import Fir.Wasm.Concrete.SpecHeapMove
import Fir.Wasm.Concrete.ReleasedBlockReuseCorrectness

/-!
# Allocation in a released block

The emitted allocator gives a released block to the next object of the same
size. Here the hosted model does the same. An operation builds the object in an empty heap,
and its bytes are copied to the released block. If no block
has the right size, the operation allocates at the frontier.

The list of released blocks is ordered like the lists of the emitted
allocator: the block released last comes first.
-/

set_option autoImplicit false
namespace Fir.Wasm.Concrete

/-- `M` with the bytes `bs` at address `a`. -/
def LinearMemory.paste (M : LinearMemory) (a : Nat) (bs : LinearMemory) : LinearMemory :=
  Array.ofFn (n := M.size) fun i => if a ≤ i.val then bs.getD (i.val - a) M[i] else M[i]

@[simp] theorem LinearMemory.paste_size (M : LinearMemory) (a : Nat) (bs : LinearMemory) : (M.paste a bs).size = M.size := by
  simp [paste]

theorem LinearMemory.paste_other (M : LinearMemory) {a x : Nat} (bs : LinearMemory) (out : x < a ∨ a + bs.size ≤ x) :
    (M.paste a bs)[x]? = M[x]? := by
  by_cases lt : x < M.size
  · rw [Array.getElem?_eq_getElem (by simpa using lt), Array.getElem?_eq_getElem lt]
    simp only [paste, Array.getElem_ofFn, Fin.getElem_fin, Option.some.injEq, ite_eq_right_iff]
    intro le
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl
  · rw [Array.getElem?_eq_none (by simpa using lt), Array.getElem?_eq_none (by omega)]

theorem LinearMemory.paste_byte (M : LinearMemory) {a off : Nat} (bs : LinearMemory) (lt : off < bs.size)
    (inside : a + off < M.size) : (M.paste a bs)[a + off]? = bs[off]? := by
  rw [Array.getElem?_eq_getElem (by simpa using inside), Array.getElem?_eq_getElem lt]
  simp [paste, Array.getD_eq_getD_getElem?, lt]

abbrev Allocated := MemoryState × ReleasedBlockIndex × Word32

/-- Copy the object at `a` in `t` to the block `b`. -/
def MemoryState.moveTo (s t : MemoryState) (a : Word32) (b : ReleasedBlock) : MemoryState :=
  { s with memory := s.memory.paste b.address.value (t.memory.extract a.value (a.value + b.bytes)) }

/-- Run an allocating operation. It uses the first released block that has the exact size. -/
def allocateIn (op : MemoryState → Except ConcreteError (MemoryState × Word32)) (blocks : ReleasedBlockIndex)
    (s : MemoryState) : Except ConcreteError Allocated :=
  let plain := (op s).map fun (t, a) => (t, blocks, a)
  match op .initial with
  | .error _ => plain
  | .ok (t, a) =>
    match blocks.takeExact (t.heapCursor - MemoryState.initial.heapCursor) with
    | none => plain
    | some (b, rest) => .ok (s.moveTo t a b, rest, b.address)

/-- The emitted allocator keeps the link to the next block behind the header. -/
def leastReusable : Nat := headerBytes + 4

/-- The list after the block of the object at `a` is released. -/
def ReleasedBlockIndex.free (blocks : ReleasedBlockIndex) (a : Word32) (hdr : Header) : ReleasedBlockIndex :=
  if leastReusable ≤ hdr.allocationBytes.toNat then ⟨a, hdr.allocationBytes.toNat⟩ :: blocks else blocks

/-- `decrementReferenceOnceFuel` with the list of released blocks. The children are released
in order, and then the block of the object itself. -/
def releaseFuel (descriptors : ClosureDescriptorTable) : Nat → MemoryState × ReleasedBlockIndex → Word32 → Bool →
    Except ConcreteError (MemoryState × ReleasedBlockIndex)
  | 0, r, a, check => (decrementReferenceOnceFuel 0 r.1 a check descriptors).map (·, r.2)
  | fuel + 1, r, a, check =>
    let same := (decrementReferenceOnceFuel (fuel + 1) r.1 a check descriptors).map (·, r.2)
    match a.classify, r.1.readLiveHeader a with
    | .heap, .ok hdr =>
      if hdr.isPromotedTag || (hdr.persistent || hdr.isFrozen) || hdr.refCount != 1 then same else do
        let owned ← readOwnedReferences r.1 a hdr descriptors
        let s ← writeLiveHeader r.1 a hdr.forRelease
        let r ← owned.foldlM (init := (s, r.2)) fun r child => releaseFuel descriptors fuel r child true
        return (r.1, r.2.free a hdr)
    | _, _ => same

/-- `decrementReferenceOnce` with the list of released blocks. -/
def releaseOnce (r : MemoryState × ReleasedBlockIndex) (a : Word32) (check : Bool)
    (descriptors : ClosureDescriptorTable := #[]) : Except ConcreteError (MemoryState × ReleasedBlockIndex) :=
  releaseFuel descriptors (r.1.heapCursor / headerBytes + 1) r a check

/-- `decrementReference` with the list of released blocks. -/
def releaseMany (r : MemoryState × ReleasedBlockIndex) (a : Word32) (amount : Nat) (check : Bool)
    (descriptors : ClosureDescriptorTable := #[]) : Except ConcreteError (MemoryState × ReleasedBlockIndex) :=
  (List.replicate amount a).foldlM (init := r) fun r a => releaseOnce r a check descriptors

/-- `deleteObject` with the list of released blocks. -/
def deleteIn (r : MemoryState × ReleasedBlockIndex) (a : Word32) : Except ConcreteError (MemoryState × ReleasedBlockIndex) :=
  (deleteObject r.1 a).map fun s =>
    match r.1.readLiveHeader a with
    | .ok hdr => if a == Word32.zero then (s, r.2) else (s, r.2.free a hdr)
    | .error _ => (s, r.2)

private theorem map_pair {α β ε : Type} (x : Except ε α) (b : β) : (x.map (·, b)).map Prod.fst = x := by cases x <;> rfl

private theorem fold_state {β : Type} {f : MemoryState × β → Word32 → Except ConcreteError (MemoryState × β)}
    {g : MemoryState → Word32 → Except ConcreteError MemoryState}
    (same : ∀ r w, (f r w).map Prod.fst = g r.1 w) (ws : List Word32) (r : MemoryState × β) :
    (ws.foldlM f r).map Prod.fst = ws.foldlM g r.1 := by
  induction ws generalizing r with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldlM_cons, bind, Except.bind, ← same r w]
    cases f r w with
    | error => rfl
    | ok r' => exact ih r'

/-- The list of blocks has no effect on the state or on a failure. -/
theorem releaseFuel_state (descriptors : ClosureDescriptorTable) (fuel : Nat) (r : MemoryState × ReleasedBlockIndex)
    (a : Word32) (check : Bool) : (releaseFuel descriptors fuel r a check).map Prod.fst =
      decrementReferenceOnceFuel fuel r.1 a check descriptors := by
  induction fuel generalizing r a check with
  | zero => exact map_pair ..
  | succ fuel ih =>
    rw [releaseFuel]
    dsimp only
    split
    · next hdr class_ read =>
      split
      · exact map_pair ..
      · next last =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at last
        obtain ⟨⟨tag, pers, froz⟩, one⟩ := last
        rw [decrementReferenceOnceFuel, class_]
        simp only [read, liftMemory, bind, Except.bind, tag, pers, froz, one, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          show ((1 : UInt32) == 0) = false from rfl, show ¬ 1 < (1 : UInt32).toNat from by decide]
        cases readOwnedReferences r.1 a hdr descriptors with
        | error => rfl
        | ok owned =>
          dsimp only
          cases writeLiveHeader r.1 a hdr.forRelease with
          | error => rfl
          | ok s =>
            dsimp only
            rw [← fold_state (g := fun s w => decrementReferenceOnceFuel fuel s w true descriptors)
              (fun r w => ih r w true) owned (s, r.2)]
            cases owned.foldlM (fun r child => releaseFuel descriptors fuel r child true) (s, r.2) <;> rfl
    · exact map_pair ..

theorem releaseOnce_state (r : MemoryState × ReleasedBlockIndex) (a : Word32) (check : Bool) (descriptors : ClosureDescriptorTable) :
    (releaseOnce r a check descriptors).map Prod.fst = decrementReferenceOnce r.1 a check descriptors :=
  releaseFuel_state ..

theorem releaseMany_state (r : MemoryState × ReleasedBlockIndex) (a : Word32) (amount : Nat) (check : Bool)
    (descriptors : ClosureDescriptorTable) :
    (releaseMany r a amount check descriptors).map Prod.fst = decrementReference r.1 a amount check descriptors :=
  fold_state (fun r w => releaseOnce_state r w check descriptors) _ r

theorem deleteIn_state (r : MemoryState × ReleasedBlockIndex) (a : Word32) :
    (deleteIn r a).map Prod.fst = deleteObject r.1 a := by
  unfold deleteIn
  cases deleteObject r.1 a with
  | error => rfl
  | ok => simp only [Except.map]; split <;> (try split) <;> rfl

namespace SpecHeap
open Fir.LeanIR

def Apart (x y : ReleasedBlock) : Prop :=
  x.address.value + x.bytes ≤ y.address.value ∨ y.address.value + y.bytes ≤ x.address.value

theorem Apart.symm {x y : ReleasedBlock} (h : Apart x y) : Apart y x := Or.symm h

/-- No released block overlaps a live object or another released block. -/
structure Blocks (blocks : ReleasedBlockIndex) (h : Spec.Heap .bits32) (s : MemoryState) (m : AddrMap) : Prop where
  fits : ∀ b ∈ blocks, b.address.classify = .heap ∧ b.address.value + b.bytes ≤ s.heapCursor ∧ headerBytes ≤ b.bytes
  apart : blocks.Pairwise Apart
  live : ∀ b ∈ blocks, ∀ (l : Spec.Location) c a hdr, h[l]? = some c → c.live = true → m l = some a →
    s.readLiveHeader a = .ok hdr → Apart b ⟨a, hdr.allocationBytes.toNat⟩

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {s t : MemoryState} {m : AddrMap} {a : Word32}
  {b : ReleasedBlock} {rest blocks : ReleasedBlockIndex}

theorem Blocks.none : Blocks [] h s m := ⟨by simp, .nil, by simp⟩

theorem Blocks.perm {bs bs' : ReleasedBlockIndex} (blocks : Blocks bs h s m) (p : bs.Perm bs') : Blocks bs' h s m :=
  ⟨fun b x => blocks.fits b (p.mem_iff.mpr x), (p.pairwise_iff Apart.symm).mp blocks.apart, fun b x => blocks.live b (p.mem_iff.mpr x)⟩

theorem Blocks.sub {bs bs' : ReleasedBlockIndex} (blocks : Blocks bs h s m) (sub : bs'.Sublist bs) : Blocks bs' h s m :=
  ⟨fun b x => blocks.fits b (sub.subset x), blocks.apart.sublist sub, fun b x => blocks.live b (sub.subset x)⟩

theorem takeExact_perm {bytes : Nat} (take : ReleasedBlockIndex.TakesExact bytes blocks b rest) : blocks.Perm (b :: rest) := by
  induction take with
  | head => exact .refl _
  | tail _ _ ih => exact (ih.cons _).trans (.swap ..)

/-- The facts about the object that an operation has built in another heap. -/
structure Built (tables : ClosureTables) (t : MemoryState) (m : AddrMap) (a : Word32) (bytes : Nat)
    (obj : Spec.HeapObject .bits32) : Prop where
  cell : CellRel tables t m a { object := obj }
  size : ∀ hdr, t.readLiveHeader a = .ok hdr → hdr.allocationBytes.toNat ≤ bytes
  bound : t.heapCursor ≤ t.memory.size

/-- Placing an object in a released block. -/
theorem HeapRel.place (rel : HeapRel tables h s m) (free : Blocks (b :: rest) h s m) {obj : Spec.HeapObject .bits32}
    {am : AddrMap} (built : Built tables t am a b.bytes obj)
    (vals : ∀ v ∈ obj.fields, ∀ w, SpecObjectRel am w v → SpecObjectRel m w v) :
    m.Extends (m.extend h.size b.address) ∧
      HeapRel tables (Spec.alloc h obj).1 (s.moveTo t a b) (m.extend h.size b.address) ∧
      SpecValueRel (m.extend h.size b.address) (.word32 b.address) (Spec.alloc h obj).2 ∧
      Blocks rest (Spec.alloc h obj).1 (s.moveTo t a b) (m.extend h.size b.address) := by
  obtain ⟨heap, limit, least⟩ := free.fits b (List.mem_cons_self ..)
  have limit' := Nat.le_trans limit rel.frontier.cursorInBounds
  have ext := m.extend_extends h.size b.address rel.fresh
  have width : (t.memory.extract a.value (a.value + b.bytes)).size ≤ b.bytes := by
    rw [Array.size_extract]; omega
  have outside {x : Nat} (out : x < b.address.value ∨ b.address.value + b.bytes ≤ x) :
      (s.moveTo t a b).memory[x]? = s.memory[x]? :=
    LinearMemory.paste_other _ _ (by omega)
  have readOut {x : Nat} (out : x < b.address.value ∨ b.address.value + b.bytes ≤ x) :
      (s.moveTo t a b).memory.readByte x = s.memory.readByte x := by
    simp only [LinearMemory.readByte, outside out]
    rw [show (s.moveTo t a b).memory.size = s.memory.size from LinearMemory.paste_size ..]
  obtain ⟨hdr, read, end_, rc, body⟩ := built.cell
  have size := built.size hdr read
  have copied : Copied t.memory (s.moveTo t a b).memory a.value b.address.value hdr.allocationBytes.toNat := by
    intro off lt
    have two : a.value + off < t.memory.size := by have := built.bound; omega
    have one : (s.moveTo t a b).memory[b.address.value + off]? = t.memory[a.value + off]? := by
      refine (LinearMemory.paste_byte _ _ (by rw [Array.size_extract]; omega) (by omega)).trans ?_
      rw [Array.getElem?_extract, ite_eq_left (by omega)]
    simp only [LinearMemory.readByte, one, Array.getElem?_eq_getElem two]
  have frontier : (s.moveTo t a b).FrontierInvariant := {
    cursorAligned := rel.frontier.cursorAligned
    cursorInBounds := by
      rw [show (s.moveTo t a b).memory.size = s.memory.size from LinearMemory.paste_size ..]
      exact rel.frontier.cursorInBounds
    unusedZero := fun x lo hi => by
      rw [outside (.inr (Nat.le_trans limit lo))]
      refine rel.frontier.unusedZero x lo ?_
      rwa [show (s.moveTo t a b).memory.size = s.memory.size from LinearMemory.paste_size ..] at hi }
  have cell : CellRel tables (s.moveTo t a b) (m.extend h.size b.address) b.address { object := obj } :=
    CellRel.moved ⟨hdr, read, end_, rc, body⟩ heap (fun v mem w val => (vals v mem w val).mono ext) (fun hdr' read' => by
      cases read.symm.trans read'
      exact ⟨copied, Nat.le_trans (Nat.add_le_add_left size _) limit⟩) frontier.cursorInBounds
  have newHeader : ∀ {r x}, (s.moveTo t a b).readLiveHeader b.address = .ok r → Apart b x →
      Apart ⟨b.address, r.allocationBytes.toNat⟩ x := by
    intro r x read' apart
    have := Copied.live (q := b.address) copied read heap
      (Nat.le_trans (Nat.add_le_add_left size _) (Nat.le_trans limit frontier.cursorInBounds))
    cases read'.symm.trans this
    exact apart.imp (Nat.le_trans (Nat.add_le_add_left size _)) id
  have old {l : Nat} {c : Spec.HeapCell .bits32} (ne : l ≠ h.size) (atCell : (h.push { object := obj })[l]? = some c) :
      h[l]? = some c := by
    have lt := (Array.getElem?_eq_some_iff.mp atCell).1
    rw [Array.size_push] at lt
    have bound : l < h.size := by omega
    rw [Array.getElem?_push_lt bound] at atCell
    rwa [Array.getElem?_eq_getElem bound]
  -- an old object has its header and its bytes
  have kept {l c w} (atCell : h[l]? = some c) (alive : c.live = true) (map : m l = some w) :
      ∃ r, s.readLiveHeader w = .ok r ∧ (s.moveTo t a b).readLiveHeader w = .ok r ∧
        CellRel tables (s.moveTo t a b) (m.extend h.size b.address) w c := by
    obtain ⟨w', map', _, rel'⟩ := rel.live l c atCell alive
    cases map.symm.trans map'
    have away : ∀ r, s.readLiveHeader w = .ok r → ∀ off, w.value ≤ off → off < w.value + r.allocationBytes.toNat →
        (s.moveTo t a b).memory.readByte off = s.memory.readByte off := by
      intro r read off lo hi
      have : Apart b ⟨w, r.allocationBytes.toNat⟩ := free.live b (List.mem_cons_self ..) l c w r atCell alive map read
      refine readOut ?_
      rcases this with le | le
      · exact .inr (Nat.le_trans le lo)
      · exact .inl (Nat.lt_of_lt_of_le hi le)
    have size : s.memory.size ≤ (s.moveTo t a b).memory.size := Nat.le_of_eq (LinearMemory.paste_size ..).symm
    have next := rel'.of_bytes_eq (t := s.moveTo t a b) ext (Nat.le_refl _) size away
    obtain ⟨r, read, _⟩ := rel'
    have least := (MemoryState.PrefixExtension.readLiveHeader_facts s w r read).2.2.2.1
    exact ⟨r, read, readLiveHeader_of_bytes_eq size read (fun off lo hi => away r read off lo (by omega)), next⟩
  have mapOld {l w} (ne : l ≠ h.size) (map : m.extend h.size b.address l = some w) : m l = some w := by
    rwa [AddrMap.extend_other m b.address ne] at map
  refine ⟨ext, ?_, SpecValueRel.heap h.size b.address (m.extend_self _ _) heap, ?_⟩
  · refine { frontier, cursorPos := rel.cursorPos, domainBound := ?_, live := ?_, disjoint := ?_ }
    · intro l w found
      simp only [Spec.alloc, Array.size_push]
      by_cases eq : l = h.size
      · rw [eq]; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (rel.domainBound l w (mapOld eq found))
    · intro l c atCell alive
      by_cases eq : l = h.size
      · subst l
        simp [Spec.alloc] at atCell
        subst c
        exact ⟨b.address, m.extend_self _ _, heap, cell⟩
      · obtain ⟨w, map, class_, _⟩ := rel.live l c (old eq atCell) alive
        obtain ⟨_, _, _, next⟩ := kept (old eq atCell) alive map
        exact ⟨w, ext _ _ map, class_, next⟩
    · intro l₁ l₂ c₁ c₂ w₁ w₂ r₁ r₂ ne at₁ live₁ at₂ live₂ map₁ map₂ read₁ read₂
      by_cases eq₁ : l₁ = h.size
      · have ne₂ : l₂ ≠ h.size := fun e => ne (eq₁.trans e.symm)
        subst l₁
        rw [AddrMap.extend_self] at map₁
        cases map₁
        obtain ⟨r, before, after, _⟩ := kept (old ne₂ at₂) live₂ (mapOld ne₂ map₂)
        cases read₂.symm.trans after
        exact newHeader read₁ (free.live b (List.mem_cons_self ..) _ _ _ _ (old ne₂ at₂) live₂ (mapOld ne₂ map₂) before)
      · obtain ⟨r, before, after, _⟩ := kept (old eq₁ at₁) live₁ (mapOld eq₁ map₁)
        cases read₁.symm.trans after
        by_cases eq₂ : l₂ = h.size
        · subst l₂
          rw [AddrMap.extend_self] at map₂
          cases map₂
          exact (newHeader read₂ (free.live b (List.mem_cons_self ..) _ _ _ _ (old eq₁ at₁) live₁ (mapOld eq₁ map₁) before)).symm
        · obtain ⟨r', before', after', _⟩ := kept (old eq₂ at₂) live₂ (mapOld eq₂ map₂)
          cases read₂.symm.trans after'
          exact rel.disjoint _ _ _ _ _ _ _ _ ne (old eq₁ at₁) live₁ (old eq₂ at₂) live₂ (mapOld eq₁ map₁) (mapOld eq₂ map₂)
            before before'
  · refine ⟨fun x mem => free.fits x (List.mem_cons_of_mem _ mem), (List.pairwise_cons.mp free.apart).2, ?_⟩
    intro x mem l c w r atCell alive map read
    by_cases eq : l = h.size
    · subst l
      rw [AddrMap.extend_self] at map
      cases map
      exact (newHeader read ((List.pairwise_cons.mp free.apart).1 x mem)).symm
    · obtain ⟨r', before, after, _⟩ := kept (old eq atCell) alive (mapOld eq map)
      cases read.symm.trans after
      exact free.live x (List.mem_cons_of_mem _ mem) l c w r (old eq atCell) alive (mapOld eq map) before

/-- What an operation does when it allocates one block of `bytes` bytes for `obj`. -/
structure Allocates (tables : ClosureTables) (s t : MemoryState) (m : AddrMap) (a : Word32) (bytes : Nat)
    (obj : Spec.HeapObject .bits32) : Prop where
  frontier : t.FrontierInvariant
  growth : s.PrefixExtension t
  fresh : s.heapCursor ≤ a.value
  heap : a.classify = .heap
  cell : CellRel tables t m a { object := obj }
  spent : t.heapCursor = s.heapCursor + bytes

theorem Allocates.built {bytes : Nat} {obj : Spec.HeapObject .bits32} (new : Allocates tables s t m a bytes obj) :
    Built tables t m a bytes obj := by
  refine ⟨new.cell, fun hdr read => ?_, new.frontier.cursorInBounds⟩
  obtain ⟨hdr', read', limit, _⟩ := new.cell
  cases read.symm.trans read'
  have := new.fresh
  have := new.spent
  omega

/-- The object of an allocation, from the relation on the new heap. -/
theorem Allocates.of_rel {bytes : Nat} {obj : Spec.HeapObject .bits32} (next : HeapRel tables (Spec.alloc h obj).1 t (m.extend h.size a))
    (growth : s.PrefixExtension t) (fresh : s.heapCursor ≤ a.value) (spent : t.heapCursor = s.heapCursor + bytes) :
    Allocates tables s t (m.extend h.size a) a bytes obj := by
  obtain ⟨w, map, heap, cell⟩ := next.live h.size { object := obj } (by simp [Spec.alloc]) rfl
  rw [AddrMap.extend_self] at map
  cases map
  exact ⟨next.frontier, growth, fresh, heap, cell, spent⟩

/-- Blocks stay free when an object is allocated at the frontier. -/
theorem Blocks.grow (rel : HeapRel tables h s m) (free : Blocks blocks h s m) {bytes : Nat} {obj : Spec.HeapObject .bits32}
    (new : Allocates tables s t (m.extend h.size a) a bytes obj) :
    Blocks blocks (Spec.alloc h obj).1 t (m.extend h.size a) := by
  refine ⟨fun b mem => ?_, free.apart, fun b mem l c w r atCell alive map read => ?_⟩
  · obtain ⟨heap, limit, least⟩ := free.fits b mem
    exact ⟨heap, Nat.le_trans limit new.growth.cursor, least⟩
  · by_cases eq : l = h.size
    · subst l
      rw [AddrMap.extend_self] at map
      cases map
      exact .inl (Nat.le_trans (free.fits b mem).2.1 new.fresh)
    · rw [AddrMap.extend_other m a eq] at map
      have atOld : h[l]? = some c := by
        change (h.push { object := obj })[l]? = some c at atCell
        have lt := (Array.getElem?_eq_some_iff.mp atCell).1
        rw [Array.size_push] at lt
        have bound : l < h.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) eq
        rw [Array.getElem?_push_lt bound] at atCell
        rwa [Array.getElem?_eq_getElem bound]
      obtain ⟨w', map', _, r', read', bound, _⟩ := rel.live l c atOld alive
      cases map.symm.trans map'
      have least := (MemoryState.PrefixExtension.readLiveHeader_facts s w r' read').2.2.2.1
      cases read.symm.trans (new.growth.readLiveHeader_eq_ok w r' (by omega) read')
      exact free.live b mem l c w r atOld alive map read'

/-- The same heap with every object dead. It is related to the empty memory, with the same map. -/
def allDead (h : Spec.Heap .bits32) : Spec.Heap .bits32 := h.map fun c => { c with live := false }

theorem HeapRel.scratch (rel : HeapRel tables h s m) : HeapRel tables (allDead h) .initial m := by
  have dead {l : Nat} {c : Spec.HeapCell .bits32} (atCell : (allDead h)[l]? = some c) (alive : c.live = true) : False := by
    simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at atCell
    obtain ⟨_, _, rfl⟩ := atCell
    cases alive
  exact {
    frontier := MemoryState.initial_frontierInvariant
    cursorPos := by decide
    domainBound := fun l w map => by simpa [allDead] using rel.domainBound l w map
    live := fun l c atCell alive => (dead atCell alive).elim
    disjoint := fun _ _ _ _ _ _ _ _ _ atCell alive => (dead atCell alive).elim }

/-- A value that has a word in `m` keeps it in every larger map. -/
theorem _root_.Fir.Wasm.Concrete.SpecObjectRel.known {m n : AddrMap} {w w' : Word32} {v : Spec.Value .bits32}
    (known : SpecObjectRel m w' v) (ext : m.Extends n) (val : SpecObjectRel n w v) : SpecObjectRel m w v := by
  cases val with
  | tagged p b => exact .tagged p b
  | erased => exact .erased
  | heap l _ map heap =>
    cases known with
    | heap _ _ map' _ =>
      cases (ext _ _ map').symm.trans map
      exact .heap l w map' heap

/-- An allocation, in a released block or at the frontier. The premise `ok` describes the operation
on any related heap. -/
theorem HeapRel.alloc_in (rel : HeapRel tables h s m) (free : Blocks blocks h s m)
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)} {bytes : Nat} {obj : Spec.HeapObject .bits32}
    (known : ∀ v ∈ obj.fields, ∀ l, v.loc? = some l → ∃ w, SpecObjectRel m w v)
    (ok : ∀ {h₀ s₀ t₀ a₀}, HeapRel tables h₀ s₀ m → h₀.size = h.size → op s₀ = .ok (t₀, a₀) →
      Allocates tables s₀ t₀ (m.extend h.size a₀) a₀ bytes obj)
    (ran : Fir.Wasm.Concrete.allocateIn op blocks s = .ok (t, rest, a)) :
    m.Extends (m.extend h.size a) ∧ HeapRel tables (Spec.alloc h obj).1 t (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h obj).2 ∧
      Blocks rest (Spec.alloc h obj).1 t (m.extend h.size a) ∧
      s.heapCursor ≤ t.heapCursor ∧ t.heapCursor ≤ s.heapCursor + bytes := by
  have direct (ran : (op s).map (fun (t, a) => (t, blocks, a)) = .ok (t, rest, a)) : m.Extends (m.extend h.size a) ∧
      HeapRel tables (Spec.alloc h obj).1 t (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h obj).2 ∧
      Blocks rest (Spec.alloc h obj).1 t (m.extend h.size a) ∧
      s.heapCursor ≤ t.heapCursor ∧ t.heapCursor ≤ s.heapCursor + bytes := by
    cases done : op s with
    | error => rw [done] at ran; cases ran
    | ok r =>
      rw [done] at ran
      cases ran
      have new := ok rel rfl done
      obtain ⟨ext, next, val⟩ := rel.alloc new.frontier new.growth new.fresh new.heap new.cell
      exact ⟨ext, next, val, free.grow rel new, new.growth.cursor, Nat.le_of_eq new.spent⟩
  unfold Fir.Wasm.Concrete.allocateIn at ran
  dsimp only at ran
  split at ran
  · exact direct ran
  · next t₀ a₀ done =>
    split at ran
    · exact direct ran
    · next b rest' found =>
      cases ran
      have take := ReleasedBlockIndex.takeExact_sound found
      have new := ok rel.scratch (by simp [allDead]) done
      have size : b.bytes = bytes := by
        rw [take.selectedExact, new.spent]
        omega
      obtain ⟨ext, next, val, left⟩ := rel.place (free.perm (takeExact_perm take)) (size ▸ new.built)
        fun v mem w val => by
          cases val with
          | tagged p b => exact .tagged p b
          | erased => exact .erased
          | heap l _ map heap =>
            exact (known _ mem l rfl).elim fun _ k => k.known (m.extend_extends h.size a₀ rel.fresh) (.heap l _ map heap)
      exact ⟨ext, next, val, left, Nat.le_refl _, Nat.le_add_right ..⟩

/-- With a released block of the right size, the allocation does not look at the frontier. -/
theorem allocateIn_reuses {op : MemoryState → Except ConcreteError (MemoryState × Word32)} {b : ReleasedBlock}
    {t₀ : MemoryState} {a₀ : Word32} (alone : op .initial = .ok (t₀, a₀))
    (found : blocks.takeExact (t₀.heapCursor - MemoryState.initial.heapCursor) = some (b, rest)) :
    Fir.Wasm.Concrete.allocateIn op blocks s = .ok (s.moveTo t₀ a₀ b, rest, b.address) := by
  simp only [Fir.Wasm.Concrete.allocateIn, alone, found]

/-- An allocation fails only if no released block fits and the operation fails at the frontier. -/
theorem allocateIn_fails {op : MemoryState → Except ConcreteError (MemoryState × Word32)} {e : ConcreteError}
    (ran : Fir.Wasm.Concrete.allocateIn op blocks s = .error e) : op s = .error e ∧
      ∀ t₀ a₀, op .initial = .ok (t₀, a₀) → blocks.takeExact (t₀.heapCursor - MemoryState.initial.heapCursor) = none := by
  unfold Fir.Wasm.Concrete.allocateIn at ran
  dsimp only at ran
  have direct (ran : (op s).map (fun (t, a) => (t, blocks, a)) = .error e) : op s = .error e := by
    cases done : op s with
    | error => rw [done] at ran; cases ran; rfl
    | ok => rw [done] at ran; cases ran
  split at ran
  · next bad => exact ⟨direct ran, fun _ _ ok => by rw [bad] at ok; cases ok⟩
  · next done =>
    split at ran
    · next none_ => exact ⟨direct ran, fun _ _ ok => by cases done.symm.trans ok; exact none_⟩
    · cases ran

end SpecHeap
end Fir.Wasm.Concrete
