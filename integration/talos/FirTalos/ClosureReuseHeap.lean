import Batteries.Tactic.OpenPrivate
import FirTalos.ConcreteResolver
import Fir.Compiler.HeapReuse

/-!
# A closure application on the reusing host

The match of an exclusive closure keeps the block, and the last projection releases it. These proofs compare the whole
application with the source and with `takeClosureApplication`, which does everything at once.

- `other_count`: the other operations neither read nor change the number of pending projections.
- `application_run`: a match and all its projections have the heap effect of the source, and leave the bytes of
  `takeClosureApplication`. The block of an exclusive closure is then among the released ones if it is large enough.
- `justified_match_returns`, `justified_projection_returns`: a justified call of the two operations does not trap.
-/

set_option autoImplicit false

namespace Fir.Wasm.Concrete

namespace LinearMemory

/-- Two memories of one size that agree outside a window. -/
def SameOff (a n : Nat) (m₁ m₂ : LinearMemory) : Prop :=
  m₁.size = m₂.size ∧ ∀ i, i < a ∨ a + n ≤ i → m₁[i]? = m₂[i]?

theorem writeByte_same {a n : Nat} {m₁ m₂ : LinearMemory} (same : SameOff a (n + 1) m₁ m₂) (v : UInt8) :
    (∃ e, m₁.writeByte a v = .error e ∧ m₂.writeByte a v = .error e) ∨
    ∃ r₁ r₂, m₁.writeByte a v = .ok r₁ ∧ m₂.writeByte a v = .ok r₂ ∧ SameOff (a + 1) n r₁ r₂ := by
  obtain ⟨size, eq⟩ := same
  unfold writeByte
  by_cases lt : a < m₁.size
  · rw [dite_eq_left lt, dite_eq_left (size ▸ lt)]
    refine .inr ⟨_, _, rfl, rfl, by simpa using size, fun i out => ?_⟩
    by_cases at_ : a = i
    · subst i; simp [lt, size ▸ lt]
    · rw [Array.getElem?_set_ne _ at_, Array.getElem?_set_ne _ at_]
      exact eq i (by omega)
  · rw [dite_eq_right lt, dite_eq_right (size ▸ lt), size]
    exact .inl ⟨_, rfl, rfl⟩

theorem writeUInt32_same {a n : Nat} {m₁ m₂ : LinearMemory} (same : SameOff a (n + 4) m₁ m₂) (v : UInt32) :
    (∃ e, m₁.writeUInt32 a v = .error e ∧ m₂.writeUInt32 a v = .error e) ∨
    ∃ r₁ r₂, m₁.writeUInt32 a v = .ok r₁ ∧ m₂.writeUInt32 a v = .ok r₂ ∧ SameOff (a + 4) n r₁ r₂ := by
  unfold writeUInt32
  simp only [bind, Except.bind]
  rcases writeByte_same (n := n + 3) same (byte32 v 0) with ⟨e, x, y⟩ | ⟨r₁, r₂, x, y, same⟩
  · rw [x, y]; exact .inl ⟨e, rfl, rfl⟩
  rw [x, y]
  rcases writeByte_same (n := n + 2) same (byte32 v 8) with ⟨e, x, y⟩ | ⟨r₁, r₂, x, y, same⟩
  · simp only [x, y]; exact .inl ⟨e, rfl, rfl⟩
  simp only [x, y]
  rcases writeByte_same (n := n + 1) same (byte32 v 16) with ⟨e, x, y⟩ | ⟨r₁, r₂, x, y, same⟩
  · simp only [x, y]; exact .inl ⟨e, rfl, rfl⟩
  simp only [x, y]
  exact writeByte_same (n := n) same (byte32 v 24)

/-- A write covers what an earlier write left in its window. -/
theorem writeUInt32s_same {a : Nat} (ws : List UInt32) {m₁ m₂ : LinearMemory} (same : SameOff a (4 * ws.length) m₁ m₂) :
    m₁.writeUInt32s a ws = m₂.writeUInt32s a ws := by
  induction ws generalizing a m₁ m₂ with
  | nil =>
    have : m₁ = m₂ := Array.ext_getElem? fun i => same.2 i (by simp; omega)
    rw [this]
  | cons w ws ih =>
    unfold writeUInt32s
    simp only [bind, Except.bind]
    rcases writeUInt32_same (n := 4 * ws.length) (by simpa [Nat.mul_add] using same) w with ⟨e, x, y⟩ | ⟨r₁, r₂, x, y, next⟩
    · rw [x, y]
    · rw [x, y]; exact ih next

end LinearMemory

/-- A second write of a header leaves nothing of the first one. -/
theorem writeLiveHeader_twice {s t : MemoryState} {a : Word32} {first : Header}
    (bound : a.value + headerBytes ≤ s.memory.size) (ok : writeLiveHeader s a first = .ok t) (second : Header) :
    writeLiveHeader t a second = writeLiveHeader s a second := by
  obtain ⟨memory, write, post⟩ := Header.write_spec s.memory a first bound
  unfold writeLiveHeader at ok
  rw [write] at ok
  cases ok
  have same : LinearMemory.SameOff a.value (4 * second.words.length) memory s.memory := by
    refine ⟨post.size, fun i out => ?_⟩
    have b := post.byteFrame i (by simpa [Header.words] using out)
    unfold LinearMemory.readByte at b
    by_cases lt : i < s.memory.size
    · have lt' : i < memory.size := by rw [post.size]; exact lt
      simp only [Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt', Except.ok.injEq] at b ⊢
      rw [b]
    · rw [Array.getElem?_eq_none (by have := post.size; omega), Array.getElem?_eq_none (by omega)]
  have eq := LinearMemory.writeUInt32s_same _ same
  unfold writeLiveHeader Header.write
  change (liftMemory (memory.writeUInt32s a.value second.words) >>= _) = _
  rw [eq]

/-- The header that a match leaves on an exclusive closure can still be read. -/
theorem readLiveHeader_counted {s t : MemoryState} {a : Word32} {hdr : Header} (read : s.readLiveHeader a = .ok hdr)
    (count : UInt32) (ok : writeLiveHeader s a { hdr with refCount := count } = .ok t) :
    t.readLiveHeader a = .ok { hdr with refCount := count } := by
  obtain ⟨heap, _, live, minimum, aligned, size⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have bound : a.value + headerBytes ≤ s.memory.size := by omega
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory a { hdr with refCount := count } bound
  have sameSize := Header.write_preserves_size _ _ _ _ bound write
  have raw := Header.read_of_write_eq_ok _ _ _ _ bound write
  unfold writeLiveHeader at ok
  rw [write] at ok
  cases ok
  simp [MemoryState.readLiveHeader, heap, raw, bind, Except.bind, live, minimum, aligned, sameSize, size]
  rfl

/-- The release after the last projection has the same effect as a release at the match: the same bytes and the same list. -/
theorem deleteIn_counted {s t : MemoryState} {bs : ReleasedBlockIndex} {a : Word32} {hdr : Header}
    (read : s.readLiveHeader a = .ok hdr) (count : UInt32)
    (ok : writeLiveHeader s a { hdr with refCount := count } = .ok t) : deleteIn (t, bs) a = deleteIn (s, bs) a := by
  have again := readLiveHeader_counted read count ok
  obtain ⟨heap, _, _, minimum, _, size⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have twice := writeLiveHeader_twice (by omega) ok hdr.forRelease
  have nonzero : (a == Word32.zero) = false := by
    change (a.value == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro zero
    simp [Word32.classify, zero] at heap
  have tag : ({ hdr with refCount := count } : Header).isPromotedTag = hdr.isPromotedTag := rfl
  have rel : ({ hdr with refCount := count } : Header).forRelease = hdr.forRelease := rfl
  simp only [deleteIn, deleteObject, nonzero, Bool.false_eq_true, ↓reduceIte, heap, again, read, liftMemory,
    bind, Except.bind, tag, rel, twice]
  rfl

variable {s t : MemoryState} {bs : ReleasedBlockIndex} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
  {a : Word32} {md : ClosureMetadata} {app : ClosureApplication}

/-- On a closure that is not exclusive a match has the effect of `takeClosureApplication`, and leaves the list alone. -/
theorem beginApplicationIn_shared (read : readClosureMetadata s dispatch descriptors a = .ok md)
    (shared : (md.header.persistent || md.header.refCount != 1) = true) :
    beginApplicationIn (s, bs) dispatch descriptors a =
      (takeClosureApplication s dispatch descriptors a).map fun (t, app) => ((t, bs), app, projectedCaptures md.captureKinds) := by
  simp only [beginApplicationIn, read, bind, Except.bind]
  cases takeClosureApplication s dispatch descriptors a with
  | error => rfl
  | ok r => simp only [shared, ↓reduceIte]; rfl

/-- A match without projections: the release is complete, and it is the one of `delete`. -/
theorem beginApplicationIn_exclusive_done (read : readClosureMetadata s dispatch descriptors a = .ok md)
    (header : s.readLiveHeader a = .ok md.header) (persistent : md.header.persistent = false) (one : md.header.refCount = 1)
    (none_ : projectedCaptures md.captureKinds = 0)
    (take : takeClosureApplication s dispatch descriptors a = .ok (t, app)) :
    ∃ blocks, deleteIn (s, bs) a = .ok (t, blocks) ∧
      beginApplicationIn (s, bs) dispatch descriptors a = .ok ((t, blocks), app, 0) := by
  have nonzero : (a == Word32.zero) = false := by
    obtain ⟨heap, _⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a _ header
    change (a.value == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro zero
    simp [Word32.classify, zero] at heap
  have deleted : deleteObject s a = .ok t := by
    simp only [takeClosureApplication, read, bind, Except.bind] at take
    cases caps : readClosureCaptures s a 0 md.captureKinds.toList with
    | error => rw [caps] at take; cases take
    | ok lanes =>
      simp only [caps, persistent, one] at take
      cases run : deleteObject s a with
      | error e => simp [run] at take
      | ok u => simp [run, pure, Except.pure] at take; rw [take.1]
  refine ⟨bs.free a md.header, ?_, ?_⟩
  · simp only [deleteIn, deleted, Except.map, header, nonzero, Bool.false_eq_true, ↓reduceIte]
  · simp only [beginApplicationIn, read, take, bind, Except.bind, persistent, one, none_]
    rfl

/-- A match before projections. The header stays live with the count zero. The release after the
last projection then ends in the heap and the list of `delete` on the heap before the match. -/
theorem beginApplicationIn_exclusive (read : readClosureMetadata s dispatch descriptors a = .ok md)
    (header : s.readLiveHeader a = .ok md.header) (persistent : md.header.persistent = false) (one : md.header.refCount = 1)
    (some_ : projectedCaptures md.captureKinds ≠ 0)
    (take : takeClosureApplication s dispatch descriptors a = .ok (t, app)) :
    ∃ mid, writeLiveHeader s a { md.header with refCount := 0 } = .ok mid ∧
      beginApplicationIn (s, bs) dispatch descriptors a = .ok ((mid, bs), app, projectedCaptures md.captureKinds) ∧
      mid.readLiveHeader a = .ok { md.header with refCount := 0 } ∧
      finishApplicationIn (mid, bs) a = deleteIn (s, bs) a := by
  obtain ⟨_, _, _, _, _, size⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a _ header
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory a { md.header with refCount := 0 } (by omega)
  have wrote : writeLiveHeader s a { md.header with refCount := 0 } = .ok { s with memory } := by
    unfold writeLiveHeader; rw [write]; rfl
  have again := readLiveHeader_counted header 0 wrote
  refine ⟨_, wrote, ?_, again, ?_⟩
  · have guard : (md.header.persistent || md.header.refCount != 1) = false := by simp [persistent, one]
    simp only [beginApplicationIn, read, take, bind, Except.bind, guard, some_, wrote, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [← deleteIn_counted header 0 wrote]
    simp only [finishApplicationIn, again, liftMemory, bind, Except.bind, persistent]
    rfl

/-- The end of an application. A closure that is persistent or still counted stays as it is. -/
theorem finishApplicationIn_shared {hdr : Header} (header : s.readLiveHeader a = .ok hdr)
    (shared : hdr.persistent = true ∨ hdr.refCount ≠ 0) : finishApplicationIn (s, bs) a = .ok (s, bs) := by
  have : (hdr.persistent || hdr.refCount != 0) = true := by simpa using shared
  simp only [finishApplicationIn, header, liftMemory, bind, Except.bind, this, ↓reduceIte]
  rfl

/-- The list stored in the state has no effect. The hosts pass the list separately. -/
theorem deleteIn_released (list : ReleasedBlockIndex) : deleteIn ({ s with released := list }, bs) a =
    (deleteIn (s, bs) a).map fun r => ({ r.1 with released := list }, r.2) := by
  have read : MemoryState.readLiveHeader { s with released := list } a = s.readLiveHeader a := rfl
  simp only [deleteIn, deleteObject, writeLiveHeader, read]
  by_cases zero : (a == Word32.zero) = true
  · simp only [zero, ↓reduceIte]
    cases s.readLiveHeader a <;> rfl
  · by_cases heap : a.classify = .heap
    · cases s.readLiveHeader a with
      | error => simp [zero, heap, liftMemory, bind, Except.bind, Except.map]
      | ok hdr =>
        by_cases tag : hdr.isPromotedTag = true
        · simp [zero, heap, liftMemory, bind, Except.bind, Except.map, tag]
          rfl
        · cases w : Header.write s.memory a hdr.forRelease <;>
            simp [zero, heap, liftMemory, bind, Except.bind, Except.map, tag, w, pure, Except.pure]
    · simp [zero, heap, bind, Except.bind, Except.map]
      rfl

theorem finishApplicationIn_released (list : ReleasedBlockIndex) :
    finishApplicationIn ({ s with released := list }, bs) a =
      (finishApplicationIn (s, bs) a).map fun r => ({ r.1 with released := list }, r.2) := by
  have read : MemoryState.readLiveHeader { s with released := list } a = s.readLiveHeader a := rfl
  simp only [finishApplicationIn, read, deleteIn_released]
  cases s.readLiveHeader a with
  | error => rfl
  | ok hdr =>
    simp only [liftMemory, bind, Except.bind]
    split <;> rfl

end Fir.Wasm.Concrete

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Fir.LeanIR Fir.Compiler
open private closure_children count_cases transfer_order retains_away release_shared persistent_retains
  from Fir.Compiler.HeapClosureCall

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap} {a : Word32}
  {h h' : Spec.Heap .bits32} {f : Name} {arity : Nat} {xs : Array (Spec.Value .bits32)}
  {l : Spec.Location} {c : Spec.HeapCell .bits32} {bs : ReleasedBlockIndex}

theorem retain_one_with {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I) (inv : I h s)
    (rel : HeapRel tables h s m) {v : Spec.Value .bits32} (val : SpecObjectRel m a v) (ok : Spec.retains h v = .ok h') :
    ∃ t, retainClosureCapture s a = .ok t ∧ t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧ I h' t := by
  cases v with
  | erased =>
    cases val
    have same : h = h' := by injection ok
    subst h'
    exact ⟨_, retainClosureCapture_zero s, rfl, rel, inv⟩
  | scalar => cases val
  | object ref =>
    have ne : (a == Word32.zero) = false := by
      change (a.value == 0) = false
      apply beq_eq_false_iff_ne.mpr
      intro zero
      have eq : a.classify = .sentinel := by simp [Word32.classify, zero]
      cases val with
      | heap _ _ _ heap => rw [heap] at eq; contradiction
      | tagged => rw [classify_encodeImmediate_bits32] at eq; contradiction
    rw [retainClosureCapture, ne, ite_eq_right (by decide)]
    exact rel.inc_with stable inv val ok

theorem retain_many_with {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I)
    (words : List Word32) (vs : List (Spec.Value .bits32)) (inv : I h s) (rel : HeapRel tables h s m)
    (len : words.length = vs.length)
    (each : ∀ (i : Nat) w v, words[i]? = some w → vs[i]? = some v → SpecObjectRel m w v)
    (ok : vs.foldlM (fun mem x => Spec.retains mem x) h = .ok h') :
    ∃ t, words.foldlM retainClosureCapture s = .ok t ∧ t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧ I h' t := by
  induction words generalizing h s vs with
  | nil =>
    cases vs with
    | nil => cases ok; exact ⟨s, rfl, rfl, rel, inv⟩
    | cons => simp at len
  | cons w ws ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [List.foldlM_cons] at ok
      cases step : Spec.retains h v with
      | error => simp [step, bind, Except.bind] at ok
      | ok mid =>
        simp only [step, bind, Except.bind] at ok
        obtain ⟨u, first, cursor, image, inv⟩ := retain_one_with stable inv rel (each 0 w v rfl rfl) step
        obtain ⟨t, rest, endCursor, result⟩ := ih vs inv image (by simpa using len) (fun i => each (i + 1)) ok
        refine ⟨t, ?_, endCursor.trans cursor, result⟩
        rw [List.foldlM_cons, first]
        exact rest

/-- The bytes of the object at `a` behind its header, and its header but for the count, are those of `s₀`
as long as the cell lives. -/
def Untouched (s₀ : MemoryState) (hdr₀ : Header) (l : Spec.Location) (a : Word32) (h : Spec.Heap .bits32) (s : MemoryState) : Prop :=
  ∀ c, h[l]? = some c → c.live = true →
    (∃ hdr, s.readLiveHeader a = .ok hdr ∧ hdr = { hdr₀ with persistent := hdr.persistent, refCount := hdr.refCount }) ∧
    ∀ off, a.value + headerBytes ≤ off → off < a.value + hdr₀.allocationBytes.toNat →
      s.memory.readByte off = s₀.memory.readByte off

theorem Untouched.stable {s₀ : MemoryState} {hdr₀ : Header} (mapped : m l = some a) :
    CountStable tables m (Untouched s₀ hdr₀ l a) := by
  intro h s i c w hdr next new t rel atCell alive map read post _ ok inv c' at' live'
  have lt := (Array.getElem?_eq_some_iff.mp atCell).1
  obtain ⟨hdr', get, limit, _, _⟩ := rel.at_live atCell alive map
  cases read.symm.trans get
  obtain ⟨heap, _, live, minimum, aligned, size⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s w hdr read
  have bound : w.value + headerBytes ≤ s.memory.size := by omega
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory w new bound
  unfold writeLiveHeader at ok
  rw [write] at ok
  cases ok
  have byte := fun off => Header.readByte_of_write_eq_ok_other s.memory memory w new off bound write
  have sameSize := Header.write_preserves_size _ _ _ _ bound write
  by_cases eq : l = i
  · subst i
    cases map.symm.trans mapped
    rw [array_getElem?_setIfInBounds_same h next lt] at at'
    cases at'
    obtain ⟨⟨hdr₁, read₁, shape₁⟩, bytes⟩ := inv c atCell alive
    cases read.symm.trans read₁
    obtain ⟨_, shape, _⟩ := post live'
    have raw := Header.read_of_write_eq_ok _ _ _ _ bound write
    refine ⟨⟨new, ?_, ?_⟩, fun off lo hi => (byte off (.inr lo)).trans (bytes off lo hi)⟩
    · have liveNew : new.live = true := by rw [shape]; exact live
      have extent : new.allocationBytes = hdr.allocationBytes := by rw [shape]
      simp [MemoryState.readLiveHeader, heap, raw, bind, Except.bind, liveNew, extent, minimum, aligned, sameSize, size]
      rfl
    · rw [shape, shape₁]
  · rw [array_getElem?_setIfInBounds_other h next eq] at at'
    obtain ⟨⟨hdr₁, read₁, shape₁⟩, bytes⟩ := inv c' at' live'
    have disj := rel.disjoint _ _ _ _ _ _ _ _ eq at' live' atCell alive mapped map read₁ read
    have extent : hdr₁.allocationBytes = hdr₀.allocationBytes := by rw [shape₁]
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr₁ read₁).2.2.2.1
    refine ⟨⟨hdr₁, readLiveHeader_of_bytes_eq (Nat.le_of_eq sameSize.symm) read₁ (fun off lo hi => byte off (by omega)), shape₁⟩,
      fun off lo hi => (byte off (by rw [extent] at disj; omega)).trans (bytes off lo hi)⟩

/-- The captures read the same if the slots do. -/
theorem readClosureCaptures_of_bytes (ks : List AbiKind) (i : Nat)
    (same : ∀ off, closureCaptureAddress a.value i ≤ off → off < closureCaptureAddress a.value (i + ks.length) →
      t.memory.readByte off = s.memory.readByte off) :
    readClosureCaptures t a i ks = readClosureCaptures s a i ks := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    simp only [closureCaptureAddress, List.length_cons, captureSlotBytes_eq] at same
    unfold readClosureCaptures
    rw [LinearMemory.readClosureCapture_of_byteFrame s.memory t.memory _ k (fun off lt => by
        simp only [closureCaptureAddress, captureSlotBytes_eq]; exact same _ (by omega) (by omega)),
      ih (i + 1) (fun off lo hi => by
        simp only [closureCaptureAddress, captureSlotBytes_eq] at lo hi; exact same _ (by omega) (by omega))]

theorem ready_released {app : ClosureApplication} (ready : app.Ready s bs) (list : ReleasedBlockIndex) :
    app.Ready { s with released := list } bs := by
  obtain ⟨hdr, read, apart, caps⟩ := ready
  exact ⟨hdr, read, apart, (readClosureCaptures_of_bytes (s := s) (t := { s with released := list }) _ 0 fun _ _ _ => rfl).trans caps⟩

/-- The checks of a closure header do not look at the count. -/
theorem readClosureHeader_counted {hdr hdr' : Header} (read : readClosureHeader s a = .ok hdr)
    (live : t.readLiveHeader a = .ok hdr') (shape : hdr' = { hdr with persistent := hdr'.persistent, refCount := hdr'.refCount }) :
    readClosureHeader t a = .ok hdr' := by
  obtain ⟨p, c, rfl⟩ : ∃ p c, hdr' = { hdr with persistent := p, refCount := c } := ⟨_, _, shape⟩
  unfold readClosureHeader at read ⊢
  by_cases heap : a.classify = .heap
  · simp only [heap, ↓reduceIte, bind, Except.bind, pure, Except.pure] at read ⊢
    cases old : s.readLiveHeader a with
    | error e => simp [old, liftMemory] at read
    | ok h₀ =>
      simp only [old, live, liftMemory] at read ⊢
      by_cases k : (h₀.kind == ObjectKind.closure) = true
      · by_cases b : (decide (h₀.aux2.toNat < h₀.aux1.toNat) &&
            decide (align8 (headerBytes + captureSlotBytes * h₀.aux2.toNat) ≤ h₀.allocationBytes.toNat)) = true
        · simp only [k, b, ↓reduceIte] at read
          cases read
          simp only [k, b, ↓reduceIte]
        · simp only [k, b, ↓reduceIte] at read
          cases read
      · simp [k] at read
  · simp [heap, bind, Except.bind] at read

/-- Metadata that can be read have a closure header. -/
theorem readClosureHeader_of_metadata {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {md : ClosureMetadata} (read : readClosureMetadata s dispatch descriptors a = .ok md) :
    readClosureHeader s a = .ok md.header := by
  unfold readClosureMetadata at read
  cases head : readClosureHeader s a with
  | error => simp [head, bind, Except.bind] at read
  | ok hdr =>
    simp only [head, bind, Except.bind] at read
    repeat' split at read
    all_goals cases read
    all_goals rfl

/-- The captures of a persistent closure are live and persistent. -/
def CapturesPersist (h : Spec.Heap .bits32) (c : Spec.HeapCell .bits32) (xs : Array (Spec.Value .bits32)) : Prop :=
  c.persistent = true → ∀ v ∈ xs.toList, ∀ i, v.loc? = some i → ∃ child, Spec.live h i = .ok child ∧ child.persistent = true

/-- The source invariant gives the two facts about the captures. A closure does not capture itself, and the captures of
a persistent closure persist. -/
theorem captures_of_wf {mod : Spec.Module} {rt : Spec.Runtime .bits32} {roots} (wf : Spec.HeapWF mod rt roots)
    (live : Spec.live rt.heap l = .ok c) (shape : c.object = .closure f arity xs) :
    (∀ v ∈ xs.toList, v.loc? ≠ some l) ∧ CapturesPersist rt.heap c xs := by
  have children := closure_children wf live shape
  refine ⟨fun v mem same => (children v mem l same).1 rfl, fun pers v mem i loc => ?_⟩
  obtain ⟨_, child, alive, keep⟩ := children v mem i loc
  exact ⟨child, alive, keep pers⟩

/-- The transfer of a closure that is not exclusive. Every invariant of header writes goes through. -/
theorem HeapRel.take_with
    {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I) (inv : I h s)
    (rel : HeapRel tables h s m) (away : ∀ v ∈ xs.toList, v.loc? ≠ some l) (closed : CapturesPersist h c xs)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    (shape : c.object = .closure f arity xs) (shared : c.exclusive = false)
    (transfer : Transferred h l c xs h') {md : ClosureMetadata} (view : Decoded tables s m a c f arity xs md)
    {lanes : List LaneValue} (read : readClosureCaptures s a 0 md.captureKinds.toList = .ok lanes) :
    (md.header.persistent || md.header.refCount != 1) = true ∧
    ∃ t, takeClosureApplication s tables.dispatch tables.descriptors a =
      .ok (t, ⟨a, f, arity, md.captureKinds, lanes.toArray⟩) ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ I h' t ∧ ∃ c', Spec.live h' l = .ok c' ∧ c'.object = c.object := by
  unfold Transferred at transfer
  simp only [shared, Bool.false_eq_true, ↓reduceIte] at transfer
  obtain ⟨mid, kept, dropped⟩ := transfer
  rcases count_cases view.rc (spec_live_iff.mp live).2 with ⟨pers, hp, _⟩ | ⟨hp, nz, count⟩
  · have same := persistent_retains xs.toList (closed pers) kept
    subst mid
    have flag : (c.persistent || c.frozen) = true := by simp [pers]
    rw [release_shared live (.inl flag), ite_eq_left flag] at dropped
    cases dropped
    refine ⟨by simp [hp], s, ?_, rfl, rel, inv, c, live, rfl⟩
    simp only [takeClosureApplication, view.read, read, view.function, view.total, hp, bind, Except.bind, ↓reduceIte]
    rfl
  rcases count with ⟨ex, _⟩ | ⟨_, ne, many⟩
  · rw [shared] at ex; cases ex
  · have alive' : ∃ c', Spec.live h' l = .ok c' ∧ c'.object = c.object := by
      obtain ⟨same, _⟩ := retains_away xs.toList away kept
      have after : Spec.live mid l = .ok c := by rw [spec_live_iff, same]; exact spec_live_iff.mp live
      rw [release_shared after many] at dropped
      cases dropped
      split
      · exact ⟨c, after, rfl⟩
      · obtain ⟨cell, on⟩ := spec_live_iff.mp after
        exact ⟨{ c with rc := c.rc - 1 }, spec_live_iff.mpr
          ⟨array_getElem?_setIfInBounds_same _ _ (Array.getElem?_eq_some_iff.mp cell).1, on⟩, rfl⟩
    obtain ⟨first, release, retained⟩ := transfer_order live many away kept dropped
    obtain ⟨words, stored, owned, size, each, stands⟩ :=
      closure_words (s := s) (m := m) (a := a) (start := 0) (kinds := md.captureKinds.toList)
        (xs := xs.toList) (by simpa using view.count) (by
          intro i k v hk hv
          simpa only [Nat.zero_add] using view.slot i k v (by simpa using hk) (by simpa using hv))
    have obj : SpecObjectRel m a (.object (.heap l)) := val.toObjectRel (by simp)
    obtain ⟨u, decr, cursor, pre, inv⟩ := rel.dec_with stable inv obj release
    obtain ⟨t, held, endCursor, image, inv⟩ := retain_many_with stable words stored inv pre
      (size.trans stands.length_eq.symm) each (foldlM_stored retains_idle stands retained)
    refine ⟨by simp [ne], t, ?_, endCursor.trans cursor, image, inv, alive'⟩
    simp [takeClosureApplication, view.read, read, view.function, view.total, hp, nz, ne,
      owned, decr, held, bind, Except.bind, pure, Except.pure]

/-- A match on a live source closure succeeds and leaves a heap related to the heap
after the source has taken the closure. This holds before the projections as well as after them. If projections follow,
each of them finds what it needs. The end keeps the heap of a shared closure, and for an exclusive one it gives the heap
and the list of `delete` on the heap before the match. -/
theorem HeapRel.begin_application (rel : HeapRel tables h s m) (free : Free bs h s m)
    (away : ∀ v ∈ xs.toList, v.loc? ≠ some l) (closed : CapturesPersist h c xs)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    (shape : c.object = .closure f arity xs) (lt : xs.size < arity)
    (transfer : Transferred h l c xs h') :
    ∃ t bs' ks lanes old, takeClosureApplication s tables.dispatch tables.descriptors a = .ok (old, ⟨a, f, arity, ks, lanes⟩) ∧
      beginApplicationIn (s, bs) tables.dispatch tables.descriptors a =
        .ok ((t, bs'), ⟨a, f, arity, ks, lanes⟩, projectedCaptures ks) ∧
      t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧ Free bs' h' t m ∧ Captures m ks xs lanes ∧
      (projectedCaptures ks = 0 → t = old ∧
        (c.exclusive = false → bs' = bs) ∧ (c.exclusive = true → deleteIn (s, bs) a = .ok (old, bs'))) ∧
      (projectedCaptures ks ≠ 0 → bs' = bs ∧ ClosureApplication.Ready ⟨a, f, arity, ks, lanes⟩ t bs ∧
        ∃ bs'', finishApplicationIn (t, bs) a = .ok (old, bs'') ∧ old.heapCursor = s.heapCursor ∧
          HeapRel tables h' old m ∧ Free bs'' h' old m ∧
          (c.exclusive = false → old = t ∧ bs'' = bs) ∧ (c.exclusive = true → deleteIn (s, bs) a = .ok (old, bs''))) := by
  obtain ⟨md, view⟩ := rel.read_closure val live shape lt
  obtain ⟨lanes, read, caps⟩ := view.snapshot
  obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
  have mapped : m l = some a := by cases val; assumption
  have map := mapped
  obtain ⟨hdr, head, _, _, obj⟩ := rel.at_live atCell alive map
  cases head.symm.trans view.header
  simp only [ObjectRel, shape] at obj
  obtain ⟨_, _, _, _, extent, _⟩ := obj
  have closureHead := readClosureHeader_of_metadata view.read
  have apart : ∀ b ∈ bs, Apart b ⟨a, md.header.allocationBytes.toNat⟩ :=
    fun b mem => free.blocks.live b mem l c a _ atCell alive map view.header
  cases ex : c.exclusive with
  | false =>
    have start : Untouched s md.header l a h s := fun _ _ _ => ⟨⟨_, view.header, rfl⟩, fun _ _ _ => rfl⟩
    obtain ⟨guard, t, take, cursor, image, ⟨free', same⟩, c', live', shape'⟩ :=
      rel.take_with (I := fun h s' => Free bs h s' m ∧ Untouched s md.header l a h s')
        (fun rel at_ on map read post counted ok inv =>
          ⟨Free.stable rel at_ on map read post counted ok inv.1, Untouched.stable mapped rel at_ on map read post counted ok inv.2⟩)
        ⟨free, start⟩ away closed val live shape ex transfer view read
    refine ⟨t, bs, md.captureKinds, lanes.toArray, t, take, ?_, cursor, image, free', caps, (fun _ => ⟨rfl, fun _ => rfl, fun e => by cases e⟩), fun _ => ⟨rfl, ?_, bs, ?_, cursor, image, free', (fun _ => ⟨rfl, rfl⟩), (fun e => by cases e)⟩⟩
    · rw [beginApplicationIn_shared view.read guard, take]; rfl
    all_goals
      obtain ⟨atCell', alive'⟩ := spec_live_iff.mp live'
      obtain ⟨⟨hdr', read', eq⟩, bytes⟩ := same c' atCell' alive'
    · have size : hdr'.allocationBytes = md.header.allocationBytes := by rw [eq]
      refine ⟨hdr', readClosureHeader_counted closureHead read' eq, by rw [size]; exact apart, ?_⟩
      change readClosureCaptures t a 0 md.captureKinds.toList = .ok lanes
      rw [readClosureCaptures_of_bytes _ 0 (fun off lo hi => bytes off ?_ ?_), read]
      all_goals
        simp only [closureCaptureAddress, captureSlotBytes_eq, Nat.zero_add, Array.length_toList, view.count] at lo hi
        omega
    · obtain ⟨hdr₂, read₂, _, rc, _⟩ := image.at_live atCell' alive' map
      cases read'.symm.trans read₂
      refine finishApplicationIn_shared read' ?_
      rcases count_cases rc alive' with ⟨_, p, _⟩ | ⟨_, nz, _⟩
      · exact .inl p
      · exact .inr nz
  | true =>
    unfold Transferred at transfer
    rw [ite_eq_left ex] at transfer
    subst h'
    have one : md.header.persistent = false ∧ md.header.refCount = 1 := by
      rcases count_cases view.rc alive with ⟨_, _, no⟩ | ⟨p, _, ⟨_, one⟩ | ⟨no, _⟩⟩
      · rw [ex] at no; cases no
      · exact ⟨p, one⟩
      · rw [ex] at no; cases no
    obtain ⟨t, rest, deleted, cursor, image, free'⟩ := rel.delete_in free val live
    have gone : deleteObject s a = .ok t := by
      have := deleteIn_state (s, bs) a
      rw [deleted] at this
      exact this.symm
    have take : takeClosureApplication s tables.dispatch tables.descriptors a =
        .ok (t, ⟨a, f, arity, md.captureKinds, lanes.toArray⟩) := by
      simp [takeClosureApplication, view.read, read, view.function, view.total, one.1, one.2, gone, bind, Except.bind,
        pure, Except.pure]
    by_cases none_ : projectedCaptures md.captureKinds = 0
    · obtain ⟨blocks, again, run⟩ := beginApplicationIn_exclusive_done (bs := bs) view.read view.header one.1 one.2 none_ take
      cases deleted.symm.trans again
      exact ⟨t, rest, md.captureKinds, lanes.toArray, t, take, by rw [run, none_], cursor, image, free', caps, (fun _ => ⟨rfl, (fun e => by cases e), fun _ => deleted⟩),
        fun no => (no none_).elim⟩
    · obtain ⟨mid, wrote, run, head', finish⟩ := beginApplicationIn_exclusive (bs := bs) view.read view.header one.1 one.2 none_ take
      obtain ⟨mid', wrote', cursor', image', kept⟩ := rel.update_with (I := fun h s => Free bs h s m) Free.stable free
        atCell alive map view.header (next := { c with live := false, rc := 0 }) (new := { md.header with refCount := 0 })
        (by simp) (by simp)
      cases wrote.symm.trans wrote'
      refine ⟨mid, bs, md.captureKinds, lanes.toArray, t, take, run, cursor', image', kept, caps, fun no => (none_ no).elim,
        fun _ => ⟨rfl, ⟨_, readClosureHeader_counted closureHead head' rfl, apart, ?_⟩, rest, by rw [finish, deleted], cursor, image, free',
          (fun no => by cases no), fun _ => deleted⟩⟩
      obtain ⟨_, _, _, minimum, _, size⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a _ view.header
      have bound : a.value + headerBytes ≤ s.memory.size := by omega
      obtain ⟨memory, write, _⟩ := Header.write_spec s.memory a { md.header with refCount := 0 } bound
      unfold writeLiveHeader at wrote
      rw [write] at wrote
      cases wrote
      change readClosureCaptures _ a 0 md.captureKinds.toList = .ok lanes
      rw [readClosureCaptures_of_bytes (s := s) _ 0 (fun off lo _ =>
        Header.readByte_of_write_eq_ok_other s.memory memory a _ off bound write (.inr lo)), read]

/-- A match on a closure succeeds if the source can take the captures. The captures of a persistent closure need not
be known to persist here, because the match changes nothing then. -/
theorem HeapRel.begin_returns (rel : HeapRel tables h s m) (free : Free bs h s m)
    (away : ∀ v ∈ xs.toList, v.loc? ≠ some l)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    (shape : c.object = .closure f arity xs) (lt : xs.size < arity) (transfer : Transferred h l c xs h') :
    ∃ r, beginApplicationIn (s, bs) tables.dispatch tables.descriptors a = .ok r := by
  cases pers : c.persistent with
  | false =>
    obtain ⟨_, _, _, _, _, _, begun, _⟩ :=
      rel.begin_application free away (fun yes => by rw [pers] at yes; cases yes) val live shape lt transfer
    exact ⟨_, begun⟩
  | true =>
    obtain ⟨md, view⟩ := rel.read_closure val live shape lt
    obtain ⟨lanes, read, _⟩ := view.snapshot
    have flag : md.header.persistent = true := view.rc.1.trans pers
    rw [beginApplicationIn_shared view.read (by simp [flag])]
    simp [takeClosureApplication, view.read, read, view.function, view.total, flag, bind, Except.bind, pure, Except.pure, Except.map]

/-- The end of an application succeeds on every block that a projection may read. -/
theorem _root_.Fir.Wasm.Concrete.ClosureApplication.Ready.finish {s : MemoryState} {bs : ReleasedBlockIndex} {app : ClosureApplication} (ready : app.Ready s bs) :
    ∃ t bs', finishApplicationIn (s, bs) app.object = .ok (t, bs') := by
  obtain ⟨hdr, read, _⟩ := ready
  have both : s.readLiveHeader app.object = .ok hdr ∧ hdr.kind = .closure := by
    unfold readClosureHeader at read
    cases live : s.readLiveHeader app.object with
    | error => simp only [live, liftMemory, bind, Except.bind] at read; repeat' split at read
               all_goals cases read
    | ok h₀ =>
      simp only [live, liftMemory, bind, Except.bind, pure, Except.pure] at read
      repeat' split at read
      all_goals cases read
      all_goals exact ⟨rfl, by cases k : hdr.kind <;> simp_all <;> contradiction⟩
  obtain ⟨live, kind⟩ := both
  obtain ⟨heap, _, _, _, _, size⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s _ _ live
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory app.object hdr.forRelease (by omega)
  have nonzero : (app.object == Word32.zero) = false := by
    change (app.object.value == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro zero
    simp [Word32.classify, zero] at heap
  have tag : hdr.isPromotedTag = false := by simp [Header.isPromotedTag, kind]; intro e; cases e
  simp only [finishApplicationIn, live, liftMemory, bind, Except.bind]
  split
  · exact ⟨_, _, rfl⟩
  · simp [deleteIn, deleteObject, nonzero, heap, live, liftMemory, bind, Except.bind, tag, writeLiveHeader, write, Except.map,
      pure, Except.pure]

end Fir.Wasm.Concrete.SpecHeap

namespace FirTalos.Concrete
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-! ## The other operations -/

/-- The operations of a closure application. -/
def isApplication : RuntimeOp → Bool
  | .closureMatches .. | .closureProj .. => true
  | _ => false

/-- The store with `n` pending projections. -/
def withCount (n : Nat) (store : Wasm.Store Host) : Wasm.Store Host :=
  { store with host := { store.host with closureRemaining := n } }

/-- The result of a call with `n` pending projections in its store. -/
def resultCount (n : Nat) : Wasm.HostResult Host → Wasm.HostResult Host
  | .Return vs out => .Return vs (withCount n out)
  | .Trap out msg => .Trap (withCount n out) msg
  | .Throw out tag vs => .Throw (withCount n out) tag vs

private theorem heap_count (n : Nat) (st : Wasm.Store Host) :
    (clearFailure (withCount n st)).host.runtime = (clearFailure st).host.runtime := rfl
private theorem descriptors_count (n : Nat) (st : Wasm.Store Host) :
    (clearFailure (withCount n st)).host.closureDescriptors = (clearFailure st).host.closureDescriptors := rfl
private theorem dispatch_count (n : Nat) (st : Wasm.Store Host) :
    (clearFailure (withCount n st)).host.closureDispatch = (clearFailure st).host.closureDispatch := rfl

private theorem allocStep_count (n : Nat) (op : MemoryState → Except ConcreteError (MemoryState × Word32)) (st : Wasm.Store Host) :
    allocStep op (clearFailure (withCount n st)) = resultCount n (allocStep op (clearFailure st)) := by
  simp only [allocStep, heap_count]
  split <;> rfl

private theorem releaseStep_count (n : Nat) (op : MemoryState × ReleasedBlockIndex → Except ConcreteError (MemoryState × ReleasedBlockIndex))
    (st : Wasm.Store Host) : releaseStep op (clearFailure (withCount n st)) = resultCount n (releaseStep op (clearFailure st)) := by
  simp only [releaseStep, heap_count]
  split <;> rfl

set_option maxHeartbeats 1000000 in
/-- Every other operation makes the same step whatever the number of pending projections is, and keeps that number.
So the field has no effect on them. -/
theorem other_count {op : RuntimeOp} (other : isApplication op = false) {f : Wasm.HostFn Host}
    (found : reusingFn? op = some f) (n : Nat) (st : Wasm.Store Host) (args : List Wasm.Value) :
    f.invoke (withCount n st) args = resultCount n (f.invoke st args) := by
  obtain ⟨base, plain, rfl⟩ := Option.map_eq_some_iff.mp found
  cases op with
  | closureMatches | closureProj => cases other
  | closureApply => cases plain
  | literal v r =>
    cases v <;> cases plain
    · simp only [reuseStep?, naturalLiteralReuse, allocStep_count]; split <;> rfl
    · simp only [reuseStep?, stringLiteralReuse, allocStep_count]; split <;> rfl
  | allocCtor =>
    simp only [reuseStep?, allocCtorReuse, allocStep_count]; repeat' split
    all_goals rfl
  | partialApply =>
    simp only [reuseStep?, partialApplyReuse, descriptors_count, dispatch_count, allocStep_count]; repeat' split
    all_goals rfl
  | dec =>
    simp only [reuseStep?, decrementReuse, descriptors_count, releaseStep_count]; repeat' split
    all_goals rfl
  | delete =>
    simp only [reuseStep?, deleteReuse, releaseStep_count]; repeat' split
    all_goals rfl
  | box s r =>
    obtain ⟨k, picked, rfl⟩ := Option.map_eq_some_iff.mp plain
    have : reuseStep? (.box s r) = some (boxReuse k) := by unfold reuseStep?; rw [picked]; rfl
    simp only [this, boxReuse, allocStep_count]; repeat' split
    all_goals rfl
  | unbox s =>
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp plain
    simp only [reuseStep?, unboxFn, unboxStep, heap_count]; repeat' split
    all_goals rfl
  | scalarProj w o k =>
    simp only [hostFn?] at plain
    split at plain <;> cases plain
    simp only [reuseStep?, scalarProjFn, scalarProjStep, heap_count]; repeat' split
    all_goals rfl
  | scalarSet w o k =>
    simp only [hostFn?] at plain
    split at plain <;> cases plain
    simp only [reuseStep?, scalarSetFn, scalarSetStep, heap_count]; repeat' split
    all_goals rfl
  | cacheSet d k =>
    simp only [hostFn?] at plain
    split at plain <;> cases plain
    simp only [reuseStep?, cacheSetFn, cacheSetStep, heap_count, descriptors_count]; repeat' split
    all_goals rfl
  | _ =>
    cases plain
    simp only [reuseStep?, objectProjFn, objectProjStep, usizeProjFn, usizeProjStep, resetFn, resetStep, reuseFn, reuseStep,
      isSharedFn, isSharedStep, objectSetFn, objectSetStep, usizeSetFn, usizeSetStep, setTagFn, setTagStep, incrementFn,
      incrementStep, getTagFn, getTagStep, heap_count, descriptors_count]
    repeat' split
    all_goals rfl

/-! ## Match and projections on the store -/

section
variable {store : Wasm.Store Host} {a : Word32} {fn : Lean.Name} {arity fixed i : Nat} {kind : AbiKind}
  {app : ClosureApplication} {lane : LaneValue}

/-- A test that does not match is a pure read, also while an application is in progress. -/
theorem closureMatchesReuse_mismatch
    (read : closureMatches store.host.runtime.heap store.host.closureDispatch store.host.closureDescriptors a fn arity fixed = .ok 0) :
    closureMatchesReuse fn arity fixed store [objectArg a] = .Return [.i32 0] (clearFailure store) := by
  simp only [closureMatchesReuse, clearFailure, Word32.ofUInt32_ofNat_value, read]
  rfl

theorem closureMatchesReuse_match {heap : MemoryState} {blocks : ReleasedBlockIndex} {n : Nat}
    (idle : store.host.closureRemaining = 0)
    (read : closureMatches store.host.runtime.heap store.host.closureDispatch store.host.closureDescriptors a fn arity fixed = .ok 1)
    (begun : beginApplicationIn (store.host.runtime.heap, store.host.runtime.heap.released) store.host.closureDispatch
      store.host.closureDescriptors a = .ok ((heap, blocks), app, n)) :
    closureMatchesReuse fn arity fixed store [objectArg a] = .Return [.i32 1]
      { setHeap store heap blocks with host := { (setHeap store heap blocks).host with
        closureApplication? := some app, closureRemaining := n } } := by
  simp only [closureMatchesReuse, clearFailure, Word32.ofUInt32_ofNat_value, read, begun, idle]
  rfl

/-- A match while projections are pending traps. The emitted helper has one application record. -/
theorem closureMatchesReuse_active (busy : store.host.closureRemaining ≠ 0)
    (read : closureMatches store.host.runtime.heap store.host.closureDispatch store.host.closureDescriptors a fn arity fixed = .ok 1) :
    ∃ out msg, closureMatchesReuse fn arity fixed store [objectArg a] = .Trap out msg := by
  simp only [closureMatchesReuse, clearFailure, Word32.ofUInt32_ofNat_value, read, busy, ne_eq, not_false_eq_true, ↓reduceIte]
  exact ⟨_, _, rfl⟩

/-- A projection without a pending one traps, although the snapshot is still there. -/
theorem closureProjReuse_idle (idle : store.host.closureRemaining = 0) :
    ∃ out msg, closureProjReuse fn arity fixed i kind store [objectArg a] = .Trap out msg := by
  simp only [closureProjReuse, clearFailure, idle]
  cases store.host.closureApplication? <;> exact ⟨_, _, rfl⟩

/-- A projection before the last one changes the count only. -/
theorem closureProjReuse_more {n : Nat} (current : store.host.closureApplication? = some app)
    (pending : store.host.closureRemaining = n + 2) (read : app.project a fn arity fixed i kind = .ok lane) :
    closureProjReuse fn arity fixed i kind store [objectArg a] = .Return [physicalOfLane lane]
      { clearFailure store with host := { (clearFailure store).host with closureRemaining := n + 1 } } := by
  simp only [closureProjReuse, clearFailure, Word32.ofUInt32_ofNat_value, current, pending, read]
  rfl

theorem closureProjReuse_last {heap : MemoryState} {blocks : ReleasedBlockIndex}
    (current : store.host.closureApplication? = some app) (pending : store.host.closureRemaining = 1)
    (read : app.project a fn arity fixed i kind = .ok lane)
    (finish : finishApplicationIn (store.host.runtime.heap, store.host.runtime.heap.released) a = .ok (heap, blocks)) :
    closureProjReuse fn arity fixed i kind store [objectArg a] = .Return [physicalOfLane lane]
      (setHeap { store with host := { store.host with closureRemaining := 0 } } heap blocks) := by
  simp only [closureProjReuse, clearFailure, Word32.ofUInt32_ofNat_value, current, pending, read, finish, ↓reduceIte]
  rw [← current]
  rfl

/-- The projections that follow a match, in order. -/
def projections (fn : Lean.Name) (arity fixed : Nat) (a : Word32) :
    List (Nat × AbiKind) → Wasm.Store Host → Option (List Wasm.Value × Wasm.Store Host)
  | [], store => some ([], store)
  | (i, kind) :: rest, store =>
    match closureProjReuse fn arity fixed i kind store [objectArg a] with
    | .Return vs out => (projections fn arity fixed a rest out).map fun r => (vs ++ r.1, r.2)
    | _ => none

theorem projections_run {ps : List (Nat × AbiKind)} {lanes : List LaneValue} {heap : MemoryState} {blocks : ReleasedBlockIndex}
    (reads : List.Forall₂ (fun p lane => app.project a fn arity fixed p.1 p.2 = .ok lane) ps lanes) (some_ : ps ≠ [])
    (current : store.host.closureApplication? = some app) (pending : store.host.closureRemaining = ps.length)
    (finish : finishApplicationIn (store.host.runtime.heap, store.host.runtime.heap.released) a = .ok (heap, blocks)) :
    projections fn arity fixed a ps store = some (lanes.map physicalOfLane,
      setHeap { store with host := { store.host with closureRemaining := 0 } } heap blocks) := by
  induction reads generalizing store with
  | nil => exact (some_ rfl).elim
  | @cons p lane ps lanes read reads ih =>
    unfold projections
    cases ps with
    | nil =>
      cases reads
      rw [closureProjReuse_last current pending read finish]
      rfl
    | cons q ps =>
      rw [closureProjReuse_more (n := ps.length) current pending read]
      dsimp only
      rw [ih (store := { clearFailure store with host := { (clearFailure store).host with closureRemaining := ps.length + 1 } })
        (by simp) current rfl finish]
      rfl
end

/-- A match on a live source closure and then the projections it asks for. The source has taken the closure (`Transferred`
is the heap effect of `Spec.applyClosure`), and the host heap is related to that heap from the match on. At the end the
bytes are those that `takeClosureApplication` leaves. The list of released blocks is unchanged unless the closure was exclusive, and
then it is the list after `delete`. -/
theorem application_run {tables : ClosureTables} {mod : Spec.Module} {rt : Spec.Runtime .bits32} {roots}
    {store : Wasm.Store Host} {am : AddrMap} {a : Word32} {l : Spec.Location} {c : Spec.HeapCell .bits32} {f : Lean.Name}
    {arity : Nat} {xs : Array (Spec.Value .bits32)} {h' : Spec.Heap .bits32}
    (rel : MemRel true tables rt.heap store.host.runtime.heap am) (idle : store.host.closureRemaining = 0)
    (dispatch : store.host.closureDispatch = tables.dispatch) (descriptors : store.host.closureDescriptors = tables.descriptors)
    (wf : Spec.HeapWF mod rt roots) (val : SpecValueRel am (.word32 a) (.object (.heap l)))
    (live : Spec.live rt.heap l = .ok c) (shape : c.object = .closure f arity xs) (lt : xs.size < arity)
    (transfer : Transferred rt.heap l c xs h') :
    ∃ mid ks lanes old, closureMatchesReuse f arity xs.size store [objectArg a] = .Return [.i32 1] mid ∧
      takeClosureApplication store.host.runtime.heap tables.dispatch tables.descriptors a = .ok (old, ⟨a, f, arity, ks, lanes⟩) ∧
      mid.host.closureApplication? = some ⟨a, f, arity, ks, lanes⟩ ∧ mid.host.closureRemaining = projectedCaptures ks ∧
      Captures am ks xs lanes ∧ MemRel true tables h' mid.host.runtime.heap am ∧
      (mid.host.closureRemaining ≠ 0 → ClosureApplication.Ready ⟨a, f, arity, ks, lanes⟩ mid.host.runtime.heap mid.host.runtime.heap.released) ∧
      ∀ ps vs, ps.length = projectedCaptures ks →
        List.Forall₂ (fun p lane => (ClosureApplication.project ⟨a, f, arity, ks, lanes⟩ a f arity xs.size p.1 p.2) = .ok lane) ps vs →
        ∃ out blocks, projections f arity xs.size a ps mid = some (vs.map physicalOfLane, out) ∧
          out.host.closureRemaining = 0 ∧ out.host.runtime.heap = { old with released := blocks } ∧
          MemRel true tables h' out.host.runtime.heap am ∧
          (c.exclusive = false → blocks = store.host.runtime.heap.released) ∧
          (c.exclusive = true → deleteIn (store.host.runtime.heap, store.host.runtime.heap.released) a = .ok (old, blocks)) := by
  obtain ⟨t, bs', ks, lanes, old, take, begun, cursor, image, free, caps, done, more⟩ :=
    rel.1.begin_application rel.2 (captures_of_wf wf live shape).1 (captures_of_wf wf live shape).2 val live shape lt transfer
  obtain ⟨md, view⟩ := rel.1.read_closure val live shape lt
  have read : closureMatches store.host.runtime.heap store.host.closureDispatch store.host.closureDescriptors a f arity xs.size = .ok 1 := by
    rw [dispatch, descriptors, view.matches]; simp
  rw [← dispatch, ← descriptors] at begun
  refine ⟨_, ks, lanes, old, closureMatchesReuse_match idle read begun, take, rfl, rfl, caps,
    ⟨image.withReleased _, free.withReleased _⟩, fun some_ => ?_, fun ps vs count reads => ?_⟩
  · obtain ⟨rfl, ready, _⟩ := more some_
    exact ready_released ready _
  · by_cases none_ : projectedCaptures ks = 0
    · obtain ⟨rfl, keep, gone⟩ := done none_
      rw [none_] at count
      cases List.length_eq_zero_iff.mp count
      cases reads
      exact ⟨_, bs', rfl, none_, rfl, ⟨image.withReleased _, free.withReleased _⟩, keep, gone⟩
    · obtain ⟨rfl, _, bs'', finish, _, image', free', keep, gone⟩ := more none_
      have finish' : finishApplicationIn ({ t with released := store.host.runtime.heap.released }, store.host.runtime.heap.released) a
          = .ok ({ old with released := store.host.runtime.heap.released }, bs'') := by
        rw [finishApplicationIn_released, finish]; rfl
      exact ⟨_, bs'', projections_run reads (by intro e; subst e; exact none_ count.symm) rfl count.symm finish', rfl, rfl,
        ⟨image'.withReleased _, free'.withReleased _⟩, fun e => (keep e).2, gone⟩

/-! ## Justified calls do not trap -/

/-- The clause for a match can be supplied where the source applies a closure: the source invariant excludes a closure
that captures itself. -/
theorem takeable_of_wf {mod : Spec.Module} {rt : Spec.Runtime .bits32} {roots} {l : Spec.Location}
    {c : Spec.HeapCell .bits32} {f : Lean.Name} {arity : Nat} {xs : Array (Spec.Value .bits32)} {h' : Spec.Heap .bits32}
    (wf : Spec.HeapWF mod rt roots) (live : Spec.live rt.heap l = .ok c) (shape : c.object = .closure f arity xs)
    (lt : xs.size < arity) (transfer : Transferred rt.heap l c xs h') : Takeable rt.heap l c arity xs :=
  ⟨lt, (captures_of_wf wf live shape).1, h', transfer⟩

/-- A dead object stays dead when another one is retained, and it cannot be retained itself. -/
private theorem retains_dead {h h' : Spec.Heap .bits32} {i : Spec.Location} {v : Spec.Value .bits32}
    (dead : ∀ child, Spec.live h i ≠ .ok child) (step : Spec.retains h v = .ok h') :
    v.loc? ≠ some i ∧ ∀ child, Spec.live h' i ≠ .ok child := by
  unfold Spec.retains at step
  obtain ⟨_, _, step⟩ := Spec.bind_ok step
  cases v with
  | scalar => cases step
  | erased =>
    obtain ⟨_, _, step⟩ := Spec.bind_ok step
    cases step
    exact ⟨by simp [Spec.Value.loc?], dead⟩
  | object ref =>
    cases ref with
    | tagged =>
      obtain ⟨_, _, step⟩ := Spec.bind_ok step
      cases step
      exact ⟨by simp [Spec.Value.loc?], dead⟩
    | heap l =>
      obtain ⟨c, live, step⟩ := Spec.bind_ok step
      cases step
      have ne : i ≠ l := by intro same; subst same; exact dead c live
      refine ⟨by simpa [Spec.Value.loc?] using Ne.symm ne, fun child alive => dead child ?_⟩
      rw [spec_live_iff] at alive ⊢
      rwa [array_getElem?_setIfInBounds_other h _ ne] at alive

/-- The source cannot take the captures of a shared closure if one of them is dead. So no match on such a closure is
justified by that heap, and the retain of a dead object cannot make a justified match trap. -/
theorem not_takeable_of_dead {h : Spec.Heap .bits32} {l i : Spec.Location} {c : Spec.HeapCell .bits32} {arity : Nat}
    {xs : Array (Spec.Value .bits32)} {v : Spec.Value .bits32} (shared : c.exclusive = false) (mem : v ∈ xs.toList)
    (loc : v.loc? = some i) (dead : ∀ child, Spec.live h i ≠ .ok child) : ¬ Takeable h l c arity xs := by
  rintro ⟨_, _, h', transfer⟩
  unfold Transferred at transfer
  simp only [shared, Bool.false_eq_true, ↓reduceIte] at transfer
  obtain ⟨mid, kept, _⟩ := transfer
  generalize xs.toList = vs at mem kept
  induction vs generalizing h with
  | nil => cases mem
  | cons w ws ih =>
    rw [List.foldlM_cons] at kept
    cases step : Spec.retains h w with
    | error => simp [step, bind, Except.bind] at kept
    | ok next =>
      simp only [step, bind, Except.bind] at kept
      obtain ⟨other, still⟩ := retains_dead dead step
      rcases List.mem_cons.mp mem with rfl | rest
      · exact other loc
      · exact ih still rest kept

/-- A justified match returns, for every candidate. -/
theorem justified_match_returns {fn : Lean.Name} {arity fixed : Nat} {store : Wasm.Store Host} {args : List Wasm.Value}
    (ok : Justified (.closureMatches fn arity fixed) store args) :
    ∃ v out, closureMatchesReuse fn arity fixed store args = .Return [.i32 v] out := by
  obtain ⟨tables, h, am, rel, idle, dispatch, descriptors, a, l, c, rfl, val, live, f, n, xs, shape, lt, away, h', transfer⟩ := ok.closure
  obtain ⟨md, view⟩ := rel.1.read_closure val live shape lt
  have read := view.matches fn arity fixed
  rw [← dispatch, ← descriptors] at read
  split at read
  · obtain ⟨⟨⟨t, bs⟩, app, k⟩, begun⟩ := rel.1.begin_returns rel.2 away val live shape lt transfer
    rw [← dispatch, ← descriptors] at begun
    exact ⟨_, _, closureMatchesReuse_match idle read begun⟩
  · exact ⟨_, _, closureMatchesReuse_mismatch read⟩

/-- A justified projection returns, also the last one. -/
theorem justified_projection_returns {fn : Lean.Name} {arity fixed i : Nat} {kind : AbiKind} {store : Wasm.Store Host}
    {args : List Wasm.Value} (ok : Justified (.closureProj fn arity fixed i kind) store args) :
    ∃ v out, closureProjReuse fn arity fixed i kind store args = .Return [v] out := by
  obtain ⟨app, lane, current, rfl, pending, ready, read⟩ := ok.projection
  obtain ⟨n, count⟩ := Nat.exists_eq_succ_of_ne_zero pending
  cases n with
  | zero =>
    obtain ⟨t, bs, finish⟩ := ready.finish
    exact ⟨_, _, closureProjReuse_last current count read finish⟩
  | succ n => exact ⟨_, _, closureProjReuse_more current count read⟩

end FirTalos.Concrete
