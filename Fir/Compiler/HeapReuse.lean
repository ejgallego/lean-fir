module

public import Fir.Compiler.PrimitiveHeap
public import Fir.Compiler.HeapClosureCall
public import Fir.Compiler.HeapNumbers
public import Fir.Wasm.Concrete.SpecHeapCanonicalAlloc
public import Fir.Wasm.Concrete.SpecHeapPersist
public import Fir.Wasm.Concrete.SpecHeapReleased
public import Fir.Wasm.Concrete.SpecHeapReuse
public import Fir.Wasm.Concrete.SpecHeapUpdate

/-!
# Which operations may allocate in a released block

`HeapRel.allocateIn` has one premise per operation. This file proves it for
leaf objects, constructors and closures. An operation that returns a tagged
value allocates nothing.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Lean.Compiler (LCNF.CtorInfo)

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {s t : MemoryState} {m : AddrMap} {a : Word32}
  {blocks rest : ReleasedBlockIndex}

/-- The released blocks are free, and the headers of the live objects have canonical words. The emitted
helpers compare whole header words, and the linked module keeps its lists in the free blocks. Live numbers
have the least count of limbs, because the number helpers trap on any other count. -/
structure Free (blocks : ReleasedBlockIndex) (h : Spec.Heap .bits32) (s : MemoryState) (m : AddrMap) : Prop where
  blocks : Blocks blocks h s m
  headers : CanonicalFrom 0 h s m
  numbers : Numbers h s m

theorem CanonicalFrom.weaken {low : Nat} (inv : CanonicalFrom low h s m) : CanonicalFrom 0 h s m :=
  ⟨Nat.zero_le _, fun l c a hdr cell live map read => ⟨Nat.zero_le _, (inv.header l c a hdr cell live map read).2⟩⟩

theorem CanonicalFrom.withReleased {low : Nat} (inv : CanonicalFrom low h s m) (list : ReleasedBlockIndex) :
    CanonicalFrom low h { s with released := list } m := ⟨inv.cursor, inv.header⟩

theorem Free.withReleased (free : Free blocks h s m) (list : ReleasedBlockIndex) :
    Free blocks h { s with released := list } m :=
  ⟨free.blocks.withReleased list, free.headers.withReleased list, free.numbers⟩

/-- Every step that writes whole headers of live objects keeps these facts. -/
theorem Free.stable : CountStable tables m fun h s => Free blocks h s m := by
  intro h s l c a hdr next new t rel atCell alive map read post counted ok inv
  exact ⟨Blocks.stable rel atCell alive map read post counted ok inv.blocks,
    CanonicalFrom.stable rel atCell alive map read post counted ok inv.headers,
    Numbers.stable rel atCell alive map read post counted ok inv.numbers⟩

theorem HeapRel.persist_free (rel : HeapRel tables h s m) {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (val : SpecObjectRel m a v) (step : Spec.persistAt h.size h v = .ok h')
    (ok : markPersistent s a tables.descriptors = .ok t) (free : Free blocks h s m) : Free blocks h' t m := by
  obtain ⟨_, again, _, _, canonical⟩ := rel.persist val step
  cases ok.symm.trans again
  obtain ⟨_, same, _, _, numbers⟩ := rel.persist_with (I := fun h s => Numbers h s m)
    (CountStable.marks Numbers.stable) free.numbers val step
  cases ok.symm.trans same
  exact ⟨rel.persist_blocks val step ok free.blocks, canonical free.headers, numbers⟩

/-- A header that is copied to another address keeps its words. -/
theorem exactWords_copied {a b : Word32} {hdr : Header} (exact : hdr.ExactWords s.memory a)
    (same : ∀ off, off < headerBytes → t.memory.readByte (b.value + off) = s.memory.readByte (a.value + off)) :
    hdr.ExactWords t.memory b where
  wordAt i w at_ := by
    have lt : i < 8 := by simpa [Header.words] using (List.getElem?_eq_some_iff.mp at_).1
    rw [← exact.wordAt i w at_]
    unfold headerBytes at same
    unfold LinearMemory.readUInt32
    have := same (4 * i) (by omega)
    have := same (4 * i + 1) (by omega)
    have := same (4 * i + 2) (by omega)
    have := same (4 * i + 3) (by omega)
    simp only [← Nat.add_assoc] at *
    simp_all only

/-- An allocation in a released block, or at the frontier, keeps the headers canonical. The premise
`kept` describes the operation on any related heap. -/
theorem CanonicalFrom.alloc_in (inv : CanonicalFrom 0 h s m) (rel : HeapRel tables h s m) (free : Blocks blocks h s m)
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)} {obj : Spec.HeapObject .bits32}
    (kept : ∀ {h₀ s₀ t₀ a₀}, HeapRel tables h₀ s₀ m → h₀.size = h.size → CanonicalFrom 0 h₀ s₀ m → op s₀ = .ok (t₀, a₀) →
      CanonicalFrom 0 (Spec.alloc h₀ obj).1 t₀ (m.extend h.size a₀) ∧ ∃ hdr, t₀.readLiveHeader a₀ = .ok hdr)
    (ran : allocateIn op blocks s = .ok (t, rest, a))
    (next : HeapRel tables (Spec.alloc h obj).1 t (m.extend h.size a)) :
    CanonicalFrom 0 (Spec.alloc h obj).1 t (m.extend h.size a) := by
  have direct (ran : (op s).map (fun (t, a) => (t, blocks, a)) = .ok (t, rest, a)) :
      CanonicalFrom 0 (Spec.alloc h obj).1 t (m.extend h.size a) := by
    cases done : op s with
    | error => rw [done] at ran; cases ran
    | ok r => rw [done] at ran; cases ran; exact (kept rel rfl inv done).1
  unfold allocateIn at ran
  dsimp only at ran
  split at ran
  · exact direct ran
  · next t₀ a₀ done =>
    split at ran
    · exact direct ran
    · next b rest' found =>
      cases ran
      have take := ReleasedBlockIndex.takeExact_sound found
      have none_ : CanonicalFrom 0 (allDead h) .initial m := ⟨Nat.zero_le _, fun l c a hdr cell live => by
        simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at cell
        obtain ⟨_, _, rfl⟩ := cell
        cases live⟩
      obtain ⟨canon, hdr, read⟩ := kept rel.scratch (by simp [allDead]) none_ done
      have size : (allDead h).size = h.size := by simp [allDead]
      have built := canon.header h.size { object := obj } a₀ hdr (by rw [← size]; simp [Spec.alloc]) rfl (m.extend_self _ _) read
      have mem := (takeExact_perm take).mem_iff.mpr (List.mem_cons_self ..)
      obtain ⟨heap, limit, least⟩ := free.fits b mem
      have limit' := Nat.le_trans limit rel.frontier.cursorInBounds
      have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ a₀ hdr read
      have width : (t₀.memory.extract a₀.value (a₀.value + b.bytes)).size ≤ b.bytes := by
        rw [Array.size_extract]; omega
      have outside {x : Nat} (out : x < b.address.value ∨ b.address.value + b.bytes ≤ x) :
          (s.moveTo t₀ a₀ b).memory.readByte x = s.memory.readByte x := by
        simp only [LinearMemory.readByte]
        rw [show (s.moveTo t₀ a₀ b).memory[x]? = s.memory[x]? from LinearMemory.paste_other _ _ (by omega),
          show (s.moveTo t₀ a₀ b).memory.size = s.memory.size from LinearMemory.paste_size ..]
      have copied : ∀ off, off < headerBytes →
          (s.moveTo t₀ a₀ b).memory.readByte (b.address.value + off) = t₀.memory.readByte (a₀.value + off) := by
        intro off lt
        have two : a₀.value + off < t₀.memory.size := by omega
        have one : (s.moveTo t₀ a₀ b).memory[b.address.value + off]? = t₀.memory[a₀.value + off]? := by
          refine (LinearMemory.paste_byte _ _ (by rw [Array.size_extract]; omega) (by omega)).trans ?_
          rw [Array.getElem?_extract, ite_eq_left (by omega)]
        simp only [LinearMemory.readByte, one, Array.getElem?_eq_getElem two]
      refine ⟨Nat.zero_le _, fun l c w r cell live map get => ⟨Nat.zero_le _, ?_⟩⟩
      by_cases eq : l = h.size
      · subst l
        rw [AddrMap.extend_self] at map
        cases map
        have moved := exactWords_copied (t := s.moveTo t₀ a₀ b) (b := b.address) built.2.1 copied
        have raw := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ r get).2.1
        have same : r = hdr := by
          have : Header.read (s.moveTo t₀ a₀ b).memory b.address = .ok hdr := by
            rw [← facts.2.1]
            have word : ∀ i, i + 4 ≤ headerBytes → (s.moveTo t₀ a₀ b).memory.readUInt32 (b.address.value + i) =
                t₀.memory.readUInt32 (a₀.value + i) := by
              intro i le
              simp only [LinearMemory.readUInt32, Nat.add_assoc]
              rw [copied i (by omega), copied (i + 1) (by omega), copied (i + 2) (by omega), copied (i + 3) (by omega)]
            simp only [Header.read, word _ (show headerKindOffset + 4 ≤ headerBytes by decide),
              word _ (show headerFlagsOffset + 4 ≤ headerBytes by decide), word _ (show headerRefCountOffset + 4 ≤ headerBytes by decide),
              word _ (show headerAllocationBytesOffset + 4 ≤ headerBytes by decide), word _ (show headerAux0Offset + 4 ≤ headerBytes by decide),
              word _ (show headerAux1Offset + 4 ≤ headerBytes by decide), word _ (show headerAux2Offset + 4 ≤ headerBytes by decide),
              word _ (show headerAux3Offset + 4 ≤ headerBytes by decide)]
          exact Except.ok.inj (raw.symm.trans this)
        subst same
        exact ⟨moved, built.2.2⟩
      · rw [AddrMap.extend_other m _ eq] at map
        have old : h[l]? = some c := by
          change (h.push { object := obj })[l]? = some c at cell
          have lt := (Array.getElem?_eq_some_iff.mp cell).1
          rw [Array.size_push] at lt
          have bound : l < h.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) eq
          rw [Array.getElem?_push_lt bound] at cell
          rwa [Array.getElem?_eq_getElem bound]
        obtain ⟨r', before, _⟩ := rel.at_live old live map
        have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w r' before).2.2.2.1
        have apart := free.live b mem l c w r' old live map before
        have bytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
            (s.moveTo t₀ a₀ b).memory.readByte off = s.memory.readByte off := fun off lo hi =>
          outside (by rcases apart with h | h <;> dsimp only at h <;> omega)
        have after := readLiveHeader_of_bytes_eq (s₂ := s.moveTo t₀ a₀ b)
          (Nat.le_of_eq (LinearMemory.paste_size ..).symm) before bytes
        cases after.symm.trans get
        obtain ⟨_, exact, zero⟩ := inv.header l c w r old live map before
        exact ⟨exactWords_of_bytes_eq exact bytes, zero⟩

/-- What an allocation in `h` gives, in a released block or at the frontier. -/
structure Took (tables : ClosureTables) (h : Spec.Heap .bits32) (s t : MemoryState) (m : AddrMap) (a : Word32)
    (rest : ReleasedBlockIndex) (obj : Spec.HeapObject .bits32) : Prop where
  ext : m.Extends (m.extend h.size a)
  heap : HeapRel tables (Spec.alloc h obj).1 t (m.extend h.size a)
  val : SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h obj).2
  free : Free rest (Spec.alloc h obj).1 t (m.extend h.size a)
  growth : s.heapCursor ≤ t.heapCursor
  spent : t.heapCursor ≤ s.heapCursor + objectBytes obj

theorem leaf_canonical (rel : HeapRel tables h s m) (inv : CanonicalFrom 0 h s m) {o : Spec.HeapObject .bits32}
    (fine : Primitives.answerable (.leaf o) = true) (ok : Primitives.allocateLeaf s o = .ok (t, a)) :
    CanonicalFrom 0 (Spec.alloc h o).1 t (m.extend h.size a) := by
  have p := Primitives.allocateLeaf_placed rel fine ok
  have ext := m.extend_extends h.size a rel.fresh
  have val : SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h o).2 := .heap h.size a (m.extend_self _ _) p.heap
  have leaf := Primitives.answerable_isLeaf fine
  cases o with
  | string x => exact inv.payload rel (.string x) ok rfl ext val
  | integer i => exact inv.payload rel (.heapInteger i) ok rfl ext val
  | natural n =>
    have big : Impure.maxTaggedPayload < n := of_decide_eq_true fine
    have off : ¬ n ≤ WordSize.bits32.maxTaggedPayload := Nat.not_le_of_lt big
    exact inv.payload rel (.natural n) ok (by simp only [Payload.source, Spec.literal, off, ↓reduceIte]; rfl) ext val
  | boxed x =>
    have off : x.type.boxIsTagged .bits32 = false := by simpa [Primitives.answerable] using fine
    exact inv.payload rel (.box x) ok (by simp only [Payload.source, off]; rfl) ext val
  | byteArray b =>
    have run : Primitives.allocateByteArray s b = .ok (t, a) := ok
    have short := containerExtent_eq (Primitives.allocateByteArray_small run)
    unfold Primitives.allocateByteArray at run
    rw [short] at run
    cases block : s.allocateObject .byteArray b.data.toList.length false
        Fir.Wasm.Emit.ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat b.size) with
    | error => rw [block] at run; cases run
    | ok pair =>
      obtain ⟨mid, a'⟩ := pair
      rw [block] at run
      simp only [liftMemory, Bind.bind, Except.bind] at run
      cases write : writeStringBytes mid.memory a'.value 0 b.data.toList with
      | error => rw [write] at run; cases run
      | ok memory =>
        rw [write] at run
        cases run
        have extent := MemoryState.allocateObject_extent block
        have room := align8_ge (headerBytes + b.data.toList.length)
        have post := writeStringBytes_post mid.memory memory a.value 0 b.data.toList
          (Nat.le_trans (by omega) (rel.frontier.allocateObject block).cursorInBounds) write
        exact inv.object rel block p.growth post.size (fun off high => post.byteFrame off (.inl (by omega))) ext val
  | _ => cases leaf

theorem HeapRel.leaf_in (rel : HeapRel tables h s m) (free : Free blocks h s m) {o : Spec.HeapObject .bits32}
    (fine : Primitives.answerable (.leaf o) = true)
    (ran : allocateIn (Primitives.allocateLeaf · o) blocks s = .ok (t, rest, a)) : Took tables h s t m a rest o := by
  obtain ⟨ext, heap, val, free', growth, spent⟩ := rel.alloc_in (bytes := cellBytes o) (obj := o) free.blocks
    (fun v mem => by
      have leaf := Primitives.answerable_isLeaf fine
      cases o <;> first | (cases leaf; done) | exact absurd mem (Array.not_mem_empty _))
    (fun rel _ ok => by
      have p := Primitives.allocateLeaf_placed rel fine ok
      exact ⟨p.frontier, p.growth, p.fresh, p.heap, p.cell _, p.spent⟩) ran
  have headers := free.headers.alloc_in (obj := o) rel free.blocks (fun rel size inv ok => by
    have p := Primitives.allocateLeaf_placed rel fine ok
    obtain ⟨hdr, read, _⟩ := p.cell m
    rw [← size]
    exact ⟨leaf_canonical rel inv fine ok, hdr, read⟩) ran heap
  have numbers := free.numbers.alloc_in (bytes := cellBytes o) (obj := o) rel free.blocks (fun rel _ ok => by
    have p := Primitives.allocateLeaf_placed rel fine ok
    exact ⟨⟨p.frontier, p.growth, p.fresh, p.heap, p.cell _, p.spent⟩, leaf_number rel fine ok⟩) ran
  exact ⟨ext, heap, val, ⟨free', headers, numbers⟩, growth, Nat.le_trans spent (Nat.add_le_add_left (cellBytes_le o) _)⟩

theorem HeapRel.ctor_in (rel : HeapRel tables h s m) (free : Free blocks h s m)
    {info : LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true) (ref : info.isRef = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x → ∃ w, fields[i]? = some w ∧ SpecObjectRel m w x)
    (ran : allocateIn (allocateConstructor · info fields) blocks s = .ok (t, rest, a)) :
    Took tables h s t m a rest (.ctor (newCtor info xs)) := by
  have made : ∀ {h₀ s₀ t₀ a₀}, HeapRel tables h₀ s₀ m → h₀.size = h.size →
      allocateConstructor s₀ info fields = .ok (t₀, a₀) →
      Allocates tables s₀ t₀ (m.extend h.size a₀) a₀ (ConstructorLayout.ofInfo info).allocationBytes
        (.ctor (newCtor info xs)) := fun {h₀ s₀ t₀ a₀} rel size ok => by
    have ⟨_, next, _⟩ := rel.alloc_ctor_new fits ref arity count words ok
    obtain ⟨nonempty, tag, sz, usize, ssize⟩ := layoutFits_bits32_ref_bounds fits ref
    have growth := allocateConstructor_nonempty_prefixExtension _ _ info fields _ rel.frontier arity nonempty tag sz usize ssize ok
    obtain ⟨_, alloc, _, _⟩ := allocateConstructor_nonempty_decompose _ _ info fields _ arity nonempty tag sz usize ssize ok
    rw [← size]
    exact .of_rel next growth (Nat.le_of_eq (rel.frontier.allocateObject_address alloc).symm)
      (rel.ctor_spent fits ref arity ok)
  obtain ⟨ext, heap, val, free', growth, spent⟩ := rel.alloc_in (bytes := (ConstructorLayout.ofInfo info).allocationBytes)
    (obj := .ctor (newCtor info xs)) free.blocks
    (fun v mem _ _ => by
      obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
      obtain ⟨w, _, val⟩ := words i v at_
      exact ⟨w, val⟩)
    made ran
  have headers := free.headers.alloc_in (obj := .ctor (newCtor info xs)) rel free.blocks (fun {h₀ s₀ t₀ a₀} rel size inv ok => by
    have ⟨ext, next, val⟩ := rel.alloc_ctor_new fits ref arity count words ok
    obtain ⟨w, map, _, hdr, read, _⟩ := next.live h₀.size { object := .ctor (newCtor info xs) } (by simp [Spec.alloc]) rfl
    rw [AddrMap.extend_self] at map
    cases map
    rw [← size]
    exact ⟨inv.alloc_ctor rel fits arity ok (by simp only [ref, ↓reduceIte]; rfl) ext val, hdr, read⟩) ran heap
  have numbers := free.numbers.alloc_in rel free.blocks (fun rel size ok => ⟨made rel size ok, fun _ _ => trivial⟩) ran
  refine ⟨ext, heap, val, ⟨free', headers, numbers⟩, growth, Nat.le_trans spent (Nat.add_le_add_left ?_ _)⟩
  have same : (ConstructorLayout.ofInfo info).allocationBytes = cellBytes (.ctor (newCtor info xs)) := by
    simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, count, Fir.Wasm.Concrete.target, Nat.add_assoc]
  rw [same]
  exact cellBytes_le _

theorem HeapRel.closure_in (rel : HeapRel tables h s m) (free : Free blocks h s m)
    {ks : Array Fir.Wasm.AbiKind} {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue} {f : Lean.Name} {arity : Nat}
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size) (res : tables.resolves f ks = true)
    (ran : allocateIn (allocateClosure · tables.dispatch tables.descriptors f arity ks lanes) blocks s = .ok (t, rest, a)) :
    Took tables h s t m a rest (.closure f arity xs) := by
  have made : ∀ {h₀ s₀ t₀ a₀}, HeapRel tables h₀ s₀ m → h₀.size = h.size →
      allocateClosure s₀ tables.dispatch tables.descriptors f arity ks lanes = .ok (t₀, a₀) →
      Allocates tables s₀ t₀ (m.extend h.size a₀) a₀ (objectBytes (.closure f arity xs)) (.closure f arity xs) :=
    fun {h₀ s₀ t₀ a₀} rel size ok => by
    obtain ⟨_, next, _, spent⟩ := rel.alloc_closure caps lt fits res ok
    obtain ⟨i, j, hi, hj⟩ := ClosureTables.ids res
    have lt' : lanes.size < arity := by rw [caps.size]; exact lt
    have post := allocateClosure_block _ _ tables.dispatch tables.descriptors f arity ks lanes
      _ i j rel.frontier (caps.count.trans caps.size.symm) lt' hi hj fits (Nat.lt_trans lt' fits) caps.typed ok
    rw [← size]
    exact .of_rel next post.frame (Nat.le_of_eq post.fresh.symm) spent
  obtain ⟨ext, heap, val, free', growth, spent⟩ := rel.alloc_in (bytes := objectBytes (.closure f arity xs)) (obj := .closure f arity xs) free.blocks
    (fun v mem l loc => by
      obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      obtain ⟨_, w, _, val⟩ := caps.slot i _ v (Array.getElem?_eq_getElem (by rw [caps.count]; exact lt)) at_
      exact ⟨w, val.resolve_right fun no => by rw [no.2.2] at loc; cases loc⟩)
    made ran
  have headers := free.headers.alloc_in (obj := .closure f arity xs) rel free.blocks (fun {h₀ s₀ t₀ a₀} rel size inv ok => by
    obtain ⟨ext, next, val, _⟩ := rel.alloc_closure caps lt fits res ok
    obtain ⟨i, j, hi, hj⟩ := ClosureTables.ids res
    have lt' : lanes.size < arity := by rw [caps.size]; exact lt
    have post := allocateClosure_block _ _ tables.dispatch tables.descriptors f arity ks lanes
      _ i j rel.frontier (caps.count.trans caps.size.symm) lt' hi hj fits (Nat.lt_trans lt' fits) caps.typed ok
    obtain ⟨mid, alloc, write, _⟩ := allocateClosure_decompose _ _ tables.dispatch tables.descriptors f arity ks lanes
      _ i j (caps.count.trans caps.size.symm) lt' hi hj fits (Nat.lt_trans lt' fits) ok
    obtain ⟨w, map, _, hdr, read, _⟩ := next.live h₀.size { object := .closure f arity xs } (by simp [Spec.alloc]) rfl
    rw [AddrMap.extend_self] at map
    cases map
    have count := caps.count.trans caps.size.symm
    have typed : ∀ (index : Nat) (kind : Fir.Wasm.AbiKind) (lane : LaneValue),
        (ks.toList.zip lanes.toList)[index]? = some (kind, lane) → lane.valueType = kind.valueType := by
      intro index kind lane atIndex
      obtain ⟨kindAt, laneAt⟩ := Array.lookup_zip_toList atIndex
      exact caps.typed index kind lane kindAt laneAt
    have top := (rel.frontier.allocateObject alloc).cursorInBounds
    rw [MemoryState.allocateObject_extent alloc] at top
    have round := align8_ge (headerBytes + ((ClosureLayout.ofCaptures ks).allocationBytes - headerBytes))
    have raw : headerBytes + captureSlotBytes * ks.size ≤ (ClosureLayout.ofCaptures ks).allocationBytes := align8_ge _
    have written := LinearMemory.writeClosureCaptures_post _ _ _ 0 _ typed (by
      simp only [closureCaptureAddress, List.length_zip, Array.length_toList, count, Nat.min_self, Nat.zero_add] at raw ⊢
      omega) write
    rw [← size]
    exact ⟨inv.object rel alloc post.frame written.size
      (fun off high => written.byteFrame off (.inl (by simp only [closureCaptureAddress]; omega))) ext val, hdr, read⟩) ran heap
  have numbers := free.numbers.alloc_in rel free.blocks (fun rel size ok => ⟨made rel size ok, fun _ _ => trivial⟩) ran
  exact ⟨ext, heap, val, ⟨free', headers, numbers⟩, growth, spent⟩

/-- An operation that returns a tagged value leaves the blocks and the heap as they are. -/
theorem allocateIn_tagged (free : Blocks blocks h s m) {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    (same : ∀ s, op s = .ok (s, a)) : allocateIn op blocks s = .ok (s, blocks, a) := by
  cases ran : allocateIn op blocks s with
  | error e =>
    cases (allocateIn_fails ran).1.symm.trans (same s)
  | ok r =>
    unfold allocateIn at ran
    simp only [same, Nat.sub_self] at ran
    split at ran
    · exact ran.symm
    · next b rest found =>
      have take := ReleasedBlockIndex.takeExact_sound found
      have least := (free.fits b ((takeExact_perm take).mem_iff.mpr (List.mem_cons_self ..))).2.2
      rw [take.selectedExact] at least
      cases least

/-- An explicit deletion frees one block. -/
theorem HeapRel.delete_in (rel : HeapRel tables h s m) (free : Free blocks h s m) {l : Spec.Location} {c : Spec.HeapCell .bits32}
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c) :
    ∃ t rest, deleteIn (s, blocks) a = .ok (t, rest) ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables (h.setIfInBounds l {c with live := false, rc := 0}) t m ∧
      Free rest (h.setIfInBounds l {c with live := false, rc := 0}) t m := by
  cases val with
  | heap _ _ map heap =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live atCell alive map
    obtain ⟨t, write, cursor, image⟩ := rel.update_header atCell alive map read
      (next := {c with live := false, rc := 0}) (new := hdr.forRelease) (by simp)
    have nonzero : (a == Word32.zero) = false := by
      change (a.value == 0) = false
      apply beq_eq_false_iff_ne.mpr
      intro zero
      simp [Word32.classify, zero] at heap
    have deleted : deleteObject s a = .ok t := by
      simp [deleteObject, nonzero, heap, read, liftMemory, bind, Except.bind, obj.not_promoted read, write]
    obtain ⟨_, same, _, _, numbers⟩ := rel.update_with (I := fun h s => Numbers h s m) Numbers.stable free.numbers
      atCell alive map read (next := {c with live := false, rc := 0}) (new := hdr.forRelease) (by simp) (by simp)
    cases write.symm.trans same
    refine ⟨t, blocks.free a hdr, ?_, cursor, image, ?_, free.headers.delete rel (.heap _ _ map heap) live deleted, numbers⟩
    · simp [deleteIn, deleteObject, nonzero, heap, read, liftMemory, bind, Except.bind, obj.not_promoted read, write, Except.map]
    · have dead := free.blocks.dead rel atCell alive map read (next := {c with live := false, rc := 0}) rfl write
      unfold ReleasedBlockIndex.free
      split
      · exact dead
      · exact dead.sub (List.sublist_cons_self ..)

end Fir.Wasm.Concrete.SpecHeap
