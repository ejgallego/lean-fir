module

public import Fir.Wasm.Concrete.SpecHeapCanonicalAlloc
public import Fir.Wasm.Concrete.SpecHeapNumbers

@[expose] public section

set_option autoImplicit false

/-!
# Updates of a constructor on a mixed heap

The refinement theorems for constructor updates speak about heaps that hold
only constructors. An update changes bytes of one object, so all other objects
keep their contents, whatever they are.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap}
  {a : Word32} {h h' : Spec.Heap .bits32} {l : Spec.Location} {c : Spec.HeapCell .bits32}
  {v : Spec.Value .bits32} {hdr : Header}

/-- Only bytes in `[lo, hi)` differ. -/
structure WritesOnly (s t : MemoryState) (lo hi : Nat) : Prop where
  cursor : t.heapCursor = s.heapCursor
  size : t.memory.size = s.memory.size
  frame : ∀ off, off < lo ∨ hi ≤ off → t.memory.readByte off = s.memory.readByte off

theorem constructors_set {next : Spec.HeapCell .bits32} {k : Spec.Constructor .bits32}
    (ctor : next.object = .ctor k) :
    (constructors h).setIfInBounds l next = constructors (h.setIfInBounds l next) := by
  have same : ctorCell next = next := by simp [ctorCell, ctor]
  rw [constructors, constructors, Array.map_setIfInBounds, same]

theorem modifyCtor_view {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    (ok : Spec.modifyCtor h v f = .ok h') :
    Spec.modifyCtor (constructors h) v f = .ok (constructors h') := by
  obtain ⟨l, cell, k, k', rfl, at_, live, excl, obj, run, rfl⟩ := spec_modifyCtor_decompose ok
  have view : (constructors h)[l]? = some cell := by
    simp [constructors, at_, ctorCell, obj]
  rw [← constructors_set (next := { cell with object := .ctor k' }) rfl]
  unfold Spec.modifyCtor at ok ⊢
  simp_all [Spec.Value.loc?, Spec.need, Spec.ensure, Spec.live, bind, Except.bind, pure, Except.pure]

/-- The object at `a` is replaced, and only its own bytes change. -/
theorem HeapRel.replace_ctor (rel : HeapRel tables h s m) (atCell : h[l]? = some c) (live : c.live = true)
    (map : m l = some a) (read : s.readLiveHeader a = .ok hdr) {k : Spec.Constructor .bits32}
    (writes : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat))
    (extent : ∀ r, t.readLiveHeader a = .ok r → r.allocationBytes = hdr.allocationBytes)
    (sub : SpecHeapRel (SpecHeap.constructors (h.setIfInBounds l { c with object := .ctor k })) t m) :
    HeapRel tables (h.setIfInBounds l { c with object := .ctor k }) t m := by
  have lt := (Array.getElem?_eq_some_iff.mp atCell).1
  have other {i d w} (ne : i ≠ l) (atD : h[i]? = some d) (liveD : d.live = true) (mapped : m i = some w) :
      CellRel tables t m w d ∧ ∀ r, s.readLiveHeader w = .ok r → t.readLiveHeader w = .ok r := by
    have frame : ∀ r, s.readLiveHeader w = .ok r →
        ∀ off, w.value ≤ off → off < w.value + r.allocationBytes.toNat →
          t.memory.readByte off = s.memory.readByte off := by
      intro r get off low high
      have disj := rel.disjoint _ _ _ _ _ _ _ _ ne atD liveD atCell live mapped map get read
      exact writes.frame off (by omega)
    refine ⟨(rel.at_live atD liveD mapped).of_bytes_eq (.refl _) (Nat.le_of_eq writes.cursor.symm)
      (Nat.le_of_eq writes.size.symm) frame, fun r get => ?_⟩
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w r get).2.2.2.1
    exact readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) get fun off low high =>
      frame r get off low (by omega)
  refine ⟨sub.frontier, sub.cursorPos, ?_, ?_, ?_⟩
  · intro i w mapped
    rw [array_size_setIfInBounds]
    exact rel.domainBound _ _ mapped
  · intro i d atD liveD
    by_cases eq : i = l
    · subst i
      rw [array_getElem?_setIfInBounds_same h _ lt] at atD
      cases atD
      have view : (SpecHeap.constructors (h.setIfInBounds l { c with object := .ctor k }))[l]? =
          some { c with object := .ctor k } := by
        rw [← constructors_set (k := k) rfl]
        exact array_getElem?_setIfInBounds_same _ _ (by simpa using lt)
      obtain ⟨w, mapped, heap, obj⟩ := sub.liveMapped l _ view live
      cases map.symm.trans mapped
      change SpecCtorCellRel t m a _ k at obj
      obtain ⟨r, get, _, _, limit, _, _, _, _, rc⟩ := obj.header
      exact ⟨a, map, heap, r, get, limit, rc, obj⟩
    · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
      obtain ⟨w, mapped, heap, _⟩ := rel.live i d atD liveD
      exact ⟨w, mapped, heap, (other eq atD liveD mapped).1⟩
  · intro i j d e w x r q ne atD liveD atE liveE mapD mapE readD readE
    have prev {i d w r} (atD : (h.setIfInBounds l { c with object := .ctor k })[i]? = some d)
        (liveD : d.live = true) (mapped : m i = some w) (get : t.readLiveHeader w = .ok r) :
        ∃ cell head, h[i]? = some cell ∧ cell.live = true ∧
          s.readLiveHeader w = .ok head ∧ r.allocationBytes = head.allocationBytes := by
      by_cases eq : i = l
      · subst i
        cases map.symm.trans mapped
        exact ⟨c, hdr, atCell, live, read, extent r get⟩
      · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
        obtain ⟨head, old, _⟩ := rel.at_live atD liveD mapped
        cases ((other eq atD liveD mapped).2 head old).symm.trans get
        exact ⟨d, r, atD, liveD, old, rfl⟩
    obtain ⟨_, _, atI, liveI, getI, sizeI⟩ := prev atD liveD mapD readD
    obtain ⟨_, _, atJ, liveJ, getJ, sizeJ⟩ := prev atE liveE mapE readE
    rw [sizeI, sizeJ]
    exact rel.disjoint _ _ _ _ _ _ _ _ ne atI liveI atJ liveJ mapD mapE getI getJ

/-- The header of the replaced object is the only one that needs a proof. -/
theorem CanonicalFrom.replace {low : Nat} (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    (atCell : h[l]? = some c) (live : c.live = true) (map : m l = some a)
    (read : s.readLiveHeader a = .ok hdr)
    (writes : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat))
    {next : Spec.HeapCell .bits32}
    (own : ∀ r, t.readLiveHeader a = .ok r →
      r.ExactWords t.memory a ∧ (r.persistent = true → r.refCount = 0)) :
    CanonicalFrom low (h.setIfInBounds l next) t m where
  cursor := by rw [writes.cursor]; exact inv.cursor
  header i d w r atD liveD mapped get := by
    by_cases eq : i = l
    · subst i
      cases map.symm.trans mapped
      exact ⟨(inv.header l c a hdr atCell live map read).1, own r get⟩
    · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
      obtain ⟨old, oldRead, _⟩ := rel.at_live atD liveD mapped
      have disj := rel.disjoint _ _ _ _ _ _ _ _ eq atD liveD atCell live mapped map oldRead read
      have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w old oldRead).2.2.2.1
      have bytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
          t.memory.readByte off = s.memory.readByte off := fun off low high =>
        writes.frame off (by omega)
      cases (readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) oldRead bytes).symm.trans get
      obtain ⟨base, exact, zero⟩ := inv.header i d w r atD liveD mapped oldRead
      exact ⟨base, exactWords_of_bytes_eq exact bytes, zero⟩

/-- A written object that is a constructor has no number in its header. -/
theorem Numbers.replace (inv : Numbers h s m) (rel : HeapRel tables h s m)
    (atCell : h[l]? = some c) (live : c.live = true) (map : m l = some a)
    (read : s.readLiveHeader a = .ok hdr)
    (writes : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat)) {k : Spec.Constructor .bits32} :
    Numbers (h.setIfInBounds l { c with object := .ctor k }) t m := by
  intro i d w r atD liveD mapped get
  by_cases eq : i = l
  · subst i
    rw [array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp atCell).1] at atD
    cases atD
    trivial
  · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
    obtain ⟨old, oldRead, _⟩ := rel.at_live atD liveD mapped
    have disj := rel.disjoint _ _ _ _ _ _ _ _ eq atD liveD atCell live mapped map oldRead read
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w old oldRead).2.2.2.1
    have bytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
        t.memory.readByte off = s.memory.readByte off := fun off low high =>
      writes.frame off (by omega)
    cases (readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) oldRead bytes).symm.trans get
    exact inv i d w r atD liveD mapped oldRead

/-- Released blocks stay free when a live object is written and keeps its extent. -/
theorem Blocks.replace {blocks : ReleasedBlockIndex} (free : Blocks blocks h s m) (rel : HeapRel tables h s m)
    (atCell : h[l]? = some c) (live : c.live = true) (map : m l = some a) (read : s.readLiveHeader a = .ok hdr)
    (writes : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat)) {next : Spec.HeapCell .bits32}
    (own : ∀ r, t.readLiveHeader a = .ok r → r.allocationBytes = hdr.allocationBytes) :
    Blocks blocks (h.setIfInBounds l next) t m := by
  refine ⟨fun b mem => writes.cursor ▸ free.fits b mem, free.apart, fun b mem i d w r atD liveD mapped get => ?_⟩
  by_cases eq : i = l
  · subst i
    cases map.symm.trans mapped
    rw [own r get]
    exact free.live b mem l c a hdr atCell live map read
  · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
    obtain ⟨old, oldRead, _⟩ := rel.at_live atD liveD mapped
    have disj := rel.disjoint _ _ _ _ _ _ _ _ eq atD liveD atCell live mapped map oldRead read
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w old oldRead).2.2.2.1
    have bytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
        t.memory.readByte off = s.memory.readByte off := fun off low high =>
      writes.frame off (by omega)
    cases (readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) oldRead bytes).symm.trans get
    exact free.live b mem i d w r atD liveD mapped oldRead

/-- What a constructor's header says about its size. -/
structure CtorExtent (s : MemoryState) (a : Word32) (hdr : Header) : Prop where
  read : readConstructorHeader s a = .ok hdr
  fields : headerBytes + target.semanticSlotBytes * (hdr.aux1.toNat + hdr.aux2.toNat) + hdr.aux3.toNat ≤
    hdr.allocationBytes.toNat
  memory : a.value + hdr.allocationBytes.toNat ≤ s.memory.size

theorem HeapRel.ctor_extent (rel : HeapRel tables h s m) {k : Spec.Constructor .bits32}
    (atCell : h[l]? = some c) (live : c.live = true) (map : m l = some a) (obj : c.object = .ctor k)
    (read : s.readLiveHeader a = .ok hdr) : CtorExtent s a hdr := by
  obtain ⟨r, get, limit, _, body⟩ := rel.at_live atCell live map
  cases read.symm.trans get
  simp only [ObjectRel, obj] at body
  obtain ⟨r, get, kind, size, _, _, objects, usizes, scalars, _⟩ := body.header
  cases read.symm.trans get
  have raw := specCtorAllocationBytes_ge_raw k
  have top := rel.frontier.cursorInBounds
  exact ⟨readConstructorHeader_eq_ok_of_readLiveHeader s a hdr read kind,
    by rw [objects, usizes, scalars]; omega, by omega⟩

/-- An update that writes behind the header, at the level of both heaps. -/
theorem HeapRel.update_ctor (rel : HeapRel tables h s m) (val : SpecValueRel m (.word32 a) v)
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    (step : Spec.modifyCtor h v f = .ok h') {run : Except ConcreteError MemoryState}
    (sub : ∃ t, run = .ok t ∧ t.heapCursor = s.heapCursor ∧ SpecHeapRel (SpecHeap.constructors h') t m)
    (inside : ∀ hdr t, CtorExtent s a hdr → run = .ok t →
      WritesOnly s t (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat)) :
    ∃ t, run = .ok t ∧ t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧
      (∀ {low : Nat}, CanonicalFrom low h s m → CanonicalFrom low h' t m) ∧
      (∀ {blocks}, Blocks blocks h s m → Blocks blocks h' t m) ∧ (Numbers h s m → Numbers h' t m) := by
  obtain ⟨l, c, k, k', rfl, atCell, live, _, obj, _, rfl⟩ := spec_modifyCtor_decompose step
  obtain ⟨t, ok, cursor, sub⟩ := sub
  cases val with
  | heap _ _ map _ =>
    obtain ⟨hdr, read, _⟩ := rel.at_live atCell live map
    have narrow := inside hdr t (rel.ctor_extent atCell live map obj read) ok
    have writes : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat) :=
      ⟨narrow.cursor, narrow.size, fun off out => narrow.frame off (by omega)⟩
    have bytes : ∀ off, a.value ≤ off → off < a.value + headerBytes →
        t.memory.readByte off = s.memory.readByte off := fun off _ high => narrow.frame off (.inl high)
    have same := readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) read bytes
    refine ⟨t, ok, cursor, rel.replace_ctor atCell live map read writes (fun r get => ?_) sub,
      fun inv => inv.replace rel atCell live map read writes fun r get => ?_,
      fun free => free.replace rel atCell live map read writes fun r get => ?_,
      fun inv => inv.replace rel atCell live map read writes⟩
    · cases same.symm.trans get; rfl
    · cases same.symm.trans get
      obtain ⟨_, exact, zero⟩ := inv.header l c a _ atCell live map read
      exact ⟨exactWords_of_bytes_eq exact bytes, zero⟩
    · cases same.symm.trans get; rfl

section Writes

variable {lo hi p : Nat} {memory : LinearMemory}

theorem WritesOnly.byte {x : UInt8} (low : lo ≤ p) (high : p + 1 ≤ hi) (bound : hi ≤ s.memory.size)
    (ok : s.memory.writeByte p x = .ok memory) : WritesOnly s { s with memory } lo hi := by
  have lt : p < s.memory.size := by omega
  simp only [LinearMemory.writeByte, lt, ↓reduceDIte, Except.ok.injEq] at ok
  subst ok
  exact ⟨rfl, by simp, fun off out => LinearMemory.readByte_set_other _ _ _ _ lt (by omega)⟩

theorem WritesOnly.word16 {x : UInt16} (low : lo ≤ p) (high : p + 2 ≤ hi) (bound : hi ≤ s.memory.size)
    (ok : s.memory.writeUInt16 p x = .ok memory) : WritesOnly s { s with memory } lo hi := by
  obtain ⟨_, ok', size, _, _, frame⟩ := LinearMemory.writeUInt16_spec s.memory p x (by omega)
  cases ok.symm.trans ok'
  exact ⟨rfl, size, fun off out => frame off (by omega) (by omega)⟩

theorem WritesOnly.word32 {x : UInt32} (low : lo ≤ p) (high : p + 4 ≤ hi) (bound : hi ≤ s.memory.size)
    (ok : s.memory.writeUInt32 p x = .ok memory) : WritesOnly s { s with memory } lo hi := by
  obtain ⟨_, ok', size, _, _, _, _, frame⟩ := LinearMemory.writeUInt32_spec s.memory p x (by omega)
  cases ok.symm.trans ok'
  exact ⟨rfl, size, fun off out => frame off (by omega) (by omega) (by omega) (by omega)⟩

theorem WritesOnly.word64 {x : UInt64} (low : lo ≤ p) (high : p + 8 ≤ hi) (bound : hi ≤ s.memory.size)
    (ok : s.memory.writeUInt64 p x = .ok memory) : WritesOnly s { s with memory } lo hi :=
  ⟨rfl, LinearMemory.size_of_writeUInt64_eq_ok _ _ _ _ (by omega) ok, fun off out =>
    LinearMemory.readByte_of_writeUInt64_eq_ok_other _ _ _ _ (by omega) ok off (by omega)⟩

end Writes

theorem HeapRel.oset (rel : HeapRel tables h s m) (val : SpecValueRel m (.word32 a) v)
    {i : Nat} {w : Word32} {x : Spec.Value .bits32} (field : SpecObjectRel m w x)
    (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    ∃ t, writeObjectField s a i w = .ok t ∧ t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧
      (∀ {low : Nat}, CanonicalFrom low h s m → CanonicalFrom low h' t m) ∧
      (∀ {blocks}, Blocks blocks h s m → Blocks blocks h' t m) ∧ (Numbers h s m → Numbers h' t m) := by
  refine rel.update_ctor val step (spec_oset_refines rel.constructors val field (modifyCtor_view step)) ?_
  intro hdr t ext ok
  have room := ext.fields
  simp only [writeObjectField, readObjectField, ext.read, bind, Except.bind, pure, Except.pure] at ok
  by_cases lt : i < hdr.aux1.toNat
  · simp only [lt, ↓reduceIte] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    next memory write =>
    cases ok
    cases eq : s.memory.writeWord32 (objectFieldAddress a.value i) w with
    | error e => simp [eq, liftMemory] at write
    | ok memory' =>
      simp only [eq, liftMemory, Except.ok.injEq] at write
      subst write
      exact .word32 (by simp [objectFieldAddress]) (by simp [objectFieldAddress, target] at room ⊢; omega)
        ext.memory eq
  · simp [lt, throw, throwThe, MonadExceptOf.throw] at ok

theorem HeapRel.uset (rel : HeapRel tables h s m) (val : SpecValueRel m (.word32 a) v)
    {slot : Nat} (u : Spec.USizeVal .bits32)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    ∃ t, writeUSizeSlot s a slot (UInt32.ofBitVec u) = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ (∀ {low : Nat}, CanonicalFrom low h s m → CanonicalFrom low h' t m) ∧
      (∀ {blocks}, Blocks blocks h s m → Blocks blocks h' t m) ∧ (Numbers h s m → Numbers h' t m) := by
  refine rel.update_ctor val step (spec_uset_refines rel.constructors val u (modifyCtor_view step)) ?_
  intro hdr t ext ok
  have room := ext.fields
  simp only [writeUSizeSlot, writeUSizeField, ext.read, bind, Except.bind, pure, Except.pure] at ok
  by_cases lt : hdr.aux1.toNat ≤ slot ∧ slot < hdr.aux1.toNat + hdr.aux2.toNat
  · have lt' : slot - hdr.aux1.toNat < hdr.aux2.toNat := by omega
    simp only [lt, lt', decide_true, Bool.and_self, ↓reduceIte] at ok
    split at ok
    · cases ok
    next memory write =>
    cases ok
    cases eq : s.memory.writeUInt32 (a.value + headerBytes + target.semanticSlotBytes *
        (hdr.aux1.toNat + (slot - hdr.aux1.toNat))) (UInt32.ofBitVec u) with
    | error e => simp [eq, liftMemory] at write
    | ok memory' =>
      simp only [eq, liftMemory, Except.ok.injEq] at write
      subst write
      exact .word32 (by omega) (by simp only [target] at room ⊢; omega) ext.memory eq
  · have no : (decide (hdr.aux1.toNat ≤ slot) && decide (slot < hdr.aux1.toNat + hdr.aux2.toNat)) = false := by
      simpa using lt
    simp [no, throw, throwThe, MonadExceptOf.throw] at ok

private theorem lift_ok {x : Except MemoryError LinearMemory} {memory : LinearMemory}
    (ok : liftMemory x = .ok memory) : x = .ok memory := by
  cases x with
  | error e => simp [liftMemory] at ok
  | ok y => simpa [liftMemory] using ok

private theorem scalar_address {slot off n p : Nat} (ext : CtorExtent s a hdr)
    (ok : scalarFieldAddress a hdr slot off n = .ok p) :
    a.value + headerBytes ≤ p ∧ p + n ≤ a.value + hdr.allocationBytes.toNat := by
  have room := ext.fields
  unfold scalarFieldAddress at ok
  by_cases at_ : slot = hdr.aux1.toNat + hdr.aux2.toNat
  · by_cases fit : off + n ≤ hdr.aux3.toNat
    · simp only [at_, fit, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      constructor <;> omega
    · simp [at_, fit, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp [at_, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

/-- All scalar writers have this shape. -/
private theorem scalar_inside {slot off n : Nat} (ext : CtorExtent s a hdr)
    {write : Nat → Except MemoryError LinearMemory}
    (frame : ∀ {p memory}, a.value + headerBytes ≤ p → p + n ≤ a.value + hdr.allocationBytes.toNat →
      write p = .ok memory →
      WritesOnly s { s with memory } (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat))
    (ok : (do
      let header ← readConstructorHeader s a
      let address ← scalarFieldAddress a header slot off n
      let memory ← liftMemory (write address)
      return { s with memory } : Except ConcreteError MemoryState) = .ok t) :
    WritesOnly s t (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat) := by
  simp only [ext.read, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  next p at_ =>
  split at ok
  · cases ok
  next memory written =>
  cases ok
  obtain ⟨low, high⟩ := scalar_address ext at_
  exact frame low high (lift_ok written)

theorem HeapRel.sset (rel : HeapRel tables h s m) (val : SpecValueRel m (.word32 a) v)
    {cv : ConcreteValue} {sv : Spec.ScalarValue .bits32} (scalar : SpecValueRel m cv (.scalar sv))
    {slot off : Nat} (step : Spec.modifyCtor h v (·.write slot off sv) = .ok h') :
    ∃ t, writeScalarField s a slot off cv sv.type = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ (∀ {low : Nat}, CanonicalFrom low h s m → CanonicalFrom low h' t m) ∧
      (∀ {blocks}, Blocks blocks h s m → Blocks blocks h' t m) ∧ (Numbers h s m → Numbers h' t m) := by
  refine rel.update_ctor val step
    (spec_sset_refines rel.constructors val scalar (modifyCtor_view step)) ?_
  intro hdr t ext ok
  unfold writeScalarField at ok
  split at ok
  · exact scalar_inside ext (fun low high => .byte low high ext.memory) ok
  · exact scalar_inside ext (fun low high => .word16 low high ext.memory) ok
  · exact scalar_inside ext (fun low high => .word32 low high ext.memory) ok
  · exact scalar_inside ext (fun low high => .word64 low high ext.memory) ok
  · exact scalar_inside ext (fun low high => .word32 low high ext.memory) ok
  · exact scalar_inside ext (fun low high => .word64 low high ext.memory) ok
  · cases ok

/-- The tag lies in the header, which is written as a whole. -/
theorem HeapRel.setTag (rel : HeapRel tables h s m) (val : SpecValueRel m (.word32 a) v)
    {tag : Nat} (fits : tag < UInt32.size)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    ∃ t, writeTag s a tag = .ok t ∧ t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧
      (∀ {low : Nat}, CanonicalFrom low h s m → CanonicalFrom low h' t m) ∧
      (∀ {blocks}, Blocks blocks h s m → Blocks blocks h' t m) ∧ (Numbers h s m → Numbers h' t m) := by
  obtain ⟨t, ok, cursor, sub⟩ := spec_setTag_refines rel.constructors val fits (modifyCtor_view step)
  obtain ⟨l, c, k, k', rfl, atCell, live, _, obj, _, rfl⟩ := spec_modifyCtor_decompose step
  cases val with
  | heap _ _ map _ =>
    obtain ⟨hdr, read, _⟩ := rel.at_live atCell live map
    have ext := rel.ctor_extent atCell live map obj read
    have room := ext.fields
    have top := ext.memory
    have bound : a.value + headerBytes ≤ s.memory.size := by omega
    have run := ok
    simp only [writeTag, ext.read, uint32Field, fits, ↓reduceIte, bind, Except.bind, pure,
      Except.pure] at run
    split at run
    · cases run
    next memory written =>
    cases run
    have write := lift_ok written
    have writes : WritesOnly s { s with memory } a.value (a.value + hdr.allocationBytes.toNat) :=
      ⟨rfl, Header.write_preserves_size _ _ _ _ bound write, fun off out =>
        Header.readByte_of_write_eq_ok_other _ _ _ _ off bound write (by omega)⟩
    have own : ∀ r, ({ s with memory } : MemoryState).readLiveHeader a = .ok r →
        r = { hdr with aux0 := UInt32.ofNat tag } := fun r get => by
      have raw := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ get).2.1
      cases raw.symm.trans (Header.read_of_write_eq_ok _ _ _ _ bound write)
      rfl
    refine ⟨_, ok, cursor, rel.replace_ctor atCell live map read writes
      (fun r get => by rw [own r get]) sub, fun inv => inv.replace rel atCell live map read writes
      fun r get => ?_, fun free => free.replace rel atCell live map read writes fun r get => by rw [own r get],
      fun inv => inv.replace rel atCell live map read writes⟩
    cases own r get
    exact ⟨.ofWrite_eq_ok bound write, (inv.header l c a hdr atCell live map read).2.2⟩

end Fir.Wasm.Concrete.SpecHeap
