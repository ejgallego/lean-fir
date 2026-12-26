import Fir.Compiler.HeapClosures
import Fir.Compiler.HeapHeadroom
import Fir.Wasm.Concrete.ClosureAllocationCorrectness
import Fir.Wasm.Concrete.SpecHeapOwned

/-!
# Partial application in a mixed Wasm32 heap

The closure descriptor fixes the type of every slot. The ordinary argument
relation supplies its bits, and the module's two tables supply its indices.
The heap charge covers the header and all aligned slots.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap}
  {a : Word32} {h : Spec.Heap .bits32} {f : Name} {arity : Nat}
  {xs : Array (Spec.Value .bits32)} {ks : Array AbiKind} {lanes : Array LaneValue}

/-- The slot facts shared by allocation and the read-back proof. -/
structure Captures (m : AddrMap) (ks : Array AbiKind) (xs : Array (Spec.Value .bits32))
    (lanes : Array LaneValue) : Prop where
  count : ks.size = xs.size
  size : lanes.size = xs.size
  slot : ∀ (i : Nat) k x, ks[i]? = some k → xs[i]? = some x →
    k.isObjectField = true ∧ ∃ w, lanes[i]? = some (.word32 w) ∧ CaptureRel m k w x

theorem Captures.of_args {args : Array ConcreteValue}
    (count : ks.size = xs.size)
    (fit : ∀ (i : Nat) k x, ks[i]? = some k → xs[i]? = some x → captureFits k x = true)
    (values : TraceRel (SpecValueRel m) args xs) :
    Captures m ks xs (args.map ConcreteValue.toLaneValue) := by
  refine ⟨count, by rw [Array.size_map, values.1], ?_⟩
  intro i k x hk hx
  have ix := (Array.getElem?_eq_some_iff.mp hx).1
  have ia : i < args.size := by rw [values.1]; exact ix
  have v := values.2 i ia ix
  rw [(Array.getElem?_eq_some_iff.mp hx).2] at v
  have fits := fit i k x hk hx
  rw [Array.getElem?_map, Array.getElem?_eq_getElem ia]
  generalize args[i] = c at v ⊢
  unfold captureFits at fits
  split at fits <;> try contradiction
  all_goals
    cases v <;> first
      | exact ⟨rfl, _, rfl, .inl .erased⟩
      | exact ⟨rfl, _, rfl, .inl (.tagged _ _)⟩
      | exact ⟨rfl, _, rfl, .inl (.heap _ _ (by assumption) (by assumption))⟩

theorem Captures.typed (caps : Captures m ks xs lanes)
    (i : Nat) (k : AbiKind) (lane : LaneValue)
    (hk : ks[i]? = some k) (hv : lanes[i]? = some lane) :
    lane.valueType = k.valueType := by
  have ix : i < xs.size := by rw [← caps.size]; exact (Array.getElem?_eq_some_iff.mp hv).1
  obtain ⟨obj, w, hw, _⟩ := caps.slot i k xs[i] hk (Array.getElem?_eq_getElem ix)
  rw [hv] at hw
  cases hw
  cases k <;> first | rfl | contradiction

theorem ClosureTables.shape (res : tables.resolves f ks = true) : (f, ks) ∈ tables.shapes := by
  unfold ClosureTables.resolves at res
  simpa using (Bool.and_eq_true_iff.mp res).2

theorem ClosureTables.ids (res : tables.resolves f ks = true) :
    ∃ i j, closureTargetId tables.dispatch f = .ok i ∧
      closureDescriptorId tables.descriptors ks = .ok j := by
  unfold ClosureTables.resolves at res
  cases hi : closureTargetId tables.dispatch f <;>
    cases hj : closureDescriptorId tables.descriptors ks <;>
      simp [hi, hj, Except.isOk, Except.toBool] at res
  exact ⟨_, _, rfl, rfl⟩

/-- The new cell points at the same captured objects. Every earlier cell
remains related, including live closures with a different descriptor. -/
theorem HeapRel.alloc_closure (rel : HeapRel tables h s m)
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size)
    (res : tables.resolves f ks = true)
    (ok : allocateClosure s tables.dispatch tables.descriptors f arity ks lanes = .ok (t, a)) :
    let result := Spec.alloc h (.closure f arity xs)
    m.Extends (m.extend h.size a) ∧ HeapRel tables result.1 t (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) result.2 ∧
      t.heapCursor = s.heapCursor + objectBytes (.closure f arity xs) := by
  obtain ⟨i, j, hi, hj⟩ := ClosureTables.ids res
  have lt' : lanes.size < arity := by rw [caps.size]; exact lt
  have small := Nat.lt_trans lt' fits
  have post := allocateClosure_block s t tables.dispatch tables.descriptors f arity ks lanes
    a i j rel.frontier (caps.count.trans caps.size.symm) lt' hi hj fits small caps.typed ok
  have cell : CellRel tables t (m.extend h.size a) a { object := .closure f arity xs } := by
    refine ⟨_, post.header, ?_, SpecRcRel.fresh _ _ rfl rfl rfl rfl rfl, ?_⟩
    · simp only [Header.forAllocation, post.extent, post.bytes, Nat.le_refl]
    · simp only [ObjectRel, Header.forAllocation]
      refine ⟨trivial, dispatch_lookup hi, UInt32.toNat_ofNat_of_lt' fits,
        (UInt32.toNat_ofNat_of_lt' small).trans caps.size, ?_, ks, descriptor_lookup hj,
        ClosureTables.shape res, caps.count, ?_⟩
      · rw [post.bytes]
        simp only [ClosureLayout.ofCaptures, caps.count, captureSlotBytes_eq]
        exact align8_ge _
      · intro n k x hk hx
        obtain ⟨obj, w, hw, related⟩ := caps.slot n k x hk hx
        exact ⟨obj, w, post.capture _ _ _ hk hw,
          related.mono (m.extend_extends _ _ rel.fresh)⟩
  obtain ⟨ext, image, val⟩ :=
    rel.alloc post.frontier post.frame (Nat.le_of_eq post.fresh.symm) post.heap cell
  refine ⟨ext, image, val, ?_⟩
  rw [post.extent, post.fresh, objectBytes_closure _ _ _ ks caps.count]

/-- Space for the aligned block suffices for every typed store, including
an empty environment. The writer cannot fail halfway through the captures. -/
theorem HeapRel.closure_room (rel : HeapRel tables h s m)
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size)
    (res : tables.resolves f ks = true)
    (room : s.heapCursor + (ClosureLayout.ofCaptures ks).allocationBytes ≤ wordModulus) :
    ∃ t a, allocateClosure s tables.dispatch tables.descriptors f arity ks lanes = .ok (t, a) := by
  obtain ⟨i, j, hi, hj⟩ := ClosureTables.ids res
  have count := caps.count.trans caps.size.symm
  have lt' : lanes.size < arity := by rw [caps.size]; exact lt
  let n := (ClosureLayout.ofCaptures ks).allocationBytes
  have lower : headerBytes + captureSlotBytes * ks.size ≤ n := align8_ge _
  have minimum : headerBytes ≤ n := by omega
  have alloc : align8 (headerBytes + (n - headerBytes)) = n := by
    rw [Nat.add_sub_of_le minimum]
    exact align8_align8 _
  have capacity : s.AllocationCapacity (align8 (headerBytes + (n - headerBytes))) := by
    unfold MemoryState.AllocationCapacity
    rw [align8_align8, alloc]
    exact ⟨rel.cursorPos, room⟩
  obtain ⟨mid, addr, block⟩ := s.allocateObject_eq_ok_of_capacity .closure (n - headerBytes)
    false i (UInt32.ofNat arity) (UInt32.ofNat lanes.size) j rel.frontier.cursorAligned capacity
  have extent := MemoryState.allocateObject_extent block
  rw [alloc] at extent
  have bound := (rel.frontier.allocateObject block).cursorInBounds
  have endSlots : closureCaptureAddress addr.value
      (0 + (ks.toList.zip lanes.toList).length) ≤ mid.memory.size := by
    simp [closureCaptureAddress, count]
    rw [count] at lower
    simp only [captureSlotBytes_eq] at lower
    omega
  obtain ⟨mem, written, _⟩ := mid.memory.writeClosureCaptures_spec addr.value 0
    (ks.toList.zip lanes.toList) (by
      intro ix k lane atPair
      obtain ⟨hk, hv⟩ := Array.lookup_zip_toList atPair
      exact caps.typed ix k lane hk hv) endSlots
  refine ⟨{mid with memory := mem}, addr, ?_⟩
  unfold allocateClosure
  simp [count, lt', hi, hj, uint32Field, fits, Nat.lt_trans lt' fits]
  change (do
    let (middle, actual) ← liftMemory <| s.allocateObject .closure (n - headerBytes) false
      i (UInt32.ofNat arity) (UInt32.ofNat lanes.size) j
    let memory ← liftMemory <| middle.memory.writeClosureCaptures actual.value 0
      (ks.toList.zip lanes.toList)
    return ({middle with memory}, actual)) = _
  rw [block]
  simp only [liftMemory, Bind.bind, Except.bind, written]
  rfl

/-- The aligned block offsets and the source charge agree for all physically
typed captures, including original arguments to erased binders. -/
theorem HeapRel.closure_of_captures
    (rel : HeapRel tables h s m) (budget : WithinCharge s h)
    (caps : Captures m ks xs lanes) (res : tables.resolves f ks = true)
    (lt : xs.size < arity) (fits : arity < UInt32.size)
    (room : heapBase + heapBytes (Spec.alloc h (.closure f arity xs)).1 ≤ wordModulus) :
    ∃ t a next, allocateClosure s tables.dispatch tables.descriptors f arity ks lanes = .ok (t, a) ∧
      let result := Spec.alloc h (.closure f arity xs)
      m.Extends next ∧ HeapRel tables result.1 t next ∧
      SpecValueRel next (.word32 a) result.2 ∧ WithinCharge t result.1 := by
  unfold WithinCharge at budget
  rw [heapBytes_alloc, objectBytes_closure _ _ _ ks caps.count] at room
  obtain ⟨t, a, ok⟩ := rel.closure_room caps lt fits res (by omega)
  obtain ⟨ext, image, val, spent⟩ := rel.alloc_closure caps lt fits res ok
  refine ⟨t, a, _, ok, ext, image, val, ?_⟩
  unfold WithinCharge
  rw [spent, heapBytes_alloc]
  omega

/-- A partial-application shape from the module, in the argument relation
used at calls. The source charge buys the actual target allocation and
maintains the cursor invariant for later steps. -/
theorem HeapRel.closure_of_charge {mod : Fir.Wasm.Module}
    (rel : HeapRel (.ofModule mod) h s m) (budget : WithinCharge s h)
    {args : Array ConcreteValue} (shape : (f, ks) ∈ moduleClosures mod)
    (lt : xs.size < arity) (fits : arity < UInt32.size)
    (count : ks.size = xs.size)
    (fit : ∀ (i : Nat) k x, ks[i]? = some k → xs[i]? = some x → captureFits k x = true)
    (values : TraceRel (SpecValueRel m) args xs)
    (room : heapBase + heapBytes (Spec.alloc h (.closure f arity xs)).1 ≤ wordModulus) :
    ∃ t a next, allocateClosure s mod.closureDispatch mod.closureDescriptors f arity ks
      (args.map ConcreteValue.toLaneValue) = .ok (t, a) ∧
      let result := Spec.alloc h (.closure f arity xs)
      m.Extends next ∧ HeapRel (.ofModule mod) result.1 t next ∧
      SpecValueRel next (.word32 a) result.2 ∧ WithinCharge t result.1 := by
  exact rel.closure_of_captures budget (Captures.of_args count fit values)
    (mem_moduleClosures.mp shape).2 lt fits room

/-- Everything needed to dispatch or snapshot a closure. These facts hold
at the current heap, including after extension and RC changes. -/
structure Decoded (tables : ClosureTables) (s : MemoryState) (m : AddrMap) (a : Word32)
    (c : Spec.HeapCell .bits32) (f : Name) (arity : Nat) (xs : Array (Spec.Value .bits32))
    (md : ClosureMetadata) : Prop where
  read : readClosureMetadata s tables.dispatch tables.descriptors a = .ok md
  header : s.readLiveHeader a = .ok md.header
  rc : SpecRcRel md.header c
  function : md.function = f
  total : md.arity = arity
  fixed : md.fixed = xs.size
  count : md.captureKinds.size = xs.size
  slot : ∀ (i : Nat) k x, md.captureKinds[i]? = some k → xs[i]? = some x →
    k.isObjectField = true ∧ ∃ w,
      s.memory.readClosureCapture (closureCaptureAddress a.value i) k = .ok (.word32 w) ∧
      CaptureRel m k w x

variable {l : Spec.Location} {c : Spec.HeapCell .bits32} {md : ClosureMetadata}

theorem HeapRel.read_closure (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    (shape : c.object = .closure f arity xs) (lt : xs.size < arity) :
    ∃ md, Decoded tables s m a c f arity xs md := by
  cases val with
  | heap _ _ map heap =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨hdr, read, _, rc, obj⟩ := rel.at_live atCell alive map
    simp only [ObjectRel, shape] at obj
    obtain ⟨kind, targetId, total, fixed, extent, ks, descriptor, _, count, slot⟩ := obj
    have space : align8 (headerBytes + 8 * xs.size) ≤ hdr.allocationBytes.toNat := by
      rw [align8_eq_of_mod_eq_zero _ (by simp [headerBytes])]
      exact extent
    have head : readClosureHeader s a = .ok hdr := by
      unfold readClosureHeader
      simp only [heap, ite_true, read, liftMemory, Bind.bind, Except.bind]
      simp [kind, fixed, total, lt, space]
      rfl
    refine ⟨⟨hdr, hdr.aux0, hdr.aux3, f, arity, xs.size, ks⟩,
      ?_, read, rc, rfl, rfl, rfl, count, slot⟩
    unfold readClosureMetadata
    simp only [head, Bind.bind, Except.bind, targetId, descriptor, fixed, total]
    simp [count]
    rfl

theorem Decoded.matches (view : Decoded tables s m a c f arity xs md)
    (g : Name) (n fixed : Nat) :
    closureMatches s tables.dispatch tables.descriptors a g n fixed =
      .ok (if f == g && arity == n && xs.size == fixed then 1 else 0) := by
  unfold closureMatches
  rw [view.read]
  simp only [Bind.bind, Except.bind, view.function, view.total, view.fixed]
  rfl

theorem Decoded.project (view : Decoded tables s m a c f arity xs md)
    {i : Nat} {k expected : AbiKind} {v : Spec.Value .bits32}
    (atKind : md.captureKinds[i]? = some k) (atValue : xs[i]? = some v)
    (fits : k.refines expected = true) (kept : k ≠ .erased) :
    ∃ w, projectClosureCapture s tables.dispatch tables.descriptors a f arity xs.size i expected =
      .ok (.word32 w) ∧ SpecValueRel m (.word32 w) v := by
  obtain ⟨_, w, read, related⟩ := view.slot i k v atKind atValue
  have lt := (Array.getElem?_eq_some_iff.mp atValue).1
  refine ⟨w, ?_, (related.kept kept).toValueRel⟩
  unfold projectClosureCapture
  rw [view.read]
  simp only [Bind.bind, Except.bind, view.function, view.total, view.fixed]
  simp [lt, atKind, fits]
  exact congrArg liftMemory read

end Fir.Wasm.Concrete.SpecHeap
