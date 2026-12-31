module

public import Fir.Compiler.HeapRepresents
public import Fir.Wasm.Concrete.SpecHeapCapacity
public import Fir.Wasm.Concrete.SpecHeapCtor

/-!
# Heap headroom at entry and across payload allocations

The source charge counts every cell ever allocated, including retired ones.
The target cursor starts after a reserved prefix. Each allocation spends at
most its source charge. This file concerns the linear heap only. Stack and
report-buffer capacity are separate obligations.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {tables : ClosureTables} {s t : MemoryState} {am : AddrMap}
  {a : Word32} {h h' : Spec.Heap .bits32}

/-- The cursor bound in terms of the actual source heap. -/
def WithinCharge (s : MemoryState) (h : Spec.Heap .bits32) : Prop :=
  s.heapCursor ≤ heapBase + heapBytes h

/-- The heap part of `TargetModel.roomy`. The legal witness can have an
arbitrarily large cursor. Build a fresh image before choosing the target
arguments, cache values and caller-owned addresses. -/
theorem HeapRel.roomy_start_canonical {backend : TargetBackend .bits32} {m : Spec.Module}
    {entries entry slots src input} {M : backend.EntryAbi → Spec.Module → Name → Prop}
    (art : CompiledArtifact backend m.program entries entry)
    (ok : LegalInput m entry slots src (HeapRel tables) M art.abi input)
    (small : SmallRun m src entry input) :
    ∃ init, RelatedStart (fun h mem am => HeapRel tables h mem am ∧ CanonicalHeaders h mem am ∧ Numbers h mem am) art input init ∧
      WithinCharge init.state.mem input.rt.heap ∧
      init.state.mem.heapCursor ≤ heapBase + floorBytes := by
  have limit : heapBytes input.rt.heap ≤ floorBytes := small.heap (n := 0) rfl
  obtain ⟨s, am, old⟩ := ok.representable
  obtain ⟨mem, addrMap, rel, bound, canonical⟩ := HeapRel.repack
    (rt := input.rt) ok.owned.heap limit old
  let bounded : HeapRelation := fun h mem am =>
    (HeapRel tables h mem am ∧ CanonicalHeaders h mem am ∧ Numbers h mem am) ∧ WithinCharge mem h
  have valid : LegalInput m entry slots src bounded M art.abi input :=
    ⟨ok.abi, ok.trace, ok.args, ok.owned, ok.caches, ok.entrySlot, mem, addrMap, ⟨rel, canonical⟩, bound⟩
  obtain ⟨init, world, map, state, args⟩ :=
    relatedStart_exists (H := bounded) (fun r => r.1.1.mapped) art input valid
  obtain ⟨image, fits⟩ := state.heap
  refine ⟨init, ⟨world, map, ⟨image, state.caches, state.host⟩, args⟩, fits, ?_⟩
  unfold WithinCharge at fits
  omega

theorem HeapRel.roomy_start {backend : TargetBackend .bits32} {m : Spec.Module}
    {entries entry slots src input} {M : backend.EntryAbi → Spec.Module → Name → Prop}
    (art : CompiledArtifact backend m.program entries entry)
    (ok : LegalInput m entry slots src (HeapRel tables) M art.abi input)
    (small : SmallRun m src entry input) :
    ∃ init, RelatedStart (HeapRel tables) art input init ∧
      WithinCharge init.state.mem input.rt.heap ∧
      init.state.mem.heapCursor ≤ heapBase + floorBytes := by
  obtain ⟨init, ⟨world, map, state, args⟩, room⟩ := HeapRel.roomy_start_canonical art ok small
  exact ⟨init, ⟨world, map, ⟨state.heap.1, state.caches, state.host⟩, args⟩, room⟩

/-- The cursor bound for a run that also reserved capacity on request. -/
def WithinBudget (s : MemoryState) (rt : Spec.Runtime .bits32) : Prop :=
  s.heapCursor ≤ heapBase + heapBytes rt.heap + traceBytes rt.trace

theorem WithinCharge.budget {rt : Spec.Runtime .bits32} (ok : WithinCharge s rt.heap) : WithinBudget s rt :=
  Nat.le_trans ok (Nat.le_add_right ..)

theorem traceBytes_push (tr : Array (Spec.Event .bits32)) (e : Spec.Event .bits32) :
    traceBytes (tr.push e) = traceBytes tr + reservedBytes e.name e.args := by
  simp [traceBytes]

/-- A frugal external call stays within the budget. The recorded event pays
for the capacity that the call asked for. -/
theorem WithinBudget.external {m : Spec.Module} {src tgt} {rt : Spec.Runtime .bits32}
    (frugal : Frugal m (HeapRel tables) src tgt) (initial : WithinBudget s rt)
    (rel : HeapRel tables rt.heap s am) {req : Spec.Request .bits32} (wf : req.wellFormed m)
    (typed : req.typed rt.heap = true) (live : LiveArgs rt.heap req.args) {args w v w' report x z event result ys} (values : TraceRel (SpecValueRel am) args req.args)
    (source : src req rt.heap w = .ok v h' w' report)
    (target : tgt req.name args s w = .ok x t z event)
    (seen : req.args.mapM (Spec.observe rt.heap) = .ok ys) :
    WithinBudget t { rt with
      heap := h', world := w', trace := rt.trace.push ⟨req.name, ys, result, w', report⟩ } := by
  have cost := (frugal req rt.heap s am args w wf typed live rel values).2 _ _ _ _ _ _ _ _ source target
  simp only [requestBytes, seen] at cost
  unfold WithinBudget at *
  simp only [traceBytes_push]
  omega

/-- In a small run, a frugal host never runs out. -/
theorem WithinBudget.enough {m : Spec.Module} {src tgt entry input} {st : Spec.State .bits32}
    (frugal : Frugal m (HeapRel tables) src tgt) (budget : WithinBudget s st.rt)
    (small : SmallRun m src entry input) {n next}
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr next)
    (rel : HeapRel tables st.rt.heap s am) {req : Spec.Request .bits32} (wf : req.wellFormed m)
    (typed : req.typed st.rt.heap = true) (live : LiveArgs st.rt.heap req.args) {args v w' report result ys} (values : TraceRel (SpecValueRel am) args req.args)
    (source : src req st.rt.heap st.rt.world = .ok v h' w' report)
    (seen : req.args.mapM (Spec.observe st.rt.heap) = .ok ys)
    (after : next.rt.heap = h' ∧ next.rt.trace = st.rt.trace.push ⟨req.name, ys, result, w', report⟩) :
    ∀ e, tgt req.name args s st.rt.world ≠ .exhausted e := by
  refine (frugal req st.rt.heap s am args _ wf typed live rel values).1 _ _ _ _ source ?_
  have fits := (small.2 n next reached).1
  have top : heapBase + floorBytes ≤ wordModulus := by decide
  rw [after.1, after.2, traceBytes_push] at fits
  simp only [requestBytes, seen]
  unfold WithinBudget at budget
  simp only at fits
  omega

theorem heapBytes_alloc (obj : Spec.HeapObject .bits32) :
    heapBytes (Spec.alloc h obj).1 = heapBytes h + objectBytes obj := by
  simp [heapBytes, Spec.alloc]

namespace Payload

/-- The source operation pays for the entire aligned block. -/
theorem cost (p : Payload) {v : Spec.Value .bits32} (source : p.source h = .ok (h', v)) :
    heapBytes h + p.bytes ≤ heapBytes h' := by
  have charge (obj : Spec.HeapObject .bits32) :
      heapBytes h + cellBytes obj ≤ heapBytes (Spec.alloc h obj).1 := by
    rw [heapBytes_alloc]
    exact Nat.add_le_add_left (cellBytes_le obj) _
  cases p with
  | string str =>
    cases source
    exact charge (.string str)
  | heapInteger z =>
    cases source
    exact charge (.integer z)
  | natural n =>
    by_cases tag : n ≤ WordSize.bits32.maxTaggedPayload
    · simp only [Payload.source, Spec.literal, tag, ↓reduceIte, Spec.tag, ↓reduceDIte] at source
      cases source
      have imm : n ≤ maxImmediatePayload := tag
      have small : n ≤ Impure.maxTaggedPayload := tag
      simp [bytes, naturalAllocationBytes, small, imm]
    · simp only [Payload.source, Spec.literal, tag, ↓reduceIte] at source
      cases source
      rw [bytes, naturalAllocationBytes, ite_eq_right (show ¬n ≤ Impure.maxTaggedPayload from tag)]
      exact charge (.natural n)
  | box x =>
    by_cases tag : x.type.boxIsTagged .bits32
    · simp only [Payload.source, tag, ↓reduceIte, Spec.tag, tagged_bits tag, ↓reduceDIte] at source
      cases source
      simp [bytes, tag]
    · rw [Payload.source, ite_eq_right tag] at source
      cases source
      rw [bytes, ite_eq_right tag]
      exact charge (.boxed x)

/-- The cost in the local cut is exactly what the producer adds on success. -/
theorem spent (p : Payload) (rel : HeapRel tables h s am) (ok : p.run s = .ok (t, a)) :
    t.heapCursor = s.heapCursor + p.bytes := by
  cases p with
  | string str =>
    obtain ⟨_, _, _, alloc, _, cursor⟩ := allocateString_decompose s t str a ok
    rw [cursor, MemoryState.allocateObject_extent alloc, rel.frontier.allocateObject_address alloc,
      bytes, containerExtent_eq (allocateString_small ok)]
  | heapInteger z =>
    obtain ⟨_, _, _, alloc, _, cursor⟩ := allocateInteger_decompose s t z a ok
    rw [cursor, MemoryState.allocateObject_extent alloc, rel.frontier.allocateObject_address alloc]
    rfl
  | natural n =>
    by_cases tag : n ≤ Impure.maxTaggedPayload
    · have lt := Nat.lt_of_le_of_lt tag (by decide : Impure.maxTaggedPayload < UInt64.size)
      have fit : (UInt64.ofNat n).toNat ≤ maxImmediatePayload := by
        rw [UInt64.toNat_ofNat_of_lt' lt]
        exact tag
      rw [run, allocateNatural, ite_eq_left tag, encodeTagged_immediate _ _ fit] at ok
      cases ok
      simp [bytes, naturalAllocationBytes, tag, show n ≤ maxImmediatePayload from tag]
    · obtain ⟨_, _, _, alloc, _, cursor⟩ := allocateNatural_heap_decompose s t n a
        (Nat.lt_of_not_ge tag) ok
      rw [cursor, MemoryState.allocateObject_extent alloc, rel.frontier.allocateObject_address alloc,
        bytes, naturalAllocationBytes, ite_eq_right tag]
  | box x =>
    by_cases tag : x.type.boxIsTagged .bits32
    · have fits : (boxInput x).payload.toNat ≤ Impure.maxTaggedPayload := by
        rw [boxInput_bits]
        exact tagged_bits tag
      rw [run, boxScalar_of_tagged _ _ ((boxInput_tagged x).trans tag) fits,
        encodeTagged_immediate _ _ fits] at ok
      cases ok
      simp [bytes, tag]
    · have off := (boxInput_tagged x).trans (Bool.eq_false_iff.mpr tag)
      rw [run, boxScalar_of_tagged_disallowed _ _ off] at ok
      obtain ⟨_, alloc, _, cursor⟩ := allocateBoxedScalar_decompose s t _ a ok
      rw [cursor, MemoryState.allocateObject_extent alloc, rel.frontier.allocateObject_address alloc,
        bytes, ite_eq_right tag]
      rfl

/-- Whenever the charged source heap fits, the corresponding concrete
step can neither overflow a header field nor exhaust the address space. -/
theorem run_of_charge (p : Payload) (rel : HeapRel tables h s am)
    (budget : WithinCharge s h) {v : Spec.Value .bits32}
    (source : p.source h = .ok (h', v)) (fits : heapBase + heapBytes h' ≤ wordModulus) :
    ∃ t a am', p.run s = .ok (t, a) ∧ am.Extends am' ∧ HeapRel tables h' t am' ∧
      SpecValueRel am' (.word32 a) v ∧ WithinCharge t h' := by
  have charge := p.cost source
  unfold WithinCharge at budget
  obtain ⟨t, a, ok⟩ := p.enough rel (by omega)
  obtain ⟨k, y, next, src, ext, image, val⟩ := p.success rel ok
  rw [source] at src
  cases src
  refine ⟨t, a, next, ok, ext, image, val, ?_⟩
  unfold WithinCharge
  rw [p.spent rel ok]
  omega

/-- Apply the actual small-run promise at the reached source state. -/
theorem run_of_small (p : Payload) (rel : HeapRel tables h s am)
    (budget : WithinCharge s h) {m src entry input} (small : SmallRun m src entry input)
    {n next} (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr next)
    {v : Spec.Value .bits32} (source : p.source h = .ok (next.rt.heap, v)) :
    ∃ t a am', p.run s = .ok (t, a) ∧ am.Extends am' ∧ HeapRel tables next.rt.heap t am' ∧
      SpecValueRel am' (.word32 a) v ∧ WithinCharge t next.rt.heap := by
  apply p.run_of_charge rel budget source
  exact Nat.le_trans (Nat.add_le_add_left (small.heap reached) heapBase)
    (by decide : heapBase + floorBytes ≤ wordModulus)

end Payload

/-- A constructor in a reachable small heap has enough space and preserves
the bound for all subsequent allocations. -/
theorem HeapRel.ctor_of_charge (rel : HeapRel tables h s am) (budget : WithinCharge s h)
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true) (ref : info.isRef = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x →
      ∃ w, fields[i]? = some w ∧ SpecObjectRel am w x)
    (room : heapBase + heapBytes (Spec.alloc h (.ctor (newCtor info xs))).1 ≤ wordModulus) :
    ∃ t a next, allocateConstructor s info fields = .ok (t, a) ∧
      let result := Spec.alloc h (.ctor (newCtor info xs))
      am.Extends next ∧ HeapRel tables result.1 t next ∧
      SpecValueRel next (.word32 a) result.2 ∧ WithinCharge t result.1 := by
  have cost : (ConstructorLayout.ofInfo info).allocationBytes ≤
      objectBytes (.ctor (newCtor info xs)) := by
    have same : (ConstructorLayout.ofInfo info).allocationBytes =
        cellBytes (.ctor (newCtor info xs)) := by
      simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, count, target, Nat.add_assoc]
    rw [same]
    exact cellBytes_le _
  unfold WithinCharge at budget
  rw [heapBytes_alloc] at room
  obtain ⟨t, a, ok⟩ := spec_allocCtor_eq_ok_of_capacity rel.constructors info fields
    fits ref arity (by omega)
  obtain ⟨h', v, next, eval, ext, image, val⟩ := rel.alloc_ctor fits arity count words ok
  rw [ite_eq_left ref] at eval
  cases eval
  refine ⟨t, a, next, ok, ext, image, val, ?_⟩
  unfold WithinCharge
  rw [rel.ctor_spent fits ref arity ok, heapBytes_alloc]
  omega

end Fir.Wasm.Concrete.SpecHeap
