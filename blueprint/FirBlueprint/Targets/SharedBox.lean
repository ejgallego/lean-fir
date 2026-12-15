import FirBlueprint.Targets.UnifiedReuseClosureExtension
import Fir.Wasm.Concrete.BoxingCorrectness
import Fir.Wasm.Concrete.ClosureApplicationCorrectness

/-! A shared closure owns a real, nonpersistent box. Taking the closure
must increment the captured cell while decrementing the closure itself. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.SharedBox

private def boxCell (v : UInt64) (n : Nat) : HeapCell :=
  { semanticBoxCell (.uint64 v) with rc := n }

private def parent (n : Nat) : HeapCell :=
  { semanticClosureCell `project 2 #[.object (.heap 0)] with rc := n }

def cells (v : UInt64) (owners retained : Nat) : RuntimeState :=
  { heap := [(1, parent owners), (0, boxCell v retained)], nextLocation := 2 }

/-- The capture is traversed, and the retain has a representable successor. -/
theorem take (v : UInt64) :
    Fir.LeanIR.Impure.takeClosureApplication (cells v 2 1) 1 =
      .ok (cells v 1 2, `project, 2, #[.object (.heap 0)]) ∧
    ∀ rt, setCell (cells v 2 1) 1 (parent 1) = .ok rt →
      ClosureRetainCapacity rt [.object (.heap 0)] := by
  refine ⟨rfl, ?_⟩
  intro rt eq
  have same : cells v 1 1 = rt := Except.ok.inj
    ((show setCell (cells v 2 1) 1 (parent 1) = .ok (cells v 1 1) from rfl).symm.trans eq)
  subst rt
  intro prior loc suffix before cell split fold found _
  cases prior with
  | cons => simp at split
  | nil =>
    simp only [List.nil_append, List.cons.injEq, Value.object.injEq, ObjectRef.heap.injEq] at split
    rcases split with ⟨rfl, _⟩
    have old : cells v 1 1 = before := Except.ok.inj fold
    subst before
    have child : cell = boxCell v 1 := Option.some.inj (found.symm.trans rfl)
    rw [child]
    exact (by decide : 1 + 1 < UInt32.size)

private abbrev dispatch : ClosureDispatchTable := #[`project]
private abbrev descriptors : ClosureDescriptorTable := #[#[.tobject]]

/-- Build both concrete objects from an empty heap, share the parent,
then apply it. No initial ownership relation is required from the caller. -/
theorem applyShared (v : UInt64) :
    ∃ boxed cap allocated addr shared result application w,
      allocateBoxedScalar MemoryState.initial (.uint64 v) = .ok (boxed, cap) ∧
      allocateClosure boxed dispatch descriptors `project 2 #[.tobject] #[.word32 cap] =
        .ok (allocated, addr) ∧
      incrementReference allocated addr 1 true = .ok shared ∧
      w.locations.lookup? 0 = some cap ∧ w.locations.lookup? 1 = some addr ∧
      LiveHeapRel shared w (cells v 2 1) ∧
      Fir.Wasm.Concrete.takeClosureApplication shared dispatch descriptors addr =
        .ok (result, application) ∧
      (∃ kinds, ClosureApplicationRel w application addr `project 2 kinds #[.object (.heap 0)]) ∧
      LiveHeapRel result w (cells v 1 2) ∧
      result.heapCursor = shared.heapCursor := by
  let w := initialWitness dispatch descriptors
  have base := LiveHeapRel.initial dispatch descriptors
  have room : MemoryState.initial.AddressSpaceBudget (boxScalarAllocationBytes +
      (ClosureLayout.ofCaptures #[.tobject]).allocationBytes) := by
    constructor <;> decide +kernel
  obtain ⟨boxed, cap, box, rest⟩ :=
    base.frontier.boxScalar_eq_ok_of_budget (.uint64 v) room (Nat.le_add_right ..)
  rw [boxScalar_of_tagged_disallowed _ _ rfl] at box
  rw [Nat.add_sub_cancel_left] at rest
  obtain ⟨rel, repr⟩ := allocateBoxedScalar_liveHeapRel _ _ w _ _ _ base box
  let ws := w.bindBoxed 0 cap .uint64
  let rt := semanticBoxResult {} (.uint64 v)
  have typed : ∀ (i : Nat) (k : AbiKind) (lane : LaneValue), (#[AbiKind.tobject])[i]? = some k →
      (#[LaneValue.word32 cap])[i]? = some lane → lane.valueType = k.valueType := by
    intro i k lane h g
    cases i <;> simp at h g
    subst k; subst lane; rfl
  have captured : ∀ (i : Nat) (k : AbiKind) (lane : LaneValue) value, (#[AbiKind.tobject])[i]? = some k →
      (#[LaneValue.word32 cap])[i]? = some lane →
      (#[Value.object (.heap 0)])[i]? = some value → ValueRel ws k lane value := by
    intro i k lane value h g f
    cases i <;> simp at h g f
    subst k; subst lane; subst value; exact repr
  have tid : closureTargetId dispatch `project = .ok 0 := by cbv
  have did : closureDescriptorId descriptors #[.tobject] = .ok 0 := by cbv
  obtain ⟨allocated, addr, made, _⟩ :=
    allocateClosure_withReserve (arity := 2) (reserve := 0) rel.frontier rest tid did
      rfl (by simp) (by decide) typed
  obtain ⟨linked, _⟩ := allocateClosure_liveHeapRel _ _ ws rt _ _ _ 2 _ _ _ _ _ _
    rel rfl rfl (by simp) tid rfl did rfl rfl rfl (by decide) (by change 1 < UInt32.size; decide) typed captured made
  let finalW := ws.bindClosure 1 addr `project 2 #[.tobject]
  have mapped : finalW.locations.lookup? 1 = some addr := by rfl
  change LiveHeapRel allocated finalW (cells v 1 1) at linked
  obtain ⟨shared, next, inc, semantic, ready⟩ :=
    linked.incrementReference_refines (cell := parent 1) mapped rfl rfl 1 (by decide) true
  have same : next = cells v 2 1 := Except.ok.inj (semantic.symm.trans rfl)
  subst next
  obtain ⟨result, application, kinds, taken, projected, post, _, cursor⟩ :=
    ready.takeClosureApplication_refines (cell := parent 2) mapped rfl rfl rfl
      (take v).2 (take v).1
  exact ⟨boxed, cap, allocated, addr, shared, result, application, finalW,
    box, made, inc, rfl, mapped, ready, taken, ⟨kinds, projected⟩, post, cursor⟩

end FirBlueprint.Targets.SharedBox
