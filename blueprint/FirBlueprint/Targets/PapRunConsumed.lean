import FirBlueprint.Targets.ObjectConsumeFrame
import FirBlueprint.Targets.PairInvariant

/-! Post-consumption `ExecutionState` frame transport and `.tobject` answer
`PhysicalValueRel` / `RefinedReturnPost` derivation for arbitrary
`PairProgram.Invocation` schedules. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram PairProgram.Invocation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem allObjectFields_consumed (q : Invocation) :
    FirBlueprint.Targets.CoreFragment.AllObjectFields q.consumed := by
  intro id cell ctor member objectEq
  simp only [Invocation.consumed, List.mem_singleton, Prod.mk.injEq] at member
  rcases member with ⟨_, rfl⟩
  simp [semanticClosureCell] at objectEq

/-- Transport `ExecutionState` across a closure-consuming match step for an
arbitrary `q : PairProgram.Invocation`, preserving the store frame and heap
cursor while refining `q.consumed` under the same witness `w`. -/
theorem pap_consumed_executionState
    (q : Invocation)
    {provider : ConcreteExternalImpl}
    {counted final : Wasm.Store Host} {w : RefinementWitness}
    (state : ExecutionState provider (q.liveHeap q.owners) counted w 0)
    (frame : ClosureMatchStoreFrame counted final)
    (cursor : final.host.runtime.heap.heapCursor = counted.host.runtime.heap.heapCursor)
    (related : ConcreteRuntimeRel final.host.runtime w q.consumed) :
    ExecutionState provider q.consumed final w 0 := by
  rcases frame with ⟨_, _, externalsEq, dispatchEq, descriptorsEq, failureClear⟩
  exact {
    related := related
    objects := allObjectFields_consumed q
    installed := externalsEq.trans state.installed
    clear := failureClear
    tables := ⟨state.tables.dispatch.trans dispatchEq.symm,
      descriptorsEq.trans state.tables.descriptors⟩
    budget := ⟨cursor.symm ▸ state.budget.cursorPositive,
      cursor.symm ▸ state.budget.endWithinAddressSpace⟩ }

/-- Selecting between physical `.tobject` values refining `q.left` and
`q.right` according to `q.first` refines `q.answer` under the same witness `w`. -/
theorem pap_answer_physicalValueRel
    (q : Invocation)
    {w : RefinementWitness} {x b : Wasm.Value}
    (hx : PhysicalValueRel w .tobject x q.left)
    (hb : PhysicalValueRel w .tobject b q.right) :
    PhysicalValueRel w .tobject (if q.first then x else b) q.answer := by
  cases h : q.first with
  | true =>
      simpa only [Invocation.answer, h, ↓reduceIte] using hx
  | false =>
      simpa only [Invocation.answer, h, Bool.false_eq_true, ↓reduceIte] using hb

/-- Direct `RefinedReturnPost` at `q.consumed` and `q.answer` for any caller
stack `tail`, from concrete runtime refinement, clear host failure, and
`.tobject` physical refinements of `q.left` and `q.right`. -/
theorem pap_consumed_returnPost
    (q : Invocation)
    {final : Wasm.Store Host} {w : RefinementWitness} {x b : Wasm.Value}
    (tail : List Wasm.Value)
    (related : ConcreteRuntimeRel final.host.runtime w q.consumed)
    (clear : final.host.failure? = none)
    (hx : PhysicalValueRel w .tobject x q.left)
    (hb : PhysicalValueRel w .tobject b q.right) :
    RefinedReturnPost q.consumed q.answer .tobject tail final
      ((if q.first then x else b) :: tail) :=
  ⟨w, if q.first then x else b, related, clear, pap_answer_physicalValueRel q hx hb, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
