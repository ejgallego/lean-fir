import FirBlueprint.Targets.PairScheduleHostIndices
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCountAdapt
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairRuntimeMembers
import FirTalos.Adapter

/-! Constructive adaptation existence for `countCode steps` (and `countCode q.steps`)
under `entryRow q.steps` and empty label context `[]`, from existence of numeric
`FirTalos.callIndex?` runtime indices for each scheduled count operation.

The adapted Wasm tape has exact form `ids.flatMap fun id => [.localGet 2, .call id]`,
paired pointwise with `steps` via `List.Forall₂` so repeated count operations are
retained in execution order without assuming whole-module adaptation success. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem instruction_localGet_c
    (sym : Fir.Wasm.Module) (steps0 : List (Bool × Nat)) (labels : FirTalos.LabelContext) :
    FirTalos.instruction sym (entryRow steps0) labels (.localGet c) =
      .ok (Wasm.Instruction.localGet 2) := by
  simp [FirTalos.instruction, entryRow, FirTalos.findFVar?, u, p, c, pure, Except.pure]

private theorem adapt_count_call
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : FirTalos.LabelContext}
    {op : RuntimeOp} {id : Nat}
    (hIdx : FirTalos.callIndex? sym (.runtime op) = some id) :
    FirTalos.instruction sym fn labels (.call (.runtime op)) =
      .ok (Wasm.Instruction.call id) := by
  simp [FirTalos.instruction, hIdx, pure, Except.pure]

private theorem callIndex_symbolicModule_of_mem_steps
    (q : Invocation) {step : Bool × Nat} (hMem : step ∈ q.steps) :
    ∃ id,
      FirTalos.callIndex? q.symbolicModule
        (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
        some id := by
  rcases step with ⟨inc, n⟩
  let op : RuntimeOp := if inc then .inc n true else .dec n true none
  have hOpMem : op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] :=
    (q.mem_collectRuntimeOps_iff op).mpr (Or.inr ⟨inc, n, hMem, rfl⟩)
  obtain ⟨id, _, _, found, _⟩ := q.runtimeOp_callIndex hOpMem
  exact ⟨id, found⟩

variable (q : Invocation)

/-- If every scheduled count operation in `steps` has a numeric runtime
`FirTalos.callIndex?` in `sym`, then adapting `countCode steps` under
`entryRow q.steps` and `[]` labels succeeds with exact tape
`ids.flatMap fun id => [.localGet 2, .call id]`, retaining every occurrence
(including repeated operations) in lockstep via `List.Forall₂`. -/
theorem countCode_adapt_of_callIndices
    {sym : Fir.Wasm.Module} (steps : List (Bool × Nat))
    (hIndices :
      ∀ step ∈ steps,
        ∃ id,
          FirTalos.callIndex? sym
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id) :
    ∃ ids : List Nat,
      List.Forall₂
        (fun step id =>
          FirTalos.callIndex? sym
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id)
        steps ids ∧
      FirTalos.instructions sym (entryRow q.steps) [] (countCode steps) =
        .ok (ids.flatMap fun id => [Wasm.Instruction.localGet 2, .call id]) := by
  induction steps with
  | nil =>
      refine ⟨[], .nil, ?_⟩
      simp [countCode, FirTalos.instructions, pure, Except.pure]
  | cons step rest ih =>
      rcases step with ⟨inc, n⟩
      obtain ⟨id, hCall⟩ := hIndices (inc, n) List.mem_cons_self
      obtain ⟨restIds, hRestRel, hRestAdapt⟩ :=
        ih (fun s hs => hIndices s (List.mem_cons_of_mem _ hs))
      refine ⟨id :: restIds, .cons hCall hRestRel, ?_⟩
      have hCode :
          countCode ((inc, n) :: rest) =
            .localGet c ::
              .call (.runtime (if inc then .inc n true else .dec n true none)) ::
              countCode rest := by
        simp [countCode]
      rw [hCode]
      have hLocal := instruction_localGet_c sym q.steps []
      have hRuntime :=
        adapt_count_call
          (fn := entryRow q.steps) (labels := []) hCall
      simp [FirTalos.instructions, hLocal, hRuntime, hRestAdapt,
        Bind.bind, Except.bind, pure, Except.pure]

/-- Unconditional adaptation existence for `countCode q.steps` in
`q.symbolicModule` under `entryRow q.steps` and `[]` labels, discharging the
per-op `FirTalos.callIndex?` witnesses from collected runtime operations. -/
theorem schedule_countCode_adapt_symbolicModule :
    ∃ ids : List Nat,
      List.Forall₂
        (fun step id =>
          FirTalos.callIndex? q.symbolicModule
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id)
        q.steps ids ∧
      FirTalos.instructions q.symbolicModule (entryRow q.steps) [] (countCode q.steps) =
        .ok (ids.flatMap fun id => [Wasm.Instruction.localGet 2, .call id]) :=
  q.countCode_adapt_of_callIndices q.steps fun _ hMem =>
    q.callIndex_symbolicModule_of_mem_steps hMem

/-- Adapting `countCode steps` under `entryRow q.steps` and `[]` labels succeeds
in `sym` if and only if every scheduled operation in `steps` has a numeric
`FirTalos.callIndex?` in `sym`. -/
theorem countCode_adapt_iff_callIndices
    {sym : Fir.Wasm.Module} (steps : List (Bool × Nat)) :
    (∃ tape, FirTalos.instructions sym (entryRow q.steps) [] (countCode steps) = .ok tape) ↔
      ∀ step ∈ steps,
        ∃ id,
          FirTalos.callIndex? sym
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id := by
  constructor
  · rintro ⟨tape, hAdapted⟩ step hMem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
    obtain ⟨id, hCall, _, _⟩ := q.countCode_adapt_getElem? hAdapted i hi
    exact ⟨id, hCall⟩
  · intro hIndices
    obtain ⟨ids, _, hAdapted⟩ := q.countCode_adapt_of_callIndices steps hIndices
    exact ⟨_, hAdapted⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
