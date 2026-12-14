import FirBlueprint.Targets.UnifiedFragmentPreservationCore
import FirTalos.ConcreteCompilerCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open private ExecutionState.replaceHeap fieldsAfterIncrement
  from FirBlueprint.Targets.UnifiedFragmentPreservationCore

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Execute a checked non-persistent reference-count increment effect step,
preserving execution state and previously owned header capacities while
advancing the adapted continuation. -/
theorem rcInc_effect
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {provider : ConcreteExternalImpl}
    {rt after : RuntimeState} {env : Env} {x : FVarId} {value : Value}
    {amount : Nat} {kind : AbiKind} {k : LCNF.Code .impure} {code : Wasm.Program}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {w : RefinementWitness}
    {reserve : Nat}
    (state : ExecutionState provider rt initial w reserve)
    (envRel : EnvLocalsRelated w (functionBindings sf) env locals)
    (looked : lookupValue env x = .ok value)
    (updated : incValue rt value amount true = .ok after)
    (localCompiled : getLocal context x = .ok (.localGet x, kind))
    (refines : kind.refines .tobject = true)
    (adapted : CodeAdapted context sm sf labels (.inc x amount true false k) code)
    (fits : ∀ (location : Location) (cell : HeapCell),
      value = .object (.heap location) →
      findCell? rt.heap location = some cell →
      cell.rc + amount < UInt32.size) :
    ∃ next rest,
      ExecutionState provider after next w reserve ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap w ∧
      FirTalos.Concrete.EffectStepSimulates context sm sf labels module.wasmModule hosts.env
        rt after env (.inc x amount true false k) k code rest initial next locals w w ∧
      CodeAdapted context sm sf labels k rest := by
  obtain ⟨objectIndex, callIndex, rest, found, kindAt, called, restAdapted, codeEq⟩ :=
    CodeAdapted.inc_eq spec.localsAligned localCompiled adapted
  obtain ⟨imp, imported, inBounds, contracted, paramsLen, resultsLen⟩ :=
    spec.incrementCall called
  have related : FirTalos.Concrete.StateRelated sf rt env initial locals w :=
    ⟨state.related, state.clear, envRel⟩
  obtain ⟨heap, sim, cursor, capacity⟩ :=
    effectStepSimulates_inc_with_capacity looked updated related localCompiled found kindAt
      refines called restAdapted imported spec.hostsSatisfy inBounds contracted paramsLen
      resultsLen fits
  refine ⟨replaceHeap initial heap, rest,
    ExecutionState.replaceHeap state sim.2.2.2.1.1 (fieldsAfterIncrement state.objects updated) cursor,
    by simpa [replaceHeap, clearFailure] using capacity,
    codeEq.symm ▸ sim, restAdapted⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
