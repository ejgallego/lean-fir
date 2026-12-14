import FirBlueprint.Targets.UnifiedFragmentPreservationCore

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private FirBlueprint.Targets.UnifiedFragment.ExecutionState.replaceHeap
  FirBlueprint.Targets.UnifiedFragment.fieldsAfterDecrement
  from FirBlueprint.Targets.UnifiedFragmentPreservationCore

/-- Execute a non-persistent checked reference-count decrement effect,
preserving `ExecutionState` and header capacities while advancing to the
adapted continuation. -/
theorem rcDec_effect
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {x : FVarId} {amount : Nat} {fields : Option Nat}
    {k : LCNF.Code .impure} {code : Wasm.Program}
    {provider : ConcreteExternalImpl} {rt after : RuntimeState} {env : Env}
    {value : Value} {kind : AbiKind} {initial : Wasm.Store Host}
    {locals : Wasm.Locals} {w : RefinementWitness} {reserve : Nat}
    (state : ExecutionState provider rt initial w reserve)
    (envRel : EnvLocalsRelated w (functionBindings sf) env locals)
    (found : lookupValue env x = .ok value)
    (decremented : decValue rt value amount true = .ok after)
    (localCompiled : getLocal context x = .ok (.localGet x, kind))
    (objectKind : kind.refines .tobject = true)
    (adapted : CodeAdapted context sm sf labels (.dec x amount true false fields k) code) :
    ∃ next rest,
      ExecutionState provider after next w reserve ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap w ∧
      EffectStepSimulates context sm sf labels module.wasmModule hosts.env rt after env
        (.dec x amount true false fields k) k code rest initial next locals w w ∧
      CodeAdapted context sm sf labels k rest := by
  obtain ⟨objectIndex, callIndex, rest, varFound, kindAt, callFound, restAdapted, codeEq⟩ :=
    CodeAdapted.dec_eq spec.localsAligned localCompiled adapted
  obtain ⟨imp, imported, inBounds, contracted, paramsLen, resultsLen⟩ :=
    spec.decrementCall callFound
  have related : StateRelated sf rt env initial locals w :=
    ⟨state.related, state.clear, envRel⟩
  obtain ⟨heap, step, cursor, capacity⟩ :=
    effectStepSimulates_dec_with_capacity found decremented related localCompiled
      varFound kindAt objectKind state.tables.descriptors callFound restAdapted
      imported spec.hostsSatisfy inBounds contracted paramsLen resultsLen
  subst codeEq
  exact ⟨replaceHeap initial heap, rest,
    state.replaceHeap step.2.2.2.1.1
      (FirBlueprint.Targets.UnifiedFragment.fieldsAfterDecrement state.objects decremented) cursor,
    capacity, step, restAdapted⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
