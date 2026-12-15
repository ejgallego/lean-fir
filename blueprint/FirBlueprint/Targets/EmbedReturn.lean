import FirBlueprint.Targets.NamedTransport
import FirBlueprint.Targets.NamedChecked
import FirBlueprint.Targets.UnifiedFragmentPreservationCore

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Select the generated export once for a checked compilation, then at every
verified execution state and represented input row derive the binding,
`LCNFEntryCondition`, and named-export return transport from the single
body-level empty-suffix return premise. -/
theorem checked_embed_return_transport
    {p : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {d : LCNF.Decl .impure} {body : LCNF.Code .impure}
    {declared : AbiKind} {name : Name} {kinds : Array AbiKind}
    (flow : closureFlowSafeProgram p = true)
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d) (code : d.value = .code body)
    (positive : 0 < d.params.size)
    (result : abiKind? d.type = .ok (some declared))
    (known : declarationParameterKinds? p d = some kinds) :
    ∃ ctx fn, ∃ spec : ConcreteSupportedExport p ctx body compiled.symbolic fn
        compiled.target compiled.hosts name.toString,
      spec.sourceDeclaration = d ∧ d.name = name ∧
      effectiveDeclarationResultKind? d = some spec.sourceResultKind ∧
      ctx.cachedDeclarations = cachedDeclarationNames p ∧ ctx.closureCandidates? = none ∧
      spec.targetFunctionIndex = compiled.symbolic.imports.size + spec.sourceFunctionIndex ∧
      ∀ {provider : ConcreteExternalImpl} {impl : ExternalImpl}
        {args : Array Value} {inputs : List Wasm.Value}
        {rt : RuntimeState} {st : Wasm.Store Host} {w : RefinementWitness} {reserve : Nat},
      ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList →
      ExecutionState provider rt st w reserve →
      LazyCacheGlobalsRel w compiled.symbolic rt st →
      ClosureAllocationsAbiAligned p w →
      provider.IntegerResultRefines impl →
      ConcreteExternalImpl.NaturalResultRefines provider impl →
      ConcreteExternalImpl.ScalarResultRefines provider impl →
      ∃ env, bindParams d.params args = .ok env ∧
        (∀ other, bindParams d.params other = .ok env → other = args) ∧
        coreStep (initialState p name args rt) = .next (sourceCodeState ctx rt env body) ∧
        LCNFEntryCondition spec impl [] reserve rt env st w inputs ∧
        ∀ {fuel : Nat} {obs : Observation} {v : Value},
          (∀ n last, ExecSteps impl n (sourceCodeState ctx rt env body) last →
            executeStep impl last = .done obs → obs.outcome = .returned v →
            ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
              name.toString st inputs (RefinedReturnPost last.runtime v spec.sourceResultKind [])) →
          runProgram fuel impl p name args rt = .done obs →
          obs.outcome = .returned v →
          ∃ n last,
            ExecSteps impl n (sourceCodeState ctx rt env body) last ∧
            ExecSteps impl (n + 1) (initialState p name args rt) last ∧
            executeStep impl last = .done obs ∧
            last.control = .yielded v ∧ last.frames = [] ∧
            obs = ReturnedObservation last.runtime v ∧
            (∀ f, runProgram f impl p name args rt = .done obs ↔ n + 2 ≤ f) ∧
            ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
              name.toString st (inputs ++ tail)
              (RefinedReturnPost last.runtime v spec.sourceResultKind tail) := by
  obtain ⟨ctx, fn, spec, decl, eq, eff, caches, candidates, index, mkEntry⟩ :=
    checked_entry flow checked found code positive result known
  refine ⟨ctx, fn, spec, decl, eq, eff, caches, candidates, index, ?_⟩
  intro provider impl args inputs rt st w reserve repr state cache abi int nat scalar
  obtain ⟨env, bound, inj, step, entry⟩ := mkEntry repr state.related state.clear state.tables
    state.budget cache abi (by rw [state.installed]; exact int)
    (by rw [state.installed]; exact nat) (by rw [state.installed]; exact scalar)
  refine ⟨env, bound, inj, step, entry, ?_⟩
  intro fuel obs v onReturn ran success
  exact transport spec (by rw [decl, eq]) (by rw [decl]; exact positive)
    (by rw [decl]; exact bound) entry.1 onReturn ran success

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
