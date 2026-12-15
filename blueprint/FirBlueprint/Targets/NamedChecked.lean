import FirBlueprint.Targets.NamedTransport
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.NamedFrame
import FirBlueprint.Targets.NamedAlias

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Select the generated export once, then construct the entry at every
related store. Parameter and runtime facts describe this invocation only.
The three primitive laws and the byte reserve remain explicit. -/
theorem checked_entry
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
      ∀ {impl : ExternalImpl} {args : Array Value} {inputs : List Wasm.Value}
        {rt : RuntimeState} {st : Wasm.Store Host} {w : RefinementWitness} {reserve : Nat},
      ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList →
      ConcreteRuntimeRel st.host.runtime w rt → st.host.failure? = none →
      ClosureTablesAgree st w → st.host.runtime.heap.AddressSpaceBudget reserve →
      LazyCacheGlobalsRel w compiled.symbolic rt st → ClosureAllocationsAbiAligned p w →
      st.host.externals.IntegerResultRefines impl →
      ConcreteExternalImpl.NaturalResultRefines st.host.externals impl →
      ConcreteExternalImpl.ScalarResultRefines st.host.externals impl →
      ∃ env, bindParams d.params args = .ok env ∧
        (∀ other, bindParams d.params other = .ok env → other = args) ∧
        coreStep (initialState p name args rt) = .next (sourceCodeState ctx rt env body) ∧
        LCNFEntryCondition spec impl [] reserve rt env st w inputs := by
  obtain ⟨ctx, fn, row, spec, decl, same, kind, candidates, index, eq⟩ :=
    named_generated_export flow checked found code result
  refine ⟨ctx, fn, spec, decl, eq, ?_, row.contextCaches, candidates, index, ?_⟩
  · rw [kind]
    exact row.sourceResultSelected
  intro impl args inputs rt st w reserve repr related clear tables space cache abi int nat scalar
  obtain ⟨env, bound, _⟩ := entryEnv row known repr
  obtain ⟨frame, count⟩ :=
    entryFrame row known bound repr related clear tables space cache abi int nat scalar
  refine ⟨env, bound, fun _ h =>
    bindParams_args_injective_of_wasmSupported spec.programSupported found h bound, ?_, ?_⟩
  · exact enter_export spec (by rw [decl, eq]) (by rw [decl]; exact positive)
      (by rw [decl]; exact bound) rt
  · unfold LCNFEntryCondition
    rw [same]
    exact ⟨count, frame⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
