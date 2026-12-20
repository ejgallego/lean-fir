import FirBlueprint.Targets.NamedTransport
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.NamedFrame
import FirBlueprint.Targets.NamedAlias

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- A positive-arity call enters the body on the generated row. Its
parameter identifiers fix the argument values, and its target function
fixes the initial locals. This step needs no whole-program flow check. -/
theorem row_entry
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure} {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {target : AdaptedModule} {name : Name} {kinds : Array AbiKind}
    {impl : ExternalImpl} {args : Array Value} {inputs : List Wasm.Value}
    {rt : RuntimeState} {st : Wasm.Store Host} {w : RefinementWitness} {reserve : Nat}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (selected : d.name = name) (positive : 0 < d.params.size)
    (known : declarationParameterKinds? p d = some kinds)
    (repr : ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList)
    (related : ConcreteRuntimeRel st.host.runtime w rt) (clear : st.host.failure? = none)
    (tables : ClosureTablesAgree st w) (space : st.host.runtime.heap.AddressSpaceBudget reserve)
    (cache : LazyCacheGlobalsRel w sym rt st) (abi : ClosureAllocationsAbiAligned p w)
    (int : st.host.externals.IntegerResultRefines impl)
    (nat : ConcreteExternalImpl.NaturalResultRefines st.host.externals impl)
    (scalar : ConcreteExternalImpl.ScalarResultRefines st.host.externals impl) :
    ∃ env, bindParams d.params args = .ok env ∧
      (∀ other, bindParams d.params other = .ok env → other = args) ∧
      coreStep (initialState p name args rt) = .next (sourceCodeState ctx rt env body) ∧
      inputs.length = row.targetFunction.numParams ∧
      ConcreteReuseCapacityCacheAbiFrame ctx sym fn impl [] reserve rt env st
        (row.targetFunction.toLocals inputs.reverse) w := by
  obtain ⟨env, bound⟩ := bindParams_iff_size.mpr (arity row known repr).1
  have distinct := distinct_parameter_ids (declarationParameterNamesNodup row.parameterIdsUnique)
  obtain ⟨frame, count⟩ :=
    entryFrame row known bound repr related clear tables space cache abi int nat scalar
  refine ⟨env, bound, fun _ h => bindParams_args_injective distinct h bound, ?_, count, frame⟩
  simp only [sourceCodeState, row.contextProgram]
  refine coreStep_initialState_code_iff.mpr ⟨_, ?_, row.declarationBody, positive, bound⟩
  simpa only [selected] using row.declarationFound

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
  unfold LCNFEntryCondition
  rw [same]
  exact row_entry row eq positive known repr related clear tables space cache abi int nat scalar

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
