import FirBlueprint.Contracts.SuccessfulExport

/-! Necessity of the entry-state hypotheses packaged in `LCNFEntryCondition` and
reserve monotonicity for the current store. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Recover all necessary entry-state hypotheses from `LCNFEntryCondition` at
the current store, for any retained-capacity fact list `facts` (in particular
`facts = []`). -/
theorem lcnfEntry_necessity
    {p : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    {spec : ConcreteSupportedExport p ctx body sym fn target hosts exportName}
    {impl : ExternalImpl} {facts : ReuseCapacityFacts} {reserve : Nat}
    {rt : RuntimeState} {env : Env} {st : Wasm.Store Host}
    {w : RefinementWitness} {inputs : List Wasm.Value}
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w inputs) :
    inputs.length = spec.targetFunction.numParams ∧
    ConcreteRuntimeRel st.host.runtime w rt ∧
    st.host.failure? = none ∧
    ClosureTablesAgree st w ∧
    st.host.runtime.heap.AddressSpaceBudget reserve ∧
    LazyCacheGlobalsRel w sym rt st ∧
    ClosureAllocationsAbiAligned p w ∧
    st.host.externals.IntegerResultRefines impl ∧
    ConcreteExternalImpl.NaturalResultRefines st.host.externals impl ∧
    ConcreteExternalImpl.ScalarResultRefines st.host.externals impl ∧
    EnvLocalsRelated w (functionBindings fn) env
      (spec.targetFunction.toLocals inputs.reverse) := by
  rcases entry with ⟨arity, ⟨⟨⟨⟨⟨related, _, _, space⟩, integer, natural, scalar⟩, _⟩,
    cache, tables⟩, ctxAbi⟩⟩
  rcases related.stateRelated with ⟨runtime, clear, locals⟩
  have abi : ClosureAllocationsAbiAligned p w := by
    rw [← spec.contextProgram]
    exact ctxAbi
  exact ⟨arity, runtime, clear, tables, space, cache, abi, integer, natural, scalar, locals⟩

/-- Lowering the address-space byte reserve preserves `LCNFEntryCondition` at
the same current store without adding any future execution premises. -/
theorem lcnfEntry_reserve_mono
    {p : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    {spec : ConcreteSupportedExport p ctx body sym fn target hosts exportName}
    {impl : ExternalImpl} {facts : ReuseCapacityFacts} {reserve reserve' : Nat}
    {rt : RuntimeState} {env : Env} {st : Wasm.Store Host}
    {w : RefinementWitness} {inputs : List Wasm.Value}
    (smaller : reserve' ≤ reserve)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w inputs) :
    LCNFEntryCondition spec impl facts reserve' rt env st w inputs := by
  rcases entry with ⟨arity, cacheFrame, ctxAbi⟩
  exact ⟨arity, cacheFrame.withBudget (cacheFrame.budget.weaken smaller), ctxAbi⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
