import FirBlueprint.Targets.NamedChecked
import FirBlueprint.Targets.NamedFrame
import FirBlueprint.Targets.PapInitialState
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Fresh module-entry `LCNFEntryCondition` construction for any generated
internal declaration and supported export pair, with an arbitrary concrete
external provider `provider : ConcreteExternalImpl` and arbitrary source
`impl : ExternalImpl`, requiring only the three pure-external refinement laws
and an address-space reserve fitting below `wordModulus`.

No cache-emptiness hypothesis (`sym.initializers = #[]`), no selected-program
restriction, and no extra safety assumption are used: lazy-cache validation
facts are discharged uniformly from `spec.adapted` via
`LazyCacheGeneratedEnvironment.validated_of_adapt` and
`lazyCacheValidatorSound`, then installed into the fresh store via
`LazyCacheGlobalsRel.adaptedInitial`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem freshCacheRel
    {p : Fir.LeanIR.ImpureProgram}
    {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts exportName)
    (provider : ConcreteExternalImpl) :
    LazyCacheGlobalsRel (initialWitness sym.closureDispatch sym.closureDescriptors)
      sym {} (initialStore sym target.wasmModule provider) :=
  LazyCacheGlobalsRel.adaptedInitial
    (lazyCacheValidatorSound (LazyCacheGeneratedEnvironment.validated_of_adapt spec.adapted))
    spec.adapted
    (initialWitness sym.closureDispatch sym.closureDescriptors)
    provider

/-- Construct the full fresh `LCNFEntryCondition` at the empty runtime `{}` and
`initialStore sym target.wasmModule provider` for any generated internal
declaration `row` and supported export `spec` sharing `targetFunction`,
arbitrary `provider` and `impl`, represented parameter actuals, an address-space
reserve fitting below `wordModulus`, and only the three pure-external refinement
laws.

Provenance of every `LCNFEntryCondition` field:
- Parameter count `inputs.length = spec.targetFunction.numParams`:
  from `NamedEntry.entryFrame` (via `NamedEntry.arity` on `row`, `known`,
  `represented`) transported along `same : spec.targetFunction = row.targetFunction`.
- `ConcreteRuntimeRel`, `failure? = none`, `ClosureTablesAgree`,
  `AddressSpaceBudget reserve`, `ClosureAllocationsAbiAligned p w`, and
  `st.host.externals = provider`:
  from `papInitial_state sym target.wasmModule p provider reserve fit`.
- `LazyCacheGlobalsRel` (for arbitrary, possibly non-empty `sym.initializers`):
  from `LazyCacheGlobalsRel.adaptedInitial`, `lazyCacheValidatorSound`, and
  `LazyCacheGeneratedEnvironment.validated_of_adapt spec.adapted`.
- `StateRelated` (environment/local correspondence), empty `ReuseTokenOrdinaryRel`,
  `ConcreteLocalFrameAligned`, pure-external ownership frame, and context
  `ClosureAllocationsAbiAligned ctx.program w`:
  from `NamedEntry.entryFrame` using `row`, `known`, `bound`, `represented`,
  and the three external refinement laws (`integer`, `natural`, `scalar`). -/
theorem fresh_entry
    {p : Fir.LeanIR.ImpureProgram}
    {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    {kinds : Array AbiKind}
    {args : Array Value}
    {env : Env}
    {inputs : List Wasm.Value}
    {provider : ConcreteExternalImpl}
    {impl : ExternalImpl}
    {reserve : Nat}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts exportName)
    (same : spec.targetFunction = row.targetFunction)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params args = .ok env)
    (represented :
      ConstructorArgumentsRelated
        (initialWitness sym.closureDispatch sym.closureDescriptors)
        kinds.toList inputs.reverse args.toList)
    (fit : heapBase + reserve ≤ wordModulus)
    (integer : provider.IntegerResultRefines impl)
    (natural : ConcreteExternalImpl.NaturalResultRefines provider impl)
    (scalar : ConcreteExternalImpl.ScalarResultRefines provider impl) :
    LCNFEntryCondition spec impl [] reserve {} env
      (initialStore sym target.wasmModule provider)
      (initialWitness sym.closureDispatch sym.closureDescriptors)
      inputs := by
  obtain ⟨state, abi⟩ :=
    papInitial_state sym target.wasmModule p provider reserve fit
  have cache := freshCacheRel spec provider
  obtain ⟨frame, arity⟩ :=
    entryFrame row known bound represented
      state.related state.clear state.tables state.budget cache abi
      integer natural scalar
  unfold LCNFEntryCondition
  rw [same]
  exact ⟨arity, frame⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
