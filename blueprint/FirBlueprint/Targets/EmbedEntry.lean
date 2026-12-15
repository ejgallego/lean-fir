import FirBlueprint.Targets.InputEntry
import FirBlueprint.Targets.InputStatic
import FirBlueprint.Targets.NamedChecked
import FirBlueprint.Targets.UnifiedFragmentPreservationCore

/-! Canonical arbitrary-store entry characterization for any positive code
declaration with selected result in a closure-flow-safe, unified-checked
program. Generalizes `InputCanonical.checked_fresh_iff` from `initialStore` and
`initialWitness` to arbitrary `(st, w)` using stack existence rather than
unique promoted-address equality. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Select the classified parameter kinds and generated export once for any
positive code declaration with selected result, then characterize entry at
every store `st`, witness `w`, external implementation `impl`, byte reserve
`reserve`, and argument vector `args` by stack-encoding existence, empty-runtime
execution state, lazy-cache globals relation, closure ABI alignment, and the
three primitive external refinement laws. -/
theorem checked_store_entry_iff
    {p : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {name : Name} {d : LCNF.Decl .impure} {body : LCNF.Code .impure}
    (flow : closureFlowSafeProgram p = true)
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d) (code : d.value = .code body)
    (positive : 0 < d.params.size) (result : effectiveDeclarationResultKind? d ≠ none) :
    let sym := compiled.symbolic
    ∃ kinds ctx fn, ∃ spec : ConcreteSupportedExport p ctx body sym fn compiled.target
        compiled.hosts name.toString,
      declarationParameterKinds? p d = some kinds ∧
      kinds.size = d.params.size ∧
      spec.sourceDeclaration = d ∧ d.name = name ∧
      effectiveDeclarationResultKind? d = some spec.sourceResultKind ∧
      ctx.cachedDeclarations = cachedDeclarationNames p ∧ ctx.closureCandidates? = none ∧
      spec.targetFunctionIndex = sym.imports.size + spec.sourceFunctionIndex ∧
      ∀ (st : Wasm.Store Host) (w : RefinementWitness) (impl : ExternalImpl)
        (reserve : Nat) (args : Array Value),
      (∃ inputs env, bindParams d.params args = .ok env ∧
        coreStep (initialState p name args) = .next (sourceCodeState ctx {} env body) ∧
        LCNFEntryCondition spec impl [] reserve {} env st w inputs) ↔
      (∃ inputs, encodeStack? (encodeInput? w) kinds.toList args.toList = some inputs) ∧
        ExecutionState st.host.externals {} st w reserve ∧
        LazyCacheGlobalsRel w sym {} st ∧
        ClosureAllocationsAbiAligned p w ∧
        st.host.externals.IntegerResultRefines impl ∧
        ConcreteExternalImpl.NaturalResultRefines st.host.externals impl ∧
        ConcreteExternalImpl.ScalarResultRefines st.host.externals impl := by
  obtain ⟨declared, classified⟩ := (effectiveResult_ne_none_iff_abiKind?_some d).mp result
  obtain ⟨kinds, known, kindsSize⟩ := declarationParameterKinds_of_checked flow checked found
  obtain ⟨ctx, fn, row, spec, decl, same, kind, candidates, index, eq⟩ :=
    named_generated_export flow checked found code classified
  refine ⟨kinds, ctx, fn, spec, known, kindsSize, decl, eq, ?_,
    row.contextCaches, candidates, index, ?_⟩
  · rw [kind]
    exact row.sourceResultSelected
  intro st w impl reserve args
  constructor
  · rintro ⟨inputs, env, bound, _, entry⟩
    obtain ⟨repr, rel, clear, tables, budget, cache, abi, int, nat, scalar⟩ :=
      (entry_iff row spec same known bound).mp entry
    exact ⟨inputs_exist_iff.mpr ⟨inputs, repr⟩,
      ⟨rel, (fun _ _ _ h => nomatch h), rfl, clear, tables, budget⟩,
      cache, abi, int, nat, scalar⟩
  · rintro ⟨encoded, state, cache, abi, int, nat, scalar⟩
    obtain ⟨inputs, repr⟩ := inputs_exist_iff.mp encoded
    obtain ⟨env, bound, _⟩ := entryEnv row known repr
    refine ⟨inputs, env, bound, ?_, ?_⟩
    · exact enter_export spec (by rw [decl, eq]) (by rw [decl]; exact positive)
        (by rw [decl]; exact bound) {}
    · exact (entry_iff row spec same known bound).mpr
        ⟨repr, state.related, state.clear, state.tables, state.budget,
          cache, abi, int, nat, scalar⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
