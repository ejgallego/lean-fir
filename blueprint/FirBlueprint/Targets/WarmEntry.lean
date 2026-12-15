import FirBlueprint.Targets.ObjectGeneratedExport
import FirBlueprint.Targets.InputEntry

/-! Exact warm-entry characterization for `ObjectBoundary.Shape` at arbitrary
stores, refinement witnesses, external implementations, and physical argument
words, with no immediate-payload restrictions on `a` or `b`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram NamedEntry

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

variable (s : Shape)

private theorem bindParams_caller (a b : UInt64) :
    bindParams s.caller.params (pair a b).args = .ok (pair a b).parameters :=
  rfl

private theorem constructorArgumentsRelated_pair_iff (w : RefinementWitness)
    (a b : UInt64) (ax bx : Wasm.Value) :
    ConstructorArgumentsRelated w #[.tobject, .tobject].toList [bx, ax].reverse (pair a b).args.toList ↔
      PhysicalValueRel w .tobject ax (pair a b).left ∧
      PhysicalValueRel w .tobject bx (.object (.tagged b)) := by
  change ConstructorArgumentsRelated w [.tobject, .tobject] [ax, bx]
      [(pair a b).left, .object (.tagged b)] ↔ _
  constructor
  · intro h
    cases h with
    | cons hLeft hRest =>
      cases hRest with
      | cons hRight _ => exact ⟨hLeft, hRight⟩
  · rintro ⟨hLeft, hRight⟩
    exact .cons hLeft (.cons hRight .nil)

private theorem executionState_empty_iff (st : Wasm.Store Host) (w : RefinementWitness)
    (reserve : Nat) :
    ExecutionState st.host.externals {} st w reserve ↔
      ConcreteRuntimeRel st.host.runtime w {} ∧
      st.host.failure? = none ∧
      ClosureTablesAgree st w ∧
      st.host.runtime.heap.AddressSpaceBudget reserve := by
  constructor
  · intro h
    exact ⟨h.related, h.clear, h.tables, h.budget⟩
  · rintro ⟨related, clear, tables, budget⟩
    refine ⟨related, ?_, rfl, clear, tables, budget⟩
    intro _ _ _ h
    cases h

/-- Exact warm-entry characterization for all four `ObjectBoundary.Shape`
variants at an arbitrary store, refinement witness, external implementation,
and physical argument stack `[bx, ax]`, without restricting `a` or `b` to
31-bit immediates. -/
theorem warm_entry_iff {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation s.source = .ok compiled) :
    ∃ ctx fn,
      ∃ row : ConcreteGeneratedInternalDeclaration s.source s.caller ctx
        s.code compiled.symbolic fn compiled.target,
      ∃ spec : ConcreteSupportedExport s.source ctx s.code compiled.symbolic fn
        compiled.target compiled.hosts "main",
        spec.targetFunction = row.targetFunction ∧
        spec.sourceDeclaration = s.caller ∧
        spec.sourceResultKind = kind s.taggedBinder ∧
        ctx.closureCandidates? = none ∧
        ctx = s.ctx ∧
        fn = s.callerRow ∧
        ∀ (a b : UInt64) (st : Wasm.Store Host) (w : RefinementWitness)
          (ax bx : Wasm.Value) (impl : ExternalImpl),
          LCNFEntryCondition spec impl [] 40 {} (pair a b).parameters st w [bx, ax] ↔
            PhysicalValueRel w .tobject ax (pair a b).left ∧
            PhysicalValueRel w .tobject bx (.object (.tagged b)) ∧
            ExecutionState st.host.externals {} st w 40 ∧
            LazyCacheGlobalsRel w compiled.symbolic {} st ∧
            ClosureAllocationsAbiAligned s.source w ∧
            st.host.externals.IntegerResultRefines impl ∧
            ConcreteExternalImpl.NaturalResultRefines st.host.externals impl ∧
            ConcreteExternalImpl.ScalarResultRefines st.host.externals impl := by
  obtain ⟨lowered, _, adapted, resolved⟩ := compilationEquations checked
  obtain ⟨ctx, fn, row, spec, same, decl, result, cands, hCtx, hFn⟩ :=
    s.generated_export lowered adapted resolved
  refine ⟨ctx, fn, row, spec, same, decl, result, cands, hCtx, hFn, ?_⟩
  intro a b st w ax bx impl
  rw [NamedEntry.entry_iff row spec same s.caller_declarationParameterKinds? (s.bindParams_caller a b),
    constructorArgumentsRelated_pair_iff]
  constructor
  · rintro ⟨⟨hLeft, hRight⟩, rel, clear, tables, budget, cache, abi, int, nat, scalar⟩
    exact ⟨hLeft, hRight, (executionState_empty_iff st w 40).mpr ⟨rel, clear, tables, budget⟩,
      cache, abi, int, nat, scalar⟩
  · rintro ⟨hLeft, hRight, state, cache, abi, int, nat, scalar⟩
    obtain ⟨rel, clear, tables, budget⟩ := (executionState_empty_iff st w 40).mp state
    exact ⟨⟨hLeft, hRight⟩, rel, clear, tables, budget, cache, abi, int, nat, scalar⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
