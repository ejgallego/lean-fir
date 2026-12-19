import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PairValidation
import FirBlueprint.Targets.NamedChecked
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.PairAdaptation
import FirBlueprint.Targets.PipelineFlow

/-! Warm-entry construction for `PairProgram.Invocation` across arbitrary
reference-count schedules `q.steps`, arbitrary compiled stores, witnesses,
external implementations, and `.tobject`-represented physical arguments. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open NamedEntry

open FirBlueprint.Targets.ClosureExportNames (mainPrinted)

/-- Every scheduled pair program passes the closure-flow safety check,
independently of the selection bit `q.first` and RC schedule `q.steps`. -/
theorem scheduled_closureFlowSafe (q : Invocation) :
    closureFlowSafeProgram q.source = true := by
  apply projection_flow_program (target := project q.first) (pap := capture) (decl := applyPair)
    (fixed := #[.fvar u]) (args := #[.fvar p]) (steps := q.steps) rfl rfl rfl rfl rfl
  intro d mem code eq
  simp [source, program] at mem
  rcases mem with rfl | rfl
  · exact .inr ⟨_, (LCNF.DeclValue.code.inj eq).symm⟩
  · exact .inl (LCNF.DeclValue.code.inj eq).symm

/-- For any scheduled invocation `q` whose source program passes unified
compilation, construct the canonical supported `"main"` export for
`entry q.steps` with `.tobject` result kind, together with `LCNFEntryCondition`
and the exact entry step at every warm store, refinement witness, external
implementation, and `.tobject`-represented physical input pair `[rhs, lhs]`. -/
theorem scheduled_entry (q : Invocation) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled) :
    ∃ ctx fn,
      ∃ spec : ConcreteSupportedExport q.source ctx (body q.steps) compiled.symbolic fn
          compiled.target compiled.hosts "main",
        spec.sourceDeclaration = entry q.steps ∧
        spec.sourceResultKind = .tobject ∧
        ctx.cachedDeclarations = cachedDeclarationNames q.source ∧
        ctx.closureCandidates? = none ∧
        spec.targetFunctionIndex = compiled.symbolic.imports.size + spec.sourceFunctionIndex ∧
        ∀ {provider : ConcreteExternalImpl} {st : Wasm.Store Host}
          {w : RefinementWitness} {impl : ExternalImpl} {lhs rhs : Wasm.Value},
          ExecutionState provider {} st w 40 →
          LazyCacheGlobalsRel w compiled.symbolic {} st →
          ClosureAllocationsAbiAligned q.source w →
          PhysicalValueRel w .tobject lhs q.left →
          PhysicalValueRel w .tobject rhs q.right →
          st.host.externals.IntegerResultRefines impl →
          ConcreteExternalImpl.NaturalResultRefines st.host.externals impl →
          ConcreteExternalImpl.ScalarResultRefines st.host.externals impl →
          coreStep q.start = .next (sourceCodeState ctx {} q.parameters (body q.steps)) ∧
          LCNFEntryCondition spec impl [] 40 {} q.parameters st w [rhs, lhs] := by
  rw [← mainPrinted]
  obtain ⟨ctx, fn, spec, decl, _, effRes, caches, cands, idx, mkEntry⟩ :=
    NamedEntry.checked_entry
      (p := q.source) (compiled := compiled) (d := entry q.steps) (body := body q.steps)
      (declared := .tobject) (name := `main) (kinds := #[.tobject, .tobject])
      q.scheduled_closureFlowSafe checked rfl rfl (Nat.zero_lt_succ 1) abiKind?_tobject
      (entry_declarationParameterKinds? q.first q.steps)
  have hRes : spec.sourceResultKind = .tobject :=
    Option.some.inj (effRes.symm.trans (entry_effective_result q.steps))
  refine ⟨ctx, fn, spec, decl, hRes, caches, cands, idx, ?_⟩
  intro provider st w impl lhs rhs state cache abi hLeft hRight hInt hNat hScalar
  have hRepr :
      ConstructorArgumentsRelated w (#[.tobject, .tobject] : Array AbiKind).toList
        ([rhs, lhs] : List Wasm.Value).reverse q.args.toList :=
    .cons hLeft (.cons hRight .nil)
  obtain ⟨env, hBind, _, hStep, hEntry⟩ :=
    mkEntry hRepr state.related state.clear state.tables state.budget cache abi hInt hNat hScalar
  have hEnv : env = q.parameters :=
    Except.ok.inj (hBind.symm.trans (show bindParams (entry q.steps).params q.args = .ok q.parameters from rfl))
  subst hEnv
  exact ⟨hStep, hEntry⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
