import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.PairSupportedRows
import FirBlueprint.Targets.ApplyCallerInput
import FirBlueprint.Targets.InputEntry

/-! Entry-argument and environment relation lemmas for arbitrary balanced
`PairProgram.Invocation` schedules.

Connects `ConstructorArgumentsRelated`, `.tobject` `PhysicalValueRel` /
`ValueRel` / `TaggedReferenceRel`, `EnvLocalsRelated` at the real lowered
`entryRow q.steps` ABI, source `bindParams` / `evalArgs` facts before and after
binding the closure `c` at heap location `0`, and direct inversion of an actual
`LCNFEntryCondition` under any supported export selecting `entry q.steps`. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem fvarId_eq_of_name_eq {a b : FVarId} (h : a.name = b.name) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem lookup_parameters_u (q : Invocation) :
    lookup q.parameters u = some q.left := by
  simp [parameters, Fir.LeanIR.Impure.bind, lookup, u, p]

private theorem lookup_parameters_p (q : Invocation) :
    lookup q.parameters p = some q.right := by
  simp [parameters, Fir.LeanIR.Impure.bind, lookup]

private theorem lookup_callerEnv_u (q : Invocation) :
    lookup q.callerEnv u = some q.left := by
  simp [callerEnv, parameters, Fir.LeanIR.Impure.bind, lookup, u, p, c]

private theorem lookup_callerEnv_p (q : Invocation) :
    lookup q.callerEnv p = some q.right := by
  simp [callerEnv, parameters, Fir.LeanIR.Impure.bind, lookup, p, c]

private theorem lookup_callerEnv_c (q : Invocation) :
    lookup q.callerEnv c = some (.object (.heap 0)) := by
  simp [callerEnv, Fir.LeanIR.Impure.bind, lookup]

private theorem evalArg_of_lookup {env : Env} {v : FVarId} {val : Value}
    (h : lookup env v = some val) :
    evalArg env (.fvar v) = .ok val := by
  simp [evalArg, h]

private theorem entryRow_of_selected
    (q : Invocation)
    {ctx : Fir.Wasm.Context} {code : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {exportName : String}
    (spec : ConcreteSupportedExport q.source ctx code sym fn target hosts exportName)
    (selected : spec.sourceDeclaration = entry q.steps) :
    spec.sourceResultKind = .tobject ∧
    code = body q.steps ∧
    fn = entryRow q.steps ∧
    ctx.localKinds = [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)] := by
  obtain ⟨hRes, hRows⟩ := q.supported_rows spec.toConcreteSupportedFunction
  rcases hRows with ⟨hProj, _, _, _⟩ | ⟨_, hCode, hFn, hLocals⟩
  · have hName : (entry q.steps).name = (project q.first).name :=
      congrArg (·.name) (selected.symm.trans hProj)
    change (`main : Name) = `project at hName
    exact absurd hName (by decide)
  · exact ⟨hRes, hCode, hFn, hLocals⟩

/-- Pointwise equivalence between the two-argument `.tobject`
`ConstructorArgumentsRelated` row on `[ax, bx]` and the pair of `.tobject`
`PhysicalValueRel` witnesses for `q.left` and `q.right`. -/
theorem scheduled_constructorArgumentsRelated_iff
    (q : Invocation) (w : RefinementWitness) (ax bx : Wasm.Value) :
    ConstructorArgumentsRelated w [.tobject, .tobject] [ax, bx] q.args.toList ↔
      PhysicalValueRel w .tobject ax q.left ∧ PhysicalValueRel w .tobject bx q.right := by
  constructor
  · intro hRel
    cases hRel with
    | cons hLeft hRest =>
      cases hRest with
      | cons hRight _ => exact ⟨hLeft, hRight⟩
  · rintro ⟨hLeft, hRight⟩
    exact .cons hLeft (.cons hRight .nil)

/-- Exact equivalence between `EnvLocalsRelated` on the real lowered entry ABI
`functionBindings (entryRow q.steps)` at `q.parameters` and the pair of
`.tobject` `PhysicalValueRel` witnesses for the reversed stack `[bx, ax]`. -/
theorem scheduled_entry_envLocalsRelated_iff
    (q : Invocation) (w : RefinementWitness) (tf : Wasm.Function) (ax bx : Wasm.Value) :
    EnvLocalsRelated w (functionBindings (entryRow q.steps)) q.parameters
        (tf.toLocals [bx, ax].reverse) ↔
      PhysicalValueRel w .tobject ax q.left ∧ PhysicalValueRel w .tobject bx q.right := by
  constructor
  · intro hRel
    obtain ⟨idxU, kindU, physU, hFindU, hKindU, hGetU, hPhysU⟩ :=
      hRel (lookup_parameters_u q)
    have hIdxU : idxU = 0 := Option.some.inj (hFindU.symm.trans rfl)
    subst idxU
    have hKindEqU : kindU = .tobject := Option.some.inj (hKindU.symm.trans rfl)
    subst kindU
    have hGetExpU : (tf.toLocals [bx, ax].reverse).get 0 = some ax := by
      simp [Wasm.Locals.get, Wasm.Function.toLocals]
    have hPhysEqU : physU = ax := Option.some.inj (hGetU.symm.trans hGetExpU)
    subst physU
    obtain ⟨idxP, kindP, physP, hFindP, hKindP, hGetP, hPhysP⟩ :=
      hRel (lookup_parameters_p q)
    have hIdxP : idxP = 1 := Option.some.inj (hFindP.symm.trans rfl)
    subst idxP
    have hKindEqP : kindP = .tobject := Option.some.inj (hKindP.symm.trans rfl)
    subst kindP
    have hGetExpP : (tf.toLocals [bx, ax].reverse).get 1 = some bx := by
      simp [Wasm.Locals.get, Wasm.Function.toLocals]
    have hPhysEqP : physP = bx := Option.some.inj (hGetP.symm.trans hGetExpP)
    subst physP
    exact ⟨hPhysU, hPhysP⟩
  · rintro ⟨hLeft, hRight⟩ fvar value hLookup
    by_cases hp : (p.name == fvar.name) = true
    · have hfvar : fvar = p := (fvarId_eq_of_name_eq (beq_iff_eq.mp hp)).symm
      subst fvar
      have hVal : value = q.right :=
        Option.some.inj (hLookup.symm.trans (lookup_parameters_p q))
      subst value
      exact ⟨1, .tobject, bx, rfl, rfl,
        by simp [Wasm.Locals.get, Wasm.Function.toLocals], hRight⟩
    · have hpFalse : (p.name == fvar.name) = false :=
        Bool.eq_false_iff.mpr hp
      have hLookupInner : lookup (bind [] u q.left) fvar = some value := by
        simpa [parameters, Fir.LeanIR.Impure.bind, lookup, hpFalse] using hLookup
      by_cases hu : (u.name == fvar.name) = true
      · have hfvar : fvar = u := (fvarId_eq_of_name_eq (beq_iff_eq.mp hu)).symm
        subst fvar
        have hVal : value = q.left :=
          Option.some.inj (hLookup.symm.trans (lookup_parameters_u q))
        subst value
        exact ⟨0, .tobject, ax, rfl, rfl,
          by simp [Wasm.Locals.get, Wasm.Function.toLocals], hLeft⟩
      · have huFalse : (u.name == fvar.name) = false :=
          Bool.eq_false_iff.mpr hu
        simp [Fir.LeanIR.Impure.bind, lookup, huFalse] at hLookupInner

/-- Exact equivalence between `ConstructorArgumentsRelated` on `[ax, bx]` and
`EnvLocalsRelated` at `functionBindings (entryRow q.steps)` and `q.parameters`. -/
theorem scheduled_constructorArgumentsRelated_iff_envLocalsRelated
    (q : Invocation) (w : RefinementWitness) (tf : Wasm.Function) (ax bx : Wasm.Value) :
    ConstructorArgumentsRelated w [.tobject, .tobject] [ax, bx] q.args.toList ↔
      EnvLocalsRelated w (functionBindings (entryRow q.steps)) q.parameters
        (tf.toLocals [bx, ax].reverse) :=
  (q.scheduled_constructorArgumentsRelated_iff w ax bx).trans
    (q.scheduled_entry_envLocalsRelated_iff w tf ax bx).symm

/-- Entry parameter binding, lookup, and `evalArgs` facts for `q.parameters`
at parameters `u` (captured `q.left`) and `p` (supplied `q.right`). -/
theorem scheduled_parameters_bindParams_evalArgs (q : Invocation) :
    bindParams (entry q.steps).params q.args = .ok q.parameters ∧
    lookup q.parameters u = some q.left ∧
    lookup q.parameters p = some q.right ∧
    evalArgs q.parameters #[.fvar u] = .ok #[q.left] ∧
    evalArgs q.parameters #[.fvar p] = .ok #[q.right] ∧
    evalArgs q.parameters #[.fvar u, .fvar p] = .ok q.args := by
  have hU := lookup_parameters_u q
  have hP := lookup_parameters_p q
  have hEvalU := evalArg_of_lookup hU
  have hEvalP := evalArg_of_lookup hP
  refine ⟨rfl, hU, hP, ?_, ?_, ?_⟩
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hEvalU]
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hEvalP]
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hEvalU, hEvalP, args, Bind.bind, Except.bind, pure, Except.pure]

/-- Callee parameter binding and post-capture `callerEnv`
(`bind q.parameters c (.object (.heap 0))`) lookup and `evalArgs` facts for
captured `u` (`q.left`), supplied `p` (`q.right`), and closure `c` (`heap 0`). -/
theorem scheduled_callerEnv_evalArgs (q : Invocation) :
    bindParams (project q.first).params q.args = .ok q.calleeEnv ∧
    lookup q.callerEnv u = some q.left ∧
    lookup q.callerEnv p = some q.right ∧
    lookup q.callerEnv c = some (.object (.heap 0)) ∧
    evalArgs q.callerEnv #[.fvar u] = .ok #[q.left] ∧
    evalArgs q.callerEnv #[.fvar p] = .ok #[q.right] ∧
    evalArgs q.callerEnv #[.fvar u, .fvar p] = .ok q.args := by
  have hU := lookup_callerEnv_u q
  have hP := lookup_callerEnv_p q
  have hC := lookup_callerEnv_c q
  have hEvalU := evalArg_of_lookup hU
  have hEvalP := evalArg_of_lookup hP
  refine ⟨rfl, hU, hP, hC, ?_, ?_, ?_⟩
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hEvalU]
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hEvalP]
  · unfold evalArgs
    rw [Array.mapM_eq_mapM_toList]
    simp [hEvalU, hEvalP, args, Bind.bind, Except.bind, pure, Except.pure]

/-- Invert an actual `LCNFEntryCondition` for any supported export selecting
`entry q.steps` at `q.parameters` and physical stack `[bx, ax]` to recover both
`.tobject` `PhysicalValueRel` witnesses for `q.left` and `q.right` under `spec`. -/
theorem scheduled_entry_physicalValueRel
    (q : Invocation)
    {ctx : Fir.Wasm.Context} {code : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
    {exportName : String} {impl : ExternalImpl} {reserve : Nat}
    {rt : RuntimeState} {st : Wasm.Store Host} {w : RefinementWitness}
    {ax bx : Wasm.Value}
    (spec : ConcreteSupportedExport q.source ctx code sym fn target hosts exportName)
    (selected : spec.sourceDeclaration = entry q.steps)
    (entryCond : LCNFEntryCondition spec impl [] reserve rt q.parameters st w [bx, ax]) :
    PhysicalValueRel w .tobject ax q.left ∧
    PhysicalValueRel w .tobject bx q.right := by
  obtain ⟨_, _, hFn, _⟩ := q.entryRow_of_selected spec selected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hLocals⟩ := lcnfEntry_necessity entryCond
  have hBindings : functionBindings fn = functionBindings (entryRow q.steps) :=
    congrArg functionBindings hFn
  rw [hBindings] at hLocals
  exact (q.scheduled_entry_envLocalsRelated_iff w spec.targetFunction ax bx).mp hLocals

/-- Exact characterization of `LCNFEntryCondition` at `entry q.steps`,
`q.parameters`, and physical stack `[bx, ax]` when the supported export's target
function sits at the canonical adapted row index. -/
theorem scheduled_entry_iff
    (q : Invocation)
    {ctx : Fir.Wasm.Context} {code : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
    {exportName : String} {impl : ExternalImpl} {reserve : Nat}
    {rt : RuntimeState} {st : Wasm.Store Host} {w : RefinementWitness}
    {ax bx : Wasm.Value}
    (spec : ConcreteSupportedExport q.source ctx code sym fn target hosts exportName)
    (selected : spec.sourceDeclaration = entry q.steps)
    (indexEq : spec.targetFunctionIndex = sym.imports.size + spec.sourceFunctionIndex) :
    LCNFEntryCondition spec impl [] reserve rt q.parameters st w [bx, ax] ↔
      PhysicalValueRel w .tobject ax q.left ∧
      PhysicalValueRel w .tobject bx q.right ∧
      ConcreteRuntimeRel st.host.runtime w rt ∧
      st.host.failure? = none ∧
      ClosureTablesAgree st w ∧
      st.host.runtime.heap.AddressSpaceBudget reserve ∧
      LazyCacheGlobalsRel w sym rt st ∧
      ClosureAllocationsAbiAligned q.source w ∧
      st.host.externals.IntegerResultRefines impl ∧
      ConcreteExternalImpl.NaturalResultRefines st.host.externals impl ∧
      ConcreteExternalImpl.ScalarResultRefines st.host.externals impl := by
  constructor
  · intro entryCond
    obtain ⟨hL, hR⟩ := q.scheduled_entry_physicalValueRel spec selected entryCond
    obtain ⟨_, rel, clear, tables, space, cache, abi, intRef, natRef, scalarRef, _⟩ :=
      lcnfEntry_necessity entryCond
    exact ⟨hL, hR, rel, clear, tables, space, cache, abi, intRef, natRef, scalarRef⟩
  · rintro ⟨hL, hR, rel, clear, tables, space, cache, abi, intRef, natRef, scalarRef⟩
    obtain ⟨lower⟩ := spec.toConcreteSupportedFunction.loweredInternalDeclaration
    obtain ⟨row⟩ :=
      ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipelineAtLoweredSingleResult
        (caller := lower.context) rfl rfl spec.programNamesUnique spec.lowered spec.adapted
        spec.sourceDeclarationFound lower
        (lower.singleResult_of_effectiveResult spec.sourceResultSelected)
    have sameFn : spec.targetFunction = row.targetFunction :=
      Except.ok.inj
        ((supportedFunction_functionAdapted spec.toConcreteSupportedFunction indexEq).symm.trans
          row.functionAdapted)
    have known : declarationParameterKinds? q.source spec.sourceDeclaration =
        some #[.tobject, .tobject] := by
      rw [selected]
      exact entry_declarationParameterKinds? q.first q.steps
    have bound : bindParams spec.sourceDeclaration.params q.args = .ok q.parameters := by
      rw [selected]
      rfl
    have repr : ConstructorArgumentsRelated w (#[.tobject, .tobject] : Array AbiKind).toList
        ([bx, ax] : List Wasm.Value).reverse q.args.toList :=
      (q.scheduled_constructorArgumentsRelated_iff w ax bx).mpr ⟨hL, hR⟩
    obtain ⟨⟨cacheFrame, _⟩, len⟩ :=
      NamedEntry.entryFrame row known bound repr rel clear tables space cache abi
        intRef natRef scalarRef
    have ctxAbi : ClosureAllocationsAbiAligned ctx.program w := by
      rw [spec.contextProgram]
      exact abi
    unfold LCNFEntryCondition
    rw [sameFn]
    exact ⟨len, ⟨cacheFrame, ctxAbi⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
