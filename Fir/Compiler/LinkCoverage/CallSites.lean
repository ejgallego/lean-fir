import Fir.Compiler.LinkCoverage.FieldOffsets
import Fir.Compiler.LinkCoverage.PlanFacts

/-! Reserved locals at call sites, and validation of the tag function. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ### Part 5C (Gap 3 FIXED): General Call-Site Reservation & Positive Regression -/

/-- A `ResidentCallSite.Rewrite` array is well-scoped when every temporary local it
requests uses the reserved `_fir_` or `inline` prefix and all rewrites agree on the
`AbiKind` of any shared temporary local name. -/
def CallSiteRewritesWellScoped (rewrites : Array ResidentCallSite.Rewrite) : Prop :=
  (∀ rw ∈ rewrites, ∀ req ∈ rw.locals,
    req.1.name.toString.startsWith "_fir_" = true ∨
    req.1.name.toString.startsWith "inline" = true) ∧
  (∀ rw1 ∈ rewrites, ∀ req1 ∈ rw1.locals,
    ∀ rw2 ∈ rewrites, ∀ req2 ∈ rw2.locals,
      req1.1 = req2.1 → req1.2 = req2.2)

/-- **General Call-Site Reservation Coverage (`BinaryNames.prepare` eliminates `Error.reservedLocal`):**
For EVERY module `m`, EVERY function `f ∈ (BinaryNames.prepare m).functions`, and EVERY
well-scoped `rewrites` array, `ResidentCallSite.reserveLocals rewrites f` succeeds
without colliding with any source parameter or local `FVarId`. -/
theorem reserveLocals_ok_of_prepared
    {m : Fir.Wasm.Module} {f : Function}
    (hf : f ∈ (BinaryNames.prepare m).functions)
    {rewrites : Array ResidentCallSite.Rewrite}
    (hWell : CallSiteRewritesWellScoped rewrites) :
    ∃ locals', ResidentCallSite.reserveLocals rewrites f = .ok { f with locals := locals' } := by
  have ⟨hParamsSep, hLocalsSep⟩ := BinaryNames.prepare_locals_separate m f hf
  apply rcsReserveLocals_ok_of_disjoint rewrites f _ hWell.2
  intro rw hrw req hreq
  have hReqPrefix := hWell.1 rw hrw req hreq
  have hNotParam : f.params.any (·.1 == req.1) = false := by
    cases hA : f.params.any (·.1 == req.1) with
    | false => rfl
    | true =>
        obtain ⟨p, hp, hEq⟩ := Array.any_eq_true'.mp hA
        have hEq' : p.1 = req.1 := beq_iff_eq.mp hEq
        have ⟨hNoFir, hNoInl⟩ := hParamsSep p hp
        rw [hEq'] at hNoFir hNoInl
        rcases hReqPrefix with h1 | h2
        · rw [h1] at hNoFir; cases hNoFir
        · rw [h2] at hNoInl; cases hNoInl
  have hNotLocal : f.locals.any (·.1 == req.1) = false := by
    cases hA : f.locals.any (·.1 == req.1) with
    | false => rfl
    | true =>
        obtain ⟨l, hl, hEq⟩ := Array.any_eq_true'.mp hA
        have hEq' : l.1 = req.1 := beq_iff_eq.mp hEq
        have ⟨hNoFir, hNoInl⟩ := hLocalsSep l hl
        rw [hEq'] at hNoFir hNoInl
        rcases hReqPrefix with h1 | h2
        · rw [h1] at hNoFir; cases hNoFir
        · rw [h2] at hNoInl; cases hNoInl
  simp [hNotParam, hNotLocal]

def allResidentSteps : List ResidentLinker.Step := [
  .getTag, .isShared, .getObjTagNatAvailable, .readProjections,
  .closureProjections, .closureMatches, .allocator, .constructors,
  .immediateNaturals, .partialApplications, .setters, .increments,
  .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable,
  .numericStrict, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
  .fixedWidthAvailable, .stringOperations, .stringOperationsAvailable,
  .hashAvailable, .nameAvailable, .stringLiterals, .fallbacks,
  .fallbacksAvailable, .floatStrict, .floatAvailable, .arraysStrict,
  .arraysAvailable, .arraysTrustedStrict, .arraysTrustedAvailable,
  .byteArraysAvailable, .byteArraysTrustedAvailable, .natModStrict,
  .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
  .directSelfTailCallsRequired, .directSelfTailCallsAvailable]

private theorem mem_allResidentSteps (s : ResidentLinker.Step) : s ∈ allResidentSteps := by
  cases s <;> simp [allResidentSteps]

theorem callSiteRewritesForStep_all_locals_prefixed :
    ∀ s ∈ allResidentSteps, ∀ rw ∈ rlCallSiteRewritesForStep s, ∀ req ∈ rw.locals,
      req.1.name.toString.startsWith "_fir_" = true ∨
      req.1.name.toString.startsWith "inline" = true := by
  have hB : allResidentSteps.all (fun s =>
      (rlCallSiteRewritesForStep s).all fun rw =>
        rw.locals.all fun req =>
          match req.1.name with
          | .str .anonymous str =>
              str.startsWith "_fir_" || str.startsWith "inline"
          | _ => false) = true := by
    decide +kernel
  have hStr : ∀ s ∈ allResidentSteps, ∀ rw ∈ rlCallSiteRewritesForStep s, ∀ req ∈ rw.locals,
      ∃ str, req.1.name = Name.mkSimple str ∧
        (str.startsWith "_fir_" = true ∨ str.startsWith "inline" = true) ∧
        str.utf8ByteSize > 0 ∧ Lean.isIdFirst str.front = true ∧
        ((str.toRawSubstring.drop 1).toSlice?.get!.copy.toList).all Lean.isIdRest = true := by
    have hB2 : allResidentSteps.all (fun s =>
        (rlCallSiteRewritesForStep s).all fun rw =>
          rw.locals.all fun req =>
            match req.1.name with
            | .str .anonymous str =>
                (str.startsWith "_fir_" || str.startsWith "inline") &&
                decide (str.utf8ByteSize > 0) &&
                Lean.isIdFirst str.front &&
                ((str.toRawSubstring.drop 1).toSlice?.get!.copy.toList).all Lean.isIdRest
            | _ => false) = true := by
      decide +kernel
    intro s hs rw hrw req hreq
    have h1 := List.all_eq_true.mp hB2 s hs
    have h2 := Array.all_eq_true'.mp h1 rw hrw
    have h3 := Array.all_eq_true'.mp h2 req hreq
    cases hNm : req.1.name with
    | anonymous => rw [hNm] at h3; cases h3
    | num _ _ => rw [hNm] at h3; cases h3
    | str parent str =>
        cases parent with
        | str _ _ => rw [hNm] at h3; cases h3
        | num _ _ => rw [hNm] at h3; cases h3
        | anonymous =>
            rw [hNm] at h3
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3
            exact ⟨str, rfl, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
  intro s hs rw hrw req hreq
  obtain ⟨str, hNm, hPre, hNE, hFirst, hRest⟩ := hStr s hs rw hrw req hreq
  rw [hNm, simple_id_toString str hNE hFirst hRest]
  exact hPre

private theorem callSiteRewritesForStep_consistent :
    ∀ s1 ∈ allResidentSteps, ∀ rw1 ∈ rlCallSiteRewritesForStep s1, ∀ q1 ∈ rw1.locals,
    ∀ s2 ∈ allResidentSteps, ∀ rw2 ∈ rlCallSiteRewritesForStep s2, ∀ q2 ∈ rw2.locals,
      q1.1 = q2.1 → q1.2 = q2.2 := by
  have hB : allResidentSteps.all (fun s1 =>
      (rlCallSiteRewritesForStep s1).all fun rw1 =>
        rw1.locals.all fun q1 =>
          allResidentSteps.all fun s2 =>
            (rlCallSiteRewritesForStep s2).all fun rw2 =>
              rw2.locals.all fun q2 =>
                !(q1.1 == q2.1) || (q1.2 == q2.2)) = true := by
    decide +kernel
  intro s1 hs1 rw1 hrw1 q1 hq1 s2 hs2 rw2 hrw2 q2 hq2 hEq
  have h1 := List.all_eq_true.mp hB s1 hs1
  have h2 := Array.all_eq_true'.mp h1 rw1 hrw1
  have h3 := Array.all_eq_true'.mp h2 q1 hq1
  have h4 := List.all_eq_true.mp h3 s2 hs2
  have h5 := Array.all_eq_true'.mp h4 rw2 hrw2
  have h6 := Array.all_eq_true'.mp h5 q2 hq2
  rw [hEq] at h6
  have hRefl : (q2.1 == q2.1) = true := by cases q2.1; exact beq_self_eq_true _
  simp only [hRefl, Bool.not_true, Bool.false_or, beq_iff_eq] at h6
  exact h6

/-- **General Resident-Linker Call-Site Reservation Coverage:**
For EVERY module `m`, EVERY prepared function `f ∈ (BinaryNames.prepare m).functions`,
EVERY linker step array `steps`, and EVERY module `m'`, `ResidentCallSite.reserveLocals`
on `availableCallSiteRewrites steps m'` succeeds unconditionally. -/
theorem reserveLocals_available_ok_of_prepared
    {m m' : Fir.Wasm.Module} {steps : Array ResidentLinker.Step} {f : Function}
    (hf : f ∈ (BinaryNames.prepare m).functions) :
    ∃ locals', ResidentCallSite.reserveLocals (rlAvailableCallSiteRewrites steps m') f =
      .ok { f with locals := locals' } := by
  apply reserveLocals_ok_of_prepared hf
  have hMemStep : ∀ rw ∈ rlAvailableCallSiteRewrites steps m',
      ∃ s ∈ allResidentSteps, rw ∈ rlCallSiteRewritesForStep s := by
    intro rw hrw
    unfold rlAvailableCallSiteRewrites at hrw
    obtain ⟨hFlat, _⟩ := Array.mem_filter.mp hrw
    obtain ⟨s, _, hrwS⟩ := Array.mem_flatMap.mp hFlat
    exact ⟨s, mem_allResidentSteps s, hrwS⟩
  refine ⟨?_, ?_⟩
  · intro rw hrw req hreq
    obtain ⟨s, hs, hrwS⟩ := hMemStep rw hrw
    exact callSiteRewritesForStep_all_locals_prefixed s hs rw hrwS req hreq
  · intro rw1 hrw1 q1 hq1 rw2 hrw2 q2 hq2 hEq
    obtain ⟨s1, hs1, hrw1S⟩ := hMemStep rw1 hrw1
    obtain ⟨s2, hs2, hrw2S⟩ := hMemStep rw2 hrw2
    exact callSiteRewritesForStep_consistent s1 hs1 rw1 hrw1S q1 hq1 s2 hs2 rw2 hrw2S q2 hq2 hEq

/-- Regression program for Gap 3 (`bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md`):
`main (⟨`_fir_inline_getTag_object⟩ : tobject, borrow := true) : uint32 := .cases ...`.
With `BinaryNames.prepare` escaping `_fir_` and `inline` local `FVarId`s, this module
now passes `ResidentCallSite.reserveLocals`, links cleanly through `ResidentPanicReport.link`,
and compiles cleanly through `compileBinaryArtifact`. -/
def reservedLocalCounterexampleDecl : LCNF.Decl .impure :=
  let x : FVarId := ⟨`_fir_inline_getTag_object⟩
  let r0 : FVarId := ⟨`r0⟩
  let r1 : FVarId := ⟨`r1⟩
  let letR0 : LCNF.LetDecl .impure :=
    { fvarId := r0, binderName := `r0, type := LCNF.ImpureType.uint32, value := .lit (.uint32 0) }
  let letR1 : LCNF.LetDecl .impure :=
    { fvarId := r1, binderName := `r1, type := LCNF.ImpureType.uint32, value := .lit (.uint32 1) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint32
    params := #[{ fvarId := x, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true }]
    value := .code (.cases ⟨`Bool, LCNF.ImpureType.uint32, x, #[
      .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.let letR0 (.return r0)),
      .default (.let letR1 (.return r1))]⟩)
    inlineAttr? := none }

def reservedLocalCounterexampleProgram : ImpureProgram :=
  { decls := #[reservedLocalCounterexampleDecl] }

def reservedLocalCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram reservedLocalCounterexampleProgram

theorem refineFunctionLocals_getTag (fn : Function) :
    ResidentCallSite.refineFunctionLocals ResidentRuntime.callSiteRewrites fn = fn := by
  have hOnce : ∀ s, rcsStateFn (rcsRefineOnce ResidentRuntime.callSiteRewrites s) = rcsStateFn s := by
    intro s
    unfold rcsRefineOnce
    dsimp only
    have hCand : (ResidentRuntime.callSiteRewrites.filterMap fun rewrite =>
        rewrite.conditionalResultRefinement?.map fun refinement =>
          (refinement, rcsRefinedResultLocals rewrite.target
            ((rcsStateFn s).params.toList ++ (rcsStateFn s).locals.toList)
            (rcsStateFacts s) refinement (rcsStateFn s).body)) = #[] := by
      simp [ResidentRuntime.callSiteRewrites, rrGetTagCS]
    rw [hCand]
    cases hf : rcsStateFn s with
    | mk nm ps rs ls bd =>
        congr 1
        apply Array.ext'
        simp only [Array.toList_map]
        exact List.map_id _
  have hLoop : ∀ n s, rcsStateFn (ResidentCallSite.refineFunctionLocals.loop
      ResidentRuntime.callSiteRewrites n s) = rcsStateFn s := by
    intro n
    induction n with
    | zero => intro s; unfold ResidentCallSite.refineFunctionLocals.loop; rfl
    | succ k ih =>
        intro s
        rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
        dsimp only
        split
        · exact hOnce s
        · exact (ih _).trans (hOnce s)
  unfold ResidentCallSite.refineFunctionLocals
  exact hLoop _ _

theorem reservedLocalCounterexample_accepted :
    Accepted reservedLocalCounterexampleModule `main ∧
    WasmSupported reservedLocalCounterexampleProgram := by
  have hHyg : ImpureHygiene.declHygienic reservedLocalCounterexampleDecl = true := by
    simp [ImpureHygiene.declHygienic, reservedLocalCounterexampleDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.altsBinders, LCNF.Cases.alts, LCNF.Cases.resultType,
      LCNF.Cases.discr, LCNF.Alt.getCode,
      ImpureHygiene.bindersUnique, bindersUnique_go_cons, bindersUnique_go_nil,
      ImpureHygiene.codeScoped, ImpureHygiene.altsScoped, ImpureHygiene.letValueScoped,
      LCNF.ImpureType.uint32, LCNF.ImpureType.tobject]
  have hAcc : Accepted reservedLocalCounterexampleModule `main := by
    refine .of_tier1 ?_ (Unrefined.unrefined_of_program (by decide_cbv))
    unfold Spec.checkTier1Ownership Spec.checkWith
    have hMod : Spec.checkModule .bits32 reservedLocalCounterexampleModule = true := by
      have hChk : (Spec.Check.declaration .bits32 .leanC reservedLocalCounterexampleProgram
          reservedLocalCounterexampleDecl).isOk = true := by decide +kernel
      have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC reservedLocalCounterexampleProgram = true := by
        simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · rw [Array.all_eq_true']; intro d hd
          simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hHyg
        · rw [Array.all_eq_true']; intro d hd
          simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hChk
      simp only [Spec.checkModule, reservedLocalCounterexampleModule, Spec.Module.ofProgram, hTyped,
        Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
      rw [Array.all_eq_true']; intro d hd
      simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide +kernel
    rw [hMod]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCert : (Spec.RC.certify true .bits32 reservedLocalCounterexampleModule `main).isOk = true := by decide +kernel
    cases hC : Spec.RC.certify true .bits32 reservedLocalCounterexampleModule `main with
    | ok _ => rfl
    | error _ => simp [hC, Except.isOk, Except.toBool] at hCert
  have hWasmSup : WasmSupported reservedLocalCounterexampleProgram := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    simp only [supportedDecl, hHyg, Bool.true_and]
    have hAK : abiKind? LCNF.ImpureType.tobject = .ok (some AbiKind.tobject) := rfl
    have hKnown : abiTypeKnown LCNF.ImpureType.tobject = true := rfl
    have hNErased : erasedOnlyParameter reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
        { fvarId := ⟨`_fir_inline_getTag_object⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } = false := by
      simp [erasedOnlyParameter, fvarUsesOnlyAtErasedParameters, lwFvarUsesOnlyAux,
        reservedLocalCounterexampleDecl, LCNF.Cases.discr, sameFVar]
    have hDPK : declarationParamKind? reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
        { fvarId := ⟨`_fir_inline_getTag_object⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } =
        some AbiKind.tobject := by
      unfold declarationParamKind?
      simp [hAK, hNErased]
    have hP : addSupportedDeclarationParams? reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl =
        some [(⟨`_fir_inline_getTag_object⟩, .tobject)] := by
      unfold addSupportedDeclarationParams?
      rw [← Array.foldlM_toList]
      rw [show reservedLocalCounterexampleDecl.params.toList =
        [{ fvarId := ⟨`_fir_inline_getTag_object⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true }] from rfl]
      simp [hKnown, hDPK, insertLocal, Bind.bind, Option.bind, pure]
    have hDeclParamUniq : declarationParameterIdsUnique reservedLocalCounterexampleDecl = true := by decide +kernel
    have hTypeKnown : abiTypeKnown reservedLocalCounterexampleDecl.type = true := rfl
    have hEffRes : effectiveDeclarationResultKind? reservedLocalCounterexampleDecl = some .uint32 := by decide +kernel
    simp only [hP, hDeclParamUniq, hTypeKnown, hEffRes, Bool.true_and,
      show reservedLocalCounterexampleDecl.value =
        .code (.cases ⟨`Bool, LCNF.ImpureType.uint32, ⟨`_fir_inline_getTag_object⟩, #[
          .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩
            (.let { fvarId := ⟨`r0⟩, binderName := `r0, type := LCNF.ImpureType.uint32,
                    value := .lit (.uint32 0) } (.return ⟨`r0⟩)),
          .default
            (.let { fvarId := ⟨`r1⟩, binderName := `r1, type := LCNF.ImpureType.uint32,
                    value := .lit (.uint32 1) } (.return ⟨`r1⟩))]⟩) from rfl,
      supportedCode, supportedCodeWithJoins, LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType,
      supportedAltsWithJoins]
    decide +kernel
  exact ⟨hAcc, hWasmSup⟩

private theorem getTagFunction_no_self :
    ∀ i ∈ ResidentRuntime.getTagFunction.body, NoDirectSelfCall ResidentRuntime.getTagFunction.name i := by
  have hAll : ResidentRuntime.getTagFunction.body.all
      (instrNoDirectSelfCall ResidentRuntime.getTagFunction.name) = true := by
    decide +kernel
  exact fun i hi => noDirectSelfCall_of_bool _ i (List.all_eq_true.mp hAll i hi)

private theorem ci_step {ctx : CheckContext} {st st' : Option OperandStack}
    {i : Instruction} {rest : List Instruction} {res : Flow}
    (hi : checkInstruction ctx st i = .ok { fallthrough := st', branches := [] })
    (hr : checkInstructions ctx st' rest = .ok res) :
    checkInstructions ctx st (i :: rest) = .ok res := by
  rw [checkInstructions_cons, hi]; dsimp only [Bind.bind, Except.bind]
  rw [hr]; simp [pure, Except.pure]

private theorem ci_nil {ctx : CheckContext} {st : Option OperandStack} :
    checkInstructions ctx st [] = .ok { fallthrough := st, branches := [] } := rfl

private theorem ci_localGet {ctx : CheckContext} {xs : OperandStack} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some xs) (.localGet v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hv, pure, Except.pure]

private theorem ci_localSet {ctx : CheckContext} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some [k]) (.localSet v) =
      .ok { fallthrough := some [], branches := [] } := by
  have hPop : popKinds ctx.function.name [k] [k] = .ok [] := by cases k <;> rfl
  simp [checkInstruction, hv, hPop, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem ci_i32Const {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {v : UInt32}
    (hk : k.valueType = .i32) :
    checkInstruction ctx (some xs) (.i32Const k v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hk, pure, Except.pure]

private theorem ci_i64Const {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {v : UInt64}
    (hk : k.valueType = .i64) :
    checkInstruction ctx (some xs) (.i64Const k v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hk, pure, Except.pure]

private theorem ci_i32And {ctx : CheckContext} {a b : AbiKind}
    (ha : a.valueType = .i32) (hb : b.valueType = .i32) :
    checkInstruction ctx (some [a, b]) .i32And =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> cases b <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i32ShrU {ctx : CheckContext} {a b : AbiKind}
    (ha : a.valueType = .i32) (hb : b.valueType = .i32) :
    checkInstruction ctx (some [a, b]) .i32ShrU =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> cases b <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i32Eq {ctx : CheckContext} {a : AbiKind} (ha : a.valueType = .i32) :
    checkInstruction ctx (some [a, a]) .i32Eq =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i64Eq {ctx : CheckContext} {a b : AbiKind}
    (ha : a.valueType = .i64) (hb : b.valueType = .i64) :
    checkInstruction ctx (some [a, b]) .i64Eq =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> cases b <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i64ExtendI32U {ctx : CheckContext} {a k : AbiKind}
    (ha : a.valueType = .i32) (hk : k.valueType = .i64) :
    checkInstruction ctx (some [a]) (.i64ExtendI32U k) =
      .ok { fallthrough := some [k], branches := [] } := by
  cases a <;> cases k <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i32Load {ctx : CheckContext} {a k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (ha : a.valueType = .i32) (hk : k.valueType = .i32) :
    checkInstruction ctx (some [a]) (.i32Load k off) =
      .ok { fallthrough := some [k], branches := [] } := by
  simp only [checkInstruction, valCheckLoadPhysical, hMem, hk, beq_self_eq_true, ↓reduceIte,
    Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  cases a <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i64Load {ctx : CheckContext} {a k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (ha : a.valueType = .i32) (hk : k.valueType = .i64) :
    checkInstruction ctx (some [a]) (.i64Load k off) =
      .ok { fallthrough := some [k], branches := [] } := by
  simp only [checkInstruction, valCheckLoadPhysical, hMem, hk, beq_self_eq_true, ↓reduceIte,
    Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  cases a <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_ret1 {ctx : CheckContext} {k : AbiKind}
    (hr : ctx.function.results = #[k]) :
    checkInstruction ctx (some [k]) .ret =
      .ok { fallthrough := none, branches := [] } := by
  have hM : stackMatches [k] [k] = true := by cases k <;> rfl
  simp [checkInstruction, hr, hM, pure, Except.pure]

private theorem ci_unreachable {ctx : CheckContext} {st : Option OperandStack} :
    checkInstruction ctx st .unreachable =
      .ok { fallthrough := none, branches := [] } := by
  simp [checkInstruction, pure, Except.pure]

private theorem ci_call1 {ctx : CheckContext} {t : CallTarget} {a r : AbiKind}
    (hSig : ctx.callSignature? t = some { params := #[a], results := #[r] }) :
    checkInstruction ctx (some [a]) (.call t) =
      .ok { fallthrough := some [r], branches := [] } := by
  have hPop : popKinds ctx.function.name [a] [a] = .ok [] := by cases a <;> rfl
  simp [checkInstruction, hSig, hPop, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem ci_ifElse_u32 {ctx : CheckContext} {t e : List Instruction}
    {ft fe ftOut : Option OperandStack}
    (ht : checkInstructions ctx (some []) t = .ok { fallthrough := ft, branches := [] })
    (he : checkInstructions ctx (some []) e = .ok { fallthrough := fe, branches := [] })
    (hm : mergeFallthrough ctx.function.name ft fe = .ok ftOut)
    (hOk : ftOut = some [] ∨ ftOut = none) :
    checkInstruction ctx (some [.uint32]) (.ifElse t e) =
      .ok { fallthrough := ftOut, branches := [] } := by
  have hPop : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
  simp only [checkInstruction, hPop, ht, he, hm, Bind.bind, Except.bind, pure, Except.pure,
    Option.mapM, Functor.map, Except.map, List.append_nil]
  rcases hOk with rfl | rfl <;> rfl

theorem validateFunction_getTagFunction
    {m : Fir.Wasm.Module} (hMem : m.memory.isSome = true) :
    Fir.Wasm.validateFunction m ResidentRuntime.getTagFunction = .ok () := by
  let fn := ResidentRuntime.getTagFunction
  let ctx := validationContext m.checkIndex m fn
  have hLocNd : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup := by decide +kernel
  have hLabNd : (collectLabels fn.body).Nodup := by decide +kernel
  have hObj : ctx.localKind? ⟨`object⟩ = some .tobject :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`object⟩, .tobject)
      (by decide +kernel)
  have hRes : ctx.localKind? ⟨`result⟩ = some .uint64 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`result⟩, .uint64)
      (by decide +kernel)
  have hMemCtx : ctx.module.memory.isSome = true := hMem
  have hResArr : ctx.function.results = #[.uint64] := rfl
  have hUnr : checkInstructions ctx (some []) [.unreachable] =
      .ok { fallthrough := none, branches := [] } :=
    ci_step ci_unreachable ci_nil
  have hInnerLoad : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i64Load .uint64 (UInt32.ofNat Fir.Wasm.Concrete.headerBytes),
        .localSet ⟨`result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i64Load hMemCtx rfl rfl)
      (ci_step (ci_localSet hRes) ci_nil))
  have hPromInner : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
        .i32Const .uint32 Fir.Wasm.Concrete.promotedTagMarker, .i32Eq,
        .ifElse
          [.localGet ⟨`object⟩, .i64Load .uint64 (UInt32.ofNat Fir.Wasm.Concrete.headerBytes),
            .localSet ⟨`result⟩]
          [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hInnerLoad hUnr rfl (Or.inl rfl)) ci_nil))))
  have hProm : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerFlagsOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.persistentFlag, .i32And,
        .i32Const .uint32 Fir.Wasm.Concrete.persistentFlag, .i32Eq,
        .ifElse
          [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
            .i32Const .uint32 Fir.Wasm.Concrete.promotedTagMarker, .i32Eq,
            .ifElse
              [.localGet ⟨`object⟩, .i64Load .uint64 (UInt32.ofNat Fir.Wasm.Concrete.headerBytes),
                .localSet ⟨`result⟩]
              [.unreachable]]
          [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
        (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
          (ci_step (ci_ifElse_u32 hPromInner hUnr rfl (Or.inl rfl)) ci_nil))))))
  have hCtorTag : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
        .i64ExtendI32U .uint64, .localSet ⟨`result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hRes) ci_nil)))
  have hNatBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.natural.code, .i32Eq,
        .ifElse _ [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hProm hUnr rfl (Or.inl rfl)) ci_nil))))
  have hHeapKind : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.constructor.code, .i32Eq,
        .ifElse _ _] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hCtorTag hNatBranch rfl (Or.inl rfl))
          ci_nil))))
  have hLiveBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerFlagsOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.liveFlag, .i32And,
        .i32Const .uint32 Fir.Wasm.Concrete.liveFlag, .i32Eq,
        .ifElse _ [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
        (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
          (ci_step (ci_ifElse_u32 hHeapKind hUnr rfl (Or.inl rfl)) ci_nil))))))
  have hAlignBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩,
        .i32Const .uint32 (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .i32And,
        .i32Const .uint32 0, .i32Eq,
        .ifElse _ [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hLiveBranch hUnr rfl (Or.inl rfl)) ci_nil)))))
  have hHeapBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Const .tobject 0, .i32Eq,
        .ifElse [.unreachable] _] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
      (ci_step (ci_ifElse_u32 hUnr hAlignBranch rfl (Or.inl rfl)) ci_nil)))
  have hScalarBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Const .uint32 1, .i32ShrU,
        .i64ExtendI32U .uint64, .localSet ⟨`result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32ShrU rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hRes) ci_nil))))
  refine validateFunction_ok_of_nodup m fn hLocNd hLabNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  change checkInstructions ctx (some [])
    [.localGet ⟨`object⟩, .i32Const .uint32 1, .i32And,
      .ifElse _ _, .localGet ⟨`result⟩, .ret] = _
  exact ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
    (ci_step (ci_ifElse_u32 hScalarBranch hHeapBranch rfl (Or.inl rfl))
      (ci_step (ci_localGet hRes) (ci_step (ci_ret1 hResArr) ci_nil)))))

theorem validateFunction_inlinedGetTagMain
    {m : Fir.Wasm.Module} {xEsc : FVarId}
    (hMem : m.memory.isSome = true)
    (hGetTagSig : m.checkIndex.callSignature? (.declaration ResidentRuntime.getTagName) =
      some { params := #[.tobject], results := #[.uint64] })
    (hNeR0 : xEsc ≠ ⟨`r0⟩) (hNeR1 : xEsc ≠ ⟨`r1⟩)
    (hNeObj : xEsc ≠ ⟨`_fir_inline_getTag_object⟩)
    (hNeRes : xEsc ≠ ⟨`_fir_inline_getTag_result⟩) :
    let b0 := rrGetTagCS.body.map (rrRewriteRtInstr .getTag ResidentRuntime.getTagName)
    let fn : Function := {
      name := `main
      params := #[(xEsc, .tobject)]
      results := #[.uint32]
      locals := #[(⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32)] ++ rrGetTagCS.locals
      body := [.localGet xEsc] ++ b0 ++ [
        .i64Const .uint64 0,
        .i64Eq,
        .ifElse
          [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
          [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
    Fir.Wasm.validateFunction m fn = .ok () := by
  intro b0 fn
  let ctx := validationContext m.checkIndex m fn
  have hLocNd : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup := by
    have hRestNd : ([⟨`r0⟩, ⟨`r1⟩, ⟨`_fir_inline_getTag_object⟩, ⟨`_fir_inline_getTag_result⟩] : List FVarId).Nodup := by
      decide
    have hNotMem : xEsc ∉ ([⟨`r0⟩, ⟨`r1⟩, ⟨`_fir_inline_getTag_object⟩, ⟨`_fir_inline_getTag_result⟩] : List FVarId) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hNeR0, hNeR1, hNeObj, hNeRes⟩
    have hEqL : ((fn.params ++ fn.locals).map (·.fst)).toList =
        xEsc :: [⟨`r0⟩, ⟨`r1⟩, ⟨`_fir_inline_getTag_object⟩, ⟨`_fir_inline_getTag_result⟩] := by
      simp [fn, rrGetTagCS]; exact ⟨rfl, rfl⟩
    rw [hEqL]
    exact List.nodup_cons.mpr ⟨hNotMem, hRestNd⟩
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup := by
    have hRestNd : ([`r0, `r1, `_fir_inline_getTag_object, `_fir_inline_getTag_result] : List Name).Nodup := by
      decide
    have hNotMem : xEsc.name ∉ ([`r0, `r1, `_fir_inline_getTag_object, `_fir_inline_getTag_result] : List Name) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => hNeR0 (by cases xEsc; simp at h; subst h; rfl),
              fun h => hNeR1 (by cases xEsc; simp at h; subst h; rfl),
              fun h => hNeObj (by cases xEsc; simp at h; subst h; rfl),
              fun h => hNeRes (by cases xEsc; simp at h; subst h; rfl)⟩
    have hEqL : ((fn.params ++ fn.locals).toList.map (·.fst.name)) =
        xEsc.name :: [`r0, `r1, `_fir_inline_getTag_object, `_fir_inline_getTag_result] := by
      simp [fn, rrGetTagCS]; exact ⟨rfl, rfl⟩
    rw [hEqL]
    exact List.nodup_cons.mpr ⟨hNotMem, hRestNd⟩
  have hLabNd : (collectLabels fn.body).Nodup := by
    simp [fn, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, Instruction.mapCalls, collectLabels,
      collectLabelsInstruction]
  have hXEscLoc : ctx.localKind? xEsc = some .tobject :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (xEsc, .tobject)
      (by simp [fn])
  have hR0Loc : ctx.localKind? ⟨`r0⟩ = some .uint32 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`r0⟩, .uint32)
      (by simp [fn])
  have hR1Loc : ctx.localKind? ⟨`r1⟩ = some .uint32 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`r1⟩, .uint32)
      (by simp [fn])
  have hObjLoc : ctx.localKind? ⟨`_fir_inline_getTag_object⟩ = some .tobject :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd
      (⟨`_fir_inline_getTag_object⟩, .tobject)
      (by change _ ∈ ([(xEsc, .tobject), (⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32),
            (⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] :
            List (FVarId × AbiKind)); simp)
  have hResLoc : ctx.localKind? ⟨`_fir_inline_getTag_result⟩ = some .uint64 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd
      (⟨`_fir_inline_getTag_result⟩, .uint64)
      (by change _ ∈ ([(xEsc, .tobject), (⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32),
            (⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] :
            List (FVarId × AbiKind)); simp)
  have hSigCtx : ctx.callSignature? (.declaration ResidentRuntime.getTagName) =
      some { params := #[.tobject], results := #[.uint64] } := hGetTagSig
  have hMemCtx : ctx.module.memory.isSome = true := hMem
  have hResArr : ctx.function.results = #[.uint32] := rfl
  have hCtorFast : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩,
        .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
        .i64ExtendI32U .uint64,
        .localSet ⟨`_fir_inline_getTag_result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hResLoc) ci_nil)))
  have hCallFallback : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩,
        .call (.declaration ResidentRuntime.getTagName),
        .localSet ⟨`_fir_inline_getTag_result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_call1 hSigCtx)
      (ci_step (ci_localSet hResLoc) ci_nil))
  have hHeapGetTag : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩,
        .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.constructor.code, .i32Eq,
        .ifElse _ _] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hCtorFast hCallFallback rfl (Or.inl rfl)) ci_nil))))
  have hScalarGetTag : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩, .i32Const .uint32 1, .i32ShrU,
        .i64ExtendI32U .uint64, .localSet ⟨`_fir_inline_getTag_result⟩] =
      .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Const rfl) (ci_step (ci_i32ShrU rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hResLoc) ci_nil))))
  have hBranch0 : checkInstructions ctx (some [])
      [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret] =
      .ok { fallthrough := none, branches := [] } :=
    ci_step (ci_i32Const rfl) (ci_step (ci_localSet hR0Loc)
      (ci_step (ci_localGet hR0Loc) (ci_step (ci_ret1 hResArr) ci_nil)))
  have hBranch1 : checkInstructions ctx (some [])
      [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret] =
      .ok { fallthrough := none, branches := [] } :=
    ci_step (ci_i32Const rfl) (ci_step (ci_localSet hR1Loc)
      (ci_step (ci_localGet hR1Loc) (ci_step (ci_ret1 hResArr) ci_nil)))
  have hBodyEq : fn.body = [
      .localGet xEsc,
      .localSet ⟨`_fir_inline_getTag_object⟩,
      .localGet ⟨`_fir_inline_getTag_object⟩,
      .i32Const .uint32 1,
      .i32And,
      .ifElse
        [.localGet ⟨`_fir_inline_getTag_object⟩, .i32Const .uint32 1, .i32ShrU,
          .i64ExtendI32U .uint64, .localSet ⟨`_fir_inline_getTag_result⟩]
        [.localGet ⟨`_fir_inline_getTag_object⟩,
          .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
          .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.constructor.code, .i32Eq,
          .ifElse
            [.localGet ⟨`_fir_inline_getTag_object⟩,
              .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
              .i64ExtendI32U .uint64,
              .localSet ⟨`_fir_inline_getTag_result⟩]
            [.localGet ⟨`_fir_inline_getTag_object⟩,
              .call (.declaration ResidentRuntime.getTagName),
              .localSet ⟨`_fir_inline_getTag_result⟩]],
      .localGet ⟨`_fir_inline_getTag_result⟩,
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] := by
    simp only [fn, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, Instruction.mapCalls,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl
  refine validateFunction_ok_of_nodup m fn hLocNd hLabNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  change checkInstructions ctx (some []) fn.body = _
  rw [hBodyEq]
  exact ci_step (ci_localGet hXEscLoc) (ci_step (ci_localSet hObjLoc)
    (ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
      (ci_step (ci_ifElse_u32 hScalarGetTag hHeapGetTag rfl (Or.inl rfl))
        (ci_step (ci_localGet hResLoc) (ci_step (ci_i64Const rfl) (ci_step (ci_i64Eq rfl rfl)
          (ci_step (ci_ifElse_u32 hBranch0 hBranch1 rfl (Or.inr rfl)) ci_nil)))))))))

theorem rlApplyStepsPlanned_getTag_tail_eq_of_at3
    (m0 m1 m2 : Fir.Wasm.Module) (userFns1 extraHelpers : Array Function)
    (hPlan1 : rlApplyPersistentPlan
      #[.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters] m0 = .ok m1)
    (hTail4 : rlApplyStepsPlanned 4
      [.cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] #[] m1 = .ok m2)
    (hFns2 : m2.functions = userFns1 ++ extraHelpers)
    (hUser3 : userFns1[3]? = some ResidentRuntime.getTagFunction) :
    rlApplyStepsPlanned 3
      [.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] #[] m0 = .ok m2 := by
  have hEqCount : ∀ (mA : Fir.Wasm.Module),
      mA.functions[3]? = some ResidentRuntime.getTagFunction →
      rlHelperTailCalls 3 mA = rlHelperTailCalls 4 mA := by
    intro mA hAt3
    unfold rlHelperTailCalls
    congr 1
    apply Array.ext'
    rw [Array.toList_mapIdx, Array.toList_mapIdx]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_mapIdx, Array.getElem_toList]
    by_cases hLt3 : i < 3
    · have hLt4 : i < 4 := by omega
      simp [hLt3, hLt4]
    · by_cases hEq3 : i = 3
      · subst hEq3
        have hVal3 : mA.functions[3]'(by simpa using hi1) = ResidentRuntime.getTagFunction := by
          have := Array.getElem?_eq_getElem (by simpa using hi1 : 3 < mA.functions.size)
          exact Option.some.inj (this.symm.trans hAt3)
        simp only [show ¬ (3 < 3) from by omega, show (3 < 4) from by omega, ↓reduceIte, hVal3]
        exact tailCall_rewriteFunction_eq_of_no_self ResidentRuntime.getTagFunction getTagFunction_no_self
      · have hNot4 : ¬ (i < 4) := by omega
        simp [hLt3, hNot4]
  simp only [rlApplyStepsPlanned, rlIsTailCallStep, rlRequiresMaterializedBodies,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hTail4 ⊢
  have hP1Arr : (((((((((((((#[] : Array ResidentLinker.Step).push .getTag).push
      .getObjTagNatAvailable).push .readProjections).push .allocator).push
      .closureProjections).push .closureMatches).push .constructors).push
      .immediateNaturals).push .partialApplications).push .setters).push
      .increments).push .releases).push .tagSetters =
      #[.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters] := rfl
  rw [hP1Arr, hPlan1]
  dsimp only
  have hEmp : rlApplyPersistentPlan #[] m1 = .ok m1 := rfl
  rw [hEmp] at hTail4; dsimp only at hTail4
  cases hC : rlApplyStep false .cacheSets m1 with
  | error e => rw [hC] at hTail4; cases hTail4
  | ok mC =>
      rw [hC] at hTail4; dsimp only at hTail4 ⊢
      cases hP2 : rlApplyPersistentPlan _ mC with
      | error e => rw [hP2] at hTail4; cases hTail4
      | ok mPre =>
          rw [hP2] at hTail4; dsimp only at hTail4 ⊢
          have hTC4 : rlHelperTailCalls 4 mPre = m2 := by
            change rlApplyPersistentPlan #[] (rlHelperTailCalls 4 mPre) = .ok m2 at hTail4
            exact Except.ok.inj hTail4
          have hUser3Lt : 3 < userFns1.size := by
            cases hLt : decide (3 < userFns1.size) with
            | true => exact of_decide_eq_true hLt
            | false =>
                rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hLt))] at hUser3
                cases hUser3
          have hSzPre : 3 < mPre.functions.size := by
            have hSz := congrArg (fun mod => mod.functions.size) hTC4
            simp [rlHelperTailCalls, hFns2] at hSz; omega
          have hAt3 : mPre.functions[3]? = some ResidentRuntime.getTagFunction := by
            have h3 := congrArg (fun mod => mod.functions[3]?) hTC4
            rw [hFns2] at h3
            have hLhs : (rlHelperTailCalls 4 mPre).functions[3]? = mPre.functions[3]? := by
              simp [rlHelperTailCalls, Array.getElem?_eq_getElem hSzPre]
            have hRhs : (userFns1 ++ extraHelpers)[3]? = some ResidentRuntime.getTagFunction := by
              have hLt : 3 < (userFns1 ++ extraHelpers).size := by simp; omega
              rw [Array.getElem?_eq_getElem hLt, Array.getElem_append_left hUser3Lt]
              rw [← Array.getElem?_eq_getElem hUser3Lt]; exact hUser3
            exact hLhs.symm.trans (h3.trans hRhs)
          change rlApplyPersistentPlan #[] (rlHelperTailCalls 3 mPre) = .ok m2
          rw [hEqCount mPre hAt3, hTC4]; rfl

end Fir.Compiler.LinkCoverage
