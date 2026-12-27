import Fir.Compiler.Coverage
import Fir.Wasm.RuntimeOpLaws
import Fir.Wasm.ValidateLaws
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-!
# General lowering and symbolic validation coverage for Final Impure LCNF

This module generalizes the straight-line scalar-literal coverage in
`Fir.Compiler.Coverage` to a full structural induction over `LCNF.Code .impure`
covering all 14 `LetValue` constructors, all 12 `Code` constructors, lazy
caching, partial application, closure dispatch, reset/reuse, join points, and
constructor cases.

## Resolved `WasmSupported` vs `Fir.Wasm.lower` gaps

Auditing `Accepted ∧ SupportedEntries` against `Fir.Wasm.lower` and
`Fir.Wasm.validateModule` originally uncovered three discrepancies, all of
which are now closed at admission in `Fir/Wasm/WellFormed.lean` and retained
below as formal regression checks proving `WasmSupported` rejects them:

1. **Erased cached constant (`NoErasedCachedCalls`)**: `supportedNamedCall`
   now rejects nullary `.fap f #[]` calls whose target has
   `effectiveDeclarationResultKind? = some .erased` (matching
   `RuntimeOp.abiWellFormed` for `.cacheSet`).
   See `erasedCachedCall_rejected_by_wasmSupported`.
2. **Local-variable erased argument at guarded reset join
   (`DirectErasedJumpsProgram`)**: `supportedJumpArgs` now requires the
   syntactic `.erased` argument form at guarded `.object` reset-join parameters
   (matching `compileJump`).
   See `fvarErasedGuardedJump_rejected_by_wasmSupported`.
3. **Reserved apply-function name collision (`NoApplyNameCollision`)**:
   `supportedDecl` now requires `applyArity? decl.name == none` so no user
   declaration can collide with a generated `fir_apply.<n>` function.
   See `applyNameCollision_rejected_by_wasmSupported`.

Because all three invariants now follow directly from `WasmSupported`
(`noErasedCachedCalls_of_wasmSupported`, `directErasedJumpsProgram_of_wasmSupported`,
`noApplyNameCollision_of_wasmSupported`), we prove **unconditionally** by
general structural induction over `LCNF.Code .impure` that for every
`WasmSupported` (resp. `Accepted ∧ SupportedEntries`) program:
- `Fir.Wasm.lower program` succeeds (`lower_ok_of_supported`),
- `Fir.Wasm.validateModule` accepts the lowered module (`validateModule_ok_of_lower`),
- `Fir.Compiler.Contract.lowerWithTailCalls program` succeeds and produces a
  validated symbolic module (`lowerWithTailCalls_ok_of_supported`,
  `lowerWithTailCalls_ok_of_accepted`).
-/

namespace Fir.Compiler.GeneralCoverage

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.Coverage Fir.Wasm

/-! ## Section 1: Exact side conditions and formal counterexamples -/

/-- No declaration in `program` uses a reserved `fir_apply.<n>` name generated
by `applyFunctions`. -/
def NoApplyNameCollision (program : ImpureProgram) : Prop :=
  ∀ decl ∈ program.decls, applyArity? decl.name = none

private theorem findDecl?_eq_none_of_mem_applyFunctions
    {program : ImpureProgram} (hNoApply : NoApplyNameCollision program)
    {targets : Array (LCNF.Decl .impure)} {functions : Array Fir.Wasm.Function}
    {f : Fir.Wasm.Function} (hf : f ∈ applyFunctions program targets functions) :
    program.findDecl? f.name = none := by
  obtain ⟨n, rfl⟩ := mem_applyFunctions hf
  apply Array.find?_eq_none.mpr
  intro d hd
  simp only [beq_iff_eq]
  intro hEq
  have hAr := hNoApply d hd
  rw [hEq] at hAr
  dsimp only [applyFunction] at hAr
  rw [applyArity?_applyName] at hAr
  cases hAr

/-- No nullary cached call in `program` targets a declaration whose effective
result kind is `.erased`. This rules out `.cacheSet _ .erased`, which fails
`RuntimeOp.abiWellFormed`. -/
def NoErasedCachedCalls (program : ImpureProgram) : Prop :=
  ∀ name ∈ cachedDeclarationNames program, ∀ target,
    program.findDecl? name = some target →
    effectiveDeclarationResultKind? target ≠ some .erased

/-- Every jump argument targeting an `.object` join parameter is not a local
variable of kind `.erased` (guarded reset-join sentinels use literal `.erased`,
matching `compileJump`). -/
def DirectErasedJumpArgs (decl : LCNF.FunDecl .impure) (locals : LocalKinds)
    (args : Array (LCNF.Arg .impure)) : Prop :=
  ∀ param arg, (param, arg) ∈ decl.params.zip args →
    joinParamAbiKind? decl param = some .object →
    ∀ fvarId, arg = .fvar fvarId →
      findLocalKind? locals fvarId ≠ some .erased

private theorem directErased_caseAlts_sizeOf_lt (cases : LCNF.Cases .impure) :
    sizeOf cases.alts.toList < sizeOf (LCNF.Code.cases cases) := by
  rcases cases with ⟨typeName, resultType, discr, alts⟩
  rcases alts with ⟨alts⟩
  simp [LCNF.Cases.alts]
  omega

private theorem directErased_funDeclValue_sizeOf_lt
    (declaration : LCNF.FunDecl .impure)
    (continuation : LCNF.Code .impure) :
    sizeOf declaration.value < sizeOf (LCNF.Code.jp declaration continuation) := by
  cases declaration
  simp_wf
  simp only [LCNF.FunDecl.value]
  omega

mutual

def DirectErasedJumpsCode (program : ImpureProgram)
    (joins : JoinPoints) (locals : LocalKinds) : LCNF.Code .impure → Prop
  | .let decl continuation =>
      match supportedLetDeclKind? program locals decl with
      | some kind =>
          DirectErasedJumpsCode program joins (insertLocal locals decl.fvarId kind) continuation
      | none => True
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      let joins' := (decl.fvarId, decl) :: joins
      match decl.params.foldlM (init := locals) (fun locals param => do
          let kind ← joinParamAbiKind? decl param
          some (insertLocal locals param.fvarId kind)) with
      | some bodyLocals =>
          DirectErasedJumpsCode program joins' bodyLocals decl.value ∧
          DirectErasedJumpsCode program joins' locals continuation
      | none => True
  | .jmp fvarId args =>
      match findJoinPoint? joins fvarId with
      | some decl => DirectErasedJumpArgs decl locals args
      | none => True
  | .cases cases => DirectErasedJumpsAlts program joins locals cases.alts.toList
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k =>
      DirectErasedJumpsCode program joins locals k
  | .return _ | .unreach _ => True
termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

def DirectErasedJumpsAlts (program : ImpureProgram)
    (joins : JoinPoints) (locals : LocalKinds) : List (LCNF.Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ code :: rest | .default code :: rest =>
      DirectErasedJumpsCode program joins locals code ∧
      DirectErasedJumpsAlts program joins locals rest
  | .alt _ _ _ h :: _ => nomatch h
termination_by alts => sizeOf alts
decreasing_by all_goals simp_all <;> omega

end

/-- Every code declaration in `program` uses literal `.erased` (not an erased
local variable) at guarded object-join arguments. -/
def DirectErasedJumpsProgram (program : ImpureProgram) : Prop :=
  ∀ decl ∈ program.decls,
    match decl.value with
    | .extern _ => True
    | .code code =>
        ∀ locals, addSupportedDeclarationParams? program decl = some locals →
          DirectErasedJumpsCode program [] locals code

/-! ### Formal counterexamples for the two `WasmSupported` vs `lower` gaps -/

private def counterexampleEntryDecl : LCNF.Decl .impure := {
  name := `entry
  levelParams := []
  type := LCNF.ImpureType.uint32
  params := #[{ fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.uint32, borrow := false }]
  value := .code (.return ⟨`x⟩)
  inlineAttr? := none
}

private def erasedConstDecl : LCNF.Decl .impure := {
  name := `deadConst
  levelParams := []
  type := LCNF.ImpureType.erased
  params := #[]
  value := .code (.let
    { fvarId := ⟨`e⟩, binderName := `e, type := LCNF.ImpureType.erased, value := .erased }
    (.return ⟨`e⟩))
  inlineAttr? := none
}

private def erasedCallerDecl : LCNF.Decl .impure := {
  name := `deadCaller
  levelParams := []
  type := LCNF.ImpureType.erased
  params := #[{ fvarId := ⟨`p⟩, binderName := `p, type := LCNF.ImpureType.uint32, borrow := false }]
  value := .code (.let
    { fvarId := ⟨`r⟩, binderName := `r, type := LCNF.ImpureType.erased, value := .fap `deadConst #[] }
    (.return ⟨`r⟩))
  inlineAttr? := none
}

private def erasedCachedProgram : ImpureProgram :=
  { decls := #[counterexampleEntryDecl, erasedConstDecl, erasedCallerDecl] }

private def erasedCachedModule : Spec.Module :=
  Spec.Module.ofProgram erasedCachedProgram fun n =>
    if n == `deadConst then { initClass := .simpleGround } else {}

private theorem bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := rfl

private theorem bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := rfl

private theorem declHygienic_erasedCached :
    ImpureHygiene.declHygienic counterexampleEntryDecl = true ∧
    ImpureHygiene.declHygienic erasedConstDecl = true ∧
    ImpureHygiene.declHygienic erasedCallerDecl = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ImpureHygiene.declHygienic, counterexampleEntryDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, LCNF.ImpureType.uint32]; decide
  · simp [ImpureHygiene.declHygienic, erasedConstDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      LCNF.ImpureType.erased]; decide
  · simp [ImpureHygiene.declHygienic, erasedCallerDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, LCNF.ImpureType.erased, LCNF.ImpureType.uint32,
      Std.HashSet.contains_insert]; decide

private theorem erasedCachedModule_accepted :
    Accepted erasedCachedModule `entry := by
  refine ⟨?_, by decide +kernel⟩
  unfold Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 erasedCachedModule = true := by
    have hHyg := declHygienic_erasedCached
    have hEntryCheck : (Spec.Check.declaration .bits32 .leanC erasedCachedProgram
        counterexampleEntryDecl).isOk = true := by decide +kernel
    have hConstCheck : (Spec.Check.declaration .bits32 .leanC erasedCachedProgram
        erasedConstDecl).isOk = true := by decide +kernel
    have hCallerCheck : (Spec.Check.declaration .bits32 .leanC erasedCachedProgram
        erasedCallerDecl).isOk = true := by decide +kernel
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC erasedCachedProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · decide
      · rw [Array.all_eq_true']
        intro d hd
        simp only [erasedCachedProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact hHyg.1
        · exact hHyg.2.1
        · exact hHyg.2.2
      · rw [Array.all_eq_true']
        intro d hd
        simp only [erasedCachedProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact hEntryCheck
        · exact hConstCheck
        · exact hCallerCheck
    simp only [Spec.checkModule, erasedCachedModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']
    intro d hd
    simp only [erasedCachedProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 erasedCachedModule `entry).isOk = true := by
    decide +kernel
  cases hC : Spec.RC.certify true .bits32 erasedCachedModule `entry with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

private theorem erasedCachedProgram_not_supported :
    ¬ WasmSupported erasedCachedProgram := by
  intro hSup
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  have hCaller : supportedDecl erasedCachedProgram erasedCallerDecl = true :=
    (Array.all_eq_true'.mp hSup.1.1) erasedCallerDecl (by simp [erasedCachedProgram])
  have hHyg := declHygienic_erasedCached.2.2
  have hFalse : supportedDecl erasedCachedProgram erasedCallerDecl = false := by
    simp only [supportedDecl, hHyg]
    decide +kernel
  rw [hFalse] at hCaller
  cases hCaller

private theorem lowerDecl_code_eq
    {program : ImpureProgram} {cached : Array Name}
    {cand : Option (Array (LCNF.Decl .impure))} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {params collected refined : LocalKinds}
    {body : List Instruction} {resKind : AbiKind}
    (hVal : decl.value = .code code)
    (hP : addDeclarationParams program decl = .ok params)
    (hC : collectLocals [] code = .ok collected)
    (hR : refineNamedCallLocalKinds program collected code = .ok refined)
    (hB : compileCode (Context.mk program (params.reverse ++ refined.reverse) [] cached cand)
      code = .ok body)
    (hRes : effectiveDeclarationResultKind? decl = some resKind) :
    lowerDeclWithClosureCandidates program cached cand decl =
      .ok (some { name := decl.name, params := params.reverse.toArray,
                  results := #[resKind], locals := refined.reverse.toArray, body }) := by
  unfold lowerDeclWithClosureCandidates
  rw [hVal]
  simp only [hP, hC, hR, hB, hRes, Bind.bind, Except.bind, pure, Except.pure]

private theorem erasedCachedProgram_lower_error :
    Fir.Wasm.lower erasedCachedProgram =
      .error (.malformed "generated runtime operation violates the semantic ABI") := by
  have hCache : cachedDeclarationNames erasedCachedProgram = #[`deadConst] := by decide +kernel
  have hEntry : lowerDeclWithClosureCandidates erasedCachedProgram #[`deadConst] none
      counterexampleEntryDecl = .ok (some {
        name := `entry
        params := #[(⟨`x⟩, .uint32)]
        results := #[.uint32]
        locals := #[]
        body := [.localGet ⟨`x⟩, .ret] }) := by
    exact lowerDecl_code_eq (code := .return ⟨`x⟩) (params := [(⟨`x⟩, .uint32)])
      (collected := []) (refined := []) (resKind := .uint32)
      rfl rfl
      (by simp [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
        Bind.bind, Except.bind, pure, Except.pure])
      (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
        applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure])
      (compileCode_return (kind := .uint32) rfl)
      rfl
  have hConst : lowerDeclWithClosureCandidates erasedCachedProgram #[`deadConst] none
      erasedConstDecl = .ok (some {
        name := `deadConst
        params := #[]
        results := #[.erased]
        locals := #[(⟨`e⟩, .erased)]
        body := [.i32Const .erased 0, .localSet ⟨`e⟩, .localGet ⟨`e⟩, .ret] }) := by
    let letE : LCNF.LetDecl .impure :=
      { fvarId := ⟨`e⟩, binderName := `e, type := LCNF.ImpureType.erased, value := .erased }
    let code : LCNF.Code .impure := .let letE (.return ⟨`e⟩)
    let ctx : Context := {
      program := erasedCachedProgram, localKinds := [(⟨`e⟩, .erased)],
      cachedDeclarations := #[`deadConst], closureCandidates? := none }
    exact lowerDecl_code_eq (code := code) (params := [])
      (collected := [(⟨`e⟩, .erased)]) (refined := [(⟨`e⟩, .erased)]) (resKind := .erased)
      rfl rfl
      (by simp [code, letE, collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
        letValueKind, insertLocal, Bind.bind, Except.bind, pure, Except.pure])
      (by simp [code, letE, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
        applyEffectiveLocalKindUpdates, effectiveLetValueKind, letValueKind,
        Bind.bind, Except.bind, pure, Except.pure]; rfl)
      (compileCode_let (context := ctx) (decl := letE) (continuation := .return ⟨`e⟩)
        rfl (compileCode_return (kind := .erased) rfl))
      rfl
  have hCaller : lowerDeclWithClosureCandidates erasedCachedProgram #[`deadConst] none
      erasedCallerDecl = .ok (some {
        name := `deadCaller
        params := #[(⟨`p⟩, .uint32)]
        results := #[.erased]
        locals := #[(⟨`r⟩, .erased)]
        body := [
          .globalGet 0 .uint32,
          .ifElse [] [
            .call (.declaration `deadConst),
            .call (.runtime (.cacheSet `deadConst .erased)),
            .globalSet 1 .erased,
            .i32Const .uint32 1,
            .globalSet 0 .uint32],
          .globalGet 1 .erased,
          .localSet ⟨`r⟩,
          .localGet ⟨`r⟩,
          .ret] }) := by
    let letD : LCNF.LetDecl .impure :=
      { fvarId := ⟨`r⟩, binderName := `r, type := LCNF.ImpureType.erased,
        value := .fap `deadConst #[] }
    let code : LCNF.Code .impure := .let letD (.return ⟨`r⟩)
    let ctx : Context := {
      program := erasedCachedProgram, localKinds := [(⟨`p⟩, .uint32), (⟨`r⟩, .erased)],
      cachedDeclarations := #[`deadConst], closureCandidates? := none }
    have hLet : compileLetValue ctx letD = .ok [
        .globalGet 0 .uint32,
        .ifElse [] [
          .call (.declaration `deadConst),
          .call (.runtime (.cacheSet `deadConst .erased)),
          .globalSet 1 .erased,
          .i32Const .uint32 1,
          .globalSet 0 .uint32],
        .globalGet 1 .erased] := by
      have hCI : ctx.cachedDeclarations.findIdx? (· == `deadConst) = some 0 := by decide +kernel
      simpa [letD] using compileLetValue_fap_cached ctx ⟨`r⟩ LCNF.ImpureType.erased `deadConst
        erasedConstDecl .erased .erased 0 rfl rfl rfl rfl hCI
    exact lowerDecl_code_eq (code := code) (params := [(⟨`p⟩, .uint32)])
      (collected := [(⟨`r⟩, .erased)]) (refined := [(⟨`r⟩, .erased)]) (resKind := .erased)
      rfl rfl
      (by simp [code, letD, collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
        letValueKind, checkedAbiKind, abiKind, abiKind?_erased, insertLocal,
        Bind.bind, Except.bind, pure, Except.pure])
      (by
        have hEff : effectiveLetValueKind erasedCachedProgram letD = .ok .erased := rfl
        simp [code, letD, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
          applyEffectiveLocalKindUpdates, hEff, Bind.bind, Except.bind, pure, Except.pure]; rfl)
      (compileCode_let (context := ctx) (decl := letD) (continuation := .return ⟨`r⟩)
        hLet (compileCode_return (kind := .erased) rfl))
      rfl
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter
  rw [hCache]
  simp only [Option.map_none, Bind.bind, Except.bind]
  let fs : Array Fir.Wasm.Function := #[
    { name := `entry, params := #[(⟨`x⟩, .uint32)], results := #[.uint32], locals := #[],
      body := [.localGet ⟨`x⟩, .ret] },
    { name := `deadConst, params := #[], results := #[.erased], locals := #[(⟨`e⟩, .erased)],
      body := [.i32Const .erased 0, .localSet ⟨`e⟩, .localGet ⟨`e⟩, .ret] },
    { name := `deadCaller, params := #[(⟨`p⟩, .uint32)], results := #[.erased],
      locals := #[(⟨`r⟩, .erased)],
      body := [
        .globalGet 0 .uint32,
        .ifElse [] [
          .call (.declaration `deadConst),
          .call (.runtime (.cacheSet `deadConst .erased)),
          .globalSet 1 .erased,
          .i32Const .uint32 1,
          .globalSet 0 .uint32],
        .globalGet 1 .erased,
        .localSet ⟨`r⟩,
        .localGet ⟨`r⟩,
        .ret] }]
  have hFuns : erasedCachedProgram.decls.filterMapM
      (lowerDeclWithClosureCandidates erasedCachedProgram #[`deadConst] none) = .ok fs := by
    have hL : List.filterMapM
        (lowerDeclWithClosureCandidates erasedCachedProgram #[`deadConst] none)
        [counterexampleEntryDecl, erasedConstDecl, erasedCallerDecl] = .ok fs.toList := by
      simp only [List.filterMapM_cons, List.filterMapM_nil, hEntry, hConst, hCaller,
        Bind.bind, Except.bind, pure, Except.pure, fs]
    change Array.filterMapM _ ([counterexampleEntryDecl, erasedConstDecl, erasedCallerDecl].toArray) = _
    rw [List.filterMapM_toArray, hL]
    rfl
  rw [hFuns]
  dsimp only
  have hApp : applyFunctions erasedCachedProgram (none.getD erasedCachedProgram.decls) fs = #[] := by
    apply applyFunctions_eq_empty
    intro f hf
    simp only [fs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  simp only [hApp, Array.append_empty, Array.all_empty, ↓reduceIte]
  have hOps : collectRuntimeOps fs = #[.cacheSet `deadConst .erased] := by
    simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fs,
      Std.HashSet.contains_emptyWithCapacity]
  rw [hOps]
  simp [RuntimeOp.abiWellFormed, throw, throwThe, MonadExceptOf.throw]

/-- Regression 1 (`FIR-BUG-wasm-none-erased-cached-call-admission`):
the historical erased-cached-call counterexample is `Accepted` and still fails
raw `Fir.Wasm.lower` with `CompileError.malformed`, and `WasmSupported` /
`SupportedEntries` now reject it at admission. -/
theorem erasedCachedCall_rejected_by_wasmSupported :
    Accepted erasedCachedModule `entry ∧
    ¬ WasmSupported erasedCachedProgram ∧
    ¬ SupportedEntries erasedCachedProgram #[`entry] ∧
    Fir.Wasm.lower erasedCachedProgram =
      .error (.malformed "generated runtime operation violates the semantic ABI") :=
  ⟨erasedCachedModule_accepted, erasedCachedProgram_not_supported,
    fun h => erasedCachedProgram_not_supported h.1, erasedCachedProgram_lower_error⟩

private def fvarErasedJumpDecl : LCNF.Decl .impure :=
  let objId : FVarId := ⟨`obj⟩
  let flagId : FVarId := ⟨`flag⟩
  let eId : FVarId := ⟨`e⟩
  let jpId : FVarId := ⟨`j⟩
  let pObjId : FVarId := ⟨`pObj⟩
  let pFlagId : FVarId := ⟨`pFlag⟩
  let r0Id : FVarId := ⟨`r0⟩
  let r1Id : FVarId := ⟨`r1⟩
  let jpDecl : LCNF.FunDecl .impure :=
    ⟨jpId, `j, #[
      { fvarId := pObjId, binderName := `pObj, type := LCNF.ImpureType.tobject, borrow := false },
      { fvarId := pFlagId, binderName := `pFlag, type := LCNF.ImpureType.uint8, borrow := false }
    ], LCNF.ImpureType.uint32,
    .cases ⟨`Bool, LCNF.ImpureType.uint32, pFlagId, #[
        .ctorAlt { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
          (.let { fvarId := r0Id, binderName := `r0, type := LCNF.ImpureType.uint32,
                  value := .lit (.uint32 0) }
            (.return r0Id)),
        .default
          (.let { fvarId := r1Id, binderName := `r1, type := LCNF.ImpureType.uint32,
                  value := .lit (.uint32 1) }
            (.return r1Id))
      ]⟩⟩
  {
    name := `deadJp
    levelParams := []
    type := LCNF.ImpureType.uint32
    params := #[{ fvarId := objId, binderName := `obj, type := LCNF.ImpureType.object, borrow := false }]
    value := .code (
      .jp jpDecl (
        .let { fvarId := flagId, binderName := `flag, type := LCNF.ImpureType.uint8,
               value := .isShared objId } (
          .cases ⟨`Bool, LCNF.ImpureType.uint32, flagId, #[
              .ctorAlt { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
                (.let { fvarId := eId, binderName := `e, type := LCNF.ImpureType.erased,
                        value := .erased }
                  (.jmp jpId #[.fvar eId, .fvar flagId])),
              .default (.jmp jpId #[.fvar objId, .fvar flagId])
            ]⟩)))
    inlineAttr? := none
  }

private def fvarErasedJumpProgram : ImpureProgram :=
  { decls := #[counterexampleEntryDecl, fvarErasedJumpDecl] }

private def fvarErasedJumpModule : Spec.Module :=
  Spec.Module.ofProgram fvarErasedJumpProgram

private theorem declHygienic_fvarErasedJump :
    ImpureHygiene.declHygienic fvarErasedJumpDecl = true := by
  have h1 : ImpureHygiene.bindersUnique
      (ImpureHygiene.paramIds fvarErasedJumpDecl.params ++
        ImpureHygiene.codeBinders (match fvarErasedJumpDecl.value with | .code c => c | .extern _ => .unreach (.bvar 0))) = true := by
    have hEq : ImpureHygiene.paramIds fvarErasedJumpDecl.params ++
        ImpureHygiene.codeBinders (match fvarErasedJumpDecl.value with | .code c => c | .extern _ => .unreach (.bvar 0)) =
        [⟨`obj⟩, ⟨`j⟩, ⟨`pObj⟩, ⟨`pFlag⟩, ⟨`r0⟩, ⟨`r1⟩, ⟨`flag⟩, ⟨`e⟩] := by
      simp [fvarErasedJumpDecl, ImpureHygiene.paramIds, ImpureHygiene.codeBinders,
        ImpureHygiene.altsBinders, LCNF.Alt.getCode, LCNF.FunDecl.fvarId, LCNF.FunDecl.params,
        LCNF.FunDecl.value, LCNF.Cases.alts]
    rw [hEq]
    simp [ImpureHygiene.bindersUnique, bindersUnique_go_cons, bindersUnique_go_nil,
      Std.HashSet.contains_insert]
  have h2 : (fvarErasedJumpDecl.params.all
      (fun param => ImpureHygiene.exprScoped (ImpureHygiene.paramIds fvarErasedJumpDecl.params) param.type) &&
      ImpureHygiene.exprScoped (ImpureHygiene.paramIds fvarErasedJumpDecl.params) fvarErasedJumpDecl.type) = true := by
    decide +kernel
  have h3 : ImpureHygiene.codeScoped { vars := ImpureHygiene.paramIds fvarErasedJumpDecl.params }
      (match fvarErasedJumpDecl.value with | .code c => c | .extern _ => .unreach (.bvar 0)) = true := by
    decide +kernel
  simpa [ImpureHygiene.declHygienic, fvarErasedJumpDecl] using And.intro (And.intro h1 h2) h3

private theorem fvarErasedJumpModule_accepted :
    Accepted fvarErasedJumpModule `entry := by
  refine ⟨?_, by decide +kernel⟩
  unfold Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 fvarErasedJumpModule = true := by
    have hHyg1 := declHygienic_erasedCached.1
    have hHyg2 := declHygienic_fvarErasedJump
    have hEntryCheck : (Spec.Check.declaration .bits32 .leanC fvarErasedJumpProgram
        counterexampleEntryDecl).isOk = true := by
      decide +kernel
    have hDeadCheck : (Spec.Check.declaration .bits32 .leanC fvarErasedJumpProgram
        fvarErasedJumpDecl).isOk = true := by
      decide +kernel
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC fvarErasedJumpProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']
        intro d hd
        simp only [fvarErasedJumpProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with rfl | rfl
        · exact hHyg1
        · exact hHyg2
      · rw [Array.all_eq_true']
        intro d hd
        simp only [fvarErasedJumpProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with rfl | rfl
        · exact hEntryCheck
        · exact hDeadCheck
    simp only [Spec.checkModule, fvarErasedJumpModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']
    intro d hd
    simp only [fvarErasedJumpProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 fvarErasedJumpModule `entry).isOk = true := by
    decide +kernel
  cases hC : Spec.RC.certify true .bits32 fvarErasedJumpModule `entry with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

private theorem fvarErasedJumpProgram_not_supported :
    ¬ WasmSupported fvarErasedJumpProgram := by
  intro hSup
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  have hDead : supportedDecl fvarErasedJumpProgram fvarErasedJumpDecl = true :=
    (Array.all_eq_true'.mp hSup.1.1) fvarErasedJumpDecl (by simp [fvarErasedJumpProgram])
  have hHyg2 := declHygienic_fvarErasedJump
  have hFalse : supportedDecl fvarErasedJumpProgram fvarErasedJumpDecl = false := by
    simp only [supportedDecl, hHyg2]
    decide +kernel
  rw [hFalse] at hDead
  cases hDead

private theorem fvarErasedJumpProgram_lower_error :
    Fir.Wasm.lower fvarErasedJumpProgram =
      .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI") := by
  have hCache : cachedDeclarationNames fvarErasedJumpProgram = #[] := by decide +kernel
  have hEntry : lowerDeclWithClosureCandidates fvarErasedJumpProgram #[] none
      counterexampleEntryDecl = .ok (some {
        name := `entry
        params := #[(⟨`x⟩, .uint32)]
        results := #[.uint32]
        locals := #[]
        body := [.localGet ⟨`x⟩, .ret] }) := by
    exact lowerDecl_code_eq (code := .return ⟨`x⟩) (params := [(⟨`x⟩, .uint32)])
      (collected := []) (refined := []) (resKind := .uint32)
      rfl rfl
      (by simp [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
        Bind.bind, Except.bind, pure, Except.pure])
      (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
        applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure])
      (compileCode_return (kind := .uint32) rfl)
      rfl
  have hDead : lowerDeclWithClosureCandidates fvarErasedJumpProgram #[] none
      fvarErasedJumpDecl =
      .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI") := by
    let objId : FVarId := ⟨`obj⟩
    let flagId : FVarId := ⟨`flag⟩
    let eId : FVarId := ⟨`e⟩
    let jpId : FVarId := ⟨`j⟩
    let pObjId : FVarId := ⟨`pObj⟩
    let pFlagId : FVarId := ⟨`pFlag⟩
    let r0Id : FVarId := ⟨`r0⟩
    let r1Id : FVarId := ⟨`r1⟩
    let p1 : LCNF.Param .impure :=
      { fvarId := pObjId, binderName := `pObj, type := LCNF.ImpureType.tobject, borrow := false }
    let p2 : LCNF.Param .impure :=
      { fvarId := pFlagId, binderName := `pFlag, type := LCNF.ImpureType.uint8, borrow := false }
    let jpDecl : LCNF.FunDecl .impure :=
      ⟨jpId, `j, #[p1, p2], LCNF.ImpureType.uint32,
      .cases ⟨`Bool, LCNF.ImpureType.uint32, pFlagId, #[
          .ctorAlt { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
            (.let { fvarId := r0Id, binderName := `r0, type := LCNF.ImpureType.uint32,
                    value := .lit (.uint32 0) }
              (.return r0Id)),
          .default
            (.let { fvarId := r1Id, binderName := `r1, type := LCNF.ImpureType.uint32,
                    value := .lit (.uint32 1) }
              (.return r1Id))
        ]⟩⟩
    let letE : LCNF.LetDecl .impure :=
      { fvarId := eId, binderName := `e, type := LCNF.ImpureType.erased, value := .erased }
    let letFlag : LCNF.LetDecl .impure :=
      { fvarId := flagId, binderName := `flag, type := LCNF.ImpureType.uint8,
        value := .isShared objId }
    let arm1 : LCNF.Code .impure := .let letE (.jmp jpId #[.fvar eId, .fvar flagId])
    let armDef : LCNF.Code .impure := .jmp jpId #[.fvar objId, .fvar flagId]
    let cs : LCNF.Cases .impure :=
      ⟨`Bool, LCNF.ImpureType.uint32, flagId, #[
        .ctorAlt { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } arm1,
        .default armDef]⟩
    let bodyCode : LCNF.Code .impure := .jp jpDecl (.let letFlag (.cases cs))
    have hP1 : checkedJoinParamKind jpDecl p1 = .ok .object := by
      have hG1 : guardedObjectJoinParam jpDecl p1 = true := by decide +kernel
      unfold checkedJoinParamKind
      rw [show checkedAbiKind p1.type = .ok .tobject from rfl]
      simp [hG1, Bind.bind, Except.bind, pure, Except.pure]
    have hP2 : checkedJoinParamKind jpDecl p2 = .ok .uint8 := by
      unfold checkedJoinParamKind
      rw [show checkedAbiKind p2.type = .ok .uint8 from rfl]
      rfl
    have hP : addDeclarationParams fvarErasedJumpProgram fvarErasedJumpDecl =
        .ok [(objId, .object)] := rfl
    have hC : collectLocals [] bodyCode =
        .ok [(eId, .erased), (flagId, .uint8), (r1Id, .uint32), (r0Id, .uint32),
             (pFlagId, .uint8), (pObjId, .object)] := by
      have hJP : collectJoinParamKindInsertions jpDecl jpDecl.params.toList =
          .ok [(pObjId, .object), (pFlagId, .uint8)] := by
        change collectJoinParamKindInsertions jpDecl [p1, p2] = _
        simp only [collectJoinParamKindInsertions, hP1, hP2, Bind.bind, Except.bind,
          pure, Except.pure, p1, p2]
      have hIns : collectLocalKindInsertions bodyCode =
          .ok [(pObjId, .object), (pFlagId, .uint8), (r0Id, .uint32), (r1Id, .uint32),
               (flagId, .uint8), (eId, .erased)] := by
        simp [bodyCode, jpDecl, cs, arm1, armDef, letFlag, letE, collectLocalKindInsertions,
          collectLocalKindInsertionsAlts, LCNF.Alt.getCode, LCNF.FunDecl.value, LCNF.Cases.alts,
          hJP, letValueKind, checkedAbiKind, abiKind, abiKind?_uint32, abiKind?_uint8,
          Bind.bind, Except.bind, pure, Except.pure]
      simp [collectLocals, hIns, applyLocalKindInsertions, insertLocal, flagId, eId,
        r0Id, r1Id, pObjId, pFlagId, Bind.bind, Except.bind, pure, Except.pure]
    have hR : refineNamedCallLocalKinds fvarErasedJumpProgram
        [(eId, .erased), (flagId, .uint8), (r1Id, .uint32), (r0Id, .uint32),
         (pFlagId, .uint8), (pObjId, .object)] bodyCode =
        .ok [(eId, .erased), (flagId, .uint8), (r1Id, .uint32), (r0Id, .uint32),
             (pFlagId, .uint8), (pObjId, .object)] := by
      have hUpd : collectEffectiveLocalKindUpdates fvarErasedJumpProgram bodyCode =
          .ok [(r0Id, .uint32), (r1Id, .uint32), (flagId, .uint8), (eId, .erased)] := by
        simp [bodyCode, jpDecl, cs, arm1, armDef, letFlag, letE,
          collectEffectiveLocalKindUpdates, collectEffectiveLocalKindUpdatesAlts,
          LCNF.Alt.getCode, LCNF.FunDecl.value, LCNF.Cases.alts, effectiveLetValueKind,
          letValueKind, checkedAbiKind, abiKind, abiKind?_uint32, abiKind?_uint8,
          Bind.bind, Except.bind, pure, Except.pure]
      simp [refineNamedCallLocalKinds, hUpd, applyEffectiveLocalKindUpdates,
        Bind.bind, Except.bind, pure, Except.pure]
      rfl
    let locals : LocalKinds :=
      [(objId, .object), (pObjId, .object), (pFlagId, .uint8), (r0Id, .uint32),
       (r1Id, .uint32), (flagId, .uint8), (eId, .erased)]
    let ctx0 : Context := {
      program := fvarErasedJumpProgram, localKinds := locals,
      cachedDeclarations := #[], closureCandidates? := none }
    let ctx1 : Context := { ctx0 with joins := [(jpId, jpDecl)] }
    have hJmpBad : compileJump ctx1 jpId #[.fvar eId, .fvar flagId] =
        .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI") := by
      unfold compileJump
      have hFindJ : findJoinPoint? ctx1.joins jpId = some jpDecl := rfl
      rw [hFindJ]
      have hSz : ((#[LCNF.Arg.fvar eId, .fvar flagId] : Array (LCNF.Arg .impure)).size != jpDecl.params.size) = false := rfl
      simp only [hSz, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
      have hZip : (jpDecl.params.zip (#[LCNF.Arg.fvar eId, .fvar flagId] : Array (LCNF.Arg .impure))).toList =
          [(p1, LCNF.Arg.fvar eId), (p2, LCNF.Arg.fvar flagId)] := by
        rw [Array.toList_zip]; rfl
      rw [← Array.foldlM_toList, hZip]
      simp only [List.foldlM_cons, hP1, Bind.bind, Except.bind]
      have hArgE : compileArg ctx1 (.fvar eId) = .ok ([.localGet eId], .erased) := rfl
      rw [hArgE]
      rfl
    have hJmpDef : compileJump ctx1 jpId #[.fvar objId, .fvar flagId] =
        .ok [.localGet objId, .localGet flagId, .localSet pFlagId, .localSet pObjId, .br jpId] := by
      unfold compileJump
      have hFindJ : findJoinPoint? ctx1.joins jpId = some jpDecl := rfl
      rw [hFindJ]
      have hSz : ((#[LCNF.Arg.fvar objId, .fvar flagId] : Array (LCNF.Arg .impure)).size != jpDecl.params.size) = false := rfl
      simp only [hSz, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
      have hZip : (jpDecl.params.zip (#[LCNF.Arg.fvar objId, .fvar flagId] : Array (LCNF.Arg .impure))).toList =
          [(p1, LCNF.Arg.fvar objId), (p2, LCNF.Arg.fvar flagId)] := by
        rw [Array.toList_zip]; rfl
      rw [← Array.foldlM_toList, hZip]
      simp only [List.foldlM_cons, List.foldlM_nil, hP1, hP2, Bind.bind, Except.bind]
      have hArgO : compileArg ctx1 (.fvar objId) = .ok ([.localGet objId], .object) := rfl
      have hArgF : compileArg ctx1 (.fvar flagId) = .ok ([.localGet flagId], .uint8) := rfl
      rw [hArgO]
      simp only [pure, Except.pure]
      rw [hArgF]
      rfl
    have hLetE : compileLetValue ctx1 letE = .ok [.i32Const .erased 0] := rfl
    have hLetFlag : compileLetValue ctx1 letFlag =
        .ok [.localGet objId, .call (.runtime .isShared)] := rfl
    have hArm1 : compileCodeCore ctx1 arm1 =
        some (.error (.malformed "jump argument is not Lean-compatible with its join parameter ABI")) := by
      rw [compileCodeCore.eq_def]
      simp only [arm1, hLetE, liftCompileResult]
      rw [compileCodeCore.eq_def]
      simp only [hJmpBad, liftCompileResult]
      rfl
    have hArmDef : compileCodeCore ctx1 armDef =
        some (.ok [.localGet objId, .localGet flagId, .localSet pFlagId, .localSet pObjId, .br jpId]) := by
      rw [compileCodeCore.eq_def]
      simp only [armDef, hJmpDef, liftCompileResult]
    have hCases : compileCodeCore ctx1 (.cases cs) =
        some (.error (.malformed "jump argument is not Lean-compatible with its join parameter ABI")) := by
      rw [compileCodeCore.eq_def]
      have hFB : compileCaseFallbackWithM (compileCodeCore ctx1) cs.alts.toList =
          some (.ok [.localGet objId, .localGet flagId, .localSet pFlagId, .localSet pObjId, .br jpId]) := by
        unfold compileCaseFallbackWithM
        change (match ([LCNF.Alt.ctorAlt { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } arm1,
                        LCNF.Alt.default armDef]).find? isDefaultAlt with
          | some (.default code) => compileCodeCore ctx1 code
          | _ => pure [.unreachable]) = _
        simpa [List.find?, isDefaultAlt] using hArmDef
      change (compileCaseFallbackWithM (compileCodeCore ctx1) cs.alts.toList >>=
        fun fallback => compileCaseChainWithM (compileCodeCore ctx1)
          (caseDiscriminatorMode ctx1 flagId) flagId cs.alts.toList fallback) = _
      rw [hFB]
      have hMode : caseDiscriminatorMode ctx1 flagId = .scalarUInt8 := rfl
      rw [hMode]
      change compileCaseChainWithM (compileCodeCore ctx1) .scalarUInt8 flagId
        [LCNF.Alt.ctorAlt { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } arm1,
         LCNF.Alt.default armDef] _ = _
      rw [compileCaseChainWithM.eq_def]
      simp only [caseConstructorTagFits, constructorTagFitsUInt8, hArm1]
      rfl
    have hCont : compileCodeCore ctx1 (.let letFlag (.cases cs)) =
        some (.error (.malformed "jump argument is not Lean-compatible with its join parameter ABI")) := by
      rw [compileCodeCore.eq_def]
      simp only [hLetFlag, liftCompileResult, hCases]
      rfl
    have hTop : compileCode ctx0 bodyCode =
        .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI") := by
      unfold compileCode finishCompileResult
      rw [compileCodeCore.eq_def]
      simp only [bodyCode]
      change (do
        let entry ← compileCodeCore ctx1 (.let letFlag (.cases cs))
        let body ← compileCodeCore ctx1 jpDecl.value
        pure ([Instruction.block jpId entry] ++ body)).getD _ = _
      rw [hCont]
      rfl
    unfold lowerDeclWithClosureCandidates
    change (do
      let paramLocals ← addDeclarationParams fvarErasedJumpProgram fvarErasedJumpDecl
      let bodyLocals ← collectLocals [] bodyCode
      let bodyLocals ← refineNamedCallLocalKinds fvarErasedJumpProgram bodyLocals bodyCode
      let params := paramLocals.reverse
      let locals := bodyLocals.reverse
      let localKinds := params ++ locals
      let context : Context := {
        program := fvarErasedJumpProgram, localKinds,
        cachedDeclarations := #[], closureCandidates? := none }
      let body ← compileCode context bodyCode
      let results ← match effectiveDeclarationResultKind? fvarErasedJumpDecl with
        | some kind => pure #[kind]
        | none =>
            match resultKinds fvarErasedJumpDecl.type with
            | .ok results => pure results
            | .error error => throw (CompileError.abi error)
      return some ({ name := `deadJp, params := params.toArray, results,
                     locals := locals.toArray, body } : Fir.Wasm.Function)) = _
    rw [hP]
    dsimp only [Bind.bind, Except.bind]
    rw [hC]
    dsimp only [Bind.bind, Except.bind]
    rw [hR]
    dsimp only [Bind.bind, Except.bind]
    change (compileCode ctx0 bodyCode >>= _) = _
    rw [hTop]
    rfl
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter
  rw [hCache]
  simp only [Option.map_none, Bind.bind, Except.bind]
  have hFuns : fvarErasedJumpProgram.decls.filterMapM
      (lowerDeclWithClosureCandidates fvarErasedJumpProgram #[] none) =
      .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI") := by
    have hL : List.filterMapM
        (lowerDeclWithClosureCandidates fvarErasedJumpProgram #[] none)
        [counterexampleEntryDecl, fvarErasedJumpDecl] =
        .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI") := by
      simp only [List.filterMapM_cons, hEntry, hDead, Bind.bind, Except.bind]
    change Array.filterMapM _ ([counterexampleEntryDecl, fvarErasedJumpDecl].toArray) = _
    rw [List.filterMapM_toArray, hL]
    rfl
  rw [hFuns]

/-- Regression 2 (`FIR-BUG-wasm-none-fvar-erased-guarded-join-admission`):
the historical `.fvar`-erased guarded-join counterexample is `Accepted` and
still fails raw `Fir.Wasm.lower` with `CompileError.malformed`, and
`WasmSupported` / `SupportedEntries` now reject it at admission. -/
theorem fvarErasedGuardedJump_rejected_by_wasmSupported :
    Accepted fvarErasedJumpModule `entry ∧
    ¬ WasmSupported fvarErasedJumpProgram ∧
    ¬ SupportedEntries fvarErasedJumpProgram #[`entry] ∧
    Fir.Wasm.lower fvarErasedJumpProgram =
      .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI") :=
  ⟨fvarErasedJumpModule_accepted, fvarErasedJumpProgram_not_supported,
    fun h => fvarErasedJumpProgram_not_supported h.1, fvarErasedJumpProgram_lower_error⟩

private def applyCollisionTargetDecl : LCNF.Decl .impure := {
  name := applyName 1
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`p⟩, binderName := `p, type := LCNF.ImpureType.object, borrow := false }]
  value := .code (.return ⟨`p⟩)
  inlineAttr? := none
}

private def applyCollisionErasedTargetDecl : LCNF.Decl .impure := {
  name := `deadErasedTarget
  levelParams := []
  type := LCNF.ImpureType.tobject
  params := #[{ fvarId := ⟨`e⟩, binderName := `e, type := LCNF.ImpureType.erased, borrow := false }]
  value := .code (.let
    { fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.tobject,
      value := .ctor { name := `Unit.unit, cidx := 0, size := 0, usize := 0, ssize := 0 } #[] }
    (.return ⟨`u⟩))
  inlineAttr? := none
}

private def applyCollisionCallerDecl : LCNF.Decl .impure := {
  name := `deadApplyCaller
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.uint32, borrow := false }]
  value := .code (
    .let { fvarId := ⟨`f⟩, binderName := `f, type := LCNF.ImpureType.object,
           value := .pap (applyName 1) #[] } (
    .let { fvarId := ⟨`r⟩, binderName := `r, type := LCNF.ImpureType.object,
           value := .fvar ⟨`f⟩ #[.erased] } (
    .return ⟨`r⟩)))
  inlineAttr? := none
}

private def applyCollisionProgram : ImpureProgram :=
  { decls := #[counterexampleEntryDecl, applyCollisionTargetDecl,
               applyCollisionErasedTargetDecl, applyCollisionCallerDecl] }

private def applyCollisionModule : Spec.Module :=
  Spec.Module.ofProgram applyCollisionProgram

private theorem declHygienic_applyCollision :
    ImpureHygiene.declHygienic applyCollisionTargetDecl = true ∧
    ImpureHygiene.declHygienic applyCollisionErasedTargetDecl = true ∧
    ImpureHygiene.declHygienic applyCollisionCallerDecl = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ImpureHygiene.declHygienic, applyCollisionTargetDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, LCNF.ImpureType.object]; decide
  · simp [ImpureHygiene.declHygienic, applyCollisionErasedTargetDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, LCNF.ImpureType.erased, LCNF.ImpureType.tobject,
      Std.HashSet.contains_insert]; decide
  · simp [ImpureHygiene.declHygienic, applyCollisionCallerDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, LCNF.ImpureType.object, LCNF.ImpureType.uint32,
      Std.HashSet.contains_insert]; decide

private theorem applyCollisionModule_accepted :
    Accepted applyCollisionModule `entry := by
  refine ⟨?_, by decide +kernel⟩
  unfold Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 applyCollisionModule = true := by
    have hHygE := declHygienic_erasedCached.1
    have hHyg := declHygienic_applyCollision
    have hEntryCheck : (Spec.Check.declaration .bits32 .leanC applyCollisionProgram
        counterexampleEntryDecl).isOk = true := by decide +kernel
    have hTargetCheck : (Spec.Check.declaration .bits32 .leanC applyCollisionProgram
        applyCollisionTargetDecl).isOk = true := by decide +kernel
    have hErasedCheck : (Spec.Check.declaration .bits32 .leanC applyCollisionProgram
        applyCollisionErasedTargetDecl).isOk = true := by decide +kernel
    have hCallerCheck : (Spec.Check.declaration .bits32 .leanC applyCollisionProgram
        applyCollisionCallerDecl).isOk = true := by decide +kernel
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC applyCollisionProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']
        intro d hd
        simp only [applyCollisionProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact hHygE
        · exact hHyg.1
        · exact hHyg.2.1
        · exact hHyg.2.2
      · rw [Array.all_eq_true']
        intro d hd
        simp only [applyCollisionProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact hEntryCheck
        · exact hTargetCheck
        · exact hErasedCheck
        · exact hCallerCheck
    simp only [Spec.checkModule, applyCollisionModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']
    intro d hd
    simp only [applyCollisionProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 applyCollisionModule `entry).isOk = true := by
    decide +kernel
  cases hC : Spec.RC.certify true .bits32 applyCollisionModule `entry with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

private theorem applyCollisionProgram_not_supported :
    ¬ WasmSupported applyCollisionProgram := by
  intro hSup
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  have hTarget : supportedDecl applyCollisionProgram applyCollisionTargetDecl = true :=
    (Array.all_eq_true'.mp hSup.1.1) applyCollisionTargetDecl (by simp [applyCollisionProgram])
  simp only [supportedDecl, Bool.and_eq_true] at hTarget
  have hAr : applyArity? applyCollisionTargetDecl.name = none := eq_of_beq hTarget.2.1.1.2
  simp [applyCollisionTargetDecl, applyArity?_applyName] at hAr

private theorem applyCollisionProgram_lower_error :
    Fir.Wasm.lower applyCollisionProgram =
      .error (.malformed "a declaration uses the name of a generated apply function") := by
  have hCache : cachedDeclarationNames applyCollisionProgram = #[] := by decide +kernel
  have hEntry : lowerDeclWithClosureCandidates applyCollisionProgram #[] none
      counterexampleEntryDecl = .ok (some {
        name := `entry
        params := #[(⟨`x⟩, .uint32)]
        results := #[.uint32]
        locals := #[]
        body := [.localGet ⟨`x⟩, .ret] }) :=
    lowerDecl_code_eq (code := .return ⟨`x⟩) (params := [(⟨`x⟩, .uint32)])
      (collected := []) (refined := []) (resKind := .uint32)
      rfl rfl
      (by simp [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
        Bind.bind, Except.bind, pure, Except.pure])
      (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
        applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure])
      (compileCode_return (kind := .uint32) rfl)
      rfl
  have hTarget : lowerDeclWithClosureCandidates applyCollisionProgram #[] none
      applyCollisionTargetDecl = .ok (some {
        name := applyName 1
        params := #[(⟨`p⟩, .object)]
        results := #[.object]
        locals := #[]
        body := [.localGet ⟨`p⟩, .ret] }) :=
    lowerDecl_code_eq (code := .return ⟨`p⟩) (params := [(⟨`p⟩, .object)])
      (collected := []) (refined := []) (resKind := .object)
      rfl rfl
      (by simp [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
        Bind.bind, Except.bind, pure, Except.pure])
      (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
        applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure])
      (compileCode_return (kind := .object) rfl)
      rfl
  let unitCtor : LCNF.CtorInfo :=
    { name := `Unit.unit, cidx := 0, size := 0, usize := 0, ssize := 0 }
  let letU : LCNF.LetDecl .impure :=
    { fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.tobject,
      value := .ctor unitCtor #[] }
  let erasedCode : LCNF.Code .impure := .let letU (.return ⟨`u⟩)
  let erasedCtx : Context := {
    program := applyCollisionProgram
    localKinds := [(⟨`e⟩, .erased), (⟨`u⟩, .tobject)]
    cachedDeclarations := #[], closureCandidates? := none }
  have hErased : lowerDeclWithClosureCandidates applyCollisionProgram #[] none
      applyCollisionErasedTargetDecl = .ok (some {
        name := `deadErasedTarget
        params := #[(⟨`e⟩, .erased)]
        results := #[.tobject]
        locals := #[(⟨`u⟩, .tobject)]
        body := [.call (.runtime (.allocCtor unitCtor #[] .tobject)),
                 .localSet ⟨`u⟩, .localGet ⟨`u⟩, .ret] }) := by
    have hLetU : compileLetValue erasedCtx letU =
        .ok [.call (.runtime (.allocCtor unitCtor #[] .tobject))] := rfl
    exact lowerDecl_code_eq (code := erasedCode) (params := [(⟨`e⟩, .erased)])
      (collected := [(⟨`u⟩, .tobject)]) (refined := [(⟨`u⟩, .tobject)]) (resKind := .tobject)
      rfl rfl
      (by simp [erasedCode, letU, collectLocals, collectLocalKindInsertions,
        applyLocalKindInsertions, letValueKind, checkedAbiKind, abiKind, abiKind?_tobject,
        insertLocal, Bind.bind, Except.bind, pure, Except.pure])
      (by simp [erasedCode, letU, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
        applyEffectiveLocalKindUpdates, effectiveLetValueKind, letValueKind, checkedAbiKind,
        abiKind, abiKind?_tobject, Bind.bind, Except.bind, pure, Except.pure]; rfl)
      (compileCode_let (context := erasedCtx) (decl := letU) (continuation := .return ⟨`u⟩)
        hLetU (compileCode_return (kind := .tobject) rfl))
      (by decide +kernel)
  let letF : LCNF.LetDecl .impure :=
    { fvarId := ⟨`f⟩, binderName := `f, type := LCNF.ImpureType.object,
      value := .pap (applyName 1) #[] }
  let letR : LCNF.LetDecl .impure :=
    { fvarId := ⟨`r⟩, binderName := `r, type := LCNF.ImpureType.object,
      value := .fvar ⟨`f⟩ #[.erased] }
  let callerCode : LCNF.Code .impure := .let letF (.let letR (.return ⟨`r⟩))
  let callerCtx : Context := {
    program := applyCollisionProgram
    localKinds := [(⟨`x⟩, .uint32), (⟨`f⟩, .object), (⟨`r⟩, .object)]
    cachedDeclarations := #[], closureCandidates? := none }
  let papInstrs : List Instruction :=
    [.call (.runtime (.partialApply (applyName 1) 1 0 #[] .object))]
  let appInstrs : List Instruction :=
    compileClosureDispatch callerCtx ⟨`r⟩ ⟨`f⟩ .object [.i32Const .erased 0] #[.erased]
  let callerBody : List Instruction :=
    papInstrs ++ [.localSet ⟨`f⟩] ++ (appInstrs ++ [.localSet ⟨`r⟩] ++ [.localGet ⟨`r⟩, .ret])
  have hCaller : lowerDeclWithClosureCandidates applyCollisionProgram #[] none
      applyCollisionCallerDecl = .ok (some {
        name := `deadApplyCaller
        params := #[(⟨`x⟩, .uint32)]
        results := #[.object]
        locals := #[(⟨`f⟩, .object), (⟨`r⟩, .object)]
        body := callerBody }) := by
    have hFindTarget : applyCollisionProgram.findDecl? (applyName 1) =
        some applyCollisionTargetDecl := rfl
    have hCarrObj : erasedParameterCarrierType LCNF.ImpureType.object = false := rfl
    have hLetF : compileLetValue callerCtx letF = .ok papInstrs := by
      simp [compileLetValue, letF, letValueKind, checkedAbiKind, abiKind, abiKind?_object,
        callerCtx, hFindTarget, applyCollisionTargetDecl, compilePartialArguments,
        checkedDeclarationParameterKinds, checkedDeclarationParamKind, checkedAbiKind?,
        erasedOnlyParameter, hCarrObj, papInstrs,
        Bind.bind, Except.bind, pure, Except.pure]
      rfl
    have hLetR : compileLetValue callerCtx letR = .ok appInstrs := rfl
    exact lowerDecl_code_eq (code := callerCode)
      (params := [(⟨`x⟩, .uint32)])
      (collected := [(⟨`r⟩, .object), (⟨`f⟩, .object)])
      (refined := [(⟨`r⟩, .object), (⟨`f⟩, .object)])
      (resKind := .object)
      rfl rfl
      (by simp [callerCode, letF, letR, collectLocals, collectLocalKindInsertions,
        applyLocalKindInsertions, letValueKind, checkedAbiKind, abiKind, abiKind?_object,
        insertLocal, Bind.bind, Except.bind, pure, Except.pure])
      (by simp [callerCode, letF, letR, refineNamedCallLocalKinds,
        collectEffectiveLocalKindUpdates, applyEffectiveLocalKindUpdates,
        effectiveLetValueKind, letValueKind, checkedAbiKind, abiKind, abiKind?_object,
        Bind.bind, Except.bind, pure, Except.pure]; rfl)
      (compileCode_let (context := callerCtx) (decl := letF)
        (continuation := .let letR (.return ⟨`r⟩)) hLetF
        (compileCode_let (context := callerCtx) (decl := letR) (continuation := .return ⟨`r⟩)
          hLetR (compileCode_return (kind := .object) rfl)))
      rfl
  let fs : Array Fir.Wasm.Function := #[
    { name := `entry, params := #[(⟨`x⟩, .uint32)], results := #[.uint32], locals := #[],
      body := [.localGet ⟨`x⟩, .ret] },
    { name := applyName 1, params := #[(⟨`p⟩, .object)], results := #[.object], locals := #[],
      body := [.localGet ⟨`p⟩, .ret] },
    { name := `deadErasedTarget, params := #[(⟨`e⟩, .erased)], results := #[.tobject],
      locals := #[(⟨`u⟩, .tobject)],
      body := [.call (.runtime (.allocCtor unitCtor #[] .tobject)),
               .localSet ⟨`u⟩, .localGet ⟨`u⟩, .ret] },
    { name := `deadApplyCaller,
      params := #[(⟨`x⟩, .uint32)],
      results := #[.object], locals := #[(⟨`f⟩, .object), (⟨`r⟩, .object)], body := callerBody }]
  have hFuns : applyCollisionProgram.decls.filterMapM
      (lowerDeclWithClosureCandidates applyCollisionProgram #[] none) = .ok fs := by
    have hL : List.filterMapM
        (lowerDeclWithClosureCandidates applyCollisionProgram #[] none)
        [counterexampleEntryDecl, applyCollisionTargetDecl,
         applyCollisionErasedTargetDecl, applyCollisionCallerDecl] = .ok fs.toList := by
      simp only [List.filterMapM_cons, List.filterMapM_nil, hEntry, hTarget, hErased, hCaller,
        Bind.bind, Except.bind, pure, Except.pure, fs]
    change Array.filterMapM _
      ([counterexampleEntryDecl, applyCollisionTargetDecl,
        applyCollisionErasedTargetDecl, applyCollisionCallerDecl].toArray) = _
    rw [List.filterMapM_toArray, hL]
    rfl
  have hNotFresh :
      (applyFunctions applyCollisionProgram (none.getD applyCollisionProgram.decls) fs).all
        (fun function => (applyCollisionProgram.findDecl? function.name).isNone) = false := by
    decide +kernel
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter
  rw [hCache]
  simp only [Option.map_none, Bind.bind, Except.bind]
  rw [hFuns]
  dsimp only
  simp only [hNotFresh, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]

/-- Regression 3 (`NoApplyNameCollision`):
the historical `fir_apply.1` collision counterexample is `Accepted` and still
fails raw `Fir.Wasm.lower` with `CompileError.malformed`, and `WasmSupported` /
`SupportedEntries` now reject it at admission. -/
theorem applyNameCollision_rejected_by_wasmSupported :
    Accepted applyCollisionModule `entry ∧
    ¬ WasmSupported applyCollisionProgram ∧
    ¬ SupportedEntries applyCollisionProgram #[`entry] ∧
    Fir.Wasm.lower applyCollisionProgram =
      .error (.malformed "a declaration uses the name of a generated apply function") :=
  ⟨applyCollisionModule_accepted, applyCollisionProgram_not_supported,
    fun h => applyCollisionProgram_not_supported h.1, applyCollisionProgram_lower_error⟩

/-! ## Section 2: Core ABI, local-table, label, and runtime-op utilities -/

private theorem abiKind_refines_refl (k : AbiKind) : k.refines k = true := by
  cases k <;> rfl

private theorem abiKind_leanCompatible_refl (k : AbiKind) : k.leanCompatible k = true := by
  cases k <;> rfl

private theorem abiKind_leanCompatible_symm {a b : AbiKind}
    (h : a.leanCompatible b = true) : b.leanCompatible a = true := by
  cases a <;> cases b <;> simp_all [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike]

private theorem abiKind_leanCompatible_trans {a b c : AbiKind}
    (hab : a.leanCompatible b = true) (hbc : b.leanCompatible c = true) :
    a.leanCompatible c = true := by
  cases a <;> cases b <;> cases c <;>
    simp_all [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike]

private theorem abiKind_isObjectLike_leanCompatible_tobject {k : AbiKind}
    (h : k.isObjectLike = true) : k.leanCompatible .tobject = true := by
  cases k <;> simp_all [AbiKind.isObjectLike, AbiKind.leanCompatible, AbiKind.refines]

private theorem abiKind_isScalar_of_supportedScalarProjectionKind {k : AbiKind}
    (h : supportedScalarProjectionKind k = true) : k.isScalar = true := by
  cases k <;> simp_all [supportedScalarProjectionKind, AbiKind.isScalar]

private theorem abiKind_isScalar_of_supportedBoxScalarKind {k : AbiKind}
    (h : supportedBoxScalarKind k = true) : k.isScalar = true := by
  cases k <;> simp_all [supportedBoxScalarKind, supportedScalarProjectionKind, AbiKind.isScalar]

private theorem abiKind_isObjectLike_of_upstreamBoxResultKind {ty : Expr} {k : AbiKind}
    (hUp : upstreamBoxResultKind? ty = some k) : k.isObjectLike = true := by
  unfold upstreamBoxResultKind? at hUp
  have hBox : Lean.Compiler.LCNF.ImpureType.Lean.Expr.boxed ty = LCNF.ImpureType.object ∨
      Lean.Compiler.LCNF.ImpureType.Lean.Expr.boxed ty = LCNF.ImpureType.tagged ∨
      Lean.Compiler.LCNF.ImpureType.Lean.Expr.boxed ty = LCNF.ImpureType.tobject := by
    unfold Lean.Compiler.LCNF.ImpureType.Lean.Expr.boxed
    split <;> simp
  rcases hBox with h | h | h
  · rw [h, abiKind?_object] at hUp; cases hUp; rfl
  · rw [h, abiKind?_tagged] at hUp; cases hUp; rfl
  · rw [h, abiKind?_tobject] at hUp; cases hUp; rfl

private theorem boxResultKind_isObjectLike {ty : Expr} {declared : AbiKind}
    (h : declared.isObjectLike = true) : (boxResultKind ty declared).isObjectLike = true := by
  unfold boxResultKind
  split <;> first | rfl | exact h | (split <;> first | rfl | (split <;> first | rfl | exact h))

private theorem abiKind_eq_of_abiValueKind?_eq_some {ty : Expr} {k : AbiKind}
    (h : abiValueKind? ty = some k) : abiKind? ty = .ok (some k) ∧ checkedAbiKind ty = .ok k := by
  unfold abiValueKind? at h
  cases hEq : abiKind? ty with
  | error e => simp [hEq] at h
  | ok opt =>
      cases opt with
      | none => simp [hEq] at h
      | some k' =>
          simp [hEq] at h
          subst h
          exact ⟨rfl, by simp [checkedAbiKind, abiKind, hEq, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem checkedAbiKind?_of_abiTypeKnown {ty : Expr}
    (h : abiTypeKnown ty = true) :
    checkedAbiKind? ty = .ok (abiValueKind? ty) := by
  unfold abiTypeKnown at h
  unfold checkedAbiKind? abiValueKind?
  cases hEq : abiKind? ty with
  | error e => simp [hEq] at h
  | ok opt => rfl

private theorem joinParamAbiKind?_eq_checked {decl : LCNF.FunDecl .impure}
    {param : LCNF.Param .impure} {kind : AbiKind}
    (h : joinParamAbiKind? decl param = some kind) :
    checkedJoinParamKind decl param = .ok kind := by
  unfold joinParamAbiKind? at h
  cases hAbi : abiKind? param.type with
  | error e => simp [hAbi] at h
  | ok opt =>
      cases opt with
      | none => simp [hAbi] at h
      | some k =>
          simp only [hAbi] at h
          unfold checkedJoinParamKind checkedAbiKind abiKind
          rw [hAbi]
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          split at h <;> cases h <;> simp_all

private theorem findLocalKind?_append (left right : LocalKinds) (query : FVarId) :
    findLocalKind? (left ++ right) query =
      match findLocalKind? left query with
      | some kind => some kind
      | none => findLocalKind? right query := by
  induction left with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      by_cases same : candidate.name = query.name
      · simp [findLocalKind?, same]
      · simp [findLocalKind?, same, ih]

private theorem findLocalKind?_none_of_names_differ
    (locals : LocalKinds) (query : FVarId)
    (different : ∀ entry ∈ locals, entry.fst.name ≠ query.name) :
    findLocalKind? locals query = none := by
  induction locals with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      have h1 := different (candidate, kind) (by simp)
      have h2 : ∀ entry ∈ rest, entry.fst.name ≠ query.name :=
        fun e he => different e (by simp [he])
      simp [findLocalKind?, h1, ih h2]

private theorem findLocalKind?_reverse_of_names_nodup
    (locals : LocalKinds) (query : FVarId)
    (unique : (locals.map fun entry => entry.fst.name).Nodup) :
    findLocalKind? locals.reverse query = findLocalKind? locals query := by
  induction locals with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      have u := List.nodup_cons.mp unique
      by_cases h : candidate.name = query.name
      · rw [List.reverse_cons, findLocalKind?_append]
        have hNone : findLocalKind? rest.reverse query = none :=
          findLocalKind?_none_of_names_differ _ _ fun item hmem hEq =>
            u.1 (List.mem_map.mpr ⟨item, by simpa using hmem, hEq.trans h.symm⟩)
        simp [findLocalKind?, h, hNone]
      · rw [List.reverse_cons, findLocalKind?_append, ih u.2]
        have hF : (candidate.name == query.name) = false := beq_eq_false_iff_ne.mpr h
        cases hRest : findLocalKind? rest query <;> simp [findLocalKind?, hF, hRest]

private theorem list_nodup_reverse {α : Type} {xs : List α} (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have u := List.nodup_cons.mp h
      rw [List.reverse_cons, List.nodup_append]
      refine ⟨ih u.2, by simp, ?_⟩
      intro a ha b hb eq
      simp only [List.mem_singleton] at hb
      subst hb; subst eq
      exact u.1 (by simpa using ha)

-- Structural predicate over every `RuntimeOp` called anywhere in an instruction tree.
mutual

def InstrOps (P : RuntimeOp → Prop) : Instruction → Prop
  | .call (.runtime op) => P op
  | .block _ body | .loop _ body => InstrsOps P body
  | .ifElse t e => InstrsOps P t ∧ InstrsOps P e
  | _ => True

def InstrsOps (P : RuntimeOp → Prop) : List Instruction → Prop
  | [] => True
  | i :: rest => InstrOps P i ∧ InstrsOps P rest

end

private theorem instrsOps_append {P : RuntimeOp → Prop} {xs ys : List Instruction} :
    InstrsOps P (xs ++ ys) ↔ InstrsOps P xs ∧ InstrsOps P ys := by
  induction xs with
  | nil => simp [InstrsOps]
  | cons x rest ih =>
      simp only [List.cons_append, InstrsOps, ih, and_assoc]

private theorem instrsOps_mono {P Q : RuntimeOp → Prop}
    (h : ∀ op, P op → Q op) :
    (∀ i, InstrOps P i → InstrOps Q i) ∧ (∀ xs, InstrsOps P xs → InstrsOps Q xs) := by
  suffices ∀ n,
      (∀ i, sizeOf i ≤ n → InstrOps P i → InstrOps Q i) ∧
      (∀ xs, sizeOf xs ≤ n → InstrsOps P xs → InstrsOps Q xs) by
    exact ⟨fun i => (this (sizeOf i)).1 i (Nat.le_refl _),
           fun xs => (this (sizeOf xs)).2 xs (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
      refine ⟨fun i hi => by cases i <;> simp_all,
              fun xs hxs => by cases xs <;> simp_all⟩
  | succ n ih =>
      refine ⟨fun i hi hp => ?_, fun xs hxs hp => ?_⟩
      · cases i with
        | call target =>
            cases target with
            | declaration _ => trivial
            | runtime op => exact h op hp
        | block label body =>
            exact ih.2 body (by simp at hi; omega) hp
        | loop label body =>
            exact ih.2 body (by simp at hi; omega) hp
        | ifElse t e =>
            exact ⟨ih.2 t (by simp at hi; omega) hp.1, ih.2 e (by simp at hi; omega) hp.2⟩
        | _ => trivial
      · cases xs with
        | nil => trivial
        | cons x rest =>
            exact ⟨ih.1 x (by simp at hxs; omega) hp.1,
                   ih.2 rest (by simp at hxs; omega) hp.2⟩

private theorem collectLabels_append (xs ys : List Instruction) :
    collectLabels (xs ++ ys) = collectLabels xs ++ collectLabels ys := by
  rw [collectLabels_eq_flatMap, List.flatMap_append,
      ← collectLabels_eq_flatMap, ← collectLabels_eq_flatMap]

private theorem collectLabels_cons (x : Instruction) (xs : List Instruction) :
    collectLabels (x :: xs) = collectLabelsInstruction x ++ collectLabels xs := by
  rw [collectLabels_eq_flatMap, List.flatMap_cons, ← collectLabels_eq_flatMap]

private theorem collectLabels_nil : collectLabels [] = [] := by
  rw [collectLabels_eq_flatMap]; rfl

/-! ## Section 3: General local-table and binder-collection coverage -/

/-- Agreement between the flattened declaration-level local table and the
lexically scoped local table threaded by `supportedCodeWithJoins`. -/
def LocalKindsAgree (globalLocals scopedLocals : LocalKinds) : Prop :=
  ∀ x kind, findLocalKind? scopedLocals x = some kind →
    findLocalKind? globalLocals x = some kind

private theorem localKindsAgree_insert {globalLocals scopedLocals : LocalKinds}
    (hAgree : LocalKindsAgree globalLocals scopedLocals)
    {fvarId : FVarId} {kind : AbiKind}
    (hBound : findLocalKind? globalLocals fvarId = some kind) :
    LocalKindsAgree globalLocals (insertLocal scopedLocals fvarId kind) := by
  intro x k hFind
  rw [findLocalKind?_insertLocal] at hFind
  split at hFind
  · next hSame =>
    cases hFind
    have : ∀ (ls : LocalKinds), findLocalKind? ls x = findLocalKind? ls fvarId := by
      intro ls
      induction ls with
      | nil => rfl
      | cons e rest ih =>
        obtain ⟨c, ck⟩ := e
        simp [findLocalKind?, hSame, ih]
    rw [this globalLocals]
    exact hBound
  · exact hAgree x k hFind

private theorem letValueKind_and_effective_of_supported
    {program : ImpureProgram} {locals : LocalKinds} {decl : LCNF.LetDecl .impure}
    {kind : AbiKind}
    (hSup : supportedLetDeclKind? program locals decl = some kind) :
    (∃ rawKind, letValueKind decl = .ok rawKind) ∧
    effectiveLetValueKind program decl = .ok kind := by
  unfold supportedLetDeclKind? at hSup
  cases hDeclTy : abiValueKind? decl.type with
  | none => simp [hDeclTy] at hSup
  | some declared =>
      have ⟨hAbi, hChecked⟩ := abiKind_eq_of_abiValueKind?_eq_some hDeclTy
      simp only [hDeclTy, Bind.bind, Option.bind] at hSup
      cases hVal : decl.value with
      | lit literal =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          cases hSup
          refine ⟨⟨kind, ?_⟩, ?_⟩
          · simp [letValueKind, hVal, hChecked]
          · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                  Bind.bind, Except.bind, pure, Except.pure]
      | erased =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          rename_i hEq
          have hDec : declared = .erased := eq_of_beq hEq
          cases hSup; subst hDec
          refine ⟨⟨.erased, ?_⟩, ?_⟩
          · simp [letValueKind, hVal, pure, Except.pure]
          · simp [effectiveLetValueKind, letValueKind, hVal,
                  Bind.bind, Except.bind, pure, Except.pure]
      | proj _ _ _ h => nomatch h
      | const _ _ _ h => nomatch h
      | ctor info args =>
          simp only [hVal] at hSup
          cases hArgs : args.mapM (supportedArgKind? locals) with
          | none => simp [hArgs] at hSup
          | some kinds =>
              simp only [hArgs] at hSup
              split at hSup <;> try contradiction
              cases hSup
              refine ⟨⟨kind, ?_⟩, ?_⟩
              · simp [letValueKind, hVal, hChecked]
              · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                      Bind.bind, Except.bind, pure, Except.pure]
      | oproj idx objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? locals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              cases hSup
              refine ⟨⟨kind, ?_⟩, ?_⟩
              · simp [letValueKind, hVal, hChecked]
              · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                      Bind.bind, Except.bind, pure, Except.pure]
      | uproj idx objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? locals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              cases hSup
              refine ⟨⟨kind, ?_⟩, ?_⟩
              · simp [letValueKind, hVal, hChecked]
              · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                      Bind.bind, Except.bind, pure, Except.pure]
      | sproj w off objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? locals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              cases hSup
              refine ⟨⟨kind, ?_⟩, ?_⟩
              · simp [letValueKind, hVal, hChecked]
              · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                      Bind.bind, Except.bind, pure, Except.pure]
      | box ty scalarId =>
          simp only [hVal] at hSup
          cases hSc : findLocalKind? locals scalarId with
          | none => simp [hSc] at hSup
          | some scalarKind =>
              cases hAnn : abiValueKind? ty with
              | none => simp [hSc, hAnn] at hSup
              | some annKind =>
                  cases hUp : upstreamBoxResultKind? ty with
                  | none => simp [hSc, hAnn, hUp] at hSup
                  | some upKind =>
                      simp only [hSc, hAnn, hUp] at hSup
                      split at hSup <;> try contradiction
                      cases hSup
                      refine ⟨⟨boxResultKind ty declared, ?_⟩, ?_⟩
                      · simp [letValueKind, hVal, hChecked, Bind.bind, Except.bind, pure, Except.pure]
                      · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                              Bind.bind, Except.bind, pure, Except.pure]
      | unbox objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? locals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              cases hSup
              refine ⟨⟨kind, ?_⟩, ?_⟩
              · simp [letValueKind, hVal, hChecked]
              · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                      Bind.bind, Except.bind, pure, Except.pure]
      | isShared objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? locals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              cases hSup
              refine ⟨⟨kind, ?_⟩, ?_⟩
              · simp [letValueKind, hVal, hChecked]
              · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                      Bind.bind, Except.bind, pure, Except.pure]
      | reset n objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? locals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              cases hSup
              refine ⟨⟨.reuseToken, ?_⟩, ?_⟩
              · simp [letValueKind, hVal, pure, Except.pure]
              · simp [effectiveLetValueKind, letValueKind, hVal,
                      Bind.bind, Except.bind, pure, Except.pure]
      | reuse tokId info upd args =>
          simp only [hVal] at hSup
          cases hTok : findLocalKind? locals tokId with
          | none => simp [hTok] at hSup
          | some tokKind =>
              cases hArgs : args.mapM (supportedArgKind? locals) with
              | none => simp [hTok, hArgs] at hSup
              | some kinds =>
                  simp only [hTok, hArgs] at hSup
                  split at hSup <;> try contradiction
                  cases hSup
                  refine ⟨⟨kind, ?_⟩, ?_⟩
                  · simp [letValueKind, hVal, hChecked]
                  · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                          Bind.bind, Except.bind, pure, Except.pure]
      | pap name args =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          cases hSup
          refine ⟨⟨kind, ?_⟩, ?_⟩
          · simp [letValueKind, hVal, hChecked]
          · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                  Bind.bind, Except.bind, pure, Except.pure]
      | fvar closureId args =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          cases hSup
          refine ⟨⟨kind, ?_⟩, ?_⟩
          · simp [letValueKind, hVal, hChecked]
          · simp [effectiveLetValueKind, letValueKind, hVal, hChecked,
                  Bind.bind, Except.bind, pure, Except.pure]
      | fap name args =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          rename_i hCall
          unfold supportedNamedCall at hCall
          cases hFind : program.findDecl? name with
          | none => simp [hFind] at hCall
          | some target =>
              simp only [hFind] at hCall hSup
              cases hEff : effectiveDeclarationResultKind? target with
              | none => simp [hEff] at hSup
              | some resKind =>
                  simp only [hEff] at hSup
                  cases hSup
                  have hCompat : kind.leanCompatible declared = true := by
                    cases hTV : target.value <;>
                      cases hArgs : supportedDeclarationArgumentKinds? program locals target args <;>
                        simp only [hTV, hEff, hArgs, Bool.or_eq_true, Bool.and_eq_true] at hCall
                    · cases hCall
                    · rcases hCall.2 with hRef | ⟨_, hC⟩
                      · exact AbiKind.leanCompatible_of_refines hRef
                      · exact hC
                    · cases hCall
                    · rcases hCall.2 with hRef | ⟨_, hC⟩
                      · exact AbiKind.leanCompatible_of_refines hRef
                      · exact hC
                  refine ⟨⟨declared, ?_⟩, ?_⟩
                  · simp [letValueKind, hVal, hChecked]
                  · simp [effectiveLetValueKind, letValueKind, hVal, hChecked, hFind, hEff, hCompat,
                          Bind.bind, Except.bind, pure, Except.pure]

private theorem collectJoinParamKindInsertions_of_foldlM
    (decl : LCNF.FunDecl .impure) (params : List (LCNF.Param .impure))
    (locals bodyLocals : LocalKinds)
    (hFold : params.foldlM (fun ls p => do
      let k ← joinParamAbiKind? decl p
      some (insertLocal ls p.fvarId k)) locals = some bodyLocals) :
    ∃ rows, collectJoinParamKindInsertions decl params = .ok rows ∧
      ∀ p ∈ params, ∃ k, joinParamAbiKind? decl p = some k ∧ (p.fvarId, k) ∈ rows := by
  induction params generalizing locals with
  | nil =>
      exact ⟨[], rfl, fun _ h => by simp at h⟩
  | cons p rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Option.bind] at hFold
      cases hK : joinParamAbiKind? decl p with
      | none => simp [hK] at hFold
      | some k =>
          simp only [hK] at hFold
          obtain ⟨rows, hRows, hMem⟩ := ih (insertLocal locals p.fvarId k) hFold
          refine ⟨(p.fvarId, k) :: rows, ?_, ?_⟩
          · simp [collectJoinParamKindInsertions, joinParamAbiKind?_eq_checked hK, hRows,
                  Bind.bind, Except.bind, pure, Except.pure]
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨k, hK, by simp⟩
            · obtain ⟨kq, hKq, hIn⟩ := hMem q hq
              exact ⟨kq, hKq, List.mem_cons_of_mem _ hIn⟩

mutual

/-- Every supported code body succeeds in both `collectLocalKindInsertions` and
`collectEffectiveLocalKindUpdates`. -/
theorem collectLocals_and_effective_of_supported
    (program : ImpureProgram) (joins : JoinPoints) (locals : LocalKinds)
    (expectedResult : Option AbiKind) (facts : SupportedCaseFacts)
    (sharing : SupportedSharingFacts) (code : LCNF.Code .impure)
    (hSup : supportedCodeWithJoins program joins locals expectedResult facts sharing code = true) :
    (∃ insertions, collectLocalKindInsertions code = .ok insertions) ∧
    (∃ updates, collectEffectiveLocalKindUpdates program code = .ok updates) := by
  match code with
  | .let decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hKind : supportedLetDeclKind? program locals decl with
      | none => simp [hKind] at hSup
      | some kind =>
          simp only [hKind] at hSup
          obtain ⟨⟨rawKind, hRawK⟩, hEffK⟩ := letValueKind_and_effective_of_supported hKind
          obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
            collectLocals_and_effective_of_supported program joins
              (insertLocal locals decl.fvarId kind) expectedResult facts _ continuation hSup
          exact ⟨⟨(decl.fvarId, rawKind) :: ins, by
                    simp [collectLocalKindInsertions, hRawK, hIns,
                          Bind.bind, Except.bind, pure, Except.pure]⟩,
                 ⟨(decl.fvarId, kind) :: upd, by
                    simp [collectEffectiveLocalKindUpdates, hEffK, hUpd,
                          Bind.bind, Except.bind, pure, Except.pure]⟩⟩
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · next bodyLocals hFold =>
          simp only [Bool.and_eq_true] at hSup
          rw [← Array.foldlM_toList] at hFold
          obtain ⟨pRows, hPRows, _⟩ :=
            collectJoinParamKindInsertions_of_foldlM decl decl.params.toList locals bodyLocals hFold
          obtain ⟨⟨bIns, hBIns⟩, ⟨bUpd, hBUpd⟩⟩ :=
            collectLocals_and_effective_of_supported program ((decl.fvarId, decl) :: joins)
              bodyLocals (abiValueKind? decl.type) [] [] decl.value hSup.1.2
          obtain ⟨⟨cIns, hCIns⟩, ⟨cUpd, hCUpd⟩⟩ :=
            collectLocals_and_effective_of_supported program ((decl.fvarId, decl) :: joins)
              locals expectedResult facts sharing continuation hSup.2
          exact ⟨⟨pRows ++ bIns ++ cIns, by
                    simp [collectLocalKindInsertions, hPRows, hBIns, hCIns,
                          Bind.bind, Except.bind, pure, Except.pure]⟩,
                 ⟨bUpd ++ cUpd, by
                    simp [collectEffectiveLocalKindUpdates, hBUpd, hCUpd,
                          Bind.bind, Except.bind, pure, Except.pure]⟩⟩
      · cases hSup
  | .cases cases =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hAlts := hSup.2
      cases hDiscr : findLocalKind? locals cases.discr with
      | none => simp [hDiscr] at hAlts
      | some dk =>
          simp only [hDiscr] at hAlts
          cases hMode : supportedCaseDiscriminatorMode? dk with
          | none => simp [hMode] at hAlts
          | some mode =>
              simp only [hMode] at hAlts
              obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
                collectLocals_and_effective_of_supportedAlts program joins locals expectedResult
                  facts sharing mode cases.discr cases.alts.toList hAlts
              exact ⟨⟨ins, by simp [collectLocalKindInsertions, hIns]⟩,
                     ⟨upd, by simp [collectEffectiveLocalKindUpdates, hUpd]⟩⟩
  | .oset _ _ _ k =>
      simp only [supportedCodeWithJoins] at hSup
      have hK : supportedCodeWithJoins program joins locals expectedResult facts sharing k = true := by
        split at hSup
        · simp only [Bool.and_eq_true] at hSup; exact hSup.2
        · cases hSup
      obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
        collectLocals_and_effective_of_supported program joins locals expectedResult facts sharing k hK
      exact ⟨⟨ins, by simp [collectLocalKindInsertions, hIns]⟩,
             ⟨upd, by simp [collectEffectiveLocalKindUpdates, hUpd]⟩⟩
  | .uset _ _ _ k =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
        collectLocals_and_effective_of_supported program joins locals expectedResult facts sharing k hSup.2
      exact ⟨⟨ins, by simp [collectLocalKindInsertions, hIns]⟩,
             ⟨upd, by simp [collectEffectiveLocalKindUpdates, hUpd]⟩⟩
  | .sset _ _ _ _ _ k =>
      simp only [supportedCodeWithJoins] at hSup
      have hK : supportedCodeWithJoins program joins locals expectedResult facts sharing k = true := by
        split at hSup
        · simp only [Bool.and_eq_true] at hSup; exact hSup.2
        · cases hSup
      obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
        collectLocals_and_effective_of_supported program joins locals expectedResult facts sharing k hK
      exact ⟨⟨ins, by simp [collectLocalKindInsertions, hIns]⟩,
             ⟨upd, by simp [collectEffectiveLocalKindUpdates, hUpd]⟩⟩
  | .setTag _ _ k | .del _ k =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
        collectLocals_and_effective_of_supported program joins locals expectedResult facts sharing k hSup.2
      exact ⟨⟨ins, by simp [collectLocalKindInsertions, hIns]⟩,
             ⟨upd, by simp [collectEffectiveLocalKindUpdates, hUpd]⟩⟩
  | .inc _ _ _ p k | .dec _ _ _ p _ k =>
      simp only [supportedCodeWithJoins] at hSup
      have hK : supportedCodeWithJoins program joins locals expectedResult facts sharing k = true := by
        cases p <;> simp_all
      obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
        collectLocals_and_effective_of_supported program joins locals expectedResult facts sharing k hK
      exact ⟨⟨ins, by simp [collectLocalKindInsertions, hIns]⟩,
             ⟨upd, by simp [collectEffectiveLocalKindUpdates, hUpd]⟩⟩
  | .jmp _ _ | .return _ | .unreach _ =>
      exact ⟨⟨[], by simp [collectLocalKindInsertions]⟩,
             ⟨[], by simp [collectEffectiveLocalKindUpdates]⟩⟩
termination_by sizeOf code
decreasing_by
  all_goals simp_wf <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

theorem collectLocals_and_effective_of_supportedAlts
    (program : ImpureProgram) (joins : JoinPoints) (locals : LocalKinds)
    (expectedResult : Option AbiKind) (facts : SupportedCaseFacts)
    (sharing : SupportedSharingFacts) (mode : CaseDiscriminatorMode) (discr : FVarId)
    (alts : List (LCNF.Alt .impure))
    (hSup : supportedAltsWithJoins program joins locals expectedResult facts sharing mode discr alts = true) :
    (∃ insertions, collectLocalKindInsertionsAlts alts = .ok insertions) ∧
    (∃ updates, collectEffectiveLocalKindUpdatesAlts program alts = .ok updates) := by
  match alts with
  | [] =>
      exact ⟨⟨[], by simp [collectLocalKindInsertionsAlts]⟩,
             ⟨[], by simp [collectEffectiveLocalKindUpdatesAlts]⟩⟩
  | .ctorAlt info code :: rest =>
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      obtain ⟨⟨cIns, hCIns⟩, ⟨cUpd, hCUpd⟩⟩ :=
        collectLocals_and_effective_of_supported program joins locals expectedResult
          (insertSupportedCaseFact facts discr info.cidx) sharing code hSup.1.2
      obtain ⟨⟨rIns, hRIns⟩, ⟨rUpd, hRUpd⟩⟩ :=
        collectLocals_and_effective_of_supportedAlts program joins locals expectedResult
          facts sharing mode discr rest hSup.2
      exact ⟨⟨cIns ++ rIns, by
                simp [collectLocalKindInsertionsAlts, LCNF.Alt.getCode, hCIns, hRIns,
                      Bind.bind, Except.bind, pure, Except.pure]⟩,
             ⟨cUpd ++ rUpd, by
                simp [collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode, hCUpd, hRUpd,
                      Bind.bind, Except.bind, pure, Except.pure]⟩⟩
  | .default code :: rest =>
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      obtain ⟨⟨cIns, hCIns⟩, ⟨cUpd, hCUpd⟩⟩ :=
        collectLocals_and_effective_of_supported program joins locals expectedResult
          (eraseSupportedCaseFact facts discr) sharing code hSup.1
      obtain ⟨⟨rIns, hRIns⟩, ⟨rUpd, hRUpd⟩⟩ :=
        collectLocals_and_effective_of_supportedAlts program joins locals expectedResult
          facts sharing mode discr rest hSup.2
      exact ⟨⟨cIns ++ rIns, by
                simp [collectLocalKindInsertionsAlts, LCNF.Alt.getCode, hCIns, hRIns,
                      Bind.bind, Except.bind, pure, Except.pure]⟩,
             ⟨cUpd ++ rUpd, by
                simp [collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode, hCUpd, hRUpd,
                      Bind.bind, Except.bind, pure, Except.pure]⟩⟩
  | .alt _ _ _ h :: _ => nomatch h
termination_by sizeOf alts
decreasing_by all_goals simp_wf <;> omega

end

/-- Every local row in `refined` (computed from `insertions` and `updates` of a
hygienic body) is preserved with its exact kind in `params.reverse ++ refined.reverse`. -/
private theorem declLocalKinds_of_refined
    (params collected refined : LocalKinds) (code : LCNF.Code .impure)
    (insertions updates : List (FVarId × AbiKind))
    (hRaw : collectLocalKindInsertions code = .ok insertions)
    (hEff : collectEffectiveLocalKindUpdates program code = .ok updates)
    (hCol : collected = applyLocalKindInsertions [] insertions)
    (hRef : refined = applyEffectiveLocalKindUpdates collected updates)
    (hCross : ∀ row ∈ params, ∀ b ∈ ImpureHygiene.codeBinders code, row.fst.name ≠ b.name)
    (hCodeHyg : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders code)) :
    (∀ x k, (x, k) ∈ updates →
      findLocalKind? (params.reverse ++ refined.reverse) x = some k) ∧
    (∀ x k, (x, k) ∈ insertions → (∀ u ∈ updates, u.fst.name ≠ x.name) →
      findLocalKind? (params.reverse ++ refined.reverse) x = some k) := by
  have hRefUnique : (refined.map fun row => row.fst.name).Nodup := by
    rw [hRef, applyEffectiveLocalKindUpdates_names, hCol]
    exact applyLocalKindInsertions_names_nodup [] insertions (by simp)
  have hRawSub := collectLocalKindInsertions_names_sublist code insertions hRaw
  have hEffSub := collectEffectiveLocalKindUpdates_names_sublist program code insertions updates hRaw hEff
  have hRawUnique : (insertions.map Prod.fst).Pairwise fun a b => a.name ≠ b.name :=
    List.Pairwise.sublist hRawSub hCodeHyg
  have hParamsNone : ∀ x, x ∈ ImpureHygiene.codeBinders code →
      findLocalKind? params.reverse x = none := by
    intro x hx
    exact findLocalKind?_none_of_names_differ params.reverse x fun row hRow =>
      hCross row (by simpa using hRow) x hx
  constructor
  · intro x k hMem
    have hCodeMem : x ∈ ImpureHygiene.codeBinders code :=
      (hEffSub.trans hRawSub).mem (List.mem_map.mpr ⟨(x, k), hMem, rfl⟩)
    rw [findLocalKind?_append, hParamsNone x hCodeMem,
        findLocalKind?_reverse_of_names_nodup refined x hRefUnique, hRef, hCol]
    exact findLocalKind?_of_collected_effective_mem program code [] insertions updates
      hRaw hEff hCodeHyg x k hMem
  · intro x k hMem hAvoid
    have hCodeMem : x ∈ ImpureHygiene.codeBinders code :=
      hRawSub.mem (List.mem_map.mpr ⟨(x, k), hMem, rfl⟩)
    rw [findLocalKind?_append, hParamsNone x hCodeMem,
        findLocalKind?_reverse_of_names_nodup refined x hRefUnique, hRef, hCol,
        findLocalKind?_applyEffectiveLocalKindUpdates_of_avoids _ updates x hAvoid]
    exact findLocalKind?_applyLocalKindInsertions_of_mem [] insertions x k hRawUnique hMem

/-! ## Section 4: General compilation coverage (`compileLetValue`, `compileJump`, `compileCode`, `lower`) -/

/-- Every runtime operation emitted by general lowering is ABI-well-formed and
is never the unsupported legacy `.closureApply` op. -/
def GoodRuntimeOp (op : RuntimeOp) : Prop :=
  op.abiWellFormed = true ∧ op.isClosure = false

private theorem addUniqueName_mem {names : Array Name} {x y : Name} :
    x ∈ addUniqueName names y ↔ x ∈ names ∨ x = y := by
  unfold addUniqueName
  split
  · next h =>
      have hy : y ∈ names := by simpa using h
      constructor
      · intro hx; exact Or.inl hx
      · rintro (hx | rfl); exact hx; exact hy
  · simp [Array.mem_push]

private theorem list_mapM_option_length {α β : Type} (f : α → Option β)
    (xs : List α) (ys : List β) (hm : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases hm; rfl
  | cons x r ih =>
      simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hm
      cases hx : f x with
      | none => simp [hx] at hm
      | some y =>
          cases hr : r.mapM f with
          | none => simp [hx, hr] at hm
          | some yr => simp [hx, hr] at hm; subst hm; simp [ih yr hr]

private theorem array_mapM_option_size {α β : Type} (f : α → Option β)
    (xs : Array α) (ys : Array β) (hm : xs.mapM f = some ys) : ys.size = xs.size := by
  have hL : xs.toList.mapM f = some ys.toList := by
    have := congrArg (Option.map Array.toList) hm
    simpa [← Array.toList_mapM] using this
  simpa using list_mapM_option_length f xs.toList ys.toList hL

private theorem addUniqueName_nodup {names : Array Name} (y : Name)
    (h : names.toList.Nodup) : (addUniqueName names y).toList.Nodup := by
  unfold addUniqueName
  split
  · exact h
  · next hNot =>
      have hNotMem : y ∉ names.toList := by
        intro hMem
        apply hNot
        simpa using hMem
      rw [Array.toList_push, List.nodup_append]
      exact ⟨h, by simp, fun a ha b hb hEq => by
        simp only [List.mem_singleton] at hb
        subst hb; subst hEq; exact hNotMem ha⟩

mutual

/-- Syntactic witness that `name` appears in a nullary `.fap name #[]` inside `code`. -/
def HasNullaryFap (name : Name) : LCNF.Code .impure → Prop
  | .let decl continuation =>
      (∃ args, decl.value = .fap name args ∧ args.isEmpty = true) ∨
        HasNullaryFap name continuation
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      HasNullaryFap name decl.value ∨ HasNullaryFap name continuation
  | .cases cases => HasNullaryFapAlts name cases.alts.toList
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k =>
      HasNullaryFap name k
  | .jmp _ _ | .return _ | .unreach _ => False
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

def HasNullaryFapAlts (name : Name) : List (LCNF.Alt .impure) → Prop
  | [] => False
  | .ctorAlt _ code :: rest | .default code :: rest =>
      HasNullaryFap name code ∨ HasNullaryFapAlts name rest
  | .alt _ _ _ h :: _ => nomatch h
termination_by alts => sizeOf alts
decreasing_by all_goals simp_wf <;> omega

end

private theorem collectCachedCallsCode_eq_foldl_toList
    (acc : Array Name) (cases : LCNF.Cases .impure) :
    collectCachedCallsCode acc (.cases cases) =
      cases.alts.toList.foldl collectCachedCallsAlt acc := by
  rw [collectCachedCallsCode]
  rw [← Array.foldl_toList]
  have h1 : ∀ (xs : List (LCNF.Alt .impure)) (h : ∀ a ∈ xs, a ∈ cases.alts) (init : Array Name),
      (xs.pmap Subtype.mk h).foldl (fun acc alt => collectCachedCallsAlt acc alt.val) init =
        xs.foldl collectCachedCallsAlt init := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons a rest ih =>
        intro h init
        simp only [List.pmap, List.foldl_cons]
        exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (collectCachedCallsAlt init a)
  simp

private theorem collectCachedCalls_iff_and_nodup :
    (∀ (code : LCNF.Code .impure) (acc : Array Name),
      (∀ x, x ∈ collectCachedCallsCode acc code ↔ x ∈ acc ∨ HasNullaryFap x code) ∧
      (acc.toList.Nodup → (collectCachedCallsCode acc code).toList.Nodup)) ∧
    (∀ (alt : LCNF.Alt .impure) (acc : Array Name),
      (∀ x, x ∈ collectCachedCallsAlt acc alt ↔
        x ∈ acc ∨ match alt with
          | .ctorAlt _ c | .default c => HasNullaryFap x c
          | .alt _ _ _ h => nomatch h) ∧
      (acc.toList.Nodup → (collectCachedCallsAlt acc alt).toList.Nodup)) := by
  suffices ∀ n,
      (∀ (code : LCNF.Code .impure), sizeOf code ≤ n → ∀ acc,
        (∀ x, x ∈ collectCachedCallsCode acc code ↔ x ∈ acc ∨ HasNullaryFap x code) ∧
        (acc.toList.Nodup → (collectCachedCallsCode acc code).toList.Nodup)) ∧
      (∀ (alt : LCNF.Alt .impure), sizeOf alt ≤ n → ∀ acc,
        (∀ x, x ∈ collectCachedCallsAlt acc alt ↔
          x ∈ acc ∨ match alt with
            | .ctorAlt _ c | .default c => HasNullaryFap x c
            | .alt _ _ _ h => nomatch h) ∧
        (acc.toList.Nodup → (collectCachedCallsAlt acc alt).toList.Nodup)) by
    exact ⟨fun code acc => (this (sizeOf code)).1 code (Nat.le_refl _) acc,
           fun alt acc => (this (sizeOf alt)).2 alt (Nat.le_refl _) acc⟩
  intro n
  induction n with
  | zero =>
      refine ⟨fun code h => by cases code <;> simp_all,
              fun alt h => by cases alt <;> simp_all⟩
  | succ n ih =>
      constructor
      · intro code hSz acc
        match code with
        | .let decl continuation =>
            have hContSz : sizeOf continuation ≤ n := by simp at hSz; omega
            let acc' := match decl.value with
              | .fap name args => if args.isEmpty then addUniqueName acc name else acc
              | _ => acc
            have hC := ih.1 continuation hContSz acc'
            have hAcc'Mem : ∀ x, x ∈ acc' ↔
                x ∈ acc ∨ (∃ args, decl.value = .fap x args ∧ args.isEmpty = true) := by
              intro x
              dsimp only [acc']
              cases hV : decl.value with
              | fap name args =>
                  by_cases hE : args.isEmpty = true
                  · simp only [hE, ↓reduceIte, addUniqueName_mem]
                    constructor
                    · rintro (hx | rfl); exact Or.inl hx; exact Or.inr ⟨args, rfl, hE⟩
                    · rintro (hx | ⟨args', hEq, _⟩)
                      · exact Or.inl hx
                      · cases hEq; exact Or.inr rfl
                  · simp only [hE, Bool.false_eq_true, ↓reduceIte]
                    constructor
                    · exact Or.inl
                    · rintro (hx | ⟨args', hEq, hE'⟩)
                      · exact hx
                      · cases hEq; exact False.elim (hE hE')
              | lit _ | erased | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
              | pap _ _ | fvar _ _ | reset _ _ | reuse _ _ _ _ | box _ _ | unbox _ | isShared _ =>
                  simp
              | proj _ _ _ h | const _ _ _ h => nomatch h
            have hAcc'Nodup : acc.toList.Nodup → acc'.toList.Nodup := by
              intro hNd
              dsimp only [acc']
              cases decl.value with
              | fap name args =>
                  by_cases hE : args.isEmpty = true
                  · simp only [hE, ↓reduceIte]; exact addUniqueName_nodup name hNd
                  · simp only [hE, Bool.false_eq_true, ↓reduceIte]; exact hNd
              | _ => exact hNd
            constructor
            · intro x
              rw [collectCachedCallsCode]
              change x ∈ collectCachedCallsCode acc' continuation ↔ _
              rw [hC.1 x, hAcc'Mem x, HasNullaryFap]
              exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
                     fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
            · intro hNd
              rw [collectCachedCallsCode]
              exact hC.2 (hAcc'Nodup hNd)
        | .fun _ _ h => nomatch h
        | .jp decl continuation =>
            have hValSz : sizeOf decl.value ≤ n := by
              have := directErased_funDeclValue_sizeOf_lt decl continuation; omega
            have hContSz : sizeOf continuation ≤ n := by simp at hSz; omega
            have hV := ih.1 decl.value hValSz acc
            have hC := ih.1 continuation hContSz (collectCachedCallsCode acc decl.value)
            constructor
            · intro x
              rw [collectCachedCallsCode, hC.1 x, hV.1 x, HasNullaryFap]
              exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
                     fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
            · intro hNd
              rw [collectCachedCallsCode]
              exact hC.2 (hV.2 hNd)
        | .cases cases =>
            have hFold : ∀ (alts : List (LCNF.Alt .impure)),
                (∀ a ∈ alts, sizeOf a ≤ n) →
                ∀ init,
                  (∀ x, x ∈ alts.foldl collectCachedCallsAlt init ↔
                    x ∈ init ∨ HasNullaryFapAlts x alts) ∧
                  (init.toList.Nodup → (alts.foldl collectCachedCallsAlt init).toList.Nodup) := by
              intro alts
              induction alts with
              | nil =>
                  intro _ init
                  exact ⟨fun x => by simp [HasNullaryFapAlts], fun h => h⟩
              | cons a rest ihA =>
                  intro hASz init
                  have hA := ih.2 a (hASz a (by simp)) init
                  have hR := ihA (fun b hb => hASz b (by simp [hb])) (collectCachedCallsAlt init a)
                  constructor
                  · intro x
                    simp only [List.foldl_cons]
                    rw [hR.1 x, hA.1 x]
                    cases a with
                    | ctorAlt _ c =>
                        rw [HasNullaryFapAlts]
                        exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
                               fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
                    | default c =>
                        rw [HasNullaryFapAlts]
                        exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
                               fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
                    | alt _ _ _ h => nomatch h
                  · intro hNd
                    simp only [List.foldl_cons]
                    exact hR.2 (hA.2 hNd)
            have hAltSz : ∀ a ∈ cases.alts.toList, sizeOf a ≤ n := by
              intro a ha
              have h1 := List.sizeOf_lt_of_mem ha
              have h2 := directErased_caseAlts_sizeOf_lt cases
              omega
            have hRes := hFold cases.alts.toList hAltSz acc
            rw [collectCachedCallsCode_eq_foldl_toList]
            exact ⟨fun x => by rw [hRes.1 x, HasNullaryFap], hRes.2⟩
        | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
        | .setTag _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k =>
            have hKSz : sizeOf k ≤ n := by simp at hSz; omega
            have hK := ih.1 k hKSz acc
            exact ⟨fun x => by rw [collectCachedCallsCode, HasNullaryFap]; exact hK.1 x,
                   fun hNd => by rw [collectCachedCallsCode]; exact hK.2 hNd⟩
        | .jmp _ _ | .return _ | .unreach _ =>
            exact ⟨fun x => by rw [collectCachedCallsCode, HasNullaryFap]; simp,
                   fun hNd => by rw [collectCachedCallsCode]; exact hNd⟩
      · intro alt hSz acc
        match alt with
        | .ctorAlt _ c | .default c =>
            have hCSz : sizeOf c ≤ n := by simp at hSz; omega
            have hC := ih.1 c hCSz acc
            exact ⟨fun x => by rw [collectCachedCallsAlt]; exact hC.1 x,
                   fun hNd => by rw [collectCachedCallsAlt]; exact hC.2 hNd⟩
        | .alt _ _ _ h => nomatch h

private theorem cachedDeclarationNames_spec (program : ImpureProgram) :
    (∀ name, name ∈ cachedDeclarationNames program ↔
      ∃ decl ∈ program.decls, ∃ code, decl.value = .code code ∧ HasNullaryFap name code) ∧
    (cachedDeclarationNames program).toList.Nodup := by
  have go : ∀ (decls : List (LCNF.Decl .impure)) (acc : Array Name),
      (∀ name, name ∈ decls.foldl (fun names decl =>
          match decl.value with
          | .code code => collectCachedCallsCode names code
          | .extern _ => names) acc ↔
        name ∈ acc ∨ ∃ decl ∈ decls, ∃ code, decl.value = .code code ∧ HasNullaryFap name code) ∧
      (acc.toList.Nodup → (decls.foldl (fun names decl =>
          match decl.value with
          | .code code => collectCachedCallsCode names code
          | .extern _ => names) acc).toList.Nodup) := by
    intro decls
    induction decls with
    | nil =>
        intro acc
        exact ⟨fun _ => by simp, fun h => h⟩
    | cons d rest ih =>
        intro acc
        cases hV : d.value with
        | extern _ =>
            have hR := ih acc
            constructor
            · intro name
              simp only [List.foldl_cons, hV]
              rw [hR.1 name]
              constructor
              · rintro (ha | ⟨d', hd', c, hc, hf⟩)
                · exact Or.inl ha
                · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', c, hc, hf⟩
              · rintro (ha | ⟨d', hd', c, hc, hf⟩)
                · exact Or.inl ha
                · rcases List.mem_cons.mp hd' with rfl | hd'
                  · rw [hV] at hc; cases hc
                  · exact Or.inr ⟨d', hd', c, hc, hf⟩
            · intro hNd
              simp only [List.foldl_cons, hV]
              exact hR.2 hNd
        | code code =>
            have hC := collectCachedCalls_iff_and_nodup.1 code acc
            have hR := ih (collectCachedCallsCode acc code)
            constructor
            · intro name
              simp only [List.foldl_cons, hV]
              rw [hR.1 name, hC.1 name]
              constructor
              · rintro ((ha | hf) | ⟨d', hd', c, hc, hf'⟩)
                · exact Or.inl ha
                · exact Or.inr ⟨d, List.mem_cons_self, code, hV, hf⟩
                · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', c, hc, hf'⟩
              · rintro (ha | ⟨d', hd', c, hc, hf⟩)
                · exact Or.inl (Or.inl ha)
                · rcases List.mem_cons.mp hd' with rfl | hd'
                  · rw [hV] at hc; cases hc; exact Or.inl (Or.inr hf)
                  · exact Or.inr ⟨d', hd', c, hc, hf⟩
            · intro hNd
              simp only [List.foldl_cons, hV]
              exact hR.2 (hC.2 hNd)
  unfold cachedDeclarationNames
  rw [← Array.foldl_toList]
  have h := go program.decls.toList #[]
  refine ⟨fun name => ?_, h.2 (by simp)⟩
  refine (h.1 name).trans ?_
  simp [Array.mem_toList_iff]

/-- Every `WasmSupported` program satisfies `NoApplyNameCollision`. -/
theorem noApplyNameCollision_of_wasmSupported
    {program : ImpureProgram} (hSup : WasmSupported program) :
    NoApplyNameCollision program := by
  intro decl hMem
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  have hDecl := (Array.all_eq_true'.mp hSup.1.1) decl hMem
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  exact eq_of_beq hDecl.2.1.1.2

mutual

private theorem directErasedJumpsCode_of_supported
    {program : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {code : LCNF.Code .impure}
    (hSup : supportedCodeWithJoins program joins locals expectedResult facts sharing code = true) :
    DirectErasedJumpsCode program joins locals code := by
  match code with
  | .let decl continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins] at hSup
      cases hKind : supportedLetDeclKind? program locals decl with
      | none => simp [hKind] at hSup
      | some kind =>
          simp only [hKind] at hSup ⊢
          exact directErasedJumpsCode_of_supported hSup
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      dsimp only
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · rename_i bodyLocals hFold
        simp only [Bool.and_eq_true] at hSup
        rw [hFold]
        exact ⟨directErasedJumpsCode_of_supported hSup.1.2,
          directErasedJumpsCode_of_supported hSup.2⟩
      · cases hSup
  | .jmp fvarId args =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins] at hSup
      cases hFind : findJoinPoint? joins fvarId with
      | none => simp [hFind] at hSup
      | some decl =>
          simp only [hFind, Bool.and_eq_true] at hSup ⊢
          intro param arg hMem hObj fv hArg hEr
          have hJmp := hSup.2
          unfold supportedJumpArgs at hJmp
          simp only [Bool.and_eq_true] at hJmp
          have hPair := (Array.all_eq_true'.mp hJmp.2) (param, arg) hMem
          subst hArg
          simp [hObj, supportedArgKind?, hEr, AbiKind.leanCompatible, AbiKind.refines,
            AbiKind.isObjectLike] at hPair
  | .cases cases =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hAlts := hSup.2
      cases hD : findLocalKind? locals cases.discr with
      | none => simp [hD] at hAlts
      | some dk =>
          simp only [hD] at hAlts
          cases hM : supportedCaseDiscriminatorMode? dk with
          | none => simp [hM] at hAlts
          | some mode =>
              simp only [hM] at hAlts
              exact directErasedJumpsAlts_of_supported hAlts
  | .oset objId _ arg continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins] at hSup
      cases hO : findLocalKind? locals objId with
      | none => simp [hO] at hSup
      | some ok =>
          cases ok <;> try (simp [hO] at hSup)
          cases hA : supportedArgKind? locals arg with
          | none => simp [hA] at hSup
          | some _ =>
              simp only [hA, Bool.and_eq_true] at hSup
              exact directErasedJumpsCode_of_supported hSup.2
  | .uset _ _ _ continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      exact directErasedJumpsCode_of_supported hSup.2
  | .sset objId _ _ fieldId ty continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins] at hSup
      cases hO : findLocalKind? locals objId with
      | none => simp [hO] at hSup
      | some ok =>
          cases ok <;> try (simp [hO] at hSup)
          cases hF : findLocalKind? locals fieldId with
          | none => simp [hF] at hSup
          | some _ =>
              cases hA : abiValueKind? ty with
              | none => simp [hF, hA] at hSup
              | some _ =>
                  simp only [hF, hA, Bool.and_eq_true] at hSup
                  exact directErasedJumpsCode_of_supported hSup.2
  | .setTag _ _ continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      exact directErasedJumpsCode_of_supported hSup.2
  | .inc _ _ _ persistent continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          exact directErasedJumpsCode_of_supported hSup
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact directErasedJumpsCode_of_supported hSup.2
  | .dec _ _ _ persistent _ continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          exact directErasedJumpsCode_of_supported hSup
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact directErasedJumpsCode_of_supported hSup.2
  | .del _ continuation =>
      rw [DirectErasedJumpsCode.eq_def]
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      exact directErasedJumpsCode_of_supported hSup.2
  | .return _ | .unreach _ =>
      rw [DirectErasedJumpsCode.eq_def]; trivial
termination_by sizeOf code
decreasing_by
  all_goals simp_wf <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

private theorem directErasedJumpsAlts_of_supported
    {program : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {mode : CaseDiscriminatorMode} {discr : FVarId}
    {alts : List (LCNF.Alt .impure)}
    (hSup : supportedAltsWithJoins program joins locals expectedResult facts sharing
      mode discr alts = true) :
    DirectErasedJumpsAlts program joins locals alts := by
  match alts with
  | [] => rw [DirectErasedJumpsAlts.eq_def]; trivial
  | .ctorAlt _ code :: rest =>
      rw [DirectErasedJumpsAlts.eq_def]
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      exact ⟨directErasedJumpsCode_of_supported hSup.1.2,
        directErasedJumpsAlts_of_supported hSup.2⟩
  | .default code :: rest =>
      rw [DirectErasedJumpsAlts.eq_def]
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      exact ⟨directErasedJumpsCode_of_supported hSup.1,
        directErasedJumpsAlts_of_supported hSup.2⟩
  | .alt _ _ _ h :: _ => nomatch h
termination_by sizeOf alts
decreasing_by all_goals simp_wf <;> omega

end

/-- Every `WasmSupported` program satisfies `DirectErasedJumpsProgram`. -/
theorem directErasedJumpsProgram_of_wasmSupported
    {program : ImpureProgram} (hSup : WasmSupported program) :
    DirectErasedJumpsProgram program := by
  intro decl hMem
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  have hDecl := (Array.all_eq_true'.mp hSup.1.1) decl hMem
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  cases hVal : decl.value with
  | extern _ => trivial
  | code code =>
      intro locals hParams
      have hBody := hDecl.2.2
      simp only [hParams, hVal, supportedCode] at hBody
      exact directErasedJumpsCode_of_supported hBody

mutual

private theorem hasNullaryFap_not_erased_of_supported
    {program : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {code : LCNF.Code .impure} {name : Name}
    (hSup : supportedCodeWithJoins program joins locals expectedResult facts sharing code = true)
    (hFap : HasNullaryFap name code) :
    ∀ target, program.findDecl? name = some target →
      effectiveDeclarationResultKind? target ≠ some .erased := by
  match code with
  | .let decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hKind : supportedLetDeclKind? program locals decl with
      | none => simp [hKind] at hSup
      | some kind =>
          simp only [hKind] at hSup
          rw [HasNullaryFap] at hFap
          rcases hFap with ⟨args, hVal, hEmpty⟩ | hCont
          · intro target hFind hEr
            unfold supportedLetDeclKind? at hKind
            rw [hVal] at hKind
            cases hDecl : abiValueKind? decl.type with
            | none => simp [hDecl] at hKind
            | some dk =>
                simp only [hDecl] at hKind
                unfold supportedNamedCall at hKind
                rw [hFind] at hKind
                cases hTV : target.value <;>
                  cases hArgs : supportedDeclarationArgumentKinds? program locals target args <;>
                    simp [hTV, hEr, hArgs, hEmpty] at hKind
          · exact hasNullaryFap_not_erased_of_supported hSup hCont
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · simp only [Bool.and_eq_true] at hSup
        rw [HasNullaryFap] at hFap
        rcases hFap with hB | hC
        · exact hasNullaryFap_not_erased_of_supported hSup.1.2 hB
        · exact hasNullaryFap_not_erased_of_supported hSup.2 hC
      · cases hSup
  | .cases cases =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hAlts := hSup.2
      cases hD : findLocalKind? locals cases.discr with
      | none => simp [hD] at hAlts
      | some dk =>
          simp only [hD] at hAlts
          cases hM : supportedCaseDiscriminatorMode? dk with
          | none => simp [hM] at hAlts
          | some mode =>
              simp only [hM] at hAlts
              rw [HasNullaryFap] at hFap
              exact hasNullaryFapAlts_not_erased_of_supported hAlts hFap
  | .oset objId _ arg continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hO : findLocalKind? locals objId with
      | none => simp [hO] at hSup
      | some ok =>
          cases ok <;> try (simp [hO] at hSup)
          cases hA : supportedArgKind? locals arg with
          | none => simp [hA] at hSup
          | some _ =>
              simp only [hA, Bool.and_eq_true] at hSup
              rw [HasNullaryFap] at hFap
              exact hasNullaryFap_not_erased_of_supported hSup.2 hFap
  | .uset _ _ _ continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFap] at hFap
      exact hasNullaryFap_not_erased_of_supported hSup.2 hFap
  | .sset objId _ _ fieldId ty continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hO : findLocalKind? locals objId with
      | none => simp [hO] at hSup
      | some ok =>
          cases ok <;> try (simp [hO] at hSup)
          cases hF : findLocalKind? locals fieldId with
          | none => simp [hF] at hSup
          | some _ =>
              cases hA : abiValueKind? ty with
              | none => simp [hF, hA] at hSup
              | some _ =>
                  simp only [hF, hA, Bool.and_eq_true] at hSup
                  rw [HasNullaryFap] at hFap
                  exact hasNullaryFap_not_erased_of_supported hSup.2 hFap
  | .setTag _ _ continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFap] at hFap
      exact hasNullaryFap_not_erased_of_supported hSup.2 hFap
  | .inc _ _ _ persistent continuation =>
      rw [HasNullaryFap] at hFap
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          exact hasNullaryFap_not_erased_of_supported hSup hFap
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact hasNullaryFap_not_erased_of_supported hSup.2 hFap
  | .dec _ _ _ persistent _ continuation =>
      rw [HasNullaryFap] at hFap
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          exact hasNullaryFap_not_erased_of_supported hSup hFap
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact hasNullaryFap_not_erased_of_supported hSup.2 hFap
  | .del _ continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFap] at hFap
      exact hasNullaryFap_not_erased_of_supported hSup.2 hFap
  | .jmp _ _ | .return _ | .unreach _ =>
      rw [HasNullaryFap] at hFap; cases hFap
termination_by sizeOf code
decreasing_by
  all_goals simp_wf <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

private theorem hasNullaryFapAlts_not_erased_of_supported
    {program : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {mode : CaseDiscriminatorMode} {discr : FVarId}
    {alts : List (LCNF.Alt .impure)} {name : Name}
    (hSup : supportedAltsWithJoins program joins locals expectedResult facts sharing
      mode discr alts = true)
    (hFap : HasNullaryFapAlts name alts) :
    ∀ target, program.findDecl? name = some target →
      effectiveDeclarationResultKind? target ≠ some .erased := by
  match alts with
  | [] => rw [HasNullaryFapAlts] at hFap; cases hFap
  | .ctorAlt _ code :: rest =>
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFapAlts] at hFap
      rcases hFap with hC | hR
      · exact hasNullaryFap_not_erased_of_supported hSup.1.2 hC
      · exact hasNullaryFapAlts_not_erased_of_supported hSup.2 hR
  | .default code :: rest =>
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFapAlts] at hFap
      rcases hFap with hC | hR
      · exact hasNullaryFap_not_erased_of_supported hSup.1 hC
      · exact hasNullaryFapAlts_not_erased_of_supported hSup.2 hR
  | .alt _ _ _ h :: _ => nomatch h
termination_by sizeOf alts
decreasing_by all_goals simp_wf <;> omega

end

/-- Every `WasmSupported` program satisfies `NoErasedCachedCalls`. -/
theorem noErasedCachedCalls_of_wasmSupported
    {program : ImpureProgram} (hSup : WasmSupported program) :
    NoErasedCachedCalls program := by
  intro name hMem target hFind
  obtain ⟨decl, hDeclMem, code, hVal, hFap⟩ := (cachedDeclarationNames_spec program).1 name |>.mp hMem
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  have hDecl := (Array.all_eq_true'.mp hSup.1.1) decl hDeclMem
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  have hBody := hDecl.2.2
  cases hP : addSupportedDeclarationParams? program decl with
  | none => simp [hP] at hBody
  | some pLocals =>
      simp only [hP, hVal, supportedCode] at hBody
      exact hasNullaryFap_not_erased_of_supported hBody hFap target hFind

private theorem array_findIdx?_loop_of_mem {α : Type} [BEq α] [LawfulBEq α]
    (xs : Array α) (x : α) (i : Nat) (hEx : ∃ j, i ≤ j ∧ ∃ hjlt : j < xs.size, xs[j] = x) :
    ∃ idx, Array.findIdx?.loop (· == x) xs i = some idx ∧ idx < xs.size ∧ xs[idx]? = some x := by
  unfold Array.findIdx?.loop
  obtain ⟨j, hij, hjlt, hjEq⟩ := hEx
  have hilt : i < xs.size := Nat.lt_of_le_of_lt hij hjlt
  simp only [hilt, ↓reduceDIte]
  by_cases hEq : xs[i] = x
  · have hBeq : (xs[i] == x) = true := beq_iff_eq.mpr hEq
    simp only [hBeq, ↓reduceIte]
    exact ⟨i, rfl, hilt, by simp [hilt, hEq]⟩
  · have hBeq : (xs[i] == x) = false := beq_eq_false_iff_ne.mpr hEq
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    have hGt : i + 1 ≤ j := by
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact False.elim (hEq hjEq)
      · exact hlt
    exact array_findIdx?_loop_of_mem xs x (i + 1) ⟨j, hGt, hjlt, hjEq⟩
termination_by xs.size - i
decreasing_by omega

private theorem array_findIdx?_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : Array α} {x : α} (hMem : x ∈ xs) :
    ∃ idx, xs.findIdx? (· == x) = some idx ∧ idx < xs.size ∧ xs[idx]? = some x := by
  obtain ⟨j, hjlt, hjEq⟩ := Array.mem_iff_getElem.mp hMem
  exact array_findIdx?_loop_of_mem xs x 0 ⟨j, Nat.zero_le j, hjlt, hjEq⟩

private theorem array_mapM_toList_option {α β : Type} {f : α → Option β}
    {xs : Array α} {ys : Array β} (h : xs.mapM f = some ys) :
    xs.toList.mapM f = some ys.toList := by
  have h1 := congrArg (Option.map Array.toList) h
  rw [Array.mapM_eq_mapM_toList] at h1
  simpa [Option.map_map] using h1

private theorem compileArg_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {arg : LCNF.Arg .impure} {kind : AbiKind}
    (hSup : supportedArgKind? scopedLocals arg = some kind)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals) :
    ∃ instrs, compileArg ctx arg = .ok (instrs, kind) ∧
      InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
  cases arg with
  | erased =>
      cases hSup
      exact ⟨[.i32Const .erased 0], rfl, ⟨trivial, trivial⟩,
        by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
  | fvar fvarId =>
      have hFind := hAgree fvarId kind hSup
      exact ⟨[.localGet fvarId], by simp [compileArg, hFind], ⟨trivial, trivial⟩,
        by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
  | type _ h => nomatch h

private theorem array_push_append_toArray {α : Type} (acc : Array α) (a : α) (rest : List α) :
    acc.push a ++ rest.toArray = acc ++ (a :: rest).toArray := by
  apply Array.toList_inj.mp
  simp only [Array.toList_append, Array.toList_push,
    List.append_assoc, List.singleton_append]

private theorem compileArgs_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {args : Array (LCNF.Arg .impure)}
    {kinds : Array AbiKind}
    (hSup : args.mapM (supportedArgKind? scopedLocals) = some kinds)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals) :
    ∃ instrs, compileArgs ctx args = .ok (instrs, kinds) ∧
      InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
  have go : ∀ (xs : List (LCNF.Arg .impure)) (ks : List AbiKind)
      (accI : List Instruction) (accK : Array AbiKind),
      xs.mapM (supportedArgKind? scopedLocals) = some ks →
      InstrsOps GoodRuntimeOp accI → collectLabels accI = [] →
      ∃ instrs,
        xs.foldlM (fun (p : List Instruction × Array AbiKind) arg => do
          let (argument, kind) ← compileArg ctx arg
          return (p.1 ++ argument, p.2.push kind)) (accI, accK) =
          .ok (instrs, accK ++ ks.toArray) ∧
        InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
    intro xs
    induction xs with
    | nil =>
        intro ks accI accK hMap hOps hLab
        cases hMap
        exact ⟨accI, by simp [pure, Except.pure], hOps, hLab⟩
    | cons a rest ih =>
        intro ks accI accK hMap hOps hLab
        simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hMap
        cases hA : supportedArgKind? scopedLocals a with
        | none => simp [hA] at hMap
        | some ka =>
            simp only [hA] at hMap
            cases hR : rest.mapM (supportedArgKind? scopedLocals) with
            | none => simp [hR] at hMap
            | some krest =>
                simp only [hR] at hMap
                cases hMap
                obtain ⟨ai, hAi, hAOps, hALab⟩ := compileArg_ok_of_supported hA hAgree
                obtain ⟨finalI, hFold, hFOps, hFLab⟩ := ih krest (accI ++ ai) (accK.push ka) hR
                  (instrsOps_append.mpr ⟨hOps, hAOps⟩) (by rw [collectLabels_append, hLab, hALab]; rfl)
                refine ⟨finalI, ?_, hFOps, hFLab⟩
                rw [List.foldlM_cons]
                dsimp only
                rw [hAi]
                dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                rw [array_push_append_toArray] at hFold
                exact hFold
  have hListMap : args.toList.mapM (supportedArgKind? scopedLocals) = some kinds.toList := by
    have h := congrArg (Option.map Array.toList) hSup
    simpa [← Array.toList_mapM] using h
  obtain ⟨instrs, hFold, hOps, hLab⟩ := go args.toList kinds.toList [] #[] hListMap trivial collectLabels_nil
  refine ⟨instrs, ?_, hOps, hLab⟩
  unfold compileArgs
  rw [← Array.foldlM_toList]
  have hArr : (#[] : Array AbiKind) ++ kinds.toList.toArray = kinds := by simp
  rw [hArr] at hFold
  exact hFold

private theorem declarationParamKind?_eq_checked
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {param : LCNF.Param .impure}
    {kind : AbiKind}
    (h : declarationParamKind? program decl param = some kind) :
    checkedDeclarationParamKind program decl param = .ok kind := by
  unfold declarationParamKind? at h
  unfold checkedDeclarationParamKind checkedAbiKind?
  cases hAbi : abiKind? param.type with
  | error e => simp [hAbi] at h
  | ok opt =>
      cases opt with
      | none =>
          simp only [hAbi] at h
          cases h
          rfl
      | some k =>
          simp only [hAbi] at h
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          split at h <;> cases h <;> simp_all

private theorem declarationParameterKinds?_eq_checked
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {kinds : Array AbiKind}
    (h : declarationParameterKinds? program decl = some kinds) :
    checkedDeclarationParameterKinds program decl = .ok kinds := by
  have go : ∀ (ps : List (LCNF.Param .impure)) (ks : List AbiKind),
      ps.mapM (declarationParamKind? program decl) = some ks →
      ps.mapM (checkedDeclarationParamKind program decl) = .ok ks := by
    intro ps
    induction ps with
    | nil => intro ks hM; cases hM; rfl
    | cons p rest ih =>
        intro ks hM
        simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hM
        cases hP : declarationParamKind? program decl p with
        | none => simp [hP] at hM
        | some kp =>
            simp only [hP] at hM
            cases hR : rest.mapM (declarationParamKind? program decl) with
            | none => simp [hR] at hM
            | some krest =>
                simp only [hR] at hM
                cases hM
                simp only [List.mapM_cons, declarationParamKind?_eq_checked hP,
                  ih krest hR, Bind.bind, Except.bind, pure, Except.pure]
  unfold declarationParameterKinds? at h
  unfold checkedDeclarationParameterKinds
  have hL : decl.params.toList.mapM (declarationParamKind? program decl) = some kinds.toList := by
    have := congrArg (Option.map Array.toList) h
    simpa [← Array.toList_mapM] using this
  have hC := go decl.params.toList kinds.toList hL
  rw [← Array.toArray_toList (xs := decl.params)]
  rw [List.mapM_toArray, hC]
  simp [Functor.map, Except.map]

private theorem compileDeclarationArguments_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)} {kinds : Array AbiKind}
    (hSup : supportedDeclarationArgumentKinds? ctx.program scopedLocals target args = some kinds)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals) :
    ∃ instrs, compileDeclarationArguments ctx target args = .ok (instrs, kinds) ∧
      InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
  unfold supportedDeclarationArgumentKinds? at hSup
  by_cases hSz : args.size = target.params.size
  · have hNe : (args.size != target.params.size) = false := by simp [hSz]
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at hSup
    cases hExp : declarationParameterKinds? ctx.program target with
    | none => simp [hExp] at hSup
    | some expected =>
        simp only [hExp] at hSup
        have hExpLen : expected.size = target.params.size :=
          array_mapM_option_size (declarationParamKind? ctx.program target) target.params expected hExp
        have hStep : ∀ (ps : List (LCNF.Param .impure)) (as : List (LCNF.Arg .impure))
            (es : List AbiKind) (ks : List AbiKind)
            (accI : List Instruction) (accK : Array AbiKind),
            ps.length = as.length → ps.length = es.length →
            (∀ (i : Nat) (h1 : i < ps.length) (h2 : i < es.length),
              declarationParamKind? ctx.program target ps[i] = some es[i]) →
            ((ps.zip as).zip es).mapM (fun pair => do
              let actual ← supportedArgKind? scopedLocals pair.1.2
              match abiValueKind? pair.1.1.type with
              | none => some .erased
              | some _ => if actual.leanCompatible pair.2 then some actual else none) = some ks →
            InstrsOps GoodRuntimeOp accI → collectLabels accI = [] →
            ∃ instrs,
              (ps.zip as).foldlM (fun (p : List Instruction × Array AbiKind) pair => do
                let exp ← checkedDeclarationParamKind ctx.program target pair.1
                let (argument, actual) ← compileDeclarationArgument ctx pair.1 pair.2
                unless actual.leanCompatible exp do
                  throw (CompileError.malformed
                    "named-call argument is not Lean-compatible with its parameter ABI")
                return (p.1 ++ argument, p.2.push actual)) (accI, accK) =
                .ok (instrs, accK ++ ks.toArray) ∧
              InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
          intro ps
          induction ps with
          | nil =>
              intro as es ks accI accK hLa hLe _ hM hOps hLab
              cases as <;> cases es <;> simp at hLa hLe
              cases hM
              exact ⟨accI, by simp [pure, Except.pure], hOps, hLab⟩
          | cons p prest ih =>
              intro as es ks accI accK hLa hLe hEs hM hOps hLab
              cases as with
              | nil => simp at hLa
              | cons a arest =>
                  cases es with
                  | nil => simp at hLe
                  | cons e erest =>
                      rw [List.zip_cons_cons, List.zip_cons_cons, List.mapM_cons] at hM
                      have hDp : declarationParamKind? ctx.program target p = some e :=
                        hEs 0 (by simp) (by simp)
                      have hCheckedP := declarationParamKind?_eq_checked hDp
                      cases hAct : supportedArgKind? scopedLocals a with
                      | none => simp [hAct, Bind.bind, Option.bind] at hM
                      | some actual =>
                          simp only [hAct] at hM
                          obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ :=
                            compileArg_ok_of_supported hAct hAgree
                          have hAbiKnown : abiTypeKnown p.type = true := by
                            unfold declarationParamKind? at hDp
                            unfold abiTypeKnown
                            cases hA : abiKind? p.type <;> simp [hA] at hDp ⊢
                          have hCheckedAbi := checkedAbiKind?_of_abiTypeKnown hAbiKnown
                          cases hValTy : abiValueKind? p.type with
                          | none =>
                              simp only [hValTy, Option.bind_some, Bind.bind] at hM
                              cases hRestM : ((prest.zip arest).zip erest).mapM (fun pair =>
                                  (supportedArgKind? scopedLocals pair.1.2).bind fun actual =>
                                    match abiValueKind? pair.1.1.type with
                                    | none => some .erased
                                    | some _ => if actual.leanCompatible pair.2 then some actual else none) with
                              | none => rw [hRestM] at hM; cases hM
                              | some krest =>
                                  rw [hRestM] at hM
                                  simp only [Option.bind_some, pure, Option.some.injEq] at hM
                                  cases hM
                                  have hE : e = .erased := by
                                    unfold declarationParamKind? at hDp
                                    unfold abiValueKind? at hValTy
                                    cases hA : abiKind? p.type with
                                    | error _ => simp [hA] at hDp
                                    | ok opt =>
                                        cases opt with
                                        | none => simp [hA] at hDp; exact hDp.symm
                                        | some _ => simp [hA] at hValTy
                                  subst hE
                                  have hCompArg : compileDeclarationArgument ctx p a =
                                      .ok ([.i32Const .erased 0], .erased) := by
                                    simp [compileDeclarationArgument, hArgI, hCheckedAbi, hValTy,
                                      Bind.bind, Except.bind, pure, Except.pure]
                                  obtain ⟨finalI, hFold, hFOps, hFLab⟩ :=
                                    ih arest erest krest (accI ++ [.i32Const .erased 0])
                                      (accK.push .erased) (by simpa using hLa) (by simpa using hLe)
                                      (fun i hi1 hi2 => hEs (i + 1) (by simpa using Nat.succ_lt_succ hi1)
                                        (by simpa using Nat.succ_lt_succ hi2))
                                      hRestM
                                      (instrsOps_append.mpr ⟨hOps, show InstrsOps GoodRuntimeOp [.i32Const .erased 0] from ⟨trivial, trivial⟩⟩)
                                      (by rw [collectLabels_append, hLab]; simp [collectLabels_cons,
                                            collectLabelsInstruction, collectLabels_nil])
                                  refine ⟨finalI, ?_, hFOps, hFLab⟩
                                  rw [List.zip_cons_cons, List.foldlM_cons]
                                  dsimp only
                                  rw [hCheckedP]
                                  dsimp only [Bind.bind, Except.bind]
                                  rw [hCompArg]
                                  dsimp only [Bind.bind, Except.bind]
                                  rw [abiKind_leanCompatible_refl]
                                  simp only [↓reduceIte, pure, Except.pure]
                                  rw [array_push_append_toArray] at hFold
                                  exact hFold
                          | some pv =>
                              simp only [hValTy, Option.bind_some, Bind.bind] at hM
                              by_cases hComp : actual.leanCompatible e = true
                              · simp only [hComp, ↓reduceIte, Option.bind_some] at hM
                                cases hRestM : ((prest.zip arest).zip erest).mapM (fun pair =>
                                    (supportedArgKind? scopedLocals pair.1.2).bind fun actual =>
                                      match abiValueKind? pair.1.1.type with
                                      | none => some .erased
                                      | some _ => if actual.leanCompatible pair.2 then some actual else none) with
                                | none => rw [hRestM] at hM; cases hM
                                | some krest =>
                                    rw [hRestM] at hM
                                    simp only [Option.bind_some, pure, Option.some.injEq] at hM
                                    cases hM
                                    have hCompArg : compileDeclarationArgument ctx p a =
                                        .ok (argI, actual) := by
                                      simp [compileDeclarationArgument, hArgI, hCheckedAbi, hValTy,
                                        Bind.bind, Except.bind, pure, Except.pure]
                                    obtain ⟨finalI, hFold, hFOps, hFLab⟩ :=
                                      ih arest erest krest (accI ++ argI) (accK.push actual)
                                        (by simpa using hLa) (by simpa using hLe)
                                        (fun i hi1 hi2 => hEs (i + 1) (by simpa using Nat.succ_lt_succ hi1)
                                          (by simpa using Nat.succ_lt_succ hi2))
                                        hRestM
                                        (instrsOps_append.mpr ⟨hOps, hArgOps⟩)
                                        (by rw [collectLabels_append, hLab, hArgLab]; rfl)
                                    refine ⟨finalI, ?_, hFOps, hFLab⟩
                                    rw [List.zip_cons_cons, List.foldlM_cons]
                                    dsimp only
                                    rw [hCheckedP]
                                    dsimp only [Bind.bind, Except.bind]
                                    rw [hCompArg]
                                    dsimp only [Bind.bind, Except.bind]
                                    rw [hComp]
                                    simp only [↓reduceIte, pure, Except.pure]
                                    rw [array_push_append_toArray] at hFold
                                    exact hFold
                              · simp [hComp] at hM
        have hListM : ((target.params.toList.zip args.toList).zip expected.toList).mapM (fun pair =>
            (supportedArgKind? scopedLocals pair.1.2).bind fun actual =>
              match abiValueKind? pair.1.1.type with
              | none => some .erased
              | some _ => if actual.leanCompatible pair.2 then some actual else none) = some kinds.toList := by
          have h2 := array_mapM_toList_option hSup
          rw [Array.toList_zip, Array.toList_zip] at h2
          exact h2
        have hEsIdx : ∀ (i : Nat) (h1 : i < target.params.toList.length)
            (h2 : i < expected.toList.length),
            declarationParamKind? ctx.program target target.params.toList[i] = some expected.toList[i] := by
          have hL : target.params.toList.mapM (declarationParamKind? ctx.program target) =
              some expected.toList := by
            have := congrArg (Option.map Array.toList) hExp
            simpa [declarationParameterKinds?, ← Array.toList_mapM] using this
          have hGet : ∀ (ps : List (LCNF.Param .impure)) (ks : List AbiKind),
              ps.mapM (declarationParamKind? ctx.program target) = some ks →
              ∀ i (h1 : i < ps.length) (h2 : i < ks.length),
                declarationParamKind? ctx.program target ps[i] = some ks[i] := by
            intro ps; induction ps with
            | nil => intro ks _ i h1; simp at h1
            | cons p r ih =>
                intro ks hm i h1 h2
                simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hm
                cases hp : declarationParamKind? ctx.program target p with
                | none => simp [hp] at hm
                | some k =>
                    cases hr : r.mapM (declarationParamKind? ctx.program target) with
                    | none => simp [hp, hr] at hm
                    | some kr =>
                        simp [hp, hr] at hm; subst hm
                        cases i with
                        | zero => exact hp
                        | succ j => exact ih kr hr j _ _
          exact hGet _ _ hL
        obtain ⟨instrs, hFold, hOps, hLab⟩ :=
          hStep target.params.toList args.toList expected.toList kinds.toList [] #[]
            (by simpa using hSz.symm) (by simpa using hExpLen.symm) hEsIdx hListM
            trivial collectLabels_nil
        refine ⟨instrs, ?_, hOps, hLab⟩
        unfold compileDeclarationArguments
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        rw [← Array.foldlM_toList, Array.toList_zip]
        have hArr : (#[] : Array AbiKind) ++ kinds.toList.toArray = kinds := by simp
        rw [hArr] at hFold
        exact hFold
  · have hNe : (args.size != target.params.size) = true := by simp [hSz]
    simp [hNe] at hSup

private theorem compilePartialArguments_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)} {paramKinds kinds : Array AbiKind}
    (hParamKinds : declarationParameterKinds? ctx.program target = some paramKinds)
    (hLt : args.size < paramKinds.size)
    (hSup : supportedPartialArgumentKinds? scopedLocals
      (target.params.extract 0 args.size) args (paramKinds.extract 0 args.size) = some kinds)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals) :
    ∃ instrs, compilePartialArguments ctx target args = .ok (instrs, kinds) ∧
      InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
  have hParamLen : paramKinds.size = target.params.size :=
    array_mapM_option_size (declarationParamKind? ctx.program target) target.params paramKinds hParamKinds
  have hLe : args.size ≤ target.params.size := by omega
  have hNotGt : ¬ (args.size > target.params.size) := by omega
  have hCheckedPK := declarationParameterKinds?_eq_checked hParamKinds
  unfold supportedPartialArgumentKinds? at hSup
  have hSz1 : (target.params.extract 0 args.size).size = args.size := by simp; omega
  have hSz2 : (paramKinds.extract 0 args.size).size = args.size := by simp; omega
  simp only [hSz1, hSz2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hSup
  have hAbiKnownAll : ∀ p ∈ (target.params.extract 0 args.size).toList, abiTypeKnown p.type = true := by
    intro p hp
    have hIn : p ∈ target.params.toList := by
      rw [Array.toList_extract] at hp
      exact List.mem_of_mem_take (by simpa using hp)
    have hL : target.params.toList.mapM (declarationParamKind? ctx.program target) =
        some paramKinds.toList := by
      have := congrArg (Option.map Array.toList) hParamKinds
      simpa [declarationParameterKinds?, ← Array.toList_mapM] using this
    have go : ∀ (ps : List (LCNF.Param .impure)) (ks : List AbiKind),
        ps.mapM (declarationParamKind? ctx.program target) = some ks →
        ∀ q ∈ ps, abiTypeKnown q.type = true := by
      intro ps; induction ps with
      | nil => intro _ _ _ h; simp at h
      | cons q r ih =>
          intro ks hm x hx
          simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hm
          cases hq : declarationParamKind? ctx.program target q with
          | none => simp [hq] at hm
          | some k =>
              cases hr : r.mapM (declarationParamKind? ctx.program target) with
              | none => simp [hq, hr] at hm
              | some kr =>
                  rcases List.mem_cons.mp hx with rfl | hx
                  · unfold declarationParamKind? at hq; unfold abiTypeKnown
                    cases ha : abiKind? x.type <;> simp [ha] at hq ⊢
                  · exact ih kr hr x hx
    exact go _ _ hL p hIn
  have hStep : ∀ (xs : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
      (ks : List AbiKind) (accI : List Instruction) (accK : Array AbiKind),
      (∀ row ∈ xs, abiTypeKnown row.1.1.type = true) →
      xs.mapM (fun pair =>
        (supportedArgKind? scopedLocals pair.1.2).bind fun actual =>
          let actual : AbiKind := match abiValueKind? pair.1.1.type with | none => .erased | some _ => actual
          if actual.leanCompatible pair.2 then some actual else none) = some ks →
      InstrsOps GoodRuntimeOp accI → collectLabels accI = [] →
      ∃ instrs,
        xs.foldlM (fun (p : List Instruction × Array AbiKind) pair => do
          let (argument, kind) ← compilePartialArgument ctx pair.1.1 pair.2 pair.1.2
          return (p.1 ++ argument, p.2.push kind)) (accI, accK) =
          .ok (instrs, accK ++ ks.toArray) ∧
        InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
    intro xs
    induction xs with
    | nil =>
        intro ks accI accK _ hm hOps hLab
        cases hm
        exact ⟨accI, by simp [pure, Except.pure], hOps, hLab⟩
    | cons row rest ih =>
        intro ks accI accK hKn hm hOps hLab
        rw [List.mapM_cons] at hm
        cases hAct : supportedArgKind? scopedLocals row.1.2 with
        | none => simp [hAct, Bind.bind, Option.bind] at hm
        | some actual =>
            simp only [hAct, Option.bind_some, Bind.bind] at hm
            obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ := compileArg_ok_of_supported hAct hAgree
            have hCheckedAbi := checkedAbiKind?_of_abiTypeKnown (hKn row (by simp))
            let actual' : AbiKind := match abiValueKind? row.1.1.type with | none => .erased | some _ => actual
            by_cases hComp : actual'.leanCompatible row.2 = true
            · simp only [show (match abiValueKind? row.1.1.type with
                  | none => AbiKind.erased | some _ => actual).leanCompatible row.2 = true from hComp,
                ↓reduceIte, Option.bind_some] at hm
              cases hR : rest.mapM (fun pair =>
                  (supportedArgKind? scopedLocals pair.1.2).bind fun actual =>
                    let actual : AbiKind := match abiValueKind? pair.1.1.type with
                      | none => .erased | some _ => actual
                    if actual.leanCompatible pair.2 then some actual else none) with
              | none => rw [hR] at hm; cases hm
              | some krest =>
                  rw [hR] at hm
                  simp only [Option.bind_some, pure, Option.some.injEq] at hm
                  cases hm
                  have hPartArg : ∃ pi, compilePartialArgument ctx row.1.1 row.2 row.1.2 =
                      .ok (pi, actual') ∧ InstrsOps GoodRuntimeOp pi ∧ collectLabels pi = [] := by
                    cases hVT : abiValueKind? row.1.1.type with
                    | none =>
                        refine ⟨[.i32Const .erased 0], ?_, ⟨trivial, trivial⟩,
                          by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
                        have hComp' : AbiKind.erased.leanCompatible row.2 = true := by
                          simpa [actual', hVT] using hComp
                        simp [compilePartialArgument, compileDeclarationArgument, hArgI,
                          hCheckedAbi, hVT, hComp', actual', Bind.bind, Except.bind, pure, Except.pure]
                    | some pv =>
                        refine ⟨argI, ?_, hArgOps, hArgLab⟩
                        have hComp' : actual.leanCompatible row.2 = true := by
                          simpa [actual', hVT] using hComp
                        simp [compilePartialArgument, compileDeclarationArgument, hArgI,
                          hCheckedAbi, hVT, hComp', actual', Bind.bind, Except.bind, pure, Except.pure]
                  obtain ⟨pi, hPi, hPiOps, hPiLab⟩ := hPartArg
                  obtain ⟨finalI, hFold, hFOps, hFLab⟩ :=
                    ih krest (accI ++ pi) (accK.push actual')
                      (fun r hr => hKn r (List.mem_cons_of_mem _ hr)) hR
                      (instrsOps_append.mpr ⟨hOps, hPiOps⟩)
                      (by rw [collectLabels_append, hLab, hPiLab]; rfl)
                  refine ⟨finalI, ?_, hFOps, hFLab⟩
                  rw [List.foldlM_cons]
                  dsimp only
                  rw [hPi]
                  simp only [Bind.bind, Except.bind, pure, Except.pure]
                  rw [array_push_append_toArray] at hFold
                  exact hFold
            · simp only [show (match abiValueKind? row.1.1.type with
                  | none => AbiKind.erased | some _ => actual).leanCompatible row.2 = false from
                  Bool.eq_false_iff.mpr hComp, Bool.false_eq_true, ↓reduceIte] at hm
              cases hm
  have hListM : (((target.params.extract 0 args.size).zip args).zip (paramKinds.extract 0 args.size)).toList.mapM
      (fun pair =>
        (supportedArgKind? scopedLocals pair.1.2).bind fun actual =>
          let actual : AbiKind := match abiValueKind? pair.1.1.type with | none => .erased | some _ => actual
          if actual.leanCompatible pair.2 then some actual else none) = some kinds.toList :=
    array_mapM_toList_option hSup
  have hRowKn : ∀ row ∈ (((target.params.extract 0 args.size).zip args).zip
      (paramKinds.extract 0 args.size)).toList, abiTypeKnown row.1.1.type = true := by
    intro row hMem
    have hMem' : row ∈ ((target.params.extract 0 args.size).toList.zip args.toList).zip
        (paramKinds.extract 0 args.size).toList := by
      simpa [Array.toList_zip] using hMem
    have h1 := List.of_mem_zip hMem'
    have h2 := List.of_mem_zip h1.1
    exact hAbiKnownAll row.1.1 h2.1
  obtain ⟨instrs, hFold, hOps, hLab⟩ :=
    hStep _ kinds.toList [] #[] hRowKn hListM trivial collectLabels_nil
  refine ⟨instrs, ?_, hOps, hLab⟩
  unfold compilePartialArguments
  simp only [hNotGt, ↓reduceIte, hCheckedPK, Bind.bind, Except.bind]
  rw [← Array.foldlM_toList]
  have hArr : (#[] : Array AbiKind) ++ kinds.toList.toArray = kinds := by simp
  rw [hArr] at hFold
  exact hFold

private theorem compileFixedClosureFields_ops_and_labels
    (closureId : FVarId) (target : LCNF.Decl .impure) (arity fixed : Nat)
    (kinds : Array AbiKind) (hLt : fixed < arity) :
    InstrsOps GoodRuntimeOp (compileFixedClosureFields closureId target arity fixed kinds) ∧
    collectLabels (compileFixedClosureFields closureId target arity fixed kinds) = [] := by
  have hField : ∀ index, index < fixed →
      InstrsOps GoodRuntimeOp (compileFixedClosureField closureId target arity fixed kinds index) ∧
      collectLabels (compileFixedClosureField closureId target arity fixed kinds index) = [] := by
    intro index hIdx
    unfold compileFixedClosureField
    cases hK : kinds[index]? with
    | none => exact ⟨trivial, collectLabels_nil⟩
    | some kind =>
        cases kind with
        | erased =>
            exact ⟨⟨trivial, trivial⟩,
              by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
        | object | tagged | tobject | reuseToken | uint8 | uint16 | uint32 | uint64
        | usize | float32 | float =>
            refine ⟨⟨trivial, ⟨?_, rfl⟩, trivial⟩,
              by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
            simp [RuntimeOp.abiWellFormed, closureProjectionKind, AbiKind.isObjectLike, hLt, hIdx]
  have go : ∀ (idxs : List Nat), (∀ i ∈ idxs, i < fixed) →
      InstrsOps GoodRuntimeOp (idxs.flatMap (compileFixedClosureField closureId target arity fixed kinds)) ∧
      collectLabels (idxs.flatMap (compileFixedClosureField closureId target arity fixed kinds)) = [] := by
    intro idxs
    induction idxs with
    | nil => intro _; exact ⟨trivial, collectLabels_nil⟩
    | cons i rest ih =>
        intro hB
        have hi := hField i (hB i (by simp))
        have hr := ih (fun j hj => hB j (by simp [hj]))
        rw [List.flatMap_cons]
        exact ⟨instrsOps_append.mpr ⟨hi.1, hr.1⟩,
               by rw [collectLabels_append, hi.2, hr.2]; rfl⟩
  unfold compileFixedClosureFields
  exact go (List.range fixed) (fun i hi => List.mem_range.mp hi)

private theorem compileClosureCandidateAt_ops_and_labels
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {paramKinds : Array AbiKind} {fixed : Nat}
    {matcher body : List Instruction}
    (hArgOps : InstrsOps GoodRuntimeOp argumentCode)
    (hArgLab : collectLabels argumentCode = [])
    (hCand : compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
      target paramKinds fixed = some (matcher, body)) :
    InstrsOps GoodRuntimeOp matcher ∧ collectLabels matcher = [] ∧
    InstrsOps GoodRuntimeOp body ∧ collectLabels body = [] := by
  unfold compileClosureCandidateAt at hCand
  by_cases hBounds : fixed >= paramKinds.size || fixed + argumentKinds.size > paramKinds.size
  · simp [hBounds] at hCand
  · simp only [hBounds] at hCand
    have hFixedLt : fixed < paramKinds.size := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hBounds; omega
    have hNewLe : fixed + argumentKinds.size ≤ paramKinds.size := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hBounds; omega
    by_cases hCompat : kindsLeanCompatible argumentKinds (paramKinds.extract fixed (fixed + argumentKinds.size)) = true
    · simp only [hCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCand
      have hFields := compileFixedClosureFields_ops_and_labels closureId target paramKinds.size fixed paramKinds hFixedLt
      have hMatchOps : InstrsOps GoodRuntimeOp [.localGet closureId,
          .call (.runtime (.closureMatches target.name paramKinds.size fixed))] :=
        ⟨trivial, ⟨by simp [RuntimeOp.abiWellFormed, hFixedLt], rfl⟩, trivial⟩
      have hMatchLab : collectLabels [.localGet closureId,
          .call (.runtime (.closureMatches target.name paramKinds.size fixed))] = [] := by
        simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
      by_cases hPartial : fixed + argumentKinds.size < paramKinds.size
      · simp only [hPartial, ↓reduceIte] at hCand
        by_cases hObj : resultKind.isObjectLike = true
        · simp only [hObj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCand
          cases hCand
          refine ⟨hMatchOps, hMatchLab, ?_, ?_⟩
          · rw [instrsOps_append, instrsOps_append]
            refine ⟨⟨hFields.1, hArgOps⟩, ⟨⟨?_, rfl⟩, trivial, trivial⟩⟩
            simp [RuntimeOp.abiWellFormed, hPartial, hObj]
            omega
          · rw [collectLabels_append, collectLabels_append, hFields.2, hArgLab]
            simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
        · simp [hObj] at hCand
      · simp only [hPartial, ↓reduceIte, Bind.bind, Option.bind] at hCand
        cases hRes : effectiveDeclarationResultKind? target with
        | none => simp [hRes] at hCand
        | some tr =>
            simp only [hRes] at hCand
            by_cases hRC : tr.leanCompatible resultKind = true
            · simp only [hRC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCand
              cases hCand
              refine ⟨hMatchOps, hMatchLab, ?_, ?_⟩
              · rw [instrsOps_append, instrsOps_append]
                exact ⟨⟨hFields.1, hArgOps⟩, ⟨trivial, trivial, trivial⟩⟩
              · rw [collectLabels_append, collectLabels_append, hFields.2, hArgLab]
                simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
            · simp [hRC] at hCand
    · simp [hCompat] at hCand

private theorem compileClosureCandidateChainFrom_ops_and_labels
    (final : List Instruction) (cands : List (List Instruction × List Instruction))
    (hFinalOps : InstrsOps GoodRuntimeOp final)
    (hFinalLab : collectLabels final = [])
    (hAll : ∀ c ∈ cands, InstrsOps GoodRuntimeOp c.1 ∧ collectLabels c.1 = [] ∧
                         InstrsOps GoodRuntimeOp c.2 ∧ collectLabels c.2 = []) :
    InstrsOps GoodRuntimeOp (compileClosureCandidateChainFrom final cands) ∧
    collectLabels (compileClosureCandidateChainFrom final cands) = [] := by
  induction cands with
  | nil => exact ⟨hFinalOps, hFinalLab⟩
  | cons c rest ih =>
      have hc := hAll c List.mem_cons_self
      have hr := ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
      unfold compileClosureCandidateChainFrom
      simp only [List.foldr_cons]
      change InstrsOps GoodRuntimeOp (c.1 ++ [.ifElse c.2 (compileClosureCandidateChainFrom final rest)]) ∧
             collectLabels (c.1 ++ [.ifElse c.2 (compileClosureCandidateChainFrom final rest)]) = []
      exact ⟨instrsOps_append.mpr ⟨hc.1, ⟨⟨hc.2.2.1, hr.1⟩, trivial⟩⟩,
             by rw [collectLabels_append, hc.2.1, collectLabels_cons, collectLabelsInstruction,
                    hc.2.2.2, hr.2, collectLabels_nil]; rfl⟩

private theorem compileClosureFallback_ops_and_labels
    (ctx : Context) (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (hArgOps : InstrsOps GoodRuntimeOp argumentCode)
    (hArgLab : collectLabels argumentCode = []) :
    InstrsOps GoodRuntimeOp
      (compileClosureFallback ctx declId closureId resultKind argumentCode argumentKinds) ∧
    collectLabels
      (compileClosureFallback ctx declId closureId resultKind argumentCode argumentKinds) = [] := by
  unfold compileClosureFallback
  split
  · have hZip : ∀ (xs : List Instruction) (ys : List AbiKind),
        InstrsOps GoodRuntimeOp xs → collectLabels xs = [] →
        let mapped := (xs.zip ys).map (fun (instruction, kind) =>
          if kind == .erased then .i32Const .tobject 0 else instruction)
        InstrsOps GoodRuntimeOp mapped ∧ collectLabels mapped = [] := by
      intro xs
      induction xs with
      | nil => intro ys _ _; exact ⟨trivial, collectLabels_nil⟩
      | cons x xs ih =>
          intro ys hOps hLab
          cases ys with
          | nil => exact ⟨trivial, collectLabels_nil⟩
          | cons y ys =>
              simp only [List.zip_cons_cons, List.map_cons]
              rw [collectLabels_cons] at hLab
              have ⟨hXLab, hXsLab⟩ := List.append_eq_nil_iff.mp hLab
              have ⟨hRestOps, hRestLab⟩ := ih ys hOps.2 hXsLab
              by_cases hE : (y == .erased) = true
              · simp only [hE, ↓reduceIte]
                exact ⟨⟨trivial, hRestOps⟩,
                  by rw [collectLabels_cons, hRestLab]; simp [collectLabelsInstruction]⟩
              · simp only [hE, Bool.false_eq_true, ↓reduceIte]
                exact ⟨⟨hOps.1, hRestOps⟩,
                  by rw [collectLabels_cons, hXLab, hRestLab]; rfl⟩
    have ⟨hMapOps, hMapLab⟩ := hZip argumentCode argumentKinds.toList hArgOps hArgLab
    refine ⟨instrsOps_append.mpr ⟨instrsOps_append.mpr ⟨⟨trivial, trivial⟩, hMapOps⟩,
              ⟨trivial, trivial, trivial⟩⟩, ?_⟩
    rw [collectLabels_append, collectLabels_append, hMapLab]
    simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
  · exact ⟨⟨trivial, trivial⟩,
      by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩

private theorem compileClosureDispatch_ops_and_labels
    (ctx : Context) (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (hArgOps : InstrsOps GoodRuntimeOp argumentCode)
    (hArgLab : collectLabels argumentCode = []) :
    InstrsOps GoodRuntimeOp
      (compileClosureDispatch ctx declId closureId resultKind argumentCode argumentKinds) ∧
    collectLabels
      (compileClosureDispatch ctx declId closureId resultKind argumentCode argumentKinds) = [] := by
  have hAll : ∀ c ∈ (ctx.closureTargets.toList.flatMap fun target =>
        compileClosureCandidatesForTarget ctx.program declId closureId resultKind
          argumentCode argumentKinds target),
      InstrsOps GoodRuntimeOp c.1 ∧ collectLabels c.1 = [] ∧
      InstrsOps GoodRuntimeOp c.2 ∧ collectLabels c.2 = [] := by
    intro c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨target, _, hMem⟩ := hc
    unfold compileClosureCandidatesForTarget at hMem
    cases hPK : declarationParameterKinds? ctx.program target with
    | none => simp [hPK] at hMem
    | some pks =>
        simp only [hPK] at hMem
        split at hMem
        · simp at hMem
        · rw [List.mem_filterMap] at hMem
          obtain ⟨fixed, _, hCand⟩ := hMem
          exact compileClosureCandidateAt_ops_and_labels hArgOps hArgLab hCand
  have ⟨hFbOps, hFbLab⟩ := compileClosureFallback_ops_and_labels ctx declId closureId
    resultKind argumentCode argumentKinds hArgOps hArgLab
  have hC := compileClosureCandidateChainFrom_ops_and_labels _ _ hFbOps hFbLab hAll
  unfold compileClosureDispatch
  refine ⟨instrsOps_append.mpr ⟨hC.1, ⟨trivial, trivial⟩⟩, ?_⟩
  rw [collectLabels_append, hC.2]
  simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]

private theorem applyArguments_ops_and_labels
    {expected : Array AbiKind} {code : List Instruction} {kinds : Array AbiKind}
    (h : applyArguments expected = some (code, kinds)) :
    InstrsOps GoodRuntimeOp code ∧ collectLabels code = [] := by
  unfold applyArguments at h
  simp only [Bind.bind, Option.bind, pure] at h
  cases hM : expected.toList.zipIdx.mapM (fun x => applyArgument x.1 x.2) with
  | none => simp [hM] at h
  | some pairs =>
      simp only [hM, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have go : ∀ (xs : List (AbiKind × Nat)) (ps : List (Instruction × AbiKind)),
          xs.mapM (fun x => applyArgument x.1 x.2) = some ps →
          InstrsOps GoodRuntimeOp (ps.map Prod.fst) ∧ collectLabels (ps.map Prod.fst) = [] := by
        intro xs
        induction xs with
        | nil =>
            intro ps hm
            simp only [List.mapM_nil, pure, Option.some.injEq] at hm
            subst hm; exact ⟨trivial, collectLabels_nil⟩
        | cons hd tl ih =>
            intro ps hm
            simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hm
            cases ha : applyArgument hd.1 hd.2 with
            | none => simp [ha] at hm
            | some p =>
                simp only [ha] at hm
                cases hrest : tl.mapM (fun x => applyArgument x.1 x.2) with
                | none => simp [hrest] at hm
                | some rest =>
                    simp only [hrest, Option.some.injEq] at hm
                    subst hm
                    have ⟨hROps, hRLab⟩ := ih rest hrest
                    have hP : InstrOps GoodRuntimeOp p.1 ∧ collectLabelsInstruction p.1 = [] := by
                      unfold applyArgument at ha
                      split at ha
                      · cases ha; exact ⟨trivial, by simp [collectLabelsInstruction]⟩
                      · split at ha
                        · cases ha; exact ⟨trivial, by simp [collectLabelsInstruction]⟩
                        · cases ha
                    exact ⟨⟨hP.1, hROps⟩, by rw [List.map_cons, collectLabels_cons, hP.2, hRLab]; rfl⟩
      exact go _ pairs hM

private theorem applyCandidateAt_ops_and_labels
    {n : Nat} {target : LCNF.Decl .impure} {paramKinds : Array AbiKind} {fixed : Nat}
    {matcher body : List Instruction}
    (hCand : applyCandidateAt n target paramKinds fixed = some (matcher, body)) :
    InstrsOps GoodRuntimeOp matcher ∧ collectLabels matcher = [] ∧
    InstrsOps GoodRuntimeOp body ∧ collectLabels body = [] := by
  unfold applyCandidateAt at hCand
  dsimp only at hCand
  simp only [Bind.bind, Option.bind] at hCand
  cases hArgs : applyArguments (paramKinds.extract fixed (fixed + min n (paramKinds.size - fixed))) with
  | none => simp [hArgs] at hCand
  | some pair =>
      rcases pair with ⟨code, kinds⟩
      simp only [hArgs] at hCand
      have ⟨hArgOps, hArgLab⟩ := applyArguments_ops_and_labels hArgs
      by_cases hEr : ((fixed + min n (paramKinds.size - fixed) == paramKinds.size) &&
          (effectiveDeclarationResultKind? target == some .erased)) = true
      · simp only [hEr, ↓reduceIte] at hCand
        by_cases hLt : min n (paramKinds.size - fixed) < n
        · simp [hLt] at hCand
        · simp only [hLt, ↓reduceIte] at hCand
          cases hCC : compileClosureCandidateAt applyErasedId applyClosureId .erased
              code kinds target paramKinds fixed with
          | none => simp [hCC] at hCand
          | some mb =>
              rcases mb with ⟨m0, b0⟩
              simp only [hCC, pure, Option.some.injEq, Prod.mk.injEq] at hCand
              rcases hCand with ⟨rfl, rfl⟩
              have ⟨hMO, hML, hBO, hBL⟩ := compileClosureCandidateAt_ops_and_labels hArgOps hArgLab hCC
              refine ⟨hMO, hML, instrsOps_append.mpr ⟨hBO, ⟨trivial, trivial, trivial⟩⟩, ?_⟩
              rw [collectLabels_append, hBL]
              simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
      · simp only [hEr, Bool.false_eq_true, ↓reduceIte] at hCand
        cases hCC : compileClosureCandidateAt applyResultId applyClosureId .tobject
            code kinds target paramKinds fixed with
        | none => simp [hCC] at hCand
        | some mb =>
            rcases mb with ⟨m0, b0⟩
            simp only [hCC] at hCand
            have ⟨hMO, hML, hBO, hBL⟩ := compileClosureCandidateAt_ops_and_labels hArgOps hArgLab hCC
            by_cases hLt : min n (paramKinds.size - fixed) < n
            · simp only [hLt, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at hCand
              rcases hCand with ⟨rfl, rfl⟩
              have hRange : ∀ (ks : List Nat),
                  InstrsOps GoodRuntimeOp (ks.map fun i => .localGet (applyArgId (min n (paramKinds.size - fixed) + i))) ∧
                  collectLabels (ks.map fun i => .localGet (applyArgId (min n (paramKinds.size - fixed) + i))) = [] := by
                intro ks
                induction ks with
                | nil => exact ⟨trivial, collectLabels_nil⟩
                | cons _ _ ih =>
                    exact ⟨⟨trivial, ih.1⟩, by rw [List.map_cons, collectLabels_cons, ih.2]; simp [collectLabelsInstruction]⟩
              have ⟨hRO, hRL⟩ := hRange (List.range (n - min n (paramKinds.size - fixed)))
              refine ⟨hMO, hML, ?_, ?_⟩
              · rw [instrsOps_append, instrsOps_append, instrsOps_append]
                exact ⟨⟨⟨hBO, ⟨trivial, trivial⟩⟩, hRO⟩, ⟨trivial, trivial, trivial⟩⟩
              · rw [collectLabels_append, collectLabels_append, collectLabels_append, hBL, hRL]
                simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
            · simp only [hLt, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at hCand
              rcases hCand with ⟨rfl, rfl⟩
              exact ⟨hMO, hML, hBO, hBL⟩

private theorem applyFunction_ops_and_labels (program : ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    InstrsOps GoodRuntimeOp (applyFunction program targets n).body ∧
    collectLabels (applyFunction program targets n).body = [] := by
  have hAll : ∀ c ∈ applyCandidates program targets n,
      InstrsOps GoodRuntimeOp c.1 ∧ collectLabels c.1 = [] ∧
      InstrsOps GoodRuntimeOp c.2 ∧ collectLabels c.2 = [] := by
    intro c hc
    unfold applyCandidates at hc
    obtain ⟨target, _, hMem⟩ := List.mem_flatMap.mp hc
    cases hPK : declarationParameterKinds? program target with
    | none => simp [hPK] at hMem
    | some pks =>
        simp only [hPK] at hMem
        obtain ⟨fixed, _, hCand⟩ := List.mem_filterMap.mp hMem
        exact applyCandidateAt_ops_and_labels hCand
  have hChain := compileClosureCandidateChainFrom_ops_and_labels [.unreachable]
    (applyCandidates program targets n) ⟨trivial, trivial⟩
    (by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]) hAll
  unfold applyFunction
  dsimp only
  rw [compileClosureCandidateChain_eq]
  refine ⟨instrsOps_append.mpr ⟨hChain.1, ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  rw [collectLabels_append, hChain.2]
  simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]

/-- General lowering coverage for all 14 `LetValue` constructors. -/
theorem compileLetValue_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {decl : LCNF.LetDecl .impure} {kind : AbiKind}
    (hSup : supportedLetDeclKind? ctx.program scopedLocals decl = some kind)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals)
    (hCached : ∀ name args, decl.value = .fap name args → args.isEmpty = true →
      name ∈ ctx.cachedDeclarations)
    (hNoErased : ∀ name args target, decl.value = .fap name args → args.isEmpty = true →
      ctx.program.findDecl? name = some target →
      effectiveDeclarationResultKind? target ≠ some .erased) :
    ∃ instrs, compileLetValue ctx decl = .ok instrs ∧
      InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
  unfold supportedLetDeclKind? at hSup
  cases hDeclTy : abiValueKind? decl.type with
  | none => simp [hDeclTy] at hSup
  | some declared =>
      have ⟨hAbi, hChecked⟩ := abiKind_eq_of_abiValueKind?_eq_some hDeclTy
      simp only [hDeclTy, Bind.bind, Option.bind] at hSup
      cases hVal : decl.value with
      | lit literal =>
          simp only [hVal] at hSup
          by_cases hAccInv : declared.acceptsLiteralInvariant literal = true
          · simp only [hAccInv, ↓reduceIte] at hSup
            cases hSup
            have hAcc := AbiKind.acceptsLiteral_of_acceptsLiteralInvariant hAccInv
            refine ⟨compileLiteral kind literal, ?_, ?_, ?_⟩
            · simp [compileLetValue, letValueKind, hVal, hChecked, hAcc,
                Bind.bind, Except.bind, pure, Except.pure]
            · cases literal with
              | nat _ | str _ =>
                  exact ⟨⟨hAcc, rfl⟩, trivial⟩
              | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
                  exact ⟨trivial, trivial⟩
            · cases literal <;>
                simp [compileLiteral, collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
          · simp [hAccInv] at hSup
      | erased =>
          simp only [hVal] at hSup
          by_cases hEq : declared == .erased
          · simp only [hEq, ↓reduceIte] at hSup
            cases hSup
            refine ⟨[.i32Const .erased 0], ?_, ⟨trivial, trivial⟩,
              by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
            simp [compileLetValue, letValueKind, hVal, Bind.bind, Except.bind, pure, Except.pure]
          · simp [hEq] at hSup
      | proj _ _ _ h => nomatch h
      | const _ _ _ h => nomatch h
      | ctor info args =>
          simp only [hVal] at hSup
          cases hArgs : args.mapM (supportedArgKind? scopedLocals) with
          | none => simp [hArgs] at hSup
          | some argKinds =>
              simp only [hArgs] at hSup
              split at hSup <;> try contradiction
              rename_i hCond
              cases hSup
              simp only [Bool.and_eq_true] at hCond
              obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ := compileArgs_ok_of_supported hArgs hAgree
              have hSzEq : argKinds.size = args.size :=
                array_mapM_option_size (supportedArgKind? scopedLocals) args argKinds hArgs
              refine ⟨argI ++ [.call (.runtime (.allocCtor info argKinds kind))], ?_, ?_, ?_⟩
              · simp [compileLetValue, letValueKind, hVal, hChecked, hCond.1.1.1, hArgI,
                  Bind.bind, Except.bind, pure, Except.pure]
              · rw [instrsOps_append]
                refine ⟨hArgOps, ⟨⟨?_, rfl⟩, trivial⟩⟩
                rw [RuntimeOp.abiWellFormed]
                simp only [Bool.and_eq_true]
                exact ⟨⟨by rw [hSzEq]; exact hCond.1.1.2, hCond.1.2⟩, hCond.2⟩
              · rw [collectLabels_append, hArgLab]
                simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
      | oproj idx objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              rename_i hCond
              cases hSup
              simp only [Bool.and_eq_true] at hCond
              have hLoc : getLocal ctx objId = .ok (.localGet objId, objKind) := by
                simp [getLocal, hAgree objId objKind hObj]
              refine ⟨[.localGet objId, .call (.runtime (.objectProj idx kind))], ?_,
                ⟨trivial, ⟨by simp [RuntimeOp.abiWellFormed, hCond.2], rfl⟩, trivial⟩,
                by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
              simp [compileLetValue, letValueKind, hVal, hChecked, hLoc,
                Bind.bind, Except.bind, pure, Except.pure]
      | uproj idx objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              rename_i hCond
              cases hSup
              simp only [Bool.and_eq_true] at hCond
              have hLoc : getLocal ctx objId = .ok (.localGet objId, objKind) := by
                simp [getLocal, hAgree objId objKind hObj]
              refine ⟨[.localGet objId, .call (.runtime (.usizeProj idx))], ?_,
                ⟨trivial, ⟨rfl, rfl⟩, trivial⟩,
                by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
              simp [compileLetValue, letValueKind, hVal, hChecked, hLoc, hCond.2,
                Bind.bind, Except.bind, pure, Except.pure]
      | sproj w off objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              rename_i hCond
              cases hSup
              simp only [Bool.and_eq_true] at hCond
              have hLoc : getLocal ctx objId = .ok (.localGet objId, objKind) := by
                simp [getLocal, hAgree objId objKind hObj]
              refine ⟨[.localGet objId, .call (.runtime (.scalarProj w off kind))], ?_,
                ⟨trivial, ⟨abiKind_isScalar_of_supportedScalarProjectionKind hCond.2, rfl⟩, trivial⟩,
                by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
              simp [compileLetValue, letValueKind, hVal, hChecked, hLoc,
                Bind.bind, Except.bind, pure, Except.pure]
      | box ty scalarId =>
          simp only [hVal] at hSup
          cases hSc : findLocalKind? scopedLocals scalarId with
          | none => simp [hSc] at hSup
          | some scalarKind =>
              cases hAnn : abiValueKind? ty with
              | none => simp [hSc, hAnn] at hSup
              | some annKind =>
                  cases hUp : upstreamBoxResultKind? ty with
                  | none => simp [hSc, hAnn, hUp] at hSup
                  | some upKind =>
                      simp only [hSc, hAnn, hUp] at hSup
                      split at hSup <;> try contradiction
                      rename_i hCond
                      cases hSup
                      simp only [Bool.and_eq_true, Bool.or_eq_true] at hCond
                      have hAnnEq : annKind = scalarKind := eq_of_beq hCond.1.1
                      have hLoc : getLocal ctx scalarId = .ok (.localGet scalarId, scalarKind) := by
                        simp [getLocal, hAgree scalarId scalarKind hSc]
                      have hCheckedAnn : checkedAbiKind ty = .ok annKind :=
                        (abiKind_eq_of_abiValueKind?_eq_some hAnn).2
                      have hDecObj : declared.isObjectLike = true := by
                        rcases hCond.2 with hT | hU
                        · rw [eq_of_beq hT]; rfl
                        · rw [eq_of_beq hU]; exact abiKind_isObjectLike_of_upstreamBoxResultKind hUp
                      have hResObj : (boxResultKind ty declared).isObjectLike = true :=
                        boxResultKind_isObjectLike hDecObj
                      have hScScalar : scalarKind.isScalar = true :=
                        abiKind_isScalar_of_supportedBoxScalarKind hCond.1.2
                      refine ⟨[.localGet scalarId,
                        .call (.runtime (.box scalarKind (boxResultKind ty declared)))], ?_,
                        ⟨trivial, ⟨by simp [RuntimeOp.abiWellFormed, hScScalar, hResObj], rfl⟩, trivial⟩,
                        by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
                      simp [compileLetValue, letValueKind, hVal, hChecked, hLoc, hCheckedAnn, hAnnEq,
                        Bind.bind, Except.bind, pure, Except.pure]
      | unbox objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              rename_i hCond
              cases hSup
              simp only [Bool.and_eq_true] at hCond
              have hLoc : getLocal ctx objId = .ok (.localGet objId, objKind) := by
                simp [getLocal, hAgree objId objKind hObj]
              refine ⟨[.localGet objId, .call (.runtime (.unbox kind))], ?_,
                ⟨trivial, ⟨abiKind_isScalar_of_supportedBoxScalarKind hCond.2, rfl⟩, trivial⟩,
                by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
              simp [compileLetValue, letValueKind, hVal, hChecked, hLoc,
                Bind.bind, Except.bind, pure, Except.pure]
      | isShared objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              rename_i hCond
              cases hSup
              simp only [Bool.and_eq_true] at hCond
              have hLoc : getLocal ctx objId = .ok (.localGet objId, objKind) := by
                simp [getLocal, hAgree objId objKind hObj]
              refine ⟨[.localGet objId, .call (.runtime .isShared)], ?_,
                ⟨trivial, ⟨rfl, rfl⟩, trivial⟩,
                by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
              simp [compileLetValue, letValueKind, hVal, hChecked, hLoc, hCond.2,
                Bind.bind, Except.bind, pure, Except.pure]
      | reset count objId =>
          simp only [hVal] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some objKind =>
              simp only [hObj] at hSup
              split at hSup <;> try contradiction
              cases hSup
              have hLoc : getLocal ctx objId = .ok (.localGet objId, objKind) := by
                simp [getLocal, hAgree objId objKind hObj]
              refine ⟨[.localGet objId, .call (.runtime (.reset count))], ?_,
                ⟨trivial, ⟨rfl, rfl⟩, trivial⟩,
                by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
              simp [compileLetValue, letValueKind, hVal, hLoc,
                Bind.bind, Except.bind, pure, Except.pure]
      | reuse tokId info upd args =>
          simp only [hVal] at hSup
          cases hTok : findLocalKind? scopedLocals tokId with
          | none => simp [hTok] at hSup
          | some tokKind =>
              cases hArgs : args.mapM (supportedArgKind? scopedLocals) with
              | none => simp [hTok, hArgs] at hSup
              | some argKinds =>
                  simp only [hTok, hArgs] at hSup
                  split at hSup <;> try contradiction
                  rename_i hCond
                  cases hSup
                  simp only [Bool.and_eq_true] at hCond
                  have hLoc : getLocal ctx tokId = .ok (.localGet tokId, tokKind) := by
                    simp [getLocal, hAgree tokId tokKind hTok]
                  obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ := compileArgs_ok_of_supported hArgs hAgree
                  have hSzEq : argKinds.size = args.size :=
                    array_mapM_option_size (supportedArgKind? scopedLocals) args argKinds hArgs
                  refine ⟨.localGet tokId :: argI ++
                    [.call (.runtime (.reuse info upd argKinds kind))], ?_, ?_, ?_⟩
                  · simp [compileLetValue, letValueKind, hVal, hChecked, hLoc, hArgI,
                      Bind.bind, Except.bind, pure, Except.pure]
                  · rw [List.cons_append, InstrsOps, instrsOps_append]
                    refine ⟨trivial, hArgOps, ⟨⟨?_, rfl⟩, trivial⟩⟩
                    rw [RuntimeOp.abiWellFormed]
                    simp only [Bool.and_eq_true]
                    exact ⟨⟨by rw [hSzEq]; exact hCond.1.1.2, hCond.1.2⟩, hCond.2⟩
                  · rw [List.cons_append, collectLabels_cons, collectLabels_append, hArgLab]
                    simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
      | pap name args =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          rename_i hPap
          cases hSup
          unfold supportedPartialApply at hPap
          cases hFind : ctx.program.findDecl? name with
          | none => simp [hFind] at hPap
          | some target =>
              cases hArgM : args.mapM (supportedArgKind? scopedLocals) with
              | none => simp [hFind, hArgM] at hPap
              | some argKinds =>
                  simp only [hFind, hArgM] at hPap
                  cases hPK : declarationParameterKinds? ctx.program target with
                  | none => simp [hPK] at hPap
                  | some paramKinds =>
                      simp only [hPK, Bool.and_eq_true] at hPap
                      have hSzArg : argKinds.size = args.size :=
                        array_mapM_option_size (supportedArgKind? scopedLocals) args argKinds hArgM
                      have hLt : args.size < paramKinds.size := by
                        simpa [hSzArg] using hPap.1.1
                      have hPKLen : paramKinds.size = target.params.size :=
                        array_mapM_option_size (declarationParamKind? ctx.program target)
                          target.params paramKinds hPK
                      have hNotGe : ¬ (args.size >= target.params.size) := by omega
                      have hPartSome := hPap.2
                      rw [hSzArg] at hPartSome
                      cases hPart : supportedPartialArgumentKinds? scopedLocals
                          (target.params.extract 0 args.size) args (paramKinds.extract 0 args.size) with
                      | none => simp [hPart] at hPartSome
                      | some capKinds =>
                          obtain ⟨partI, hPartI, hPartOps, hPartLab⟩ :=
                            compilePartialArguments_ok_of_supported hPK hLt hPart hAgree
                          have hCapSz : capKinds.size = args.size := by
                            unfold supportedPartialArgumentKinds? at hPart
                            have h1 : (target.params.extract 0 args.size).size = args.size := by simp; omega
                            have h2 : (paramKinds.extract 0 args.size).size = args.size := by simp; omega
                            simp only [h1, h2, bne_self_eq_false, Bool.or_self,
                              Bool.false_eq_true, ↓reduceIte] at hPart
                            have hLen := array_mapM_option_size _ _ capKinds hPart
                            simp [h1, h2] at hLen
                            exact hLen
                          refine ⟨partI ++ [.call (.runtime (.partialApply name target.params.size
                            args.size capKinds kind))], ?_, ?_, ?_⟩
                          · simp [compileLetValue, letValueKind, hVal, hChecked, hFind, hNotGe,
                              hPartI, Bind.bind, Except.bind, pure, Except.pure]
                          · rw [instrsOps_append]
                            refine ⟨hPartOps, ⟨⟨?_, rfl⟩, trivial⟩⟩
                            simp [RuntimeOp.abiWellFormed, hCapSz, hPap.1.2]
                            omega
                          · rw [collectLabels_append, hPartLab]
                            simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
      | fvar closureId args =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          rename_i hClo
          cases hSup
          unfold supportedClosureCall at hClo
          cases hObj : findLocalKind? scopedLocals closureId with
          | none => simp [hObj] at hClo
          | some cloKind =>
              cases hArgM : args.mapM (supportedArgKind? scopedLocals) with
              | none => simp [hObj, hArgM] at hClo
              | some argKinds =>
                  have hLoc : getLocal ctx closureId = .ok (.localGet closureId, cloKind) := by
                    simp [getLocal, hAgree closureId cloKind hObj]
                  obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ := compileArgs_ok_of_supported hArgM hAgree
                  by_cases hEmpty : args.isEmpty = true
                  · refine ⟨[.localGet closureId], ?_, ⟨trivial, trivial⟩,
                      by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
                    simp [compileLetValue, letValueKind, hVal, hChecked, hLoc, hArgI, hEmpty,
                      Bind.bind, Except.bind, pure, Except.pure]
                  · have hD := compileClosureDispatch_ops_and_labels ctx decl.fvarId closureId
                      kind argI argKinds hArgOps hArgLab
                    refine ⟨compileClosureDispatch ctx decl.fvarId closureId kind argI argKinds,
                      ?_, hD.1, hD.2⟩
                    simp [compileLetValue, letValueKind, hVal, hChecked, hLoc, hArgI, hEmpty,
                      Bind.bind, Except.bind, pure, Except.pure]
      | fap name args =>
          simp only [hVal] at hSup
          split at hSup <;> try contradiction
          rename_i hCall
          unfold supportedNamedCall at hCall
          cases hFind : ctx.program.findDecl? name with
          | none => simp [hFind] at hCall
          | some target =>
              simp only [hFind] at hCall hSup
              cases hEff : effectiveDeclarationResultKind? target with
              | none => simp [hEff] at hSup
              | some targetResKind =>
                  simp only [hEff] at hSup
                  cases hSup
                  have hArgSup : ∃ argKinds,
                      supportedDeclarationArgumentKinds? ctx.program scopedLocals target args =
                        some argKinds := by
                    cases hTV : target.value <;>
                      cases hA : supportedDeclarationArgumentKinds? ctx.program scopedLocals target args <;>
                        simp [hTV, hEff, hA] at hCall
                    · exact ⟨_, rfl⟩
                    · exact ⟨_, rfl⟩
                  obtain ⟨argKinds, hArgSup⟩ := hArgSup
                  by_cases hCachedBranch : args.isEmpty = true ∧ target.params.isEmpty = true
                  · have hInCache := hCached name args hVal hCachedBranch.1
                    obtain ⟨cacheIdx, hCacheIdx, _, _⟩ := array_findIdx?_of_mem hInCache
                    have hNotErased := hNoErased name args target hVal hCachedBranch.1 hFind
                    have hNeErased : (kind != .erased) = true := by
                      cases hK : kind with
                      | erased => exact False.elim (hNotErased (by rw [hEff, hK]))
                      | _ => rfl
                    refine ⟨[
                      .globalGet (2 * cacheIdx) .uint32,
                      .ifElse [] [
                        .call (.declaration name),
                        .call (.runtime (.cacheSet name kind)),
                        .globalSet (2 * cacheIdx + 1) kind,
                        .i32Const .uint32 1,
                        .globalSet (2 * cacheIdx) .uint32],
                      .globalGet (2 * cacheIdx + 1) kind], ?_, ?_, ?_⟩
                    · simp [compileLetValue, letValueKind, hVal, hChecked, hFind,
                        hCachedBranch.1, hCachedBranch.2, hEff, hCacheIdx,
                        Bind.bind, Except.bind, pure, Except.pure]
                    · exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨hNeErased, rfl⟩, trivial, trivial,
                        trivial, trivial⟩⟩, trivial, trivial⟩
                    · simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]
                  · obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ :=
                      compileDeclarationArguments_ok_of_supported hArgSup hAgree
                    have hCondFalse : (args.isEmpty && target.params.isEmpty) = false := by
                      cases h1 : args.isEmpty <;> cases h2 : target.params.isEmpty <;> simp_all
                    refine ⟨argI ++ [.call (.declaration name)], ?_, ?_, ?_⟩
                    · simp [compileLetValue, letValueKind, hVal, hChecked, hFind, hCondFalse,
                        hArgI, Bind.bind, Except.bind, pure, Except.pure]
                    · rw [instrsOps_append]
                      exact ⟨hArgOps, ⟨trivial, trivial⟩⟩
                    · rw [collectLabels_append, hArgLab]
                      simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]

/-- General lowering coverage for join-point jumps (`compileJump`), under the
`DirectErasedJumpArgs` side condition. -/
private theorem list_foldlM_congr {α β ε : Type} {f g : β → α → Except ε β}
    {xs : List α} {init : β} (h : ∀ b a, a ∈ xs → f b a = g b a) :
    xs.foldlM f init = xs.foldlM g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldlM_cons, h init a List.mem_cons_self]
      cases g init a with
      | error _ => rfl
      | ok b => exact ih fun b' x hx => h b' x (List.mem_cons_of_mem _ hx)

private theorem array_filterMapM_congr {α β ε : Type} {f g : α → Except ε (Option β)}
    {xs : Array α} (h : ∀ a, a ∈ xs → f a = g a) :
    xs.filterMapM f = xs.filterMapM g := by
  unfold Array.filterMapM
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  apply list_foldlM_congr
  intro acc a ha
  simp only [h a (Array.mem_toList_iff.mp ha)]

theorem compileJump_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {fvarId : FVarId} {jDecl : LCNF.FunDecl .impure}
    {args : Array (LCNF.Arg .impure)}
    (hFind : findJoinPoint? ctx.joins fvarId = some jDecl)
    (hSup : supportedJumpArgs scopedLocals facts sharing jDecl args = true)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals) :
    ∃ instrs, compileJump ctx fvarId args = .ok instrs ∧
      InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
  unfold supportedJumpArgs at hSup
  simp only [Bool.and_eq_true] at hSup
  have hSz : args.size = jDecl.params.size := eq_of_beq hSup.1
  have hNe : (args.size != jDecl.params.size) = false := by simp [hSz]
  have hAllPairs : ∀ pair ∈ (jDecl.params.zip args).toList,
      (match joinParamAbiKind? jDecl pair.1, supportedArgKind? scopedLocals pair.2 with
      | some expected, some actual =>
          actual.leanCompatible expected ||
            ((match pair.2 with | .erased => true | _ => false) && expected == .object &&
              guardedErasedJoinArgumentSafe facts sharing jDecl args pair.1) ||
            (actual == .tobject && expected == .object &&
              guardedObjectJoinArgumentSafe facts sharing jDecl args pair.1 pair.2)
      | _, _ => false) = true := by
    intro pair hMem
    exact (Array.all_eq_true'.mp hSup.2) pair (Array.mem_toList_iff.mp hMem)
  let jumpArgFn (param : LCNF.Param .impure) (arg : LCNF.Arg .impure) (expected : AbiKind) :
      Except CompileError (List Instruction × AbiKind) :=
    match arg, expected with
    | .erased, .object => pure ([Instruction.i32Const .object 0], AbiKind.object)
    | arg@(.fvar fvarId), .object => do
        let compiled@(_, actual) ← compileArg ctx arg
        if actual == AbiKind.tobject && guardedObjectJoinParam jDecl param then
          pure ([Instruction.localGetObject fvarId], AbiKind.object)
        else
          pure compiled
    | arg, _ => compileArg ctx arg
  let stepFn : List Instruction → LCNF.Param .impure × LCNF.Arg .impure →
      Except CompileError (List Instruction) := fun instructions (param, arg) => do
    let expected ← checkedJoinParamKind jDecl param
    let (argument, actual) ← jumpArgFn param arg expected
    unless actual.leanCompatible expected do
      throw (CompileError.malformed
        "jump argument is not Lean-compatible with its join parameter ABI")
    return instructions ++ argument
  have hStep : ∀ (pairs : List (LCNF.Param .impure × LCNF.Arg .impure)) (acc : List Instruction),
      (∀ pair ∈ pairs, pair ∈ (jDecl.params.zip args).toList) →
      InstrsOps GoodRuntimeOp acc → collectLabels acc = [] →
      ∃ instrs, pairs.foldlM stepFn acc = .ok instrs ∧
        InstrsOps GoodRuntimeOp instrs ∧ collectLabels instrs = [] := by
    intro pairs
    induction pairs with
    | nil =>
        intro acc _ hOps hLab
        exact ⟨acc, rfl, hOps, hLab⟩
    | cons pair rest ih =>
        intro acc hSub hOps hLab
        have hMem := hSub pair (by simp)
        have hPair := hAllPairs pair hMem
        rcases pair with ⟨p, a⟩
        dsimp only at hMem hPair
        cases hExp : joinParamAbiKind? jDecl p with
        | none => simp [hExp] at hPair
        | some expected =>
            cases hAct : supportedArgKind? scopedLocals a with
            | none => simp [hExp, hAct] at hPair
            | some actual =>
                simp only [hExp, hAct, Bool.or_eq_true, Bool.and_eq_true] at hPair
                have hCheckedExp := joinParamAbiKind?_eq_checked hExp
                obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ := compileArg_ok_of_supported hAct hAgree
                have hOne : ∃ (oneI : List Instruction) (actKind : AbiKind),
                    jumpArgFn p a expected = .ok (oneI, actKind) ∧
                    actKind.leanCompatible expected = true ∧
                    InstrsOps GoodRuntimeOp oneI ∧ collectLabels oneI = [] := by
                  cases a with
                  | erased =>
                      by_cases hObj : expected = .object
                      · subst hObj
                        exact ⟨[.i32Const .object 0], .object, rfl, rfl, ⟨trivial, trivial⟩,
                          by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
                      · have hCompat : actual.leanCompatible expected = true := by
                          rcases hPair with (hC | ⟨⟨_, hO⟩, _⟩) | ⟨⟨_, hO⟩, _⟩
                          · exact hC
                          · exact False.elim (hObj (eq_of_beq hO))
                          · exact False.elim (hObj (eq_of_beq hO))
                        cases expected with
                        | object => exact False.elim (hObj rfl)
                        | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
                        | usize | float32 | float =>
                            exact ⟨argI, actual, hArgI, hCompat, hArgOps, hArgLab⟩
                  | fvar fv =>
                      by_cases hObj : expected = .object
                      · subst hObj
                        by_cases hGuard : (actual == AbiKind.tobject && guardedObjectJoinParam jDecl p) = true
                        · refine ⟨[.localGetObject fv], .object, ?_, rfl, ⟨trivial, trivial⟩,
                            by simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]⟩
                          simp only [jumpArgFn, hArgI, hGuard, ↓reduceIte, Bind.bind, Except.bind]
                          rfl
                        · have hGuardF : (actual == AbiKind.tobject && guardedObjectJoinParam jDecl p) = false :=
                            Bool.eq_false_iff.mpr hGuard
                          have hCompat : actual.leanCompatible .object = true := by
                            rcases hPair with (hC | ⟨⟨hE, _⟩, _⟩) | ⟨⟨hT, _⟩, _⟩
                            · exact hC
                            · cases hE
                            · rw [eq_of_beq hT]; rfl
                          refine ⟨argI, actual, ?_, hCompat, hArgOps, hArgLab⟩
                          simp only [jumpArgFn, hArgI, hGuardF, Bool.false_eq_true, ↓reduceIte,
                            Bind.bind, Except.bind]
                          rfl
                      · have hCompat : actual.leanCompatible expected = true := by
                          rcases hPair with (hC | ⟨⟨_, hO⟩, _⟩) | ⟨⟨_, hO⟩, _⟩
                          · exact hC
                          · exact False.elim (hObj (eq_of_beq hO))
                          · exact False.elim (hObj (eq_of_beq hO))
                        cases expected with
                        | object => exact False.elim (hObj rfl)
                        | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
                        | usize | float32 | float =>
                            exact ⟨argI, actual, hArgI, hCompat, hArgOps, hArgLab⟩
                  | type _ h => nomatch h
                obtain ⟨oneI, actKind, hOneEq, hCompat, hOneOps, hOneLab⟩ := hOne
                obtain ⟨finalI, hFold, hFOps, hFLab⟩ := ih (acc ++ oneI)
                  (fun p hp => hSub p (List.mem_cons_of_mem _ hp))
                  (instrsOps_append.mpr ⟨hOps, hOneOps⟩)
                  (by rw [collectLabels_append, hLab, hOneLab]; rfl)
                have hStepEq : stepFn acc (p, a) = .ok (acc ++ oneI) := by
                  dsimp only [stepFn]
                  rw [hCheckedExp]
                  simp only [Bind.bind, Except.bind, hOneEq, hCompat, ↓reduceIte, pure, Except.pure]
                refine ⟨finalI, ?_, hFOps, hFLab⟩
                rw [List.foldlM_cons, hStepEq]
                exact hFold
  obtain ⟨argInstrs, hArgsOk, hArgOps, hArgLab⟩ :=
    hStep (jDecl.params.zip args).toList [] (fun _ h => h) trivial collectLabels_nil
  let assigns := jDecl.params.toList.reverse.map fun param => Instruction.localSet param.fvarId
  have hAssignsOps : InstrsOps GoodRuntimeOp assigns := by
    have go : ∀ ps : List (LCNF.Param .impure),
        InstrsOps GoodRuntimeOp (ps.map fun p => Instruction.localSet p.fvarId) := by
      intro ps; induction ps with | nil => trivial | cons _ _ ih => exact ⟨trivial, ih⟩
    exact go jDecl.params.toList.reverse
  have hAssignsLab : collectLabels assigns = [] := by
    have go : ∀ ps : List (LCNF.Param .impure),
        collectLabels (ps.map fun p => Instruction.localSet p.fvarId) = [] := by
      intro ps; induction ps with
      | nil => exact collectLabels_nil
      | cons p r ih => simp [collectLabels_cons, collectLabelsInstruction, ih]
    exact go jDecl.params.toList.reverse
  refine ⟨argInstrs ++ assigns ++ [.br fvarId], ?_, ?_, ?_⟩
  · unfold compileJump
    rw [hFind]
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [← Array.foldlM_toList]
    rw [list_foldlM_congr (g := stepFn) (fun instructions pair _ => by
      rcases pair with ⟨param, arg⟩
      dsimp only [stepFn, jumpArgFn]
      cases checkedJoinParamKind jDecl param with
      | error _ => rfl
      | ok exp =>
          cases arg with
          | erased =>
              cases exp with
              | object => rfl
              | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
              | usize | float32 | float =>
                  cases hCA : compileArg ctx .erased with
                  | error _ => simp [hCA, Bind.bind, Except.bind]
                  | ok res =>
                      rcases res with ⟨ins, act⟩
                      simp only [hCA, Bind.bind, Except.bind, pure, Except.pure,
                        throw, throwThe, MonadExceptOf.throw]
          | fvar fv =>
              cases exp with
              | object =>
                  cases hCA : compileArg ctx (.fvar fv) with
                  | error _ => simp [hCA, Bind.bind, Except.bind]
                  | ok res =>
                      rcases res with ⟨ins, act⟩
                      simp only [hCA, Bind.bind, Except.bind, pure, Except.pure,
                        throw, throwThe, MonadExceptOf.throw]
                      split <;> simp_all
              | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
              | usize | float32 | float =>
                  cases hCA : compileArg ctx (.fvar fv) with
                  | error _ => simp [hCA, Bind.bind, Except.bind]
                  | ok res =>
                      rcases res with ⟨ins, act⟩
                      simp only [hCA, Bind.bind, Except.bind, pure, Except.pure,
                        throw, throwThe, MonadExceptOf.throw]
          | type _ h => nomatch h), hArgsOk]
    rfl
  · rw [instrsOps_append, instrsOps_append]
    exact ⟨⟨hArgOps, hAssignsOps⟩, ⟨trivial, trivial⟩⟩
  · rw [collectLabels_append, collectLabels_append, hArgLab, hAssignsLab]
    simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil]

private theorem compileCode_jp
    {ctx : Context} {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure}
    {entry body : List Instruction}
    (hEntry : compileCode { ctx with joins := (decl.fvarId, decl) :: ctx.joins } continuation =
      .ok entry)
    (hBody : compileCode { ctx with joins := (decl.fvarId, decl) :: ctx.joins } decl.value =
      .ok body) :
    compileCode ctx (.jp decl continuation) = .ok ([.block decl.fvarId entry] ++ body) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have hE := finishCompileResult_eq_ok_iff.mp hEntry
  have hB := finishCompileResult_eq_ok_iff.mp hBody
  rw [compileCodeCore.eq_def]
  simp only
  rw [hE, hB]
  rfl

private theorem compileCode_jmp
    {ctx : Context} {fvarId : FVarId} {args : Array (LCNF.Arg .impure)}
    {instrs : List Instruction}
    (hJmp : compileJump ctx fvarId args = .ok instrs) :
    compileCode ctx (.jmp fvarId args) = .ok instrs := by
  apply finishCompileResult_eq_ok_iff.mpr
  rw [compileCodeCore.eq_def]
  simp only [hJmp, liftCompileResult]

private theorem caseDiscriminatorMode_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {discr : FVarId}
    {dk : AbiKind} {mode : CaseDiscriminatorMode}
    (hFind : findLocalKind? scopedLocals discr = some dk)
    (hMode : supportedCaseDiscriminatorMode? dk = some mode)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals) :
    caseDiscriminatorMode ctx discr = mode := by
  have hG := hAgree discr dk hFind
  unfold caseDiscriminatorMode
  rw [hG]
  cases dk <;> simp_all [supportedCaseDiscriminatorMode?]

private theorem caseAltsNormalized_default_last
    {alts : List (LCNF.Alt .impure)}
    (hNorm : caseAltsNormalized alts = true) :
    (∀ code rest, alts = .default code :: rest → rest = []) ∧
    (∀ info code rest, alts = .ctorAlt info code :: rest → caseAltsNormalized rest = true) := by
  constructor
  · intro code rest hEq
    subst hEq
    simpa [caseAltsNormalized] using hNorm
  · intro info code rest hEq
    subst hEq
    simpa [caseAltsNormalized] using hNorm

private theorem find_default_none_of_no_default
    {alts : List (LCNF.Alt .impure)}
    (hNo : ∀ c, .default c ∉ alts) :
    alts.find? isDefaultAlt = none := by
  induction alts with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | ctorAlt info code =>
          simp only [List.find?, isDefaultAlt]
          exact ih fun c hc => hNo c (List.mem_cons_of_mem _ hc)
      | default code =>
          exact False.elim (hNo code List.mem_cons_self)
      | alt _ _ _ h => nomatch h

private theorem localKindsAgree_joinParams
    {globalLocals locals bodyLocals : LocalKinds}
    {decl : LCNF.FunDecl .impure} {params : List (LCNF.Param .impure)}
    {pRows : List (FVarId × AbiKind)}
    (hAgree : LocalKindsAgree globalLocals locals)
    (hFold : params.foldlM (fun ls p => do
      let k ← joinParamAbiKind? decl p
      some (insertLocal ls p.fvarId k)) locals = some bodyLocals)
    (hRows : collectJoinParamKindInsertions decl params = .ok pRows)
    (hBound : ∀ x k, (x, k) ∈ pRows → findLocalKind? globalLocals x = some k) :
    LocalKindsAgree globalLocals bodyLocals := by
  induction params generalizing locals pRows with
  | nil =>
      cases hFold
      exact hAgree
  | cons p rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Option.bind] at hFold
      cases hK : joinParamAbiKind? decl p with
      | none => simp [hK] at hFold
      | some k =>
          simp only [hK] at hFold
          simp only [collectJoinParamKindInsertions, joinParamAbiKind?_eq_checked hK,
            Bind.bind, Except.bind, pure, Except.pure] at hRows
          cases hR : collectJoinParamKindInsertions decl rest with
          | error _ => simp [hR] at hRows
          | ok rRows =>
              simp only [hR] at hRows
              cases hRows
              have hPBound : findLocalKind? globalLocals p.fvarId = some k :=
                hBound p.fvarId k List.mem_cons_self
              exact ih (localKindsAgree_insert hAgree hPBound) hFold hR
                (fun x kx hx => hBound x kx (List.mem_cons_of_mem _ hx))

private theorem binderNamesUnique_split_append
    {xs ys : List FVarId} (h : ImpureHygiene.BinderNamesUnique (xs ++ ys)) :
    ImpureHygiene.BinderNamesUnique xs ∧
    ImpureHygiene.BinderNamesUnique ys ∧
    (∀ a ∈ xs, ∀ b ∈ ys, a.name ≠ b.name) := by
  have hp := List.pairwise_append.mp h
  exact ⟨hp.1, hp.2.1, hp.2.2⟩

private theorem binderNamesUnique_append
    {xs ys : List FVarId}
    (hx : ImpureHygiene.BinderNamesUnique xs)
    (hy : ImpureHygiene.BinderNamesUnique ys)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, a.name ≠ b.name) :
    ImpureHygiene.BinderNamesUnique (xs ++ ys) :=
  List.pairwise_append.mpr ⟨hx, hy, hdisj⟩

private theorem binderNamesUnique_cons
    {x : FVarId} {xs : List FVarId}
    (hfresh : ∀ y ∈ xs, x.name ≠ y.name)
    (hxs : ImpureHygiene.BinderNamesUnique xs) :
    ImpureHygiene.BinderNamesUnique (x :: xs) :=
  List.pairwise_cons.mpr ⟨hfresh, hxs⟩

private theorem nodup_of_binderNamesUnique
    {xs : List FVarId} (h : ImpureHygiene.BinderNamesUnique xs) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      have ⟨hHead, hTail⟩ := List.pairwise_cons.mp h
      exact List.nodup_cons.mpr ⟨fun hMem => hHead x hMem rfl, ih hTail⟩

mutual

/-- General lowering coverage for all 12 `LCNF.Code .impure` constructors:
every supported, hygienic code body (under `NoErasedCachedCalls` and
`DirectErasedJumpsCode`) compiles cleanly, emits only ABI-well-formed
non-closure runtime operations, and introduces duplicate-free symbolic block
labels drawn from its source binders. -/
theorem compileCode_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {expectedResult : Option AbiKind}
    {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts}
    {code : LCNF.Code .impure} {ins upd : List (FVarId × AbiKind)}
    (hSup : supportedCodeWithJoins ctx.program ctx.joins scopedLocals expectedResult
      facts sharing code = true)
    (hDirect : DirectErasedJumpsCode ctx.program ctx.joins scopedLocals code)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals)
    (hRaw : collectLocalKindInsertions code = .ok ins)
    (hEff : collectEffectiveLocalKindUpdates ctx.program code = .ok upd)
    (hLocUpd : ∀ x k, (x, k) ∈ upd → findLocalKind? ctx.localKinds x = some k)
    (hLocJp : ∀ x k, (x, k) ∈ ins → (∀ u ∈ upd, u.fst.name ≠ x.name) →
      findLocalKind? ctx.localKinds x = some k)
    (hHyg : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders code))
    (hCached : ∀ name, HasNullaryFap name code → name ∈ ctx.cachedDeclarations)
    (hNoErased : ∀ name target, HasNullaryFap name code →
      ctx.program.findDecl? name = some target →
      effectiveDeclarationResultKind? target ≠ some .erased) :
    ∃ instrs, compileCode ctx code = .ok instrs ∧
      InstrsOps GoodRuntimeOp instrs ∧
      ImpureHygiene.BinderNamesUnique (collectLabels instrs) ∧
      ∀ l ∈ collectLabels instrs, l ∈ ImpureHygiene.codeBinders code := by
  match code with
  | .let decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hKind : supportedLetDeclKind? ctx.program scopedLocals decl with
      | none => simp [hKind] at hSup
      | some kind =>
          simp only [hKind] at hSup
          simp only [DirectErasedJumpsCode, hKind] at hDirect
          obtain ⟨⟨rawKind, hRawK⟩, hEffK⟩ := letValueKind_and_effective_of_supported hKind
          simp only [collectLocalKindInsertions, hRawK, Bind.bind, Except.bind, pure, Except.pure] at hRaw
          cases hInsRest : collectLocalKindInsertions continuation with
          | error _ => simp [hInsRest] at hRaw
          | ok insRest =>
              simp only [hInsRest] at hRaw; cases hRaw
              simp only [collectEffectiveLocalKindUpdates, hEffK, Bind.bind, Except.bind, pure, Except.pure] at hEff
              cases hUpdRest : collectEffectiveLocalKindUpdates ctx.program continuation with
              | error _ => simp [hUpdRest] at hEff
              | ok updRest =>
                  simp only [hUpdRest] at hEff; cases hEff
                  have hValCached : ∀ name args, decl.value = .fap name args →
                      args.isEmpty = true → name ∈ ctx.cachedDeclarations :=
                    fun name args hV hE => hCached name (by rw [HasNullaryFap]; exact Or.inl ⟨args, hV, hE⟩)
                  have hValNoEr : ∀ name args target, decl.value = .fap name args →
                      args.isEmpty = true → ctx.program.findDecl? name = some target →
                      effectiveDeclarationResultKind? target ≠ some .erased :=
                    fun name args target hV hE hF =>
                      hNoErased name target (by rw [HasNullaryFap]; exact Or.inl ⟨args, hV, hE⟩) hF
                  obtain ⟨valI, hValI, hValOps, hValLab⟩ :=
                    compileLetValue_ok_of_supported hKind hAgree hValCached hValNoEr
                  have hDeclBound : findLocalKind? ctx.localKinds decl.fvarId = some kind :=
                    hLocUpd decl.fvarId kind List.mem_cons_self
                  simp only [ImpureHygiene.codeBinders] at hHyg ⊢
                  have hHygCons := List.pairwise_cons.mp hHyg
                  have hInsRestSub := collectLocalKindInsertions_names_sublist continuation insRest hInsRest
                  obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
                    compileCode_ok_of_supported hSup hDirect
                      (localKindsAgree_insert hAgree hDeclBound)
                      hInsRest hUpdRest
                      (fun x k hx => hLocUpd x k (List.mem_cons_of_mem _ hx))
                      (fun x k hx hAv => hLocJp x k (List.mem_cons_of_mem _ hx) (by
                        intro u hu
                        rcases List.mem_cons.mp hu with rfl | hu
                        · have hInB : x ∈ ImpureHygiene.codeBinders continuation :=
                            hInsRestSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                          exact hHygCons.1 x hInB
                        · exact hAv u hu))
                      hHygCons.2
                      (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inr hn))
                      (fun name target hn hF =>
                        hNoErased name target (by rw [HasNullaryFap]; exact Or.inr hn) hF)
                  refine ⟨valI ++ [.localSet decl.fvarId] ++ restI,
                    compileCode_let hValI hRestI, ?_, ?_, ?_⟩
                  · rw [instrsOps_append, instrsOps_append]
                    exact ⟨⟨hValOps, ⟨trivial, trivial⟩⟩, hRestOps⟩
                  · rw [collectLabels_append, collectLabels_append, hValLab]
                    simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
                  · intro l hl
                    rw [collectLabels_append, collectLabels_append, hValLab] at hl
                    simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                      List.nil_append] at hl
                    exact List.mem_cons_of_mem _ (hRestLabMem l hl)
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · next bodyLocals hFold =>
          simp only [Bool.and_eq_true] at hSup
          simp only [DirectErasedJumpsCode, hFold] at hDirect
          simp only [collectLocalKindInsertions, Bind.bind, Except.bind, pure, Except.pure] at hRaw
          cases hPRows : collectJoinParamKindInsertions decl decl.params.toList with
          | error _ => simp [hPRows] at hRaw
          | ok pRows =>
              simp only [hPRows] at hRaw
              cases hBIns : collectLocalKindInsertions decl.value with
              | error _ => simp [hBIns] at hRaw
              | ok bIns =>
                  simp only [hBIns] at hRaw
                  cases hCIns : collectLocalKindInsertions continuation with
                  | error _ => simp [hCIns] at hRaw
                  | ok cIns =>
                      simp only [hCIns] at hRaw; cases hRaw
                      simp only [collectEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure] at hEff
                      cases hBUpd : collectEffectiveLocalKindUpdates ctx.program decl.value with
                      | error _ => simp [hBUpd] at hEff
                      | ok bUpd =>
                          simp only [hBUpd] at hEff
                          cases hCUpd : collectEffectiveLocalKindUpdates ctx.program continuation with
                          | error _ => simp [hCUpd] at hEff
                          | ok cUpd =>
                              simp only [hCUpd] at hEff; cases hEff
                              simp only [ImpureHygiene.codeBinders] at hHyg
                              have hHygRest := ImpureHygiene.BinderNamesUnique.of_cons hHyg
                              have ⟨hParamAndBody, hContHyg, hPBDisjC⟩ :=
                                binderNamesUnique_split_append hHygRest
                              have ⟨hParamHyg, hBodyHyg, hPDisjB⟩ :=
                                binderNamesUnique_split_append hParamAndBody
                              have hPNames : pRows.map Prod.fst = ImpureHygiene.paramIds decl.params :=
                                collectJoinParamKindInsertions_names decl decl.params.toList pRows hPRows
                              have hBInsSub := collectLocalKindInsertions_names_sublist decl.value bIns hBIns
                              have hCInsSub := collectLocalKindInsertions_names_sublist continuation cIns hCIns
                              have hBUpdSub := (collectEffectiveLocalKindUpdates_names_sublist
                                ctx.program decl.value bIns bUpd hBIns hBUpd).trans hBInsSub
                              have hCUpdSub := (collectEffectiveLocalKindUpdates_names_sublist
                                ctx.program continuation cIns cUpd hCIns hCUpd).trans hCInsSub
                              have hPBound : ∀ x k, (x, k) ∈ pRows →
                                  findLocalKind? ctx.localKinds x = some k := by
                                intro x k hx
                                apply hLocJp x k (by simp [hx])
                                intro u hu
                                have hxP : x ∈ ImpureHygiene.paramIds decl.params := by
                                  rw [← hPNames]; exact List.mem_map.mpr ⟨(x, k), hx, rfl⟩
                                rcases List.mem_append.mp hu with huB | huC
                                · have huInB : u.fst ∈ ImpureHygiene.codeBinders decl.value :=
                                    hBUpdSub.mem (List.mem_map.mpr ⟨u, huB, rfl⟩)
                                  exact (hPDisjB x hxP u.fst huInB).symm
                                · have huInC : u.fst ∈ ImpureHygiene.codeBinders continuation :=
                                    hCUpdSub.mem (List.mem_map.mpr ⟨u, huC, rfl⟩)
                                  exact (hPBDisjC x (List.mem_append_left _ hxP) u.fst huInC).symm
                              rw [← Array.foldlM_toList] at hFold
                              have hBodyAgree := localKindsAgree_joinParams hAgree hFold hPRows hPBound
                              let ctx' : Context := { ctx with joins := (decl.fvarId, decl) :: ctx.joins }
                              obtain ⟨bodyI, hBodyI, hBodyOps, hBodyLabUniq, hBodyLabMem⟩ :=
                                compileCode_ok_of_supported (ctx := ctx') hSup.1.2 hDirect.1 hBodyAgree
                                  hBIns hBUpd
                                  (fun x k hx => hLocUpd x k (List.mem_append_left _ hx))
                                  (fun x k hx hAv => hLocJp x k (by simp [hx]) (by
                                    intro u hu
                                    rcases List.mem_append.mp hu with huB | huC
                                    · exact hAv u huB
                                    · have hxB : x ∈ ImpureHygiene.codeBinders decl.value :=
                                        hBInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                                      have huC' : u.fst ∈ ImpureHygiene.codeBinders continuation :=
                                        hCUpdSub.mem (List.mem_map.mpr ⟨u, huC, rfl⟩)
                                      exact (hPBDisjC x (List.mem_append_right _ hxB) u.fst huC').symm))
                                  hBodyHyg
                                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inl hn))
                                  (fun name target hn hF =>
                                    hNoErased name target (by rw [HasNullaryFap]; exact Or.inl hn) hF)
                              obtain ⟨entryI, hEntryI, hEntryOps, hEntryLabUniq, hEntryLabMem⟩ :=
                                compileCode_ok_of_supported (ctx := ctx') hSup.2 hDirect.2 hAgree
                                  hCIns hCUpd
                                  (fun x k hx => hLocUpd x k (List.mem_append_right _ hx))
                                  (fun x k hx hAv => hLocJp x k (by simp [hx]) (by
                                    intro u hu
                                    rcases List.mem_append.mp hu with huB | huC
                                    · have hxC : x ∈ ImpureHygiene.codeBinders continuation :=
                                        hCInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                                      have huB' : u.fst ∈ ImpureHygiene.codeBinders decl.value :=
                                        hBUpdSub.mem (List.mem_map.mpr ⟨u, huB, rfl⟩)
                                      exact hPBDisjC u.fst (List.mem_append_right _ huB') x hxC
                                    · exact hAv u huC))
                                  hContHyg
                                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inr hn))
                                  (fun name target hn hF =>
                                    hNoErased name target (by rw [HasNullaryFap]; exact Or.inr hn) hF)
                              have hHygHead := (List.pairwise_cons.mp hHyg).1
                              refine ⟨[.block decl.fvarId entryI] ++ bodyI,
                                compileCode_jp hEntryI hBodyI, ?_, ?_, ?_⟩
                              · rw [instrsOps_append]
                                exact ⟨⟨hEntryOps, trivial⟩, hBodyOps⟩
                              · rw [collectLabels_append, collectLabels_cons, collectLabelsInstruction,
                                    collectLabels_nil, List.append_nil, List.cons_append]
                                apply binderNamesUnique_cons
                                · intro y hy
                                  rcases List.mem_append.mp hy with hyE | hyB
                                  · exact hHygHead y (List.mem_append_right _ (hEntryLabMem y hyE))
                                  · exact hHygHead y (List.mem_append_left _ (List.mem_append_right _ (hBodyLabMem y hyB)))
                                · apply binderNamesUnique_append hEntryLabUniq hBodyLabUniq
                                  intro a ha b hb
                                  exact (hPBDisjC b (List.mem_append_right _ (hBodyLabMem b hb))
                                    a (hEntryLabMem a ha)).symm
                              · intro l hl
                                rw [collectLabels_append, collectLabels_cons, collectLabelsInstruction,
                                    collectLabels_nil, List.append_nil, List.cons_append] at hl
                                simp only [ImpureHygiene.codeBinders]
                                rcases List.mem_cons.mp hl with rfl | hl
                                · exact List.mem_cons_self
                                · rcases List.mem_append.mp hl with hlE | hlB
                                  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hEntryLabMem l hlE))
                                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (hBodyLabMem l hlB)))
      · cases hSup
  | .jmp fvarId args =>
      simp only [supportedCodeWithJoins] at hSup
      cases hFind : findJoinPoint? ctx.joins fvarId with
      | none => simp [hFind] at hSup
      | some jDecl =>
          simp only [hFind, Bool.and_eq_true] at hSup
          simp only [DirectErasedJumpsCode, hFind] at hDirect
          obtain ⟨instrs, hJmp, hOps, hLab⟩ :=
            compileJump_ok_of_supported hFind hSup.2 hAgree
          refine ⟨instrs, compileCode_jmp hJmp, hOps, by rw [hLab]; exact List.Pairwise.nil,
            by intro l hl; rw [hLab] at hl; cases hl⟩
  | .cases cases =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hNorm := hSup.1.2
      have hAlts := hSup.2
      cases hDiscr : findLocalKind? scopedLocals cases.discr with
      | none => simp [hDiscr] at hAlts
      | some dk =>
          simp only [hDiscr] at hAlts
          cases hMode : supportedCaseDiscriminatorMode? dk with
          | none => simp [hMode] at hAlts
          | some mode =>
              simp only [hMode] at hAlts
              have hModeEq := caseDiscriminatorMode_of_supported hDiscr hMode hAgree
              simp only [DirectErasedJumpsCode] at hDirect
              simp only [collectLocalKindInsertions] at hRaw
              simp only [collectEffectiveLocalKindUpdates] at hEff
              simp only [ImpureHygiene.codeBinders] at hHyg ⊢
              obtain ⟨fallback, hFB, hFBOps, body, hChain, hChainOps, hChainLabUniq, hChainLabMem⟩ :=
                compileAlts_ok_of_supported hAlts hNorm hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                  (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                  hModeEq
              exact ⟨body, compileCode_cases hFB hChain, hChainOps, hChainLabUniq, hChainLabMem⟩
  | .return fvarId =>
      unfold supportedCodeWithJoins at hSup
      cases hFind : findLocalKind? scopedLocals fvarId with
      | none => simp [hFind] at hSup
      | some actual =>
          have hLoc : getLocal ctx fvarId = .ok (.localGet fvarId, actual) := by
            simp [getLocal, hAgree fvarId actual hFind]
          exact ⟨[.localGet fvarId, .ret], compileCode_return hLoc,
            ⟨trivial, trivial, trivial⟩,
            by simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                 List.nil_append]; exact List.Pairwise.nil,
            by intro l hl; simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] at hl⟩
  | .unreach ty =>
      exact ⟨[.unreachable], compileCode_unreach ctx ty, ⟨trivial, trivial⟩,
        by simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
             List.nil_append]; exact List.Pairwise.nil,
        by intro l hl; simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] at hl⟩
  | .oset objId idx arg continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hObj : findLocalKind? scopedLocals objId with
      | none => simp [hObj] at hSup
      | some ok =>
          cases ok <;> try (simp [hObj] at hSup)
          cases hArg : supportedArgKind? scopedLocals arg with
          | none => simp [hArg] at hSup
          | some fk =>
              simp only [hArg, Bool.and_eq_true] at hSup
              have hLoc : getLocal ctx objId = .ok (.localGet objId, .object) := by
                simp [getLocal, hAgree objId .object hObj]
              obtain ⟨argI, hArgI, hArgOps, hArgLab⟩ := compileArg_ok_of_supported hArg hAgree
              simp only [DirectErasedJumpsCode] at hDirect
              simp only [collectLocalKindInsertions] at hRaw
              simp only [collectEffectiveLocalKindUpdates] at hEff
              simp only [ImpureHygiene.codeBinders] at hHyg ⊢
              obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
                compileCode_ok_of_supported hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                  (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
              refine ⟨.localGet objId :: argI ++ [.call (.runtime (.objectSet idx fk))] ++ restI,
                compileCode_oset hLoc hArgI hRestI, ?_, ?_, ?_⟩
              · rw [List.cons_append, List.cons_append]
                refine ⟨trivial, ?_⟩
                rw [instrsOps_append, instrsOps_append]
                exact ⟨⟨hArgOps, ⟨⟨hSup.1.2, rfl⟩, trivial⟩⟩, hRestOps⟩
              · rw [List.cons_append, List.cons_append, collectLabels_cons, collectLabels_append,
                    collectLabels_append, hArgLab]
                simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
              · intro l hl
                rw [List.cons_append, List.cons_append, collectLabels_cons, collectLabels_append,
                    collectLabels_append, hArgLab] at hl
                simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                  List.nil_append] at hl
                exact hRestLabMem l hl
  | .uset objId idx fieldId continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hObj : findLocalKind? scopedLocals objId = some .object := eq_of_beq hSup.1.1.2
      have hFld : findLocalKind? scopedLocals fieldId = some .usize := eq_of_beq hSup.1.2
      have hLocO : getLocal ctx objId = .ok (.localGet objId, .object) := by
        simp [getLocal, hAgree objId .object hObj]
      have hLocF : getLocal ctx fieldId = .ok (.localGet fieldId, .usize) := by
        simp [getLocal, hAgree fieldId .usize hFld]
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg ⊢
      obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
        compileCode_ok_of_supported hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
          (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
          (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
      refine ⟨[.localGet objId, .localGet fieldId, .call (.runtime (.usizeSet idx))] ++ restI,
        compileCode_uset hLocO hLocF hRestI, ?_, ?_, ?_⟩
      · rw [instrsOps_append]
        exact ⟨⟨trivial, trivial, ⟨rfl, rfl⟩, trivial⟩, hRestOps⟩
      · rw [collectLabels_append]
        simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
      · intro l hl
        rw [collectLabels_append] at hl
        simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
          List.nil_append] at hl
        exact hRestLabMem l hl
  | .sset objId w off fieldId ty continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hObj : findLocalKind? scopedLocals objId with
      | none => simp [hObj] at hSup
      | some ok =>
          cases ok <;> try (simp [hObj] at hSup)
          cases hFld : findLocalKind? scopedLocals fieldId with
          | none => simp [hFld] at hSup
          | some fk =>
              cases hAnn : abiValueKind? ty with
              | none => simp [hFld, hAnn] at hSup
              | some ak =>
                  simp only [hFld, hAnn, Bool.and_eq_true] at hSup
                  have hLocO : getLocal ctx objId = .ok (.localGet objId, .object) := by
                    simp [getLocal, hAgree objId .object hObj]
                  have hLocF : getLocal ctx fieldId = .ok (.localGet fieldId, fk) := by
                    simp [getLocal, hAgree fieldId fk hFld]
                  simp only [DirectErasedJumpsCode] at hDirect
                  simp only [collectLocalKindInsertions] at hRaw
                  simp only [collectEffectiveLocalKindUpdates] at hEff
                  simp only [ImpureHygiene.codeBinders] at hHyg ⊢
                  obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
                    compileCode_ok_of_supported hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
                      (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                      (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                  refine ⟨[.localGet objId, .localGet fieldId,
                    .call (.runtime (.scalarSet w off fk))] ++ restI,
                    compileCode_sset hLocO hLocF hRestI, ?_, ?_, ?_⟩
                  · rw [instrsOps_append]
                    exact ⟨⟨trivial, trivial,
                      ⟨abiKind_isScalar_of_supportedScalarProjectionKind hSup.1.2, rfl⟩, trivial⟩, hRestOps⟩
                  · rw [collectLabels_append]
                    simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
                  · intro l hl
                    rw [collectLabels_append] at hl
                    simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                      List.nil_append] at hl
                    exact hRestLabMem l hl
  | .setTag objId tag continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hObj : findLocalKind? scopedLocals objId = some .object := eq_of_beq hSup.1.2
      have hLocO : getLocal ctx objId = .ok (.localGet objId, .object) := by
        simp [getLocal, hAgree objId .object hObj]
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg ⊢
      obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
        compileCode_ok_of_supported hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
          (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
          (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
      refine ⟨[.localGet objId, .call (.runtime (.setTag tag))] ++ restI,
        compileCode_setTag hLocO hRestI, ?_, ?_, ?_⟩
      · rw [instrsOps_append]
        exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, hRestOps⟩
      · rw [collectLabels_append]
        simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
      · intro l hl
        rw [collectLabels_append] at hl
        simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
          List.nil_append] at hl
        exact hRestLabMem l hl
  | .inc objId amount check persistent continuation =>
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg ⊢
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
            compileCode_ok_of_supported hSup hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
              (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
              (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
          exact ⟨restI, compileCode_inc_persistent hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some ok =>
              have hLocO : getLocal ctx objId = .ok (.localGet objId, ok) := by
                simp [getLocal, hAgree objId ok hObj]
              obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
                compileCode_ok_of_supported hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                  (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
              refine ⟨[.localGet objId, .call (.runtime (.inc amount check))] ++ restI,
                compileCode_inc hLocO hRestI, ?_, ?_, ?_⟩
              · rw [instrsOps_append]
                exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, hRestOps⟩
              · rw [collectLabels_append]
                simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
              · intro l hl
                rw [collectLabels_append] at hl
                simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                  List.nil_append] at hl
                exact hRestLabMem l hl
  | .dec objId amount check persistent objFields? continuation =>
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg ⊢
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
            compileCode_ok_of_supported hSup hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
              (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
              (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
          exact ⟨restI, compileCode_dec_persistent hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          cases hObj : findLocalKind? scopedLocals objId with
          | none => simp [hObj] at hSup
          | some ok =>
              have hLocO : getLocal ctx objId = .ok (.localGet objId, ok) := by
                simp [getLocal, hAgree objId ok hObj]
              obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
                compileCode_ok_of_supported hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                  (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
              refine ⟨[.localGet objId, .call (.runtime (.dec amount check objFields?))] ++ restI,
                compileCode_dec hLocO hRestI, ?_, ?_, ?_⟩
              · rw [instrsOps_append]
                exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, hRestOps⟩
              · rw [collectLabels_append]
                simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
              · intro l hl
                rw [collectLabels_append] at hl
                simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                  List.nil_append] at hl
                exact hRestLabMem l hl
  | .del objId continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hObj : findLocalKind? scopedLocals objId = some .object := eq_of_beq hSup.1
      have hLocO : getLocal ctx objId = .ok (.localGet objId, .object) := by
        simp [getLocal, hAgree objId .object hObj]
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg ⊢
      obtain ⟨restI, hRestI, hRestOps, hRestLabUniq, hRestLabMem⟩ :=
        compileCode_ok_of_supported hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp hHyg
          (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
          (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
      refine ⟨[.localGet objId, .call (.runtime .delete)] ++ restI,
        compileCode_delete hLocO hRestI, ?_, ?_, ?_⟩
      · rw [instrsOps_append]
        exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, hRestOps⟩
      · rw [collectLabels_append]
        simpa [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] using hRestLabUniq
      · intro l hl
        rw [collectLabels_append] at hl
        simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
          List.nil_append] at hl
        exact hRestLabMem l hl
termination_by sizeOf code
decreasing_by
  all_goals simp_wf <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

theorem compileAlts_ok_of_supported
    {ctx : Context} {scopedLocals : LocalKinds} {expectedResult : Option AbiKind}
    {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts}
    {mode : CaseDiscriminatorMode} {discr : FVarId}
    {alts : List (LCNF.Alt .impure)} {ins upd : List (FVarId × AbiKind)}
    (hSup : supportedAltsWithJoins ctx.program ctx.joins scopedLocals expectedResult
      facts sharing mode discr alts = true)
    (hNorm : caseAltsNormalized alts = true)
    (hDirect : DirectErasedJumpsAlts ctx.program ctx.joins scopedLocals alts)
    (hAgree : LocalKindsAgree ctx.localKinds scopedLocals)
    (hRaw : collectLocalKindInsertionsAlts alts = .ok ins)
    (hEff : collectEffectiveLocalKindUpdatesAlts ctx.program alts = .ok upd)
    (hLocUpd : ∀ x k, (x, k) ∈ upd → findLocalKind? ctx.localKinds x = some k)
    (hLocJp : ∀ x k, (x, k) ∈ ins → (∀ u ∈ upd, u.fst.name ≠ x.name) →
      findLocalKind? ctx.localKinds x = some k)
    (hHyg : ImpureHygiene.BinderNamesUnique (ImpureHygiene.altsBinders alts))
    (hCached : ∀ name, HasNullaryFapAlts name alts → name ∈ ctx.cachedDeclarations)
    (hNoErased : ∀ name target, HasNullaryFapAlts name alts →
      ctx.program.findDecl? name = some target →
      effectiveDeclarationResultKind? target ≠ some .erased)
    (hModeEq : caseDiscriminatorMode ctx discr = mode) :
    ∃ fallback, compileCaseFallback ctx alts = .ok fallback ∧
      InstrsOps GoodRuntimeOp fallback ∧
      ∃ body, compileCaseChain ctx discr alts fallback = .ok body ∧
        InstrsOps GoodRuntimeOp body ∧
        ImpureHygiene.BinderNamesUnique (collectLabels body) ∧
        ∀ l ∈ collectLabels body, l ∈ ImpureHygiene.altsBinders alts := by
  match alts with
  | [] =>
      refine ⟨[.unreachable], rfl, ⟨trivial, trivial⟩, [.unreachable],
        by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure],
        ⟨trivial, trivial⟩,
        by simp only [collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
             List.nil_append]; exact List.Pairwise.nil,
        by intro l hl; simp [collectLabels_cons, collectLabelsInstruction, collectLabels_nil] at hl⟩
  | .default code :: rest =>
      have hRestNil : rest = [] := (caseAltsNormalized_default_last hNorm).1 code rest rfl
      subst hRestNil
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      simp only [DirectErasedJumpsAlts] at hDirect
      simp only [collectLocalKindInsertionsAlts, LCNF.Alt.getCode, Bind.bind, Except.bind,
        pure, Except.pure, List.append_nil] at hRaw
      cases hCRaw : collectLocalKindInsertions code with
      | error _ => simp [hCRaw] at hRaw
      | ok cIns =>
          simp only [hCRaw] at hRaw; cases hRaw
          simp only [collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode, Bind.bind,
            Except.bind, pure, Except.pure, List.append_nil] at hEff
          cases hCEff : collectEffectiveLocalKindUpdates ctx.program code with
          | error _ => simp [hCEff] at hEff
          | ok cUpd =>
              simp only [hCEff] at hEff; cases hEff
              simp only [ImpureHygiene.altsBinders, LCNF.Alt.getCode, List.append_nil] at hHyg ⊢
              obtain ⟨body, hBody, hOps, hLabUniq, hLabMem⟩ :=
                compileCode_ok_of_supported hSup.1 hDirect.1 hAgree hCRaw hCEff hLocUpd hLocJp hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFapAlts]; exact Or.inl hn))
                  (fun name target hn hF =>
                    hNoErased name target (by rw [HasNullaryFapAlts]; exact Or.inl hn) hF)
              refine ⟨body, ?_, hOps, body, ?_, hOps, hLabUniq, hLabMem⟩
              · simp [compileCaseFallback, compileCaseFallbackWithM, List.find?, isDefaultAlt, hBody]
              · simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]
  | .ctorAlt info code :: rest =>
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      have hNormRest : caseAltsNormalized rest = true :=
        (caseAltsNormalized_default_last hNorm).2 info code rest rfl
      simp only [DirectErasedJumpsAlts] at hDirect
      simp only [collectLocalKindInsertionsAlts, LCNF.Alt.getCode, Bind.bind, Except.bind,
        pure, Except.pure] at hRaw
      cases hCRaw : collectLocalKindInsertions code with
      | error _ => simp [hCRaw] at hRaw
      | ok cIns =>
          simp only [hCRaw] at hRaw
          cases hRRaw : collectLocalKindInsertionsAlts rest with
          | error _ => simp [hRRaw] at hRaw
          | ok rIns =>
              simp only [hRRaw] at hRaw; cases hRaw
              simp only [collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode, Bind.bind,
                Except.bind, pure, Except.pure] at hEff
              cases hCEff : collectEffectiveLocalKindUpdates ctx.program code with
              | error _ => simp [hCEff] at hEff
              | ok cUpd =>
                  simp only [hCEff] at hEff
                  cases hREff : collectEffectiveLocalKindUpdatesAlts ctx.program rest with
                  | error _ => simp [hREff] at hEff
                  | ok rUpd =>
                      simp only [hREff] at hEff; cases hEff
                      simp only [ImpureHygiene.altsBinders, LCNF.Alt.getCode] at hHyg ⊢
                      have ⟨hCHyg, hRHyg, hDisj⟩ := binderNamesUnique_split_append hHyg
                      have hCInsSub := collectLocalKindInsertions_names_sublist code cIns hCRaw
                      have hCUpdSub := (collectEffectiveLocalKindUpdates_names_sublist
                        ctx.program code cIns cUpd hCRaw hCEff).trans hCInsSub
                      have hAltsEq : (LCNF.Cases.mk `_ (Expr.bvar 0) discr rest.toArray).alts.toList = rest := rfl
                      have hRInsSub : (rIns.map Prod.fst).Sublist (ImpureHygiene.altsBinders rest) := by
                        have hTmp := collectLocalKindInsertions_names_sublist
                          (.cases ⟨`_, .bvar 0, discr, rest.toArray⟩) rIns
                          (by simp only [collectLocalKindInsertions, hAltsEq]; exact hRRaw)
                        simpa only [ImpureHygiene.codeBinders, hAltsEq] using hTmp
                      have hRUpdSub : (rUpd.map Prod.fst).Sublist (ImpureHygiene.altsBinders rest) := by
                        have hTmp := collectEffectiveLocalKindUpdates_names_sublist ctx.program
                          (.cases ⟨`_, .bvar 0, discr, rest.toArray⟩) rIns rUpd
                          (by simp only [collectLocalKindInsertions, hAltsEq]; exact hRRaw)
                          (by simp only [collectEffectiveLocalKindUpdates, hAltsEq]; exact hREff)
                        exact hTmp.trans hRInsSub
                      obtain ⟨thenI, hThenI, hThenOps, hThenLabUniq, hThenLabMem⟩ :=
                        compileCode_ok_of_supported hSup.1.2 hDirect.1 hAgree hCRaw hCEff
                          (fun x k hx => hLocUpd x k (List.mem_append_left _ hx))
                          (fun x k hx hAv => hLocJp x k (List.mem_append_left _ hx) (by
                            intro u hu
                            rcases List.mem_append.mp hu with huC | huR
                            · exact hAv u huC
                            · have hxC : x ∈ ImpureHygiene.codeBinders code :=
                                hCInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                              have huR' : u.fst ∈ ImpureHygiene.altsBinders rest :=
                                hRUpdSub.mem (List.mem_map.mpr ⟨u, huR, rfl⟩)
                              exact (hDisj x hxC u.fst huR').symm))
                          hCHyg
                          (fun name hn => hCached name (by rw [HasNullaryFapAlts]; exact Or.inl hn))
                          (fun name target hn hF =>
                            hNoErased name target (by rw [HasNullaryFapAlts]; exact Or.inl hn) hF)
                      obtain ⟨fallback, hFB, hFBOps, elseI, hElseI, hElseOps, hElseLabUniq, hElseLabMem⟩ :=
                        compileAlts_ok_of_supported hSup.2 hNormRest hDirect.2 hAgree hRRaw hREff
                          (fun x k hx => hLocUpd x k (List.mem_append_right _ hx))
                          (fun x k hx hAv => hLocJp x k (List.mem_append_right _ hx) (by
                            intro u hu
                            rcases List.mem_append.mp hu with huC | huR
                            · have hxR : x ∈ ImpureHygiene.altsBinders rest :=
                                hRInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                              have huC' : u.fst ∈ ImpureHygiene.codeBinders code :=
                                hCUpdSub.mem (List.mem_map.mpr ⟨u, huC, rfl⟩)
                              exact hDisj u.fst huC' x hxR
                            · exact hAv u huR))
                          hRHyg
                          (fun name hn => hCached name (by rw [HasNullaryFapAlts]; exact Or.inr hn))
                          (fun name target hn hF =>
                            hNoErased name target (by rw [HasNullaryFapAlts]; exact Or.inr hn) hF)
                          hModeEq
                      have hTestOps : InstrsOps GoodRuntimeOp (caseTagTest mode discr info) := by
                        cases mode <;> simp [caseTagTest, InstrsOps, InstrOps, GoodRuntimeOp,
                          RuntimeOp.abiWellFormed, RuntimeOp.isClosure]
                      have hTestLab : collectLabels (caseTagTest mode discr info) = [] := by
                        cases mode <;> simp [caseTagTest, collectLabels_cons,
                          collectLabelsInstruction, collectLabels_nil]
                      refine ⟨fallback, ?_, hFBOps,
                        caseTagTest mode discr info ++ [caseTagEq mode, .ifElse thenI elseI], ?_, ?_, ?_, ?_⟩
                      · simp only [compileCaseFallback, compileCaseFallbackWithM, List.find?,
                          isDefaultAlt] at hFB ⊢
                        exact hFB
                      · unfold compileCaseChain compileCaseChainWith at hElseI ⊢
                        rw [hModeEq] at hElseI ⊢
                        rw [compileCaseChainWithM.eq_def]
                        simp only [hSup.1.1, ↓reduceIte, hThenI, hElseI,
                          Bind.bind, Except.bind, pure, Except.pure]
                      · rw [instrsOps_append]
                        refine ⟨hTestOps, ?_, ⟨hThenOps, hElseOps⟩, trivial⟩
                        cases mode <;> trivial
                      · rw [collectLabels_append, hTestLab, List.nil_append, collectLabels_cons,
                            collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                            List.append_nil]
                        have hEqLab : collectLabelsInstruction (caseTagEq mode) = [] := by
                          cases mode <;> simp [caseTagEq, collectLabelsInstruction]
                        rw [hEqLab, List.nil_append]
                        apply binderNamesUnique_append hThenLabUniq hElseLabUniq
                        intro a ha b hb
                        exact hDisj a (hThenLabMem a ha) b (hElseLabMem b hb)
                      · intro l hl
                        rw [collectLabels_append, hTestLab, List.nil_append, collectLabels_cons,
                            collectLabels_cons, collectLabelsInstruction, collectLabels_nil,
                            List.append_nil] at hl
                        have hEqLab : collectLabelsInstruction (caseTagEq mode) = [] := by
                          cases mode <;> simp [caseTagEq, collectLabelsInstruction]
                        rw [hEqLab, List.nil_append] at hl
                        rcases List.mem_append.mp hl with hlT | hlE
                        · exact List.mem_append_left _ (hThenLabMem l hlT)
                        · exact List.mem_append_right _ (hElseLabMem l hlE)
  | .alt _ _ _ h :: _ => nomatch h
termination_by sizeOf alts
decreasing_by all_goals simp_wf <;> omega

end

/-! ### Module-level lowering coverage (`lower_ok_of_supported`) -/

private def CollectOpsStateOk (P : RuntimeOp → Prop)
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  (∀ op ∈ st.1, P op) ∧
  st.1.toList.Nodup ∧
  (∀ op, st.2.contains op = true ↔ op ∈ st.1)

private theorem collectInstruction_spec {P : RuntimeOp → Prop} :
    (∀ (i : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectOpsStateOk P st →
      InstrOps P i →
      let st' := collectRuntimeOpsFrom.collectInstruction st i
      CollectOpsStateOk P st' ∧
      (∀ op ∈ st.1, op ∈ st'.1) ∧
      InstrOps (fun op => op ∈ st'.1) i) ∧
    (∀ (is : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectOpsStateOk P st →
      InstrsOps P is →
      let st' := is.foldl collectRuntimeOpsFrom.collectInstruction st
      CollectOpsStateOk P st' ∧
      (∀ op ∈ st.1, op ∈ st'.1) ∧
      InstrsOps (fun op => op ∈ st'.1) is) := by
  have hMain : ∀ (i : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectOpsStateOk P st →
      InstrOps P i →
      let st' := collectRuntimeOpsFrom.collectInstruction st i
      CollectOpsStateOk P st' ∧
      (∀ op ∈ st.1, op ∈ st'.1) ∧
      InstrOps (fun op => op ∈ st'.1) i := by
    intro i
    induction i using Instruction.rec (motive_2 := fun is =>
      ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp),
        CollectOpsStateOk P st →
        InstrsOps P is →
        let st' := is.foldl collectRuntimeOpsFrom.collectInstruction st
        CollectOpsStateOk P st' ∧
        (∀ op ∈ st.1, op ∈ st'.1) ∧
        InstrsOps (fun op => op ∈ st'.1) is) with
    | nil =>
        exact ⟨by assumption, fun _ h => h, trivial⟩
    | cons head tail ihHead ihTail =>
        rename_i st hOk hOps st'
        have ⟨hOk1, hMono1, hHeadMem⟩ := ihHead st hOk hOps.1
        have ⟨hOk2, hMono2, hTailMem⟩ := ihTail _ hOk1 hOps.2
        refine ⟨hOk2, fun op hop => hMono2 op (hMono1 op hop), ?_, hTailMem⟩
        exact (instrsOps_mono hMono2).1 head hHeadMem
    | call target =>
        intro st hOk hOps
        cases target with
        | declaration _ =>
            simp only [collectRuntimeOpsFrom.collectInstruction]
            exact ⟨hOk, fun _ h => h, trivial⟩
        | runtime op =>
            simp only [collectRuntimeOpsFrom.collectInstruction]
            by_cases hC : st.2.contains op = true
            · simp only [hC, ↓reduceIte]
              exact ⟨hOk, fun _ h => h, hOk.2.2 op |>.mp hC⟩
            · have hCF : st.2.contains op = false := Bool.eq_false_iff.mpr hC
              simp only [hCF, Bool.false_eq_true, ↓reduceIte]
              have hNotMem : op ∉ st.1 := fun hm => hC ((hOk.2.2 op).mpr hm)
              refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
              · intro x hx
                rcases Array.mem_push.mp hx with hx | rfl
                · exact hOk.1 x hx
                · exact hOps
              · rw [Array.toList_push]
                exact List.nodup_append.mpr ⟨hOk.2.1, by simp, fun a ha b hb => by
                  simp only [List.mem_singleton] at hb
                  subst hb
                  intro hEq; subst hEq
                  exact hNotMem (Array.mem_toList_iff.mp ha)⟩
              · intro x
                rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
                  hOk.2.2 x, Array.mem_push]
                constructor
                · rintro (rfl | hx); exact Or.inr rfl; exact Or.inl hx
                · rintro (hx | rfl); exact Or.inr hx; exact Or.inl rfl
              · intro x hx; exact Array.mem_push.mpr (Or.inl hx)
              · exact Array.mem_push.mpr (Or.inr rfl)
    | block label body ihBody =>
        intro st hOk hOps
        simp only [collectRuntimeOpsFrom.collectInstruction]
        exact ihBody st hOk hOps
    | loop label body ihBody =>
        intro st hOk hOps
        simp only [collectRuntimeOpsFrom.collectInstruction]
        exact ihBody st hOk hOps
    | ifElse thenBody elseBody ihThen ihElse =>
        intro st hOk hOps
        simp only [collectRuntimeOpsFrom.collectInstruction]
        have ⟨hOk1, hMono1, hThenMem⟩ := ihThen st hOk hOps.1
        have ⟨hOk2, hMono2, hElseMem⟩ := ihElse _ hOk1 hOps.2
        refine ⟨hOk2, fun op hop => hMono2 op (hMono1 op hop), ?_, hElseMem⟩
        exact (instrsOps_mono hMono2).2 thenBody hThenMem
    | _ =>
        intro st hOk _
        simp only [collectRuntimeOpsFrom.collectInstruction]
        exact ⟨hOk, fun _ h => h, trivial⟩
  refine ⟨hMain, ?_⟩
  intro is
  induction is with
  | nil => intro st hOk _; exact ⟨hOk, fun _ h => h, trivial⟩
  | cons hd tl ih =>
      intro st hOk hOps
      have ⟨hOk1, hMono1, hHd⟩ := hMain hd st hOk hOps.1
      have ⟨hOk2, hMono2, hTl⟩ := ih _ hOk1 hOps.2
      exact ⟨hOk2, fun op hop => hMono2 op (hMono1 op hop), (instrsOps_mono hMono2).1 hd hHd, hTl⟩

private theorem collectRuntimeOps_spec {P : RuntimeOp → Prop}
    (functions : Array Function)
    (hOps : ∀ f ∈ functions, InstrsOps P f.body) :
    (∀ op ∈ collectRuntimeOps functions, P op) ∧
    (collectRuntimeOps functions).toList.Nodup ∧
    (∀ f ∈ functions, InstrsOps (fun op => op ∈ collectRuntimeOps functions) f.body) := by
  have hStep : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectOpsStateOk P st →
      (∀ f ∈ fs, InstrsOps P f.body) →
      let st' := fs.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) st
      CollectOpsStateOk P st' ∧
      (∀ op ∈ st.1, op ∈ st'.1) ∧
      (∀ f ∈ fs, InstrsOps (fun op => op ∈ st'.1) f.body) := by
    intro fs
    induction fs with
    | nil =>
        intro st hOk _
        exact ⟨hOk, fun _ h => h, fun _ h => by cases h⟩
    | cons f rest ih =>
        intro st hOk hFOps
        have ⟨hOk1, hMono1, hFMem⟩ :=
          collectInstruction_spec.2 f.body st hOk (hFOps f List.mem_cons_self)
        have ⟨hOk2, hMono2, hRestMem⟩ :=
          ih _ hOk1 (fun g hg => hFOps g (List.mem_cons_of_mem _ hg))
        refine ⟨hOk2, fun op hop => hMono2 op (hMono1 op hop), ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (instrsOps_mono hMono2).2 g.body hFMem
        · exact hRestMem g hg
  have hInit : CollectOpsStateOk P
      (#[], Std.HashSet.emptyWithCapacity (0 + functions.size)) := by
    refine ⟨fun _ h => by simp at h, by simp, fun op => ?_⟩
    simp [Std.HashSet.contains_emptyWithCapacity]
  have hRes := hStep functions.toList (#[], Std.HashSet.emptyWithCapacity (0 + functions.size))
    hInit (fun f hf => hOps f (Array.mem_toList_iff.mp hf))
  have hEq : collectRuntimeOps functions =
      (functions.toList.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s)
        (#[], Std.HashSet.emptyWithCapacity (0 + functions.size))).1 := by
    unfold collectRuntimeOps collectRuntimeOpsFrom
    simp only [Array.foldl_empty, Array.foldl_toList]
    rfl
  rw [hEq]
  exact ⟨hRes.1.1, hRes.1.2.1, fun f hf => hRes.2.2 f (Array.mem_toList_iff.mpr hf)⟩

private theorem addDeclarationParams_of_supported
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {locals : LocalKinds}
    (hSup : addSupportedDeclarationParams? program decl [] = some locals)
    (hParamUniq : ImpureHygiene.BinderNamesUnique (ImpureHygiene.paramIds decl.params)) :
    addDeclarationParams program decl = .ok locals ∧
    (∃ paramKinds, declarationParameterKinds? program decl = some paramKinds ∧
      locals.reverse.map Prod.fst = decl.params.toList.map (·.fvarId) ∧
      locals.reverse.map Prod.snd = paramKinds.toList) ∧
    (∀ p ∈ decl.params, abiTypeKnown p.type = true) := by
  have go : ∀ (ps : List (LCNF.Param .impure)) (acc : LocalKinds),
      ImpureHygiene.BinderNamesUnique (acc.reverse.map Prod.fst ++ ps.map (·.fvarId)) →
      ps.foldlM (fun ls p => do
        if !abiTypeKnown p.type then none
        let k ← declarationParamKind? program decl p
        some (insertLocal ls p.fvarId k)) acc = some locals →
      ps.foldlM (fun ls p => do
        let k ← checkedDeclarationParamKind program decl p
        return insertLocal ls p.fvarId k) acc = .ok locals ∧
      (∃ ks, ps.mapM (declarationParamKind? program decl) = some ks ∧
        locals.reverse.map Prod.fst = acc.reverse.map Prod.fst ++ ps.map (·.fvarId) ∧
        locals.reverse.map Prod.snd = acc.reverse.map Prod.snd ++ ks) ∧
      (∀ p ∈ ps, abiTypeKnown p.type = true) := by
    intro ps
    induction ps with
    | nil =>
        intro acc _ hF
        simp only [List.foldlM_nil] at hF
        cases hF
        exact ⟨rfl, ⟨[], rfl, by simp, by simp⟩, fun _ h => by cases h⟩
    | cons p rest ih =>
        intro acc hU hF
        simp only [List.foldlM_cons, Bind.bind, Option.bind] at hF
        cases hKn : abiTypeKnown p.type with
        | false => simp [hKn] at hF
        | true =>
            simp only [hKn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF
            cases hK : declarationParamKind? program decl p with
            | none => simp [hK] at hF
            | some k =>
                simp only [hK] at hF
                have hCh := declarationParamKind?_eq_checked hK
                have ⟨hAccU, hPsU, hDisj⟩ := binderNamesUnique_split_append hU
                have hFilterEq : acc.filter (fun entry => entry.fst.name != p.fvarId.name) = acc := by
                  apply List.filter_eq_self.mpr
                  intro e he
                  exact bne_iff_ne.mpr (hDisj e.fst (List.mem_map.mpr ⟨e, List.mem_reverse.mpr he, rfl⟩)
                    p.fvarId List.mem_cons_self)
                have hInsEq : insertLocal acc p.fvarId k = (p.fvarId, k) :: acc := by
                  simp [insertLocal, hFilterEq]
                have hNextU : ImpureHygiene.BinderNamesUnique
                    ((insertLocal acc p.fvarId k).reverse.map Prod.fst ++ rest.map (·.fvarId)) := by
                  rw [hInsEq, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
                    List.singleton_append]
                  exact hU
                obtain ⟨hRestOk, ⟨ks, hKs, hFst, hSnd⟩, hRestKn⟩ := ih (insertLocal acc p.fvarId k) hNextU hF
                refine ⟨?_, ⟨k :: ks, ?_, ?_, ?_⟩, ?_⟩
                · simp only [List.foldlM_cons, hCh, Bind.bind, Except.bind, pure, Except.pure]
                  exact hRestOk
                · simp [List.mapM_cons, hK, hKs, Bind.bind, Option.bind, pure]
                · rw [hInsEq, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
                    List.singleton_append] at hFst
                  exact hFst
                · rw [hInsEq, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
                    List.singleton_append] at hSnd
                  exact hSnd
                · intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact hKn
                  · exact hRestKn q hq
  unfold addSupportedDeclarationParams? at hSup
  rw [← Array.foldlM_toList] at hSup
  have hInitU : ImpureHygiene.BinderNamesUnique (([] : LocalKinds).reverse.map Prod.fst ++ decl.params.toList.map (·.fvarId)) := by
    simpa [ImpureHygiene.paramIds] using hParamUniq
  obtain ⟨hOk, ⟨ks, hKs, hFst, hSnd⟩, hKn⟩ := go decl.params.toList [] hInitU hSup
  refine ⟨?_, ⟨ks.toArray, ?_, by simpa using hFst, by simpa using hSnd⟩,
    fun p hp => hKn p (Array.mem_toList_iff.mpr hp)⟩
  · unfold addDeclarationParams
    rw [← Array.foldlM_toList]
    exact hOk
  · unfold declarationParameterKinds?
    rw [Array.mapM_eq_mapM_toList, hKs]
    rfl

private theorem resultKinds_ok_of_abiTypeKnown {ty : Expr} (hKn : abiTypeKnown ty = true) :
    ∃ rs, resultKinds ty = .ok rs ∧
      (match abiKind? ty with
       | .ok (some k) => rs = #[k]
       | .ok none => rs = #[]
       | .error _ => False) := by
  unfold abiTypeKnown at hKn
  cases hA : abiKind? ty with
  | error _ => simp [hA] at hKn
  | ok opt =>
      cases opt with
      | none => exact ⟨#[], by simp [resultKinds, hA, Bind.bind, Except.bind, pure, Except.pure], rfl⟩
      | some k => exact ⟨#[k], by simp [resultKinds, hA, Bind.bind, Except.bind, pure, Except.pure], rfl⟩

private theorem externalImport_ok_of_supported
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {attr : ExternAttrData}
    (hExt : decl.value = .extern attr)
    (hSup : supportedDecl program decl = true) :
    ∃ imp, externalImport decl = .ok imp ∧
      imp.key = .external decl.name ∧
      imp.moduleName = "lean.extern" ∧
      imp.itemName = Symbol.spelling decl.name ∧
      (∃ types, imp.externalTypes? = some types ∧ types.signature = .ok imp.signature) ∧
      declarationParameterKinds? program decl = some imp.signature.params ∧
      resultKinds decl.type = .ok imp.signature.results ∧
      (∀ k, effectiveDeclarationResultKind? decl = some k → imp.signature.results = #[k]) := by
  simp only [supportedDecl, Bool.and_eq_true] at hSup
  have hTyKn : abiTypeKnown decl.type = true := hSup.2.1.2
  have hBody := hSup.2.2
  cases hParams : addSupportedDeclarationParams? program decl with
  | none => simp [hParams] at hBody
  | some pLocals =>
      have hParamUniq : ImpureHygiene.BinderNamesUnique (ImpureHygiene.paramIds decl.params) := by
        have hU := ImpureHygiene.declHygienic_binderNamesUnique hSup.1
        simpa [ImpureHygiene.declBinders, hExt] using hU
      obtain ⟨_, ⟨paramKinds, hParamKinds, _, _⟩, hPKn⟩ := addDeclarationParams_of_supported hParams hParamUniq
      obtain ⟨resKinds, hResKinds, hResMatch⟩ := resultKinds_ok_of_abiTypeKnown hTyKn
      have hFoldParams : (decl.params.map (·.type)).foldlM (init := (#[] : Array AbiKind))
          (fun params type => do
            match ← abiKind? type with
            | some kind => return params.push kind
            | none => return params.push .erased) = .ok paramKinds := by
        have hListMap : decl.params.toList.mapM (declarationParamKind? program decl) =
            some paramKinds.toList := array_mapM_toList_option hParamKinds
        have go : ∀ (ps : List (LCNF.Param .impure)) (ks : List AbiKind) (acc : Array AbiKind),
            ps.mapM (declarationParamKind? program decl) = some ks →
            (ps.map (·.type)).foldlM (fun params type => do
              match ← abiKind? type with
              | some kind => return params.push kind
              | none => return params.push .erased) acc = .ok (acc ++ ks.toArray) := by
          intro ps
          induction ps with
          | nil =>
              intro ks acc hm
              simp only [List.mapM_nil] at hm
              cases hm; simp [pure, Except.pure]
          | cons p rest ih =>
              intro ks acc hm
              rw [List.mapM_cons] at hm
              cases hK : declarationParamKind? program decl p with
              | none => simp [hK, Bind.bind, Option.bind] at hm
              | some k =>
                  simp only [hK, Option.bind_some, Bind.bind] at hm
                  cases hR : rest.mapM (declarationParamKind? program decl) with
                  | none => rw [hR] at hm; cases hm
                  | some krest =>
                      rw [hR] at hm
                      simp only [Option.bind_some, pure, Option.some.injEq] at hm
                      cases hm
                      have hNotErased : erasedOnlyParameter program decl p = false := by
                        simp [erasedOnlyParameter, hExt]
                      unfold declarationParamKind? at hK
                      rw [hNotErased] at hK
                      cases hA : abiKind? p.type with
                      | error _ => simp [hA] at hK
                      | ok opt =>
                          cases opt with
                          | none =>
                              simp only [hA, Option.some.injEq] at hK
                              subst hK
                              simp only [List.map_cons, List.foldlM_cons, hA,
                                Bind.bind, Except.bind, pure, Except.pure]
                              rw [← array_push_append_toArray]
                              exact ih krest (acc.push .erased) hR
                          | some pk =>
                              simp only [hA, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hK
                              subst hK
                              simp only [List.map_cons, List.foldlM_cons, hA,
                                Bind.bind, Except.bind, pure, Except.pure]
                              rw [← array_push_append_toArray]
                              exact ih krest (acc.push pk) hR
        rw [← Array.foldlM_toList, Array.toList_map]
        simpa using go decl.params.toList paramKinds.toList #[] hListMap
      let types : ExternalTypes := { params := decl.params.map (·.type), result := decl.type }
      have hSig : types.signature = .ok { params := paramKinds, results := resKinds } := by
        unfold ExternalTypes.signature
        simp only [Bind.bind, Except.bind, pure, Except.pure]
        rw [← Array.foldlM_toList]
        have hFoldList : types.params.toList.foldlM (fun (params : Array AbiKind) type => do
            match ← abiKind? type with
            | some kind => return params.push kind
            | none => return params.push .erased) #[] = .ok paramKinds := by
          rw [← Array.foldlM_toList] at hFoldParams
          exact hFoldParams
        rw [list_foldlM_congr (g := fun (params : Array AbiKind) type => do
            match ← abiKind? type with
            | some kind => return params.push kind
            | none => return params.push .erased) (fun ps ty _ => by
              cases abiKind? ty with
              | error _ => rfl
              | ok o => cases o <;> rfl), hFoldList, hResKinds]
      let imp : Fir.Wasm.Import := {
        key := .external decl.name
        moduleName := "lean.extern"
        itemName := Symbol.spelling decl.name
        signature := { params := paramKinds, results := resKinds }
        externalTypes? := some { types with isPanicCore := Fir.LeanIR.Spec.isPanicCore decl.name attr } }
      refine ⟨imp, ?_, rfl, rfl, rfl, ⟨{ types with isPanicCore := Fir.LeanIR.Spec.isPanicCore decl.name attr }, rfl, ?_⟩,
        hParamKinds, hResKinds, ?_⟩
      · simp [externalImport, types, hSig, hExt, imp, Bind.bind, Except.bind, pure, Except.pure]
      · simpa [ExternalTypes.signature, types] using hSig
      · intro k hk
        unfold effectiveDeclarationResultKind? at hk
        cases hA : abiKind? decl.type with
        | error _ => simp [hA] at hResMatch
        | ok opt =>
            cases opt with
            | none => simp [hA] at hk
            | some dk =>
                simp only [hA] at hResMatch
                by_cases hT : dk = .tobject
                · subst hT
                  simp only [hA, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hExt,
                    Bind.bind, Option.bind, pure, Option.some.injEq] at hk
                  rw [← hk]; exact hResMatch
                · have hBne : (dk != .tobject) = true := bne_iff_ne.mpr hT
                  simp only [hA, hBne, ↓reduceIte, Bind.bind, Option.bind, pure,
                    Option.some.injEq] at hk
                  rw [← hk]; exact hResMatch

private theorem declHygienic_to_binderNamesUnique
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure}
    (hVal : decl.value = .code code)
    (hHyg : ImpureHygiene.declHygienic decl = true) :
    ImpureHygiene.BinderNamesUnique (ImpureHygiene.paramIds decl.params ++ ImpureHygiene.codeBinders code) := by
  have hU := ImpureHygiene.declHygienic_binderNamesUnique hHyg
  simpa [ImpureHygiene.declBinders, hVal] using hU

private theorem lowerDeclWithClosureCandidates_ok_of_supported
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    (hMem : decl ∈ program.decls)
    (hSup : supportedDecl program decl = true)
    (hNoErased : NoErasedCachedCalls program)
    (hDirect : DirectErasedJumpsProgram program) :
    match decl.value with
    | .extern _ =>
        lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none decl = .ok none
    | .code _ =>
        ∃ fn, lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none decl =
            .ok (some fn) ∧
          fn.name = decl.name ∧
          (∃ paramKinds, declarationParameterKinds? program decl = some paramKinds ∧
            fn.params.map (·.snd) = paramKinds) ∧
          (∀ k, effectiveDeclarationResultKind? decl = some k → fn.results = #[k]) ∧
          (effectiveDeclarationResultKind? decl = none → resultKinds decl.type = .ok fn.results) ∧
          InstrsOps GoodRuntimeOp fn.body ∧
          (collectLabels fn.body).Nodup := by
  cases hVal : decl.value with
  | extern attr =>
      simp [lowerDeclWithClosureCandidates, hVal, pure, Except.pure]
  | code code =>
      have hSupOrig := hSup
      simp only [supportedDecl, Bool.and_eq_true] at hSup
      have hHyg : ImpureHygiene.declHygienic decl = true := hSup.1
      have hTyKn : abiTypeKnown decl.type = true := hSup.2.1.2
      have hBodySup := hSup.2.2
      cases hParams : addSupportedDeclarationParams? program decl with
      | none => simp [hParams] at hBodySup
      | some pLocals =>
          simp only [hParams, hVal] at hBodySup
          have hAllUniq := declHygienic_to_binderNamesUnique hVal hHyg
          have ⟨hParamHyg, hCodeHyg, hPDisjC⟩ := binderNamesUnique_split_append hAllUniq
          obtain ⟨hAddP, ⟨paramKinds, hParamKinds, hPFst, hPSnd⟩, _⟩ :=
            addDeclarationParams_of_supported hParams hParamHyg
          have hBodyLocals := collectLocals_and_effective_of_supported program [] pLocals
            (effectiveDeclarationResultKind? decl) [] [] code hBodySup
          obtain ⟨⟨ins, hRaw⟩, ⟨upd, hEff⟩⟩ := hBodyLocals
          have hColLoc : collectLocals [] code = .ok (applyLocalKindInsertions [] ins) := by
            simp [collectLocals, hRaw, Bind.bind, Except.bind, pure, Except.pure]
          let rawBodyLocals := applyLocalKindInsertions [] ins
          have hRef : refineNamedCallLocalKinds program rawBodyLocals code =
              .ok (applyEffectiveLocalKindUpdates rawBodyLocals upd) := by
            simp [refineNamedCallLocalKinds, hEff, Bind.bind, Except.bind, pure, Except.pure]
          let refinedBodyLocals := applyEffectiveLocalKindUpdates rawBodyLocals upd
          let params := pLocals.reverse
          let locals := refinedBodyLocals.reverse
          let localKinds := params ++ locals
          let ctx : Context := {
            program
            localKinds
            cachedDeclarations := cachedDeclarationNames program
            closureCandidates? := none }
          have hPNamesEq : params.map Prod.fst = ImpureHygiene.paramIds decl.params := by
            simpa [params, ImpureHygiene.paramIds] using hPFst
          have hPLocalsNamesNodup : (pLocals.map fun row => row.fst.name).Nodup := by
            have hPN : (params.map fun row => row.fst.name).Nodup := by
              have h1 := List.Pairwise.map (fun x : FVarId => x.name) (fun _ _ h => h) hParamHyg
              rw [← hPNamesEq, List.map_map] at h1
              exact h1
            have hRev : List.Pairwise (· ≠ ·) (pLocals.map fun row => row.fst.name) := by
              have h2 := List.pairwise_reverse.mpr (hPN.imp fun h => h.symm)
              rw [← List.map_reverse] at h2
              simpa [params] using h2
            exact hRev
          have hAgree : LocalKindsAgree localKinds pLocals := by
            intro x k hx
            rw [findLocalKind?_append, findLocalKind?_reverse_of_names_nodup pLocals x hPLocalsNamesNodup, hx]
          have hCross : ∀ row ∈ pLocals, ∀ b ∈ ImpureHygiene.codeBinders code, row.fst.name ≠ b.name := by
            intro row hRow b hb
            have hInP : row.fst ∈ ImpureHygiene.paramIds decl.params := by
              rw [← hPNamesEq]
              exact List.mem_map.mpr ⟨row, List.mem_reverse.mpr hRow, rfl⟩
            exact hPDisjC row.fst hInP b hb
          have ⟨hLocUpd, hLocJp⟩ := declLocalKinds_of_refined pLocals rawBodyLocals refinedBodyLocals
            code ins upd hRaw hEff rfl rfl hCross hCodeHyg
          have hDirectCode : DirectErasedJumpsCode program [] pLocals code := by
            have hD := hDirect decl hMem
            rw [hVal] at hD
            exact hD pLocals hParams
          have hCached : ∀ name, HasNullaryFap name code → name ∈ ctx.cachedDeclarations :=
            fun name hn => (cachedDeclarationNames_spec program).1 name |>.mpr
              ⟨decl, hMem, code, hVal, hn⟩
          have hNoEr : ∀ name target, HasNullaryFap name code →
              program.findDecl? name = some target →
              effectiveDeclarationResultKind? target ≠ some .erased :=
            fun name target hn hF => hNoErased name (hCached name hn) target hF
          obtain ⟨body, hComp, hBodyOps, hBodyLabUniq, _⟩ :=
            compileCode_ok_of_supported (ctx := ctx) hBodySup hDirectCode hAgree hRaw hEff
              hLocUpd hLocJp hCodeHyg hCached hNoEr
          have hRef' : refineNamedCallLocalKinds program (applyLocalKindInsertions [] ins) code =
              .ok refinedBodyLocals := hRef
          have hComp' : compileCode (Context.mk program
              (List.reverse pLocals ++ List.reverse refinedBodyLocals) []
              (cachedDeclarationNames program) none) code = .ok body := hComp
          cases hEffRes : effectiveDeclarationResultKind? decl with
          | some resKind =>
              refine ⟨Function.mk decl.name params.toArray #[resKind] locals.toArray body,
                ?_, rfl, ⟨paramKinds, hParamKinds, ?_⟩,
                (fun k hk => by cases hk; rfl),
                (fun h => by cases h), hBodyOps,
                nodup_of_binderNamesUnique hBodyLabUniq⟩
              · unfold lowerDeclWithClosureCandidates
                rw [hVal]
                simp only [hAddP, hColLoc, hRef', hComp', hEffRes,
                  Bind.bind, Except.bind, pure, Except.pure]
                rfl
              · apply Array.toList_inj.mp
                simpa [params, Array.toList_map] using hPSnd
          | none =>
              obtain ⟨resKinds, hResKinds, _⟩ := resultKinds_ok_of_abiTypeKnown hTyKn
              refine ⟨Function.mk decl.name params.toArray resKinds locals.toArray body,
                ?_, rfl, ⟨paramKinds, hParamKinds, ?_⟩,
                (fun k hk => by cases hk),
                (fun _ => hResKinds), hBodyOps,
                nodup_of_binderNamesUnique hBodyLabUniq⟩
              · unfold lowerDeclWithClosureCandidates
                rw [hVal]
                simp only [hAddP, hColLoc, hRef', hComp', hEffRes, hResKinds,
                  Bind.bind, Except.bind, pure, Except.pure]
                rfl
              · apply Array.toList_inj.mp
                simpa [params, Array.toList_map] using hPSnd

private theorem filterMapM_ok_of_all {α β ε : Type} {f : α → Except ε (Option β)}
    (xs : Array α) (hAll : ∀ x ∈ xs, ∃ o, f x = .ok o) :
    ∃ ys : Array β, xs.filterMapM f = .ok ys ∧
      (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok (some y)) ∧
      (∀ x ∈ xs, ∀ y, f x = .ok (some y) → y ∈ ys) := by
  have go : ∀ (l : List α) (acc : Array β),
      (∀ x ∈ l, ∃ o, f x = .ok o) →
      ∃ ys : Array β, l.foldlM (fun acc x => do
        match ← f x with
        | some y => return acc.push y
        | none => return acc) acc = .ok ys ∧
        (∀ y ∈ ys, y ∈ acc ∨ ∃ x ∈ l, f x = .ok (some y)) ∧
        (∀ y ∈ acc, y ∈ ys) ∧
        (∀ x ∈ l, ∀ y, f x = .ok (some y) → y ∈ ys) := by
    intro l
    induction l with
    | nil =>
        intro acc _
        exact ⟨acc, rfl, fun y hy => Or.inl hy, fun _ h => h, fun _ h => by cases h⟩
    | cons x rest ih =>
        intro acc hL
        obtain ⟨o, ho⟩ := hL x List.mem_cons_self
        cases o with
        | none =>
            obtain ⟨ys, hFold, hMem, hSub, hMap⟩ := ih acc (fun z hz => hL z (List.mem_cons_of_mem _ hz))
            refine ⟨ys, ?_, ?_, hSub, ?_⟩
            · simp only [List.foldlM_cons, ho, Bind.bind, Except.bind, pure, Except.pure]
              exact hFold
            · intro y hy
              rcases hMem y hy with hy | ⟨z, hz, hfz⟩
              · exact Or.inl hy
              · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
            · intro z hz y hfz
              rcases List.mem_cons.mp hz with rfl | hz
              · rw [ho] at hfz; cases hfz
              · exact hMap z hz y hfz
        | some y0 =>
            obtain ⟨ys, hFold, hMem, hSub, hMap⟩ :=
              ih (acc.push y0) (fun z hz => hL z (List.mem_cons_of_mem _ hz))
            refine ⟨ys, ?_, ?_, fun y hy => hSub y (Array.mem_push.mpr (Or.inl hy)), ?_⟩
            · simp only [List.foldlM_cons, ho, Bind.bind, Except.bind, pure, Except.pure]
              exact hFold
            · intro y hy
              rcases hMem y hy with hy | ⟨z, hz, hfz⟩
              · rcases Array.mem_push.mp hy with hy | rfl
                · exact Or.inl hy
                · exact Or.inr ⟨x, List.mem_cons_self, ho⟩
              · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
            · intro z hz y hfz
              rcases List.mem_cons.mp hz with rfl | hz
              · rw [ho] at hfz; cases hfz
                exact hSub y0 (Array.mem_push.mpr (Or.inr rfl))
              · exact hMap z hz y hfz
  obtain ⟨ys, hFold, hMem, _, hMap⟩ := go xs.toList #[] (fun x hx => hAll x (Array.mem_toList_iff.mp hx))
  refine ⟨ys, ?_, ?_, ?_⟩
  · unfold Array.filterMapM
    rw [← Array.foldlM_toList]
    exact hFold
  · intro y hy
    rcases hMem y hy with hEmp | ⟨x, hx, hfx⟩
    · simp at hEmp
    · exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩
  · intro x hx y hfx
    exact hMap x (Array.mem_toList_iff.mpr hx) y hfx

/-- **General module-level lowering coverage**: every `WasmSupported` program
lowers cleanly to a symbolic Wasm module. -/
theorem lower_ok_of_supported
    {program : ImpureProgram}
    (hSup : WasmSupported program) :
    ∃ m, Fir.Wasm.lower program = .ok m := by
  have hNoErased := noErasedCachedCalls_of_wasmSupported hSup
  have hDirect := directErasedJumpsProgram_of_wasmSupported hSup
  have hNoApply := noApplyNameCollision_of_wasmSupported hSup
  have hAllDecl : ∀ d ∈ program.decls, supportedDecl program d = true := by
    simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
    exact Array.all_eq_true'.mp hSup.1.1
  have hLowerAll : ∀ d ∈ program.decls,
      ∃ o, lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none d = .ok o := by
    intro d hd
    have hD := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
    cases hV : d.value with
    | extern _ => rw [hV] at hD; exact ⟨none, hD⟩
    | code _ => rw [hV] at hD; obtain ⟨fn, hFn, _⟩ := hD; exact ⟨some fn, hFn⟩
  obtain ⟨declared, hFns, hFnFrom, _⟩ := filterMapM_ok_of_all program.decls hLowerAll
  let applied := applyFunctions program program.decls declared
  have hFnOps : ∀ f ∈ declared ++ applied, InstrsOps GoodRuntimeOp f.body := by
    intro f hf
    rcases Array.mem_append.mp hf with hD | hA
    · obtain ⟨d, hd, hEq⟩ := hFnFrom f hD
      have hDec := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
      cases hV : d.value with
      | extern _ => rw [hV] at hDec; rw [hDec] at hEq; cases hEq
      | code _ =>
          rw [hV] at hDec
          obtain ⟨fn, hFn, _, _, _, _, hOps, _⟩ := hDec
          rw [hFn] at hEq; cases hEq; exact hOps
    · obtain ⟨n, rfl⟩ := mem_applyFunctions hA
      exact (applyFunction_ops_and_labels program program.decls (n + 1)).1
  have hOpsSpec := collectRuntimeOps_spec (declared ++ applied) hFnOps
  have hExtAll : ∀ d ∈ program.decls, ∃ o, externalDeclarationRow d = .ok o := by
    intro d hd
    cases hV : d.value with
    | code _ => exact ⟨none, by simp [externalDeclarationRow, hV, pure, Except.pure]⟩
    | extern attr =>
        obtain ⟨imp, hImp, _⟩ := externalImport_ok_of_supported hV (hAllDecl d hd)
        exact ⟨some imp, by simp [externalDeclarationRow, hV, hImp, pure, Except.pure]⟩
  obtain ⟨extImports, hExt, _, _⟩ := filterMapM_ok_of_all program.decls hExtAll
  refine ⟨loweredModule program declared applied extImports, ?_⟩
  exact lowerWithClosureTargetFilter_ok_iff.mpr ⟨declared, extImports, hFns, hExt,
    fun f hf => findDecl?_eq_none_of_mem_applyFunctions hNoApply hf,
    fun op hop => (hOpsSpec.1 op hop).1, rfl⟩

/-! ## Section 5: General symbolic validation and `lowerWithTailCalls` coverage -/

/-! ### Part 5A: Module-shape & check-index infrastructure -/

local instance : LawfulHashable AbiKind where
  hash_eq := by
    intro a b h
    cases LawfulBEq.eq_of_beq h
    rfl

local instance : LawfulHashable (Array AbiKind) where
  hash_eq := by
    intro a b h
    cases LawfulBEq.eq_of_beq h
    rfl

local instance : ReflBEq ImportKey where
  rfl := by
    intro a
    cases a with
    | runtime op => exact beq_self_eq_true op
    | external n => exact beq_self_eq_true n

local instance : LawfulBEq ImportKey where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b
    · exact congrArg ImportKey.runtime (eq_of_beq h)
    · cases h
    · cases h
    · exact congrArg ImportKey.external (eq_of_beq h)

local instance : LawfulHashable ImportKey where
  hash_eq := by
    intro a b h
    cases LawfulBEq.eq_of_beq h
    rfl

private def firstDup' [BEq α] [Hashable α] (values : Array α) : Option α := Id.run do
  let mut seen := Std.HashSet.emptyWithCapacity values.size
  let mut duplicates := Std.HashSet.emptyWithCapacity values.size
  for value in values do
    if seen.contains value then duplicates := duplicates.insert value
    else seen := seen.insert value
  for value in values do
    if duplicates.contains value then return some value
  return none

private def dupStep' [BEq α] [Hashable α]
    (state : Std.HashSet α × Std.HashSet α) (value : α) :
    Std.HashSet α × Std.HashSet α :=
  if state.1.contains value then (state.1, state.2.insert value)
  else (state.1.insert value, state.2)

private def hashSetOfArray' [BEq α] [Hashable α] (values : Array α) : Std.HashSet α :=
  values.foldl (init := Std.HashSet.emptyWithCapacity values.size) fun seen value =>
    seen.insert value

private theorem firstDup'_none_of_nodup [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (values : Array α) (hUniq : values.toList.Nodup) :
    firstDup' values = none := by
  have hScan1 : ∀ (xs : List α) (seen dups : Std.HashSet α),
      xs.Nodup →
      (∀ v ∈ xs, seen.contains v = false) →
      (∀ v, dups.contains v = false) →
      ∀ q, (xs.foldl dupStep' (seen, dups)).2.contains q = false := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hD q; exact hD q
    | cons hd tl ih =>
        intro seen dups hU hFresh hD q
        have hU' := List.nodup_cons.mp hU
        have hHdF : seen.contains hd = false := hFresh hd List.mem_cons_self
        have hTlF : ∀ v ∈ tl, (seen.insert hd).contains v = false := by
          intro v hv
          have hNe : hd ≠ v := fun hEq => hU'.1 (hEq ▸ hv)
          rw [Std.HashSet.contains_insert, beq_eq_false_iff_ne.mpr hNe]
          simpa using hFresh v (List.mem_cons_of_mem _ hv)
        simpa [List.foldl_cons, dupStep', hHdF] using ih (seen.insert hd) dups hU'.2 hTlF hD q
  have hScan2 : ∀ (xs : List α) (dups : Std.HashSet α),
      (∀ v, dups.contains v = false) →
      (forIn xs (none, ()) (fun value _ =>
        if value ∈ dups then pure (.done (some (some value), ()))
        else pure (.yield (none, ())) : α → _ → Id _)).run.fst = none := by
    intro xs dups hD
    induction xs with
    | nil => rfl
    | cons v vs ih =>
        have hNot : v ∉ dups := by
          intro hMem
          have hT : dups.contains v = true := Std.HashSet.contains_iff_mem.mpr hMem
          rw [hD v] at hT; cases hT
        simp [hNot, ih]
  have hBody : ∀ (v : α) (s : Std.HashSet α × Std.HashSet α),
      (if v ∈ s.1 then pure (ForInStep.yield (s.1, s.2.insert v))
        else pure (ForInStep.yield (s.1.insert v, s.2)) : Id _) =
        pure (ForInStep.yield (dupStep' s v)) := by
    intro v s
    by_cases h : v ∈ s.1 <;> simp [h, dupStep']
  have hDupsEmpty : ∀ q,
      (values.toList.foldl dupStep'
        (Std.HashSet.emptyWithCapacity values.size, Std.HashSet.emptyWithCapacity values.size)).2.contains q = false :=
    hScan1 values.toList _ _ hUniq
      (fun _ _ => by simp [Std.HashSet.contains_emptyWithCapacity])
      (fun _ => by simp [Std.HashSet.contains_emptyWithCapacity])
  simp [firstDup', hBody]
  rw [← Array.forIn_toList, hScan2 values.toList _ (by
    simpa [Array.foldl_toList] using hDupsEmpty)]
  rfl

private theorem hashSetOfArray'_contains_of_mem [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (xs : Array α) {x : α} (hMem : x ∈ xs) :
    (hashSetOfArray' xs).contains x = true := by
  have go : ∀ (l : List α) (s : Std.HashSet α),
      (s.contains x = true ∨ x ∈ l) →
      (l.foldl (fun seen v => seen.insert v) s).contains x = true := by
    intro l; induction l with
    | nil => intro s h; rcases h with h | h; exact h; cases h
    | cons hd tl ih =>
        intro s h
        apply ih
        rcases h with hs | hm
        · exact Or.inl (by simp [Std.HashSet.contains_insert, hs])
        · rcases List.mem_cons.mp hm with rfl | htl
          · exact Or.inl (by simp [Std.HashSet.contains_insert])
          · exact Or.inr htl
  unfold hashSetOfArray'
  rw [← Array.foldl_toList]
  exact go xs.toList _ (Or.inr (Array.mem_toList_iff.mpr hMem))

private theorem list_allUnique_of_nodup [BEq α] [LawfulBEq α]
    {xs : List α} (h : xs.Nodup) : listAllUnique xs = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      have ⟨hNot, hRest⟩ := List.nodup_cons.mp h
      simp [listAllUnique, hNot, ih hRest]

private theorem array_forM_ok_of_all {α ε : Type} {f : α → Except ε Unit}
    (xs : Array α) (hAll : ∀ x ∈ xs, f x = .ok ()) :
    xs.forM f = .ok () := by
  have go : ∀ (l : List α), (∀ x ∈ l, f x = .ok ()) →
      l.foldlM (fun _ x => f x) PUnit.unit = .ok () := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro h
        simp only [List.foldlM_cons, h hd List.mem_cons_self, Bind.bind, Except.bind]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  unfold Array.forM
  rw [← Array.foldlM_toList]
  exact go xs.toList fun x hx => hAll x (Array.mem_toList_iff.mp hx)

private theorem array_forIn_unit_ok_of_all {α ε : Type}
    {f : α → Unit → Except ε (ForInStep Unit)}
    (xs : Array α) (hAll : ∀ x ∈ xs, f x () = .ok (.yield ())) :
    forIn xs () f = .ok () := by
  have go : ∀ (l : List α), (∀ x ∈ l, f x () = .ok (.yield ())) →
      forIn l () f = .ok () := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro h
        simp only [List.forIn_cons, h hd List.mem_cons_self, Bind.bind, Except.bind]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  rw [← Array.forIn_toList]
  exact go xs.toList fun x hx => hAll x (Array.mem_toList_iff.mp hx)

private def validateModuleShapeSpec (index : CheckIndex) (module : Fir.Wasm.Module) :
    Except SymbolicError Unit := do
  let functionNames := module.functions.map (·.name)
  if let some name := firstDup' functionNames then
    throw (.duplicateFunction name)
  if let some name := firstDup' module.closureDispatch then
    throw (.duplicateClosureTarget name)
  if let some descriptor := firstDup' module.closureDescriptors then
    throw (.duplicateClosureDescriptor descriptor)
  let closureTargets := hashSetOfArray' module.closureDispatch
  let closureDescriptors := hashSetOfArray' module.closureDescriptors
  for operation in module.runtimeOperations do
    if let some name := operation.closureTarget? then
      unless closureTargets.contains name do
        throw (.missingClosureTarget name)
    if let some descriptor := operation.closureDescriptor? then
      unless closureDescriptors.contains descriptor do
        throw (.missingClosureDescriptor descriptor)
  let expectedOperations := collectRuntimeOps module.functions
  unless runtimeOperationsCover module.runtimeOperations expectedOperations do
    throw .runtimeOperationOrder
  validateOperations module.runtimeOperations.toList 0
  let expectedImports := module.runtimeOperations.mapIdx runtimeImport
  validateImportPrefix expectedImports.toList module.imports.toList 0
  if (firstDup' (module.imports.map (·.key))).isSome then
    throw .duplicateImportKey
  let importNames := module.imports.map fun import_ =>
    (import_.moduleName, import_.itemName)
  if let some (moduleName, itemName) := firstDup' importNames then
    throw (.duplicateImportName moduleName itemName)
  let externalNames := module.imports.filterMap (·.declaration?)
  if let some name := firstDup' (externalNames ++ functionNames) then
    throw (.duplicateDeclaration name)
  if let some name := firstDup' module.exports then
    throw (.duplicateExport name)
  let functionNameSet := hashSetOfArray' functionNames
  for name in module.exports do
    unless functionNameSet.contains name do
      throw (.unknownExport name)
  if let some memory := module.memory then
    unless memory.pagesMin.toNat ≤ 65536 do
      throw .invalidMemoryLimits
    if let some pagesMax := memory.pagesMax then
      unless memory.pagesMin.toNat ≤ pagesMax.toNat &&
          pagesMax.toNat ≤ 65536 do
        throw .invalidMemoryLimits
    if let some exportName := memory.exportName then
      if module.exports.any (·.toString == exportName) then
        throw (.duplicateExport (Name.mkSimple exportName))
  else if !module.dataSegments.isEmpty then
    throw (.dataSegmentWithoutMemory 0)
  if let some memory := module.memory then
    let initialBytes := memory.pagesMin.toNat * 65536
    for (segment, index) in module.dataSegments.toList.zipIdx do
      unless segment.offset.toNat + segment.bytes.size ≤ initialBytes do
        throw (.dataSegmentOutOfBounds index)
  if (firstDup' module.initializers).isSome then
    throw (.invalidInitializer module.initializers[0]!)
  for initializer in module.initializers do
    let some signature := index.callSignature? (.declaration initializer) |
      throw (.invalidInitializer initializer)
    unless signature.params.isEmpty && signature.results.size == 1 do
      throw (.invalidInitializer initializer)
  for (global, index) in module.globals.toList.zipIdx do
    unless global.kind.valueType == global.init.valueType do
      throw (.invalidGlobalInitializer index)

private theorem validateModuleShape_eq_spec (m : Fir.Wasm.Module) :
    validateModuleShape m = validateModuleShapeSpec m.checkIndex m := rfl

private theorem validateModule_ok_of_parts {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hFns : ∀ f ∈ m.functions, validateFunction m f = .ok ()) :
    validateModule m = .ok () := by
  have hUnfold : validateModule m = (do
      validateModuleShape m
      (unless m.lazyCacheInitializersValid do
        throw (.invalidInitializer m.initializers[0]!))
      m.functions.forM (validateFunction m)) := rfl
  rw [hUnfold, hShape]
  simp only [hLazy, ↓reduceIte, Bind.bind, Except.bind]
  exact array_forM_ok_of_all m.functions hFns

private theorem collectClosureDispatch_spec (ops : Array RuntimeOp) :
    (collectClosureDispatch ops).toList.Nodup ∧
    ∀ op ∈ ops, ∀ name, op.closureTarget? = some name → name ∈ collectClosureDispatch ops := by
  have go : ∀ (xs : List RuntimeOp) (acc : Array Name),
      acc.toList.Nodup →
      let res := xs.foldl (fun targets operation =>
        match operation.closureTarget? with
        | none => targets
        | some target => if targets.contains target then targets else targets.push target) acc
      res.toList.Nodup ∧
      (∀ x ∈ acc, x ∈ res) ∧
      (∀ op ∈ xs, ∀ name, op.closureTarget? = some name → name ∈ res) := by
    intro xs
    induction xs with
    | nil =>
        intro acc hN
        exact ⟨hN, fun _ h => h, fun _ h => by cases h⟩
    | cons op rest ih =>
        intro acc hN
        simp only [List.foldl_cons]
        cases hT : op.closureTarget? with
        | none =>
            have ⟨h1, h2, h3⟩ := ih acc hN
            exact ⟨h1, h2, fun o ho n hn => by
              rcases List.mem_cons.mp ho with rfl | ho
              · rw [hT] at hn; cases hn
              · exact h3 o ho n hn⟩
        | some name =>
            by_cases hC : acc.contains name = true
            · simp only [hC, ↓reduceIte]
              have ⟨h1, h2, h3⟩ := ih acc hN
              exact ⟨h1, h2, fun o ho n hn => by
                rcases List.mem_cons.mp ho with rfl | ho
                · rw [hT] at hn; cases hn
                  exact h2 name (by simpa using hC)
                · exact h3 o ho n hn⟩
            · have hCF : acc.contains name = false := Bool.eq_false_iff.mpr hC
              simp only [hCF, Bool.false_eq_true, ↓reduceIte]
              have hNotMem : name ∉ acc.toList := by
                intro hm; apply hC; simpa using hm
              have hN' : (acc.push name).toList.Nodup := by
                rw [Array.toList_push]
                exact List.nodup_append.mpr ⟨hN, by simp, fun a ha b hb hEq => by
                  simp only [List.mem_singleton] at hb; subst hb; subst hEq; exact hNotMem ha⟩
              have ⟨h1, h2, h3⟩ := ih (acc.push name) hN'
              exact ⟨h1, fun x hx => h2 x (Array.mem_push.mpr (Or.inl hx)), fun o ho n hn => by
                rcases List.mem_cons.mp ho with rfl | ho
                · rw [hT] at hn; cases hn
                  exact h2 name (Array.mem_push.mpr (Or.inr rfl))
                · exact h3 o ho n hn⟩
  unfold collectClosureDispatch
  rw [← Array.foldl_toList]
  have ⟨h1, _, h3⟩ := go ops.toList #[] (by simp)
  exact ⟨h1, fun op hop n hn => h3 op (Array.mem_toList_iff.mpr hop) n hn⟩

private theorem collectClosureDescriptors_spec (ops : Array RuntimeOp) :
    (collectClosureDescriptors ops).toList.Nodup ∧
    ∀ op ∈ ops, ∀ desc, op.closureDescriptor? = some desc → desc ∈ collectClosureDescriptors ops := by
  have go : ∀ (xs : List RuntimeOp) (acc : Array (Array AbiKind)),
      acc.toList.Nodup →
      let res := xs.foldl (fun descriptors operation =>
        match operation.closureDescriptor? with
        | none => descriptors
        | some descriptor =>
            if descriptors.contains descriptor then descriptors else descriptors.push descriptor) acc
      res.toList.Nodup ∧
      (∀ x ∈ acc, x ∈ res) ∧
      (∀ op ∈ xs, ∀ desc, op.closureDescriptor? = some desc → desc ∈ res) := by
    intro xs
    induction xs with
    | nil =>
        intro acc hN
        exact ⟨hN, fun _ h => h, fun _ h => by cases h⟩
    | cons op rest ih =>
        intro acc hN
        simp only [List.foldl_cons]
        cases hT : op.closureDescriptor? with
        | none =>
            have ⟨h1, h2, h3⟩ := ih acc hN
            exact ⟨h1, h2, fun o ho d hd => by
              rcases List.mem_cons.mp ho with rfl | ho
              · rw [hT] at hd; cases hd
              · exact h3 o ho d hd⟩
        | some desc =>
            by_cases hC : acc.contains desc = true
            · simp only [hC, ↓reduceIte]
              have ⟨h1, h2, h3⟩ := ih acc hN
              exact ⟨h1, h2, fun o ho d hd => by
                rcases List.mem_cons.mp ho with rfl | ho
                · rw [hT] at hd; cases hd
                  exact h2 desc (by simpa using hC)
                · exact h3 o ho d hd⟩
            · have hCF : acc.contains desc = false := Bool.eq_false_iff.mpr hC
              simp only [hCF, Bool.false_eq_true, ↓reduceIte]
              have hNotMem : desc ∉ acc.toList := by
                intro hm; apply hC; simpa using hm
              have hN' : (acc.push desc).toList.Nodup := by
                rw [Array.toList_push]
                exact List.nodup_append.mpr ⟨hN, by simp, fun a ha b hb hEq => by
                  simp only [List.mem_singleton] at hb; subst hb; subst hEq; exact hNotMem ha⟩
              have ⟨h1, h2, h3⟩ := ih (acc.push desc) hN'
              exact ⟨h1, fun x hx => h2 x (Array.mem_push.mpr (Or.inl hx)), fun o ho d hd => by
                rcases List.mem_cons.mp ho with rfl | ho
                · rw [hT] at hd; cases hd
                  exact h2 desc (Array.mem_push.mpr (Or.inr rfl))
                · exact h3 o ho d hd⟩
  unfold collectClosureDescriptors
  rw [← Array.foldl_toList]
  have ⟨h1, _, h3⟩ := go ops.toList #[] (by simp)
  exact ⟨h1, fun op hop d hd => h3 op (Array.mem_toList_iff.mpr hop) d hd⟩

private theorem validateOperations_ok_of_good (ops : List RuntimeOp) (idx : Nat)
    (hGood : ∀ op ∈ ops, GoodRuntimeOp op) :
    validateOperations ops idx = .ok () := by
  induction ops generalizing idx with
  | nil => rfl
  | cons op rest ih =>
      have ⟨hWF, hNoCl⟩ := hGood op List.mem_cons_self
      simp only [validateOperations, hWF, hNoCl, ↓reduceIte, Bind.bind, Except.bind]
      exact ih (idx + 1) fun o ho => hGood o (List.mem_cons_of_mem _ ho)

private theorem validateImportPrefix_ok_of_lowered
    (expected : List Fir.Wasm.Import) (ext : List Fir.Wasm.Import) (idx : Nat)
    (hNoExt : ∀ imp ∈ expected, imp.externalTypes? = none)
    (hExt : ∀ imp ∈ ext,
      (∃ name, imp.key = .external name) ∧
      (∃ types, imp.externalTypes? = some types ∧ types.signature = .ok imp.signature)) :
    validateImportPrefix expected (expected ++ ext) idx = .ok () := by
  have hGo : ∀ (xs : List Fir.Wasm.Import) (k : Nat),
      (∀ imp ∈ xs, (∃ name, imp.key = .external name) ∧
        (∃ types, imp.externalTypes? = some types ∧ types.signature = .ok imp.signature)) →
      validateImportPrefix.go xs k = .ok () := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons imp rest ih =>
        intro k hAll
        obtain ⟨⟨name, hKey⟩, ⟨types, hTy, hSig⟩⟩ := hAll imp List.mem_cons_self
        have hBeq : (imp.signature == imp.signature) = true := by
          cases imp.signature with
          | mk ps rs =>
              change (ps == ps && rs == rs) = true
              simp
        unfold validateImportPrefix.go
        simp only [hKey, hTy, hSig, hBeq, ↓reduceIte]
        exact ih (k + 1) fun x hx => hAll x (List.mem_cons_of_mem _ hx)
  induction expected generalizing idx with
  | nil =>
      exact hGo ext idx hExt
  | cons imp rest ih =>
      have hENone : imp.externalTypes? = none := hNoExt imp List.mem_cons_self
      have hBeq : (imp == imp) = true := by
        cases imp with
        | mk k m i s e =>
            simp only at hENone; subst hENone
            have hSig : (s == s) = true := by
              cases s with
              | mk ps rs =>
                  change (ps == ps && rs == rs) = true
                  rw [beq_self_eq_true ps, beq_self_eq_true rs]
                  rfl
            change Fir.Wasm.instBEqImport.beq _ _ = true
            unfold Fir.Wasm.instBEqImport.beq
            dsimp only
            rw [beq_self_eq_true k, beq_self_eq_true m, beq_self_eq_true i, hSig]
            rfl
      simp only [List.cons_append, validateImportPrefix, hBeq, ↓reduceIte]
      exact ih (idx + 1) fun x hx => hNoExt x (List.mem_cons_of_mem _ hx)

private theorem nat_toDigitsCore_digits (fuel n : Nat) (ds : List Char)
    (hDs : ∀ c ∈ ds, c.isDigit = true) :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, c.isDigit = true := by
  induction fuel generalizing n ds with
  | zero => exact hDs
  | succ f ih =>
      have hDigit : (Nat.digitChar (n % 10)).isDigit = true := by
        have hLt : n % 10 < 10 := Nat.mod_lt n (by omega)
        match n % 10, hLt with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
        | _ + 10, h => omega
      unfold Nat.toDigitsCore
      dsimp only
      by_cases hDiv : n / 10 = 0
      · simp only [hDiv, ↓reduceIte]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hDigit
        · exact hDs c hc
      · simp only [hDiv, ↓reduceIte]
        apply ih
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hDigit
        · exact hDs c hc

private theorem nat_toDigits_digits (n : Nat) :
    ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true :=
  nat_toDigitsCore_digits (n + 1) n [] (fun _ h => by cases h)

private def parseDecDigits (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: rest => parseDecDigits (10 * acc + (c.toNat - '0'.toNat)) rest

private theorem parseDecDigits_toDigitsCore (fuel n : Nat) (hLt : n < fuel)
    (ds : List Char) :
    parseDecDigits 0 (Nat.toDigitsCore 10 fuel n ds) = parseDecDigits n ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
      have hDVal : (Nat.digitChar (n % 10)).toNat - '0'.toNat = n % 10 := by
        have hMod : n % 10 < 10 := Nat.mod_lt n (by omega)
        match n % 10, hMod with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
        | _ + 10, h => omega
      unfold Nat.toDigitsCore
      dsimp only
      by_cases hDiv : n / 10 = 0
      · simp only [hDiv, ↓reduceIte]
        have hSmall : n < 10 := Nat.div_eq_zero_iff.mp hDiv |>.resolve_left (by omega)
        have hModEq : n % 10 = n := Nat.mod_eq_of_lt hSmall
        dsimp only [parseDecDigits]
        rw [hDVal, hModEq]
        simp only [Nat.mul_zero, Nat.zero_add]
      · simp only [hDiv, ↓reduceIte]
        have hDivLt : n / 10 < f := by omega
        rw [ih (n / 10) hDivLt]
        dsimp only [parseDecDigits]
        rw [hDVal]
        have hEq : 10 * (n / 10) + n % 10 = n := by omega
        rw [hEq]

private theorem nat_toDigits_inj {i j : Nat}
    (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have hi := parseDecDigits_toDigitsCore (i + 1) i (Nat.lt_succ_self i) []
  have hj := parseDecDigits_toDigitsCore (j + 1) j (Nat.lt_succ_self j) []
  change parseDecDigits 0 (Nat.toDigits 10 i) = i at hi
  change parseDecDigits 0 (Nat.toDigits 10 j) = j at hj
  rw [← hi, ← hj, h]

private theorem takeWhile_append_of_all_and_not_last {α : Type} (p : α → Bool)
    (xs ys : List α) (b : α)
    (hAll : ∀ x ∈ xs, p x = true) (hNot : p b = false) :
    (xs ++ b :: ys).takeWhile p = xs := by
  induction xs with
  | nil => simp [hNot]
  | cons a rest ih =>
      simp [hAll a List.mem_cons_self, ih fun x hx => hAll x (List.mem_cons_of_mem _ hx)]

private theorem runtimeImport_itemName_inj {i j : Nat} {op1 op2 : RuntimeOp}
    (h : (runtimeImport i op1).itemName = (runtimeImport j op2).itemName) : i = j := by
  have hChars : (runtimeImport i op1).itemName.toList = (runtimeImport j op2).itemName.toList :=
    congrArg String.toList h
  have hFmt : ∀ (op : RuntimeOp) (n : Nat),
      ((runtimeImport n op).itemName.toList.reverse.takeWhile Char.isDigit).reverse =
        Nat.toDigits 10 n := by
    intro op n
    have hStr : (runtimeImport n op).itemName = op.stem ++ "_" ++ Nat.repr n := rfl
    rw [hStr, String.toList_append, String.toList_append, List.reverse_append, List.reverse_append]
    have hRepr : (Nat.repr n).toList = Nat.toDigits 10 n := by
      simp [Nat.repr]
    rw [hRepr]
    have hUnder : ("_").toList.reverse = ['_'] := rfl
    rw [hUnder, List.singleton_append]
    have hAllDig : ∀ c ∈ (Nat.toDigits 10 n).reverse, c.isDigit = true :=
      fun c hc => nat_toDigits_digits n c (List.mem_reverse.mp hc)
    rw [takeWhile_append_of_all_and_not_last Char.isDigit _ _ '_' hAllDig rfl, List.reverse_reverse]
  have hDig : Nat.toDigits 10 i = Nat.toDigits 10 j := by
    rw [← hFmt op1 i, ← hFmt op2 j, hChars]
  exact nat_toDigits_inj hDig

private theorem runtimeImport_names_nodup (ops : Array RuntimeOp) :
    ((ops.mapIdx runtimeImport).map fun imp => (imp.moduleName, imp.itemName)).toList.Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj hEq
  simp only [Array.toList_map, List.getElem_map, Array.getElem_toList, Array.getElem_mapIdx,
    Prod.mk.injEq] at hEq
  exact runtimeImport_itemName_inj hEq.2

private theorem findDecl?_eq_some_of_mem_unique {program : ImpureProgram}
    (hNames : program.NamesUnique) {decl : LCNF.Decl .impure} (hMem : decl ∈ program.decls) :
    program.findDecl? decl.name = some decl := by
  unfold Program.findDecl?
  have hListUniq : (program.decls.toList.map (fun d : LCNF.Decl .impure => d.name)).Nodup :=
    List.Pairwise.map (fun d : LCNF.Decl .impure => d.name) (fun _ _ h => h) hNames
  have go : ∀ (ds : List (LCNF.Decl .impure)),
      (ds.map (·.name)).Nodup → decl ∈ ds →
      ds.find? (fun d => d.name == decl.name) = some decl := by
    intro ds; induction ds with
    | nil => intro _ h; cases h
    | cons d rest ih =>
        intro hU hM
        simp only [List.map_cons, List.nodup_cons] at hU
        rcases List.mem_cons.mp hM with rfl | hR
        · simp [List.find?]
        · have hNe : d.name ≠ decl.name := fun hEq =>
            hU.1 (List.mem_map.mpr ⟨decl, hR, hEq.symm⟩)
          simp [List.find?, beq_eq_false_iff_ne.mpr hNe, ih hU.2 hR]
  rw [← Array.find?_toList]
  exact go program.decls.toList hListUniq (Array.mem_toList_iff.mpr hMem)

mutual

private theorem hasNullaryFap_supported_spec
    {program : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {code : LCNF.Code .impure} {name : Name}
    (hSup : supportedCodeWithJoins program joins locals expectedResult facts sharing code = true)
    (hFap : HasNullaryFap name code) :
    ∃ target k, program.findDecl? name = some target ∧
      target.params = #[] ∧
      effectiveDeclarationResultKind? target = some k := by
  match code with
  | .let decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hKind : supportedLetDeclKind? program locals decl with
      | none => simp [hKind] at hSup
      | some kind =>
          simp only [hKind] at hSup
          rw [HasNullaryFap] at hFap
          rcases hFap with ⟨args, hVal, hEmpty⟩ | hCont
          · unfold supportedLetDeclKind? at hKind
            rw [hVal] at hKind
            cases hDecl : abiValueKind? decl.type with
            | none => simp [hDecl] at hKind
            | some dk =>
                simp only [hDecl] at hKind
                unfold supportedNamedCall at hKind
                cases hFind : program.findDecl? name with
                | none => simp [hFind] at hKind
                | some target =>
                    simp only [hFind] at hKind
                    cases hArgs : supportedDeclarationArgumentKinds? program locals target args with
                    | none => simp [hArgs] at hKind
                    | some _ =>
                        cases hRes : effectiveDeclarationResultKind? target with
                        | none => simp [hArgs, hRes] at hKind
                        | some targetRes =>
                            unfold supportedDeclarationArgumentKinds? at hArgs
                            by_cases hNe : (args.size != target.params.size) = true
                            · simp [hNe] at hArgs
                            · have hSz : args.size = target.params.size := by
                                simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hNe
                                exact hNe
                              have hZero : args.size = 0 := by
                                simpa [Array.isEmpty] using hEmpty
                              have hPEmp : target.params = #[] := by
                                cases hTP : target.params with
                                | mk l =>
                                    cases l with
                                    | nil => rfl
                                    | cons _ _ => simp [hTP] at hSz; omega
                              exact ⟨target, targetRes, rfl, hPEmp, hRes⟩
          · exact hasNullaryFap_supported_spec hSup hCont
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · simp only [Bool.and_eq_true] at hSup
        rw [HasNullaryFap] at hFap
        rcases hFap with hB | hC
        · exact hasNullaryFap_supported_spec hSup.1.2 hB
        · exact hasNullaryFap_supported_spec hSup.2 hC
      · cases hSup
  | .cases cases =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      have hAlts := hSup.2
      cases hD : findLocalKind? locals cases.discr with
      | none => simp [hD] at hAlts
      | some dk =>
          simp only [hD] at hAlts
          cases hM : supportedCaseDiscriminatorMode? dk with
          | none => simp [hM] at hAlts
          | some mode =>
              simp only [hM] at hAlts
              rw [HasNullaryFap] at hFap
              exact hasNullaryFapAlts_supported_spec hAlts hFap
  | .oset objId _ arg continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hO : findLocalKind? locals objId with
      | none => simp [hO] at hSup
      | some ok =>
          cases ok <;> try (simp [hO] at hSup)
          cases hA : supportedArgKind? locals arg with
          | none => simp [hA] at hSup
          | some _ =>
              simp only [hA, Bool.and_eq_true] at hSup
              rw [HasNullaryFap] at hFap
              exact hasNullaryFap_supported_spec hSup.2 hFap
  | .uset _ _ _ continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFap] at hFap
      exact hasNullaryFap_supported_spec hSup.2 hFap
  | .sset objId _ _ fieldId ty continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hO : findLocalKind? locals objId with
      | none => simp [hO] at hSup
      | some ok =>
          cases ok <;> try (simp [hO] at hSup)
          cases hF : findLocalKind? locals fieldId with
          | none => simp [hF] at hSup
          | some _ =>
              cases hA : abiValueKind? ty with
              | none => simp [hF, hA] at hSup
              | some _ =>
                  simp only [hF, hA, Bool.and_eq_true] at hSup
                  rw [HasNullaryFap] at hFap
                  exact hasNullaryFap_supported_spec hSup.2 hFap
  | .setTag _ _ continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFap] at hFap
      exact hasNullaryFap_supported_spec hSup.2 hFap
  | .inc _ _ _ persistent continuation =>
      rw [HasNullaryFap] at hFap
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          exact hasNullaryFap_supported_spec hSup hFap
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact hasNullaryFap_supported_spec hSup.2 hFap
  | .dec _ _ _ persistent _ continuation =>
      rw [HasNullaryFap] at hFap
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          exact hasNullaryFap_supported_spec hSup hFap
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact hasNullaryFap_supported_spec hSup.2 hFap
  | .del _ continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFap] at hFap
      exact hasNullaryFap_supported_spec hSup.2 hFap
  | .jmp _ _ | .return _ | .unreach _ =>
      rw [HasNullaryFap] at hFap; exact False.elim hFap
termination_by sizeOf code
decreasing_by
  all_goals simp_wf <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

private theorem hasNullaryFapAlts_supported_spec
    {program : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {mode : CaseDiscriminatorMode}
    {discr : FVarId} {alts : List (LCNF.Alt .impure)} {name : Name}
    (hSup : supportedAltsWithJoins program joins locals expectedResult facts sharing mode discr alts = true)
    (hFap : HasNullaryFapAlts name alts) :
    ∃ target k, program.findDecl? name = some target ∧
      target.params = #[] ∧
      effectiveDeclarationResultKind? target = some k := by
  match alts with
  | [] => rw [HasNullaryFapAlts] at hFap; exact False.elim hFap
  | .ctorAlt _ code :: rest =>
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFapAlts] at hFap
      rcases hFap with hC | hR
      · exact hasNullaryFap_supported_spec hSup.1.2 hC
      · exact hasNullaryFapAlts_supported_spec hSup.2 hR
  | .default code :: rest =>
      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
      rw [HasNullaryFapAlts] at hFap
      rcases hFap with hC | hR
      · exact hasNullaryFap_supported_spec hSup.1 hC
      · exact hasNullaryFapAlts_supported_spec hSup.2 hR
  | .alt _ _ _ h :: _ => nomatch h
termination_by sizeOf alts
decreasing_by all_goals simp_wf <;> omega

end

private theorem filterMapM_nodup_image {α β γ ε : Type}
    {f : α → Except ε (Option β)} {g : β → γ} {h : α → γ}
    {xs : Array α} {ys : Array β}
    (hFM : xs.filterMapM f = .ok ys)
    (hUniq : (xs.toList.map h).Nodup)
    (hCompat : ∀ x ∈ xs, ∀ y, f x = .ok (some y) → g y = h x) :
    (ys.toList.map g).Nodup := by
  have go : ∀ (l : List α) (acc : Array β),
      (l.map h).Nodup →
      (acc.toList.map g).Nodup →
      (∀ a ∈ acc.toList, ∀ x ∈ l, g a ≠ h x) →
      (∀ x ∈ l, ∀ y, f x = .ok (some y) → g y = h x) →
      ∀ res, l.foldlM (fun acc x => do
        match ← f x with
        | some y => return acc.push y
        | none => return acc) acc = .ok res →
      (res.toList.map g).Nodup := by
    intro l
    induction l with
    | nil =>
        intro acc _ hAcc _ _ res hFold
        cases hFold; exact hAcc
    | cons x rest ih =>
        intro acc hLU hAcc hDisj hC res hFold
        simp only [List.map_cons, List.nodup_cons] at hLU
        have hNot := hLU.1
        have hRestU := hLU.2
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
        cases hfx : f x with
        | error _ => simp [hfx] at hFold
        | ok o =>
            simp only [hfx, pure, Except.pure] at hFold
            cases o with
            | none =>
                exact ih acc hRestU hAcc
                  (fun a ha z hz => hDisj a ha z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hC z (List.mem_cons_of_mem _ hz)) res hFold
            | some y =>
                have hgy : g y = h x := hC x List.mem_cons_self y hfx
                have hAcc' : ((acc.push y).toList.map g).Nodup := by
                  rw [Array.toList_push, List.map_append, List.map_singleton]
                  apply List.nodup_append.mpr
                  refine ⟨hAcc, by simp, fun a ha b hb hEq => ?_⟩
                  simp only [List.mem_singleton] at hb; subst hb
                  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
                  rw [hgy] at hEq
                  exact hDisj a0 ha0 x List.mem_cons_self hEq
                have hDisj' : ∀ a ∈ (acc.push y).toList, ∀ z ∈ rest, g a ≠ h z := by
                  intro a ha z hz
                  rw [Array.toList_push] at ha
                  rcases List.mem_append.mp ha with ha | ha
                  · exact hDisj a ha z (List.mem_cons_of_mem _ hz)
                  · simp only [List.mem_singleton] at ha; subst ha
                    rw [hgy]
                    exact fun hEq => hNot (List.mem_map.mpr ⟨z, hz, hEq.symm⟩)
                exact ih (acc.push y) hRestU hAcc' hDisj'
                  (fun z hz => hC z (List.mem_cons_of_mem _ hz)) res hFold
  unfold Array.filterMapM at hFM
  rw [← Array.foldlM_toList] at hFM
  exact go xs.toList #[] hUniq (by simp) (fun _ h => by simp at h)
    (fun x hx => hCompat x (Array.mem_toList_iff.mp hx)) ys hFM

private theorem checkIndex_runtime_callSignature?
    (m : Fir.Wasm.Module) (op : RuntimeOp)
    (hMem : ∃ imp ∈ m.imports, imp.operation? = some op) :
    m.checkIndex.callSignature? (.runtime op) = some op.signature := by
  unfold CheckIndex.callSignature? Module.checkIndex
  dsimp only
  rw [← Array.foldl_toList]
  obtain ⟨imp, hImp, hOp⟩ := hMem
  have hC := foldRuntimeIndex m.imports.toList
    (Std.HashSet.emptyWithCapacity m.runtimeOperations.size) op
    (Or.inr ⟨imp, Array.mem_toList_iff.mpr hImp, hOp⟩)
  change (if (m.imports.toList.foldl (fun calls imp =>
      match imp.operation? with | some runtime => calls.insert runtime | none => calls)
      (Std.HashSet.emptyWithCapacity m.runtimeOperations.size)).contains op = true then
      some op.signature else none) = some op.signature
  split
  · rfl
  · contradiction

private theorem checkIndex_decl_callSignature?
    {m : Fir.Wasm.Module} {name : Name} {sig : Signature}
    (hDisj : ∀ imp ∈ m.imports, ∀ fn ∈ m.functions, imp.declaration? = some fn.name → False)
    (hImpUniq : ∀ i1 ∈ m.imports, ∀ i2 ∈ m.imports, ∀ n,
      i1.declaration? = some n → i2.declaration? = some n → i1.signature = i2.signature)
    (hFnUniq : ∀ f1 ∈ m.functions, ∀ f2 ∈ m.functions,
      f1.name = f2.name → f1.signature = f2.signature)
    (hFound : (∃ imp ∈ m.imports, imp.declaration? = some name ∧ imp.signature = sig) ∨
      (∃ fn ∈ m.functions, fn.name = name ∧ fn.signature = sig)) :
    m.callSignature? (.declaration name) = some sig ∧
    m.checkIndex.callSignature? (.declaration name) = some sig := by
  have hInsPres : ∀ (map : Std.HashMap Name Signature) (n : Name) (s : Signature),
      map[name]? = some sig →
      (if map.contains n then map else map.insert n s)[name]? = some sig := by
    intro map n s hGet
    split
    · exact hGet
    · next hNot =>
        have hNe : n ≠ name := by
          intro hEq; subst hEq
          have hC : map.contains n = true := by
            rw [← Std.HashMap.isSome_getElem?_eq_contains, hGet]; rfl
          exact hNot hC
        rw [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hNe]
        exact hGet
  have hFoldImp' : ∀ (imps : List Fir.Wasm.Import) (map : Std.HashMap Name Signature),
      (∀ imp ∈ imps, imp.declaration? = some name → imp.signature = sig) →
      (∀ s', map[name]? = some s' → s' = sig) →
      (∀ s', (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some n => if calls.contains n then calls else calls.insert n imp.signature
        | none => calls) map)[name]? = some s' → s' = sig) ∧
      ((map[name]? = some sig ∨ ∃ imp ∈ imps, imp.declaration? = some name) →
        (imps.foldl (fun calls imp =>
          match imp.declaration? with
          | some n => if calls.contains n then calls else calls.insert n imp.signature
          | none => calls) map)[name]? = some sig) := by
    intro imps
    induction imps with
    | nil =>
        intro map _ hAgree
        exact ⟨hAgree, fun h => by rcases h with h | ⟨_, hm, _⟩; exact h; cases hm⟩
    | cons imp rest ih =>
        intro map hEq hAgree
        simp only [List.foldl_cons]
        cases hD : imp.declaration? with
        | none =>
            have ⟨hA, hG⟩ := ih map (fun i hi => hEq i (List.mem_cons_of_mem _ hi)) hAgree
            refine ⟨hA, fun h => hG ?_⟩
            rcases h with h | ⟨i, hi, hid⟩
            · exact Or.inl h
            · rcases List.mem_cons.mp hi with rfl | hi
              · rw [hD] at hid; cases hid
              · exact Or.inr ⟨i, hi, hid⟩
        | some n =>
            let map' := if map.contains n then map else map.insert n imp.signature
            have hAgree' : ∀ s', map'[name]? = some s' → s' = sig := by
              intro s' hs'
              dsimp only [map'] at hs'
              split at hs'
              · exact hAgree s' hs'
              · by_cases hN : n = name
                · subst hN
                  simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte,
                    Option.some.injEq] at hs'
                  rw [← hs']
                  exact hEq imp List.mem_cons_self hD
                · rw [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hN] at hs'
                  exact hAgree s' hs'
            have ⟨hA, hG⟩ := ih map' (fun i hi => hEq i (List.mem_cons_of_mem _ hi)) hAgree'
            refine ⟨hA, fun h => hG ?_⟩
            rcases h with h | ⟨i, hi, hid⟩
            · exact Or.inl (hInsPres map n imp.signature h)
            · rcases List.mem_cons.mp hi with rfl | hi
              · rw [hD] at hid; cases hid
                left
                dsimp only [map']
                split
                · next hC =>
                    have hSome : (map[name]?).isSome = true := by
                      rwa [Std.HashMap.isSome_getElem?_eq_contains]
                    cases hG0 : map[name]? with
                    | none => simp [hG0] at hSome
                    | some s0 => rw [hAgree s0 hG0]
                · simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte]
                  exact congrArg some (hEq i List.mem_cons_self hD)
              · exact Or.inr ⟨i, hi, hid⟩
  have hFoldFn' : ∀ (fns : List Function) (map : Std.HashMap Name Signature),
      (∀ fn ∈ fns, fn.name = name → fn.signature = sig) →
      (∀ s', map[name]? = some s' → s' = sig) →
      ((map[name]? = some sig ∨ ∃ fn ∈ fns, fn.name = name) →
        (fns.foldl (fun calls fn =>
          if calls.contains fn.name then calls else calls.insert fn.name fn.signature) map)[name]? = some sig) := by
    intro fns
    induction fns with
    | nil =>
        intro map _ _ h
        rcases h with h | ⟨_, hm, _⟩; exact h; cases hm
    | cons fn rest ih =>
        intro map hEq hAgree h
        simp only [List.foldl_cons]
        let map' := if map.contains fn.name then map else map.insert fn.name fn.signature
        have hAgree' : ∀ s', map'[name]? = some s' → s' = sig := by
          intro s' hs'
          dsimp only [map'] at hs'
          split at hs'
          · exact hAgree s' hs'
          · by_cases hN : fn.name = name
            · subst hN
              simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte,
                Option.some.injEq] at hs'
              rw [← hs']; exact hEq fn List.mem_cons_self rfl
            · rw [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hN] at hs'
              exact hAgree s' hs'
        apply ih map' (fun f hf => hEq f (List.mem_cons_of_mem _ hf)) hAgree'
        rcases h with h | ⟨f, hf, hfn⟩
        · exact Or.inl (hInsPres map fn.name fn.signature h)
        · rcases List.mem_cons.mp hf with rfl | hf
          · subst hfn
            left
            dsimp only [map']
            split
            · next hC =>
                have hSome : (map[f.name]?).isSome = true := by
                  rwa [Std.HashMap.isSome_getElem?_eq_contains]
                cases hG0 : map[f.name]? with
                | none => simp [hG0] at hSome
                | some s0 => rw [hAgree s0 hG0]
            · simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte,
                hEq f List.mem_cons_self rfl]
          · exact Or.inr ⟨f, hf, hfn⟩
  have hImpSig : ∀ imp ∈ m.imports.toList, imp.declaration? = some name → imp.signature = sig := by
    intro imp hImp hD
    rcases hFound with ⟨i0, hi0, hi0d, hi0s⟩ | ⟨f0, hf0, hf0n, _⟩
    · rw [← hi0s]; exact hImpUniq imp (Array.mem_toList_iff.mp hImp) i0 hi0 name hD hi0d
    · exact False.elim (hDisj imp (Array.mem_toList_iff.mp hImp) f0 hf0 (hf0n ▸ hD))
  have hFnSig : ∀ fn ∈ m.functions.toList, fn.name = name → fn.signature = sig := by
    intro fn hFn hN
    rcases hFound with ⟨i0, hi0, hi0d, _⟩ | ⟨f0, hf0, hf0n, hf0s⟩
    · exact False.elim (hDisj i0 hi0 fn (Array.mem_toList_iff.mp hFn) (hN ▸ hi0d))
    · rw [← hf0s]; exact hFnUniq fn (Array.mem_toList_iff.mp hFn) f0 hf0 (hN.trans hf0n.symm)
  constructor
  · unfold Module.callSignature?
    dsimp only
    rw [← Array.find?_toList, ← Array.find?_toList]
    cases hFindI : m.imports.toList.find? (·.declaration? == some name) with
    | some imp =>
        have hMem := List.mem_of_find?_eq_some hFindI
        have hPred := List.find?_some hFindI
        have hD : imp.declaration? = some name := eq_of_beq hPred
        exact congrArg some (hImpSig imp hMem hD)
    | none =>
        rcases hFound with ⟨i0, hi0, hi0d, _⟩ | ⟨f0, hf0, hf0n, _⟩
        · have hNone := List.find?_eq_none.mp hFindI i0 (Array.mem_toList_iff.mpr hi0)
          simp [hi0d] at hNone
        · cases hFindF : m.functions.toList.find? (·.name == name) with
          | none =>
              have hNone := List.find?_eq_none.mp hFindF f0 (Array.mem_toList_iff.mpr hf0)
              simp [hf0n] at hNone
          | some fn =>
              have hMem := List.mem_of_find?_eq_some hFindF
              have hPred := List.find?_some (p := fun x : Function => x.name == name) hFindF
              have hN : fn.name = name := eq_of_beq hPred
              simp [hFnSig fn hMem hN]
  · have hUnf : m.checkIndex.callSignature? (.declaration name) =
        (m.functions.toList.foldl (fun calls fn =>
          if calls.contains fn.name then calls else calls.insert fn.name fn.signature)
          (m.imports.toList.foldl (fun calls imp =>
            match imp.declaration? with
            | some n => if calls.contains n then calls else calls.insert n imp.signature
            | none => calls)
            (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size))))[name]? := by
      unfold CheckIndex.callSignature? Module.checkIndex
      dsimp only
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      rfl
    rw [hUnf]
    have hInitAgree : ∀ s',
        (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size) :
          Std.HashMap Name Signature)[name]? = some s' → s' = sig := by
      intro s' hs'; simp at hs'
    have ⟨hMidAgree, hMidGet⟩ := hFoldImp' m.imports.toList _ hImpSig hInitAgree
    apply hFoldFn' m.functions.toList _ hFnSig hMidAgree
    rcases hFound with ⟨i0, hi0, hi0d, _⟩ | ⟨f0, hf0, hf0n, _⟩
    · exact Or.inl (hMidGet (Or.inr ⟨i0, Array.mem_toList_iff.mpr hi0, hi0d⟩))
    · exact Or.inr ⟨f0, Array.mem_toList_iff.mpr hf0, hf0n⟩

private def applySignature (n : Nat) : Fir.Wasm.Signature :=
  { params := #[.tobject] ++ Array.replicate n .tobject
    results := #[.tobject] }

private theorem applyFunction_signature (program : ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    (applyFunction program targets n).signature = applySignature n := by
  unfold applyFunction Function.signature applySignature
  dsimp only
  congr 1
  rw [Array.map_append]
  have h1 : (#[(applyClosureId, AbiKind.tobject)]).map (·.snd) = #[.tobject] := by simp
  rw [h1]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp

private def applyCountOf (functions : Array Fir.Wasm.Function) : Nat :=
  functions.foldl (init := 0) fun n f => max n (Instruction.applyCountCode f.body)

private theorem applyName_inj {a b : Nat} (h : applyName a = applyName b) : a = b := by
  have := congrArg applyArity? h
  simpa using this

private theorem applyFunctions_names_nodup (program : ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (declared : Array Fir.Wasm.Function) :
    ((applyFunctions program targets declared).map (·.name)).toList.Nodup := by
  unfold applyFunctions
  dsimp only
  rw [Array.map_map, Array.toList_map, Array.toList_range]
  exact List.Pairwise.map (fun i => (applyFunction program targets (i + 1)).name)
    (fun a b (hNe : a ≠ b) hEq => hNe (Nat.succ.inj (applyName_inj hEq)))
    List.nodup_range

private structure LoweredModuleFacts (program : ImpureProgram) (m : Fir.Wasm.Module)
    (declared : Array Fir.Wasm.Function) (extImports : Array Fir.Wasm.Import) : Prop where
  functionsEq : m.functions = declared ++ applyFunctions program program.decls declared
  importsEq : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ extImports
  runtimeOpsEq : m.runtimeOperations = collectRuntimeOps m.functions
  exportsEq : m.exports = declared.map (·.name)
  initsEq : m.initializers = cachedDeclarationNames program
  dispatchEq : m.closureDispatch = collectClosureDispatch m.runtimeOperations
  descriptorsEq : m.closureDescriptors = collectClosureDescriptors m.runtimeOperations
  memoryEq : m.memory = none
  dataSegsEq : m.dataSegments = #[]
  globalsEq : m.globals = #[]
  opsGood : ∀ op ∈ m.runtimeOperations, GoodRuntimeOp op
  opsNodup : m.runtimeOperations.toList.Nodup
  fnOpsInModule : ∀ f ∈ m.functions, InstrsOps (fun op => op ∈ m.runtimeOperations) f.body
  declaredFromDecl : ∀ f ∈ declared, ∃ d ∈ program.decls, ∃ code,
    d.value = .code code ∧
    lowerDeclWithClosureCandidates program m.initializers none d = .ok (some f) ∧
    f.name = d.name ∧
    (∃ paramKinds, declarationParameterKinds? program d = some paramKinds ∧
      f.params.map (·.snd) = paramKinds) ∧
    (∀ k, effectiveDeclarationResultKind? d = some k → f.results = #[k]) ∧
    (effectiveDeclarationResultKind? d = none → resultKinds d.type = .ok f.results) ∧
    (collectLabels f.body).Nodup
  appliedFresh : ∀ f ∈ applyFunctions program program.decls declared,
    program.findDecl? f.name = none
  declToFn : ∀ d ∈ program.decls, ∀ code, d.value = .code code →
    ∃ f ∈ m.functions, f.name = d.name ∧
      (∃ paramKinds, declarationParameterKinds? program d = some paramKinds ∧
        f.params.map (·.snd) = paramKinds) ∧
      (∀ k, effectiveDeclarationResultKind? d = some k → f.results = #[k]) ∧
      (effectiveDeclarationResultKind? d = none → resultKinds d.type = .ok f.results)
  extFromDecl : ∀ imp ∈ extImports, ∃ d ∈ program.decls, ∃ attr,
    d.value = .extern attr ∧ externalImport d = .ok imp ∧
    imp.key = .external d.name ∧
    imp.moduleName = "lean.extern" ∧
    imp.itemName = Symbol.spelling d.name ∧
    (∃ types, imp.externalTypes? = some types ∧ types.signature = .ok imp.signature) ∧
    declarationParameterKinds? program d = some imp.signature.params ∧
    resultKinds d.type = .ok imp.signature.results ∧
    (∀ k, effectiveDeclarationResultKind? d = some k → imp.signature.results = #[k])
  declToExt : ∀ d ∈ program.decls, ∀ attr, d.value = .extern attr →
    ∃ imp ∈ extImports, imp.declaration? = some d.name ∧
      declarationParameterKinds? program d = some imp.signature.params ∧
      resultKinds d.type = .ok imp.signature.results ∧
      (∀ k, effectiveDeclarationResultKind? d = some k → imp.signature.results = #[k])
  declaredNamesNodup : (declared.map (·.name)).toList.Nodup
  fnNamesNodup : (m.functions.map (·.name)).toList.Nodup
  extKeysNodup : (extImports.map (·.key)).toList.Nodup
  extNamesNodup : (extImports.map fun i => (i.moduleName, i.itemName)).toList.Nodup
  extDeclsNodup : (extImports.filterMap (·.declaration?)).toList.Nodup
  extDisjFn : ∀ imp ∈ extImports, ∀ f ∈ m.functions, imp.declaration? = some f.name → False

private theorem loweredModuleFacts_of_lower
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    (hSup : WasmSupported program)
    (hNames : program.NamesUnique)
    (hNoErased : NoErasedCachedCalls program)
    (hDirect : DirectErasedJumpsProgram program)
    (hLow : Fir.Wasm.lower program = .ok m) :
    ∃ declared extImports, LoweredModuleFacts program m declared extImports := by
  obtain ⟨declared0, extImports0, hFns0, hExt0, hFresh0, _, hModEq⟩ :=
    lowerWithClosureTargetFilter_ok_iff.mp hLow
  dsimp only [Option.map_none, Option.getD_none] at hFns0 hFresh0 hModEq
  have hAllDecl : ∀ d ∈ program.decls, supportedDecl program d = true := by
    simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
    exact Array.all_eq_true'.mp hSup.1.1
  have hLowerAll : ∀ d ∈ program.decls,
      ∃ o, lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none d = .ok o := by
    intro d hd
    have hD := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
    cases hV : d.value with
    | extern _ => rw [hV] at hD; exact ⟨none, hD⟩
    | code _ => rw [hV] at hD; obtain ⟨fn, hFn, _⟩ := hD; exact ⟨some fn, hFn⟩
  obtain ⟨declared, hFns, hFnFrom, hFnTo⟩ := filterMapM_ok_of_all program.decls hLowerAll
  have hDeclEq : declared0 = declared := Except.ok.inj (hFns0.symm.trans hFns)
  subst declared0
  let applied := applyFunctions program program.decls declared
  have hFnOps : ∀ f ∈ declared ++ applied, InstrsOps GoodRuntimeOp f.body := by
    intro f hf
    rcases Array.mem_append.mp hf with hD | hA
    · obtain ⟨d, hd, hEq⟩ := hFnFrom f hD
      have hDec := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
      cases hV : d.value with
      | extern _ => rw [hV] at hDec; rw [hDec] at hEq; cases hEq
      | code _ =>
          rw [hV] at hDec; obtain ⟨fn, hFn, _, _, _, _, hOps, _⟩ := hDec
          rw [hFn] at hEq; cases hEq; exact hOps
    · obtain ⟨n, rfl⟩ := mem_applyFunctions hA
      exact (applyFunction_ops_and_labels program program.decls (n + 1)).1
  have hOpsSpec := collectRuntimeOps_spec (declared ++ applied) hFnOps
  have hExtAll : ∀ d ∈ program.decls, ∃ o, externalDeclarationRow d = .ok o := by
    intro d hd
    cases hV : d.value with
    | code _ => exact ⟨none, by simp [externalDeclarationRow, hV, pure, Except.pure]⟩
    | extern attr =>
        obtain ⟨imp, hImp, _⟩ := externalImport_ok_of_supported hV (hAllDecl d hd)
        exact ⟨some imp, by simp [externalDeclarationRow, hV, hImp, pure, Except.pure]⟩
  obtain ⟨extImports, hExt, hExtFrom, hExtTo⟩ := filterMapM_ok_of_all program.decls hExtAll
  have hExtEq : extImports0 = extImports := Except.ok.inj (hExt0.symm.trans hExt)
  subst extImports0
  subst hModEq
  have hNamesL : (program.decls.toList.map (fun d : LCNF.Decl .impure => d.name)).Nodup :=
    List.Pairwise.map (fun d : LCNF.Decl .impure => d.name) (fun _ _ h => h) hNames
  have hDeclNamesN : (declared.map (·.name)).toList.Nodup := by
    rw [Array.toList_map]
    exact filterMapM_nodup_image hFns hNamesL fun d hd f hf => by
      have hD := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
      cases hV : d.value with
      | extern _ => rw [hV] at hD; rw [hD] at hf; cases hf
      | code _ =>
          rw [hV] at hD; obtain ⟨fn, hFn, hNm, _⟩ := hD
          rw [hFn] at hf; cases hf; exact hNm
  have hFnNamesN : ((declared ++ applied).map (·.name)).toList.Nodup := by
    rw [Array.map_append, Array.toList_append]
    apply List.nodup_append.mpr
    refine ⟨hDeclNamesN, applyFunctions_names_nodup program program.decls declared, ?_⟩
    intro a ha b hb hEq
    subst hEq
    rw [Array.toList_map] at ha hb
    obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f2, hf2, hNmEq⟩ := List.mem_map.mp hb
    obtain ⟨d, hd, hLowD⟩ := hFnFrom f1 (Array.mem_toList_iff.mp hf1)
    have hD := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
    cases hV : d.value with
    | extern _ => rw [hV] at hD; rw [hD] at hLowD; cases hLowD
    | code _ =>
        rw [hV] at hD; obtain ⟨fn, hFn, hNm, _⟩ := hD
        rw [hFn] at hLowD; cases hLowD
        have hNone := Array.find?_eq_none.mp (hFresh0 f2 (Array.mem_toList_iff.mp hf2)) d hd
        simp [hNmEq, hNm] at hNone
  have hExtNameMap : ∀ d ∈ program.decls, ∀ imp, externalDeclarationRow d = .ok (some imp) →
      imp.key = .external d.name ∧ imp.moduleName = "lean.extern" ∧
      imp.itemName = Symbol.spelling d.name := by
    intro d hd imp himp
    unfold externalDeclarationRow at himp
    cases hV : d.value with
    | code _ => simp [hV, pure, Except.pure] at himp
    | extern attr =>
        simp only [hV] at himp
        obtain ⟨i0, hi0, hK, hM, hI, _⟩ := externalImport_ok_of_supported hV (hAllDecl d hd)
        simp only [hi0, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at himp
        subst himp; exact ⟨hK, hM, hI⟩
  have hExtKeysN : (extImports.map (·.key)).toList.Nodup := by
    rw [Array.toList_map]
    have hKUniq : (program.decls.toList.map (fun d => ImportKey.external d.name)).Nodup := by
      rw [show (fun d : LCNF.Decl .impure => ImportKey.external d.name) =
          ImportKey.external ∘ (·.name) from rfl, ← List.map_map]
      exact List.Pairwise.map ImportKey.external (fun _ _ h hEq => h (ImportKey.external.inj hEq)) hNamesL
    exact filterMapM_nodup_image hExt hKUniq fun d hd imp himp => (hExtNameMap d hd imp himp).1
  have hExtNamesN : (extImports.map fun i => (i.moduleName, i.itemName)).toList.Nodup := by
    rw [Array.toList_map]
    have hSUniq : (program.decls.toList.map (fun d => ("lean.extern", Symbol.spelling d.name))).Nodup := by
      rw [show (fun d : LCNF.Decl .impure => ("lean.extern", Symbol.spelling d.name)) =
          (fun n => ("lean.extern", Symbol.spelling n)) ∘ (·.name) from rfl, ← List.map_map]
      exact List.Pairwise.map (fun n => ("lean.extern", Symbol.spelling n))
        (fun _ _ h hEq => h (Symbol.spelling_inj (Prod.mk.inj hEq).2)) hNamesL
    exact filterMapM_nodup_image hExt hSUniq fun d hd imp himp => by
      have ⟨_, hM, hI⟩ := hExtNameMap d hd imp himp
      exact Prod.ext hM hI
  have hExtDeclsEq : (extImports.filterMap (·.declaration?)).toList =
      extImports.toList.map (fun imp => match imp.key with | .external n => n | .runtime _ => .anonymous) := by
    have hAllExtKey : ∀ imp ∈ extImports, ∃ n, imp.key = .external n := by
      intro imp himp
      obtain ⟨d, hd, hEq⟩ := hExtFrom imp himp
      exact ⟨d.name, (hExtNameMap d hd imp hEq).1⟩
    have go : ∀ (xs : List Fir.Wasm.Import), (∀ imp ∈ xs, ∃ n, imp.key = .external n) →
        xs.filterMap (·.declaration?) =
          xs.map (fun imp => match imp.key with | .external n => n | .runtime _ => .anonymous) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons i r ih =>
          intro hA
          obtain ⟨n, hn⟩ := hA i List.mem_cons_self
          rw [List.filterMap_cons, List.map_cons, ih fun x hx => hA x (List.mem_cons_of_mem _ hx)]
          simp only [Import.declaration?, hn]
    rw [Array.toList_filterMap]
    exact go extImports.toList fun i hi => hAllExtKey i (Array.mem_toList_iff.mp hi)
  have hExtDeclsN : (extImports.filterMap (·.declaration?)).toList.Nodup := by
    rw [hExtDeclsEq]
    exact filterMapM_nodup_image hExt hNamesL fun d hd imp himp => by
      rw [(hExtNameMap d hd imp himp).1]
  refine ⟨declared, extImports, {
    functionsEq := rfl
    importsEq := rfl
    runtimeOpsEq := rfl
    exportsEq := rfl
    initsEq := rfl
    dispatchEq := rfl
    descriptorsEq := rfl
    memoryEq := rfl
    dataSegsEq := rfl
    globalsEq := rfl
    opsGood := hOpsSpec.1
    opsNodup := hOpsSpec.2.1
    fnOpsInModule := hOpsSpec.2.2
    declaredFromDecl := ?_
    appliedFresh := hFresh0
    declToFn := ?_
    extFromDecl := ?_
    declToExt := ?_
    declaredNamesNodup := hDeclNamesN
    fnNamesNodup := hFnNamesN
    extKeysNodup := hExtKeysN
    extNamesNodup := hExtNamesN
    extDeclsNodup := hExtDeclsN
    extDisjFn := ?_ }⟩
  · intro f hf
    obtain ⟨d, hd, hEq⟩ := hFnFrom f hf
    have hD := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
    cases hV : d.value with
    | extern _ => rw [hV] at hD; rw [hD] at hEq; cases hEq
    | code code =>
        rw [hV] at hD
        obtain ⟨fn, hFn, hNm, hPK, hER, hNR, _, hLab⟩ := hD
        rw [hFn] at hEq; cases hEq
        exact ⟨d, hd, code, hV, hFn, hNm, hPK, hER, hNR, hLab⟩
  · intro d hd code hV
    have hD := lowerDeclWithClosureCandidates_ok_of_supported hd (hAllDecl d hd) hNoErased hDirect
    rw [hV] at hD
    obtain ⟨fn, hFn, hNm, hPK, hER, hNR, _, _⟩ := hD
    exact ⟨fn, Array.mem_append_left _ (hFnTo d hd fn hFn), hNm, hPK, hER, hNR⟩
  · intro imp himp
    obtain ⟨d, hd, hEq⟩ := hExtFrom imp himp
    unfold externalDeclarationRow at hEq
    cases hV : d.value with
    | code _ => simp [hV, pure, Except.pure] at hEq
    | extern attr =>
        simp only [hV] at hEq
        obtain ⟨i0, hi0, hK, hM, hI, hT, hPK, hRK, hER⟩ := externalImport_ok_of_supported hV (hAllDecl d hd)
        simp only [hi0, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hEq
        subst hEq
        exact ⟨d, hd, attr, hV, hi0, hK, hM, hI, hT, hPK, hRK, hER⟩
  · intro d hd attr hV
    obtain ⟨imp, hImp, hK, _, _, _, hPK, hRK, hER⟩ := externalImport_ok_of_supported hV (hAllDecl d hd)
    have hIn : imp ∈ extImports := hExtTo d hd imp (by simp [externalDeclarationRow, hV, hImp, pure, Except.pure])
    exact ⟨imp, hIn, by simp [Import.declaration?, hK], hPK, hRK, hER⟩
  · intro imp himp f hf hDeclEq
    obtain ⟨d1, hd1, hEq1⟩ := hExtFrom imp himp
    have hKey1 := (hExtNameMap d1 hd1 imp hEq1).1
    have hN1 : d1.name = f.name := by
      simp [Import.declaration?, hKey1] at hDeclEq; exact hDeclEq
    rcases Array.mem_append.mp hf with hfD | hfA
    · obtain ⟨d2, hd2, hEq2⟩ := hFnFrom f hfD
      have hD2 := lowerDeclWithClosureCandidates_ok_of_supported hd2 (hAllDecl d2 hd2) hNoErased hDirect
      cases hV2 : d2.value with
      | extern _ => rw [hV2] at hD2; rw [hD2] at hEq2; cases hEq2
      | code code =>
          rw [hV2] at hD2; obtain ⟨fn, hFn, hNm2, _⟩ := hD2
          rw [hFn] at hEq2; cases hEq2
          have hSameName : d1.name = d2.name := hN1.trans hNm2
          have hFind1 := findDecl?_eq_some_of_mem_unique hNames hd1
          have hFind2 := findDecl?_eq_some_of_mem_unique hNames hd2
          rw [hSameName] at hFind1
          rw [hFind1] at hFind2; cases hFind2
          unfold externalDeclarationRow at hEq1
          simp [hV2, pure, Except.pure] at hEq1
    · have hNone := Array.find?_eq_none.mp (hFresh0 f hfA) d1 hd1
      simp [hN1] at hNone

private theorem loweredModule_decl_signature
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hFacts : LoweredModuleFacts program m declared extImports)
    {d : LCNF.Decl .impure} (hMem : d ∈ program.decls) :
    ∃ sig, m.callSignature? (.declaration d.name) = some sig ∧
      m.checkIndex.callSignature? (.declaration d.name) = some sig ∧
      declarationParameterKinds? program d = some sig.params ∧
      (∀ k, effectiveDeclarationResultKind? d = some k → sig.results = #[k]) ∧
      (effectiveDeclarationResultKind? d = none → resultKinds d.type = .ok sig.results) := by
  have hImpDeclOnlyExt : ∀ imp ∈ m.imports, ∀ n, imp.declaration? = some n → imp ∈ extImports := by
    intro imp himp n hn
    rw [hFacts.importsEq] at himp
    rcases Array.mem_append.mp himp with hR | hE
    · obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp hR
      simp only [Array.getElem_mapIdx] at hEq
      subst hEq; simp [runtimeImport, Import.declaration?] at hn
    · exact hE
  have hDisj : ∀ imp ∈ m.imports, ∀ fn ∈ m.functions, imp.declaration? = some fn.name → False :=
    fun imp himp fn hfn hd => hFacts.extDisjFn imp (hImpDeclOnlyExt imp himp fn.name hd) fn hfn hd
  have hImpUniq : ∀ i1 ∈ m.imports, ∀ i2 ∈ m.imports, ∀ n,
      i1.declaration? = some n → i2.declaration? = some n → i1.signature = i2.signature := by
    intro i1 hi1 i2 hi2 n hd1 hd2
    have h1 := hImpDeclOnlyExt i1 hi1 n hd1
    have h2 := hImpDeclOnlyExt i2 hi2 n hd2
    obtain ⟨d1, _, _, _, _, hk1, _⟩ := hFacts.extFromDecl i1 h1
    obtain ⟨d2, _, _, _, _, hk2, _⟩ := hFacts.extFromDecl i2 h2
    have hn1 : d1.name = n := by simpa [Import.declaration?, hk1] using hd1
    have hn2 : d2.name = n := by simpa [Import.declaration?, hk2] using hd2
    have hEqImp : i1 = i2 := by
      obtain ⟨idx1, hlt1, hget1⟩ := Array.mem_iff_getElem.mp h1
      obtain ⟨idx2, hlt2, hget2⟩ := Array.mem_iff_getElem.mp h2
      have hKeyEq : (extImports.map (·.key)).toList[idx1]'(by simpa using hlt1) =
          (extImports.map (·.key)).toList[idx2]'(by simpa using hlt2) := by
        simp [hget1, hget2, hk1, hk2, hn1, hn2]
      have hIdxEq := List.nodup_iff_eq_of_getElem_eq.mp hFacts.extKeysNodup idx1 idx2
        (by simpa using hlt1) (by simpa using hlt2) hKeyEq
      subst hIdxEq; rw [← hget1, hget2]
    rw [hEqImp]
  have hFnUniq : ∀ f1 ∈ m.functions, ∀ f2 ∈ m.functions,
      f1.name = f2.name → f1.signature = f2.signature := by
    intro f1 hf1 f2 hf2 hNameEq
    obtain ⟨idx1, hlt1, hget1⟩ := Array.mem_iff_getElem.mp hf1
    obtain ⟨idx2, hlt2, hget2⟩ := Array.mem_iff_getElem.mp hf2
    have hNmEq : (m.functions.map (·.name)).toList[idx1]'(by simpa using hlt1) =
        (m.functions.map (·.name)).toList[idx2]'(by simpa using hlt2) := by
      simp [hget1, hget2, hNameEq]
    have hIdxEq := List.nodup_iff_eq_of_getElem_eq.mp hFacts.fnNamesNodup idx1 idx2
      (by simpa using hlt1) (by simpa using hlt2) hNmEq
    subst hIdxEq; rw [← hget1, hget2]
  cases hV : d.value with
  | extern attr =>
      obtain ⟨imp, himp, hDecl, hPK, hRK, hER⟩ := hFacts.declToExt d hMem attr hV
      have hInM : imp ∈ m.imports := by
        rw [hFacts.importsEq]; exact Array.mem_append.mpr (Or.inr himp)
      have ⟨hCall, hIdx⟩ := checkIndex_decl_callSignature? hDisj hImpUniq hFnUniq
        (Or.inl ⟨imp, hInM, hDecl, rfl⟩)
      exact ⟨imp.signature, hCall, hIdx, hPK, hER, fun _ => hRK⟩
  | code code =>
      obtain ⟨fn, hfn, hNm, ⟨pk, hPK, hParamsEq⟩, hER, hNR⟩ := hFacts.declToFn d hMem code hV
      have ⟨hCall, hIdx⟩ := checkIndex_decl_callSignature? hDisj hImpUniq hFnUniq
        (Or.inr ⟨fn, hfn, hNm, rfl⟩)
      exact ⟨fn.signature, hCall, hIdx, by simpa [Function.signature, hParamsEq] using hPK, hER, hNR⟩

private theorem loweredModule_apply_signature
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hFacts : LoweredModuleFacts program m declared extImports)
    {n : Nat} (hPos : 1 ≤ n) (hLe : n ≤ applyCountOf declared) :
    m.checkIndex.callSignature? (.declaration (applyName n)) = some (applySignature n) := by
  have hImpDeclOnlyExt : ∀ imp ∈ m.imports, ∀ nm, imp.declaration? = some nm → imp ∈ extImports := by
    intro imp himp nm hn
    rw [hFacts.importsEq] at himp
    rcases Array.mem_append.mp himp with hR | hE
    · obtain ⟨i, _, hEq⟩ := Array.mem_iff_getElem.mp hR
      simp only [Array.getElem_mapIdx] at hEq
      subst hEq; simp [runtimeImport, Import.declaration?] at hn
    · exact hE
  have hDisj : ∀ imp ∈ m.imports, ∀ fn ∈ m.functions, imp.declaration? = some fn.name → False :=
    fun imp himp fn hfn hd => hFacts.extDisjFn imp (hImpDeclOnlyExt imp himp fn.name hd) fn hfn hd
  have hImpUniq : ∀ i1 ∈ m.imports, ∀ i2 ∈ m.imports, ∀ nm,
      i1.declaration? = some nm → i2.declaration? = some nm → i1.signature = i2.signature := by
    intro i1 hi1 i2 hi2 nm hd1 hd2
    have h1 := hImpDeclOnlyExt i1 hi1 nm hd1
    have h2 := hImpDeclOnlyExt i2 hi2 nm hd2
    obtain ⟨d1, _, _, _, _, hk1, _⟩ := hFacts.extFromDecl i1 h1
    obtain ⟨d2, _, _, _, _, hk2, _⟩ := hFacts.extFromDecl i2 h2
    have hn1 : d1.name = nm := by simpa [Import.declaration?, hk1] using hd1
    have hn2 : d2.name = nm := by simpa [Import.declaration?, hk2] using hd2
    have hEqImp : i1 = i2 := by
      obtain ⟨idx1, hlt1, hget1⟩ := Array.mem_iff_getElem.mp h1
      obtain ⟨idx2, hlt2, hget2⟩ := Array.mem_iff_getElem.mp h2
      have hKeyEq : (extImports.map (·.key)).toList[idx1]'(by simpa using hlt1) =
          (extImports.map (·.key)).toList[idx2]'(by simpa using hlt2) := by
        simp [hget1, hget2, hk1, hk2, hn1, hn2]
      have hIdxEq := List.nodup_iff_eq_of_getElem_eq.mp hFacts.extKeysNodup idx1 idx2
        (by simpa using hlt1) (by simpa using hlt2) hKeyEq
      subst hIdxEq; rw [← hget1, hget2]
    rw [hEqImp]
  have hFnUniq : ∀ f1 ∈ m.functions, ∀ f2 ∈ m.functions,
      f1.name = f2.name → f1.signature = f2.signature := by
    intro f1 hf1 f2 hf2 hNameEq
    obtain ⟨idx1, hlt1, hget1⟩ := Array.mem_iff_getElem.mp hf1
    obtain ⟨idx2, hlt2, hget2⟩ := Array.mem_iff_getElem.mp hf2
    have hNmEq : (m.functions.map (·.name)).toList[idx1]'(by simpa using hlt1) =
        (m.functions.map (·.name)).toList[idx2]'(by simpa using hlt2) := by
      simp [hget1, hget2, hNameEq]
    have hIdxEq := List.nodup_iff_eq_of_getElem_eq.mp hFacts.fnNamesNodup idx1 idx2
      (by simpa using hlt1) (by simpa using hlt2) hNmEq
    subst hIdxEq; rw [← hget1, hget2]
  have hAppMem : applyFunction program program.decls n ∈
      applyFunctions program program.decls declared := by
    unfold applyFunctions
    dsimp only
    rw [Array.mem_map]
    refine ⟨n - 1, ?_, by congr 1; omega⟩
    rw [Array.mem_iff_getElem]
    exact ⟨n - 1, by simp only [Array.size_range]; change n - 1 < applyCountOf declared; omega, by simp⟩
  have hInM : applyFunction program program.decls n ∈ m.functions := by
    rw [hFacts.functionsEq]; exact Array.mem_append_right _ hAppMem
  have ⟨_, hIdx⟩ := checkIndex_decl_callSignature? hDisj hImpUniq hFnUniq
    (Or.inr ⟨applyFunction program program.decls n, hInM, rfl,
      applyFunction_signature program program.decls n⟩)
  exact hIdx

private theorem loweredModule_initializer_spec
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hSup : WasmSupported program)
    (hFacts : LoweredModuleFacts program m declared extImports)
    {name : Name} (hMem : name ∈ m.initializers) :
    ∃ target k sig,
      program.findDecl? name = some target ∧
      target ∈ program.decls ∧
      target.params = #[] ∧
      effectiveDeclarationResultKind? target = some k ∧
      m.callSignature? (.declaration name) = some sig ∧
      m.checkIndex.callSignature? (.declaration name) = some sig ∧
      sig.params = #[] ∧ sig.results = #[k] := by
  have hAllDecl : ∀ d ∈ program.decls, supportedDecl program d = true := by
    simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
    exact Array.all_eq_true'.mp hSup.1.1
  rw [hFacts.initsEq] at hMem
  obtain ⟨d, hd, code, hV, hFap⟩ := (cachedDeclarationNames_spec program).1 name |>.mp hMem
  have hSD := hAllDecl d hd
  simp only [supportedDecl, Bool.and_eq_true] at hSD
  have hBody := hSD.2.2
  cases hP : addSupportedDeclarationParams? program d with
  | none => simp [hP] at hBody
  | some pLocals =>
      simp only [hP, hV] at hBody
      obtain ⟨target, k, hFind, hPEmp, hEff⟩ := hasNullaryFap_supported_spec hBody hFap
      have hFindL : program.decls.toList.find? (·.name == name) = some target := by
        unfold Program.findDecl? at hFind
        rw [← Array.find?_toList] at hFind
        exact hFind
      have hTargetMem : target ∈ program.decls :=
        Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFindL)
      have hTargetPred := List.find?_some (p := fun d : LCNF.Decl .impure => d.name == name) hFindL
      have hTargetName : target.name = name := eq_of_beq hTargetPred
      obtain ⟨sig, hCall, hIdx, hPK, hER, _⟩ := loweredModule_decl_signature hFacts hTargetMem
      rw [hTargetName] at hCall hIdx
      have hSigParams : sig.params = #[] := by
        unfold declarationParameterKinds? at hPK
        rw [hPEmp] at hPK
        simp only [Array.mapM_empty, pure, Option.some.injEq] at hPK
        exact hPK.symm
      exact ⟨target, k, sig, hFind, hTargetMem, hPEmp, hEff, hCall, hIdx, hSigParams, hER k hEff⟩

private theorem lazyCacheInitializersValid_of_lower
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hSup : WasmSupported program)
    (hFacts : LoweredModuleFacts program m declared extImports) :
    m.lazyCacheInitializersValid = true := by
  unfold Module.lazyCacheInitializersValid
  simp only [Bool.and_eq_true]
  constructor
  · rw [hFacts.initsEq]
    exact list_allUnique_of_nodup (cachedDeclarationNames_spec program).2
  · rw [Array.all_eq_true']
    intro name hMem
    obtain ⟨_, _, sig, _, _, _, _, hCall, _, hP, hR⟩ :=
      loweredModule_initializer_spec hSup hFacts hMem
    simp [hCall, hP, hR]

private theorem array_getElem?_push_push {α : Type} (acc : Array α) (x y : α) :
    (∀ j, j < acc.size → ((acc.push x).push y)[j]? = acc[j]?) ∧
    ((acc.push x).push y)[acc.size]? = some x ∧
    ((acc.push x).push y)[acc.size + 1]? = some y := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have h1 : j < (acc.push x).size := by simp; omega
    have h2 : j < ((acc.push x).push y).size := by simp; omega
    rw [Array.getElem?_eq_getElem h2, Array.getElem?_eq_getElem hj,
      Array.getElem_push_lt h1, Array.getElem_push_lt hj]
  · have h1 : acc.size < (acc.push x).size := by simp
    have h2 : acc.size < ((acc.push x).push y).size := by simp; omega
    rw [Array.getElem?_eq_getElem h2, Array.getElem_push_lt h1, Array.getElem_push_eq]
  · have h2 : acc.size + 1 < ((acc.push x).push y).size := by simp
    rw [Array.getElem?_eq_getElem h2]
    have hEq : acc.size + 1 = (acc.push x).size := by simp
    simp only [hEq, Array.getElem_push_eq]

private theorem globalKinds_cache_of_lower
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hSup : WasmSupported program)
    (hFacts : LoweredModuleFacts program m declared extImports)
    {idx : Nat} {name : Name} {target : LCNF.Decl .impure} {k : AbiKind}
    (hIdx : m.initializers[idx]? = some name)
    (hFind : program.findDecl? name = some target)
    (hEff : effectiveDeclarationResultKind? target = some k) :
    m.globalKinds[2 * idx]? = some .uint32 ∧ m.globalKinds[2 * idx + 1]? = some k := by
  have hStep : ∀ (names : List Name) (acc : Array AbiKind),
      (∀ n ∈ names, ∃ sig k', m.callSignature? (.declaration n) = some sig ∧ sig.results = #[k']) →
      let res := names.foldl (fun kinds name =>
        match m.callSignature? (.declaration name) with
        | some signature =>
            match signature.results[0]? with
            | some result => (kinds.push .uint32).push result
            | none => kinds
        | none => kinds) acc
      (∀ j, j < acc.size → res[j]? = acc[j]?) ∧
      (∀ j (hj : j < names.length) sig k',
        m.callSignature? (.declaration names[j]) = some sig → sig.results = #[k'] →
        res[acc.size + 2 * j]? = some .uint32 ∧ res[acc.size + 2 * j + 1]? = some k') := by
    intro names
    induction names with
    | nil =>
        intro acc _
        exact ⟨fun _ _ => rfl, fun _ hj => by simp at hj⟩
    | cons n rest ih =>
        intro acc hAll
        obtain ⟨sig0, k0, hCall0, hRes0⟩ := hAll n List.mem_cons_self
        let acc1 := (acc.push .uint32).push k0
        have hStepEq : (match m.callSignature? (.declaration n) with
            | some signature =>
                match signature.results[0]? with
                | some result => (acc.push .uint32).push result
                | none => acc
            | none => acc) = acc1 := by
          simp [hCall0, hRes0, acc1]
        have ⟨hPres, hAt⟩ := ih acc1 fun x hx => hAll x (List.mem_cons_of_mem _ hx)
        have ⟨hPP_lt, hPP_0, hPP_1⟩ := array_getElem?_push_push acc .uint32 k0
        simp only [List.foldl_cons, hStepEq]
        refine ⟨?_, ?_⟩
        · intro j hj
          have hj1 : j < acc1.size := by simp [acc1]; omega
          rw [hPres j hj1]
          exact hPP_lt j hj
        · intro j hj sig k' hCall hRes
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero] at hCall
              rw [hCall0] at hCall; cases hCall
              rw [hRes0] at hRes; cases hRes
              constructor
              · have hLt : acc.size + 2 * 0 < acc1.size := by simp [acc1]; omega
                rw [hPres _ hLt]
                simpa using hPP_0
              · have hLt : acc.size + 2 * 0 + 1 < acc1.size := by simp [acc1]
                rw [hPres _ hLt]
                simp only [Nat.mul_zero, Nat.add_zero]
                exact hPP_1
          | succ j' =>
              have hAt' := hAt j' (by simpa using hj) sig k' hCall hRes
              have hSz : acc1.size = acc.size + 2 := by simp [acc1]
              have h1 : acc.size + 2 * (j' + 1) = acc1.size + 2 * j' := by omega
              rw [h1]
              exact hAt'
  have hAllInit : ∀ n ∈ m.initializers.toList,
      ∃ sig k', m.callSignature? (.declaration n) = some sig ∧ sig.results = #[k'] := by
    intro n hn
    obtain ⟨_, k', sig, _, _, _, _, hCall, _, _, hR⟩ :=
      loweredModule_initializer_spec hSup hFacts (Array.mem_toList_iff.mp hn)
    exact ⟨sig, k', hCall, hR⟩
  have hIdxLt : idx < m.initializers.size := by
    by_cases hlt : idx < m.initializers.size
    · exact hlt
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hIdx
  have hGetEq : m.initializers[idx] = name := by
    simpa [Array.getElem?_eq_getElem hIdxLt] using hIdx
  have hMem : name ∈ m.initializers := Array.mem_iff_getElem.mpr ⟨idx, hIdxLt, hGetEq⟩
  obtain ⟨t0, k0, sig, hFind0, _, _, hEff0, hCall, _, _, hRes⟩ :=
    loweredModule_initializer_spec hSup hFacts hMem
  rw [hFind] at hFind0; cases hFind0
  rw [hEff] at hEff0; cases hEff0
  have ⟨_, hAt⟩ := hStep m.initializers.toList #[] hAllInit
  have hRes' := hAt idx (by simpa using hIdxLt) sig k
    (by simpa [hGetEq] using hCall) hRes
  unfold Module.globalKinds Module.cacheGlobalKinds
  rw [hFacts.globalsEq, Array.map_empty, Array.append_empty, ← Array.foldl_toList]
  have hSz0 : (#[] : Array AbiKind).size = 0 := rfl
  rw [hSz0, Nat.zero_add] at hRes'
  exact hRes'

private theorem validateModuleShape_ok_of_lower
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hSup : WasmSupported program)
    (hFacts : LoweredModuleFacts program m declared extImports) :
    validateModuleShape m = .ok () := by
  rw [validateModuleShape_eq_spec]
  unfold validateModuleShapeSpec
  have hDupFns : firstDup' (m.functions.map (·.name)) = none :=
    firstDup'_none_of_nodup _ hFacts.fnNamesNodup
  have ⟨hDispN, hDispMem⟩ := collectClosureDispatch_spec m.runtimeOperations
  have hDupDisp : firstDup' m.closureDispatch = none :=
    firstDup'_none_of_nodup _ (by rw [hFacts.dispatchEq]; exact hDispN)
  have ⟨hDescN, hDescMem⟩ := collectClosureDescriptors_spec m.runtimeOperations
  have hDupDesc : firstDup' m.closureDescriptors = none :=
    firstDup'_none_of_nodup _ (by rw [hFacts.descriptorsEq]; exact hDescN)
  have hCover : runtimeOperationsCover m.runtimeOperations (collectRuntimeOps m.functions) = true := by
    rw [hFacts.runtimeOpsEq]
    unfold runtimeOperationsCover
    simp
  have hValOps : validateOperations m.runtimeOperations.toList 0 = .ok () :=
    validateOperations_ok_of_good m.runtimeOperations.toList 0
      (fun op hop => hFacts.opsGood op (Array.mem_toList_iff.mp hop))
  have hValPref : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList
      m.imports.toList 0 = .ok () := by
    rw [hFacts.importsEq, Array.toList_append]
    apply validateImportPrefix_ok_of_lowered
    · intro imp himp
      obtain ⟨i, _, hEq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
      simp only [Array.getElem_mapIdx] at hEq
      subst hEq; rfl
    · intro imp himp
      obtain ⟨d, _, _, _, _, hK, _, _, hT, _⟩ := hFacts.extFromDecl imp (Array.mem_toList_iff.mp himp)
      exact ⟨⟨d.name, hK⟩, hT⟩
  have hDupImpKeys : firstDup' (m.imports.map (·.key)) = none := by
    apply firstDup'_none_of_nodup
    rw [hFacts.importsEq, Array.map_append, Array.toList_append]
    apply List.nodup_append.mpr
    refine ⟨runtimeImportKeys_nodup m.runtimeOperations hFacts.opsNodup, hFacts.extKeysNodup, ?_⟩
    intro a ha b hb hEq
    subst hEq
    obtain ⟨i, _, hAi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ha)
    obtain ⟨j, hj, hBj⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
    have hj' : j < extImports.size := by simpa using hj
    simp only [Array.getElem_map, Array.getElem_mapIdx] at hAi hBj
    have hExtMem : extImports[j]'hj' ∈ extImports := Array.getElem_mem hj'
    obtain ⟨_, _, _, _, _, hK, _⟩ := hFacts.extFromDecl _ hExtMem
    rw [← hAi] at hBj; rw [hK] at hBj
    simp [runtimeImport] at hBj
  have hDupImpNames : firstDup' (m.imports.map fun i => (i.moduleName, i.itemName)) = none := by
    apply firstDup'_none_of_nodup
    rw [hFacts.importsEq, Array.map_append, Array.toList_append]
    apply List.nodup_append.mpr
    refine ⟨runtimeImport_names_nodup m.runtimeOperations, hFacts.extNamesNodup, ?_⟩
    intro a ha b hb hEq
    subst hEq
    obtain ⟨i, _, hAi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ha)
    obtain ⟨j, hj, hBj⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
    have hj' : j < extImports.size := by simpa using hj
    simp only [Array.getElem_map, Array.getElem_mapIdx] at hAi hBj
    have hExtMem : extImports[j]'hj' ∈ extImports := Array.getElem_mem hj'
    obtain ⟨_, _, _, _, _, _, hMod, _⟩ := hFacts.extFromDecl _ hExtMem
    rw [← hAi] at hBj; rw [hMod] at hBj
    have hFst := congrArg Prod.fst hBj
    simp [runtimeImport] at hFst
  have hExtFilter : m.imports.filterMap (·.declaration?) =
      extImports.filterMap (·.declaration?) := by
    apply Array.toList_inj.mp
    rw [hFacts.importsEq, Array.toList_filterMap, Array.toList_filterMap, Array.toList_append,
      List.filterMap_append]
    have hRunNone : (m.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
      have hNone : ∀ imp ∈ (m.runtimeOperations.mapIdx runtimeImport).toList,
          imp.declaration? = none := by
        intro imp himp
        obtain ⟨i, _, hEq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
        simp only [Array.getElem_mapIdx] at hEq
        subst hEq; rfl
      have go : ∀ (l : List Fir.Wasm.Import), (∀ imp ∈ l, imp.declaration? = none) →
          l.filterMap (·.declaration?) = [] := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x r ih => intro h; simp [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      exact go _ hNone
    rw [hRunNone, List.nil_append]
  have hDupDecls : firstDup' (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) = none := by
    apply firstDup'_none_of_nodup
    rw [hExtFilter, Array.toList_append]
    apply List.nodup_append.mpr
    refine ⟨hFacts.extDeclsNodup, hFacts.fnNamesNodup, ?_⟩
    intro a ha b hb hEq
    subst hEq
    rw [Array.toList_filterMap] at ha
    obtain ⟨imp, himp, hDecl⟩ := List.mem_filterMap.mp ha
    rw [Array.toList_map] at hb
    obtain ⟨fn, hfn, hNm⟩ := List.mem_map.mp hb
    exact hFacts.extDisjFn imp (Array.mem_toList_iff.mp himp) fn (Array.mem_toList_iff.mp hfn)
      (hNm ▸ hDecl)
  have hDupExp : firstDup' m.exports = none := by
    rw [hFacts.exportsEq]
    exact firstDup'_none_of_nodup _ hFacts.declaredNamesNodup
  have hDupInit : firstDup' m.initializers = none := by
    apply firstDup'_none_of_nodup
    rw [hFacts.initsEq]; exact (cachedDeclarationNames_spec program).2
  dsimp only
  simp only [hDupFns, hDupDisp, hDupDesc, hCover, hValOps, hValPref,
    hDupImpKeys, hDupImpNames, hDupDecls, hDupExp,
    hFacts.memoryEq, hFacts.dataSegsEq, hFacts.globalsEq,
    hDupInit, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Array.isEmpty_empty, Bool.not_true, Array.toList_empty, List.zipIdx_nil,
    List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
  rw [array_forIn_unit_ok_of_all m.runtimeOperations (fun op hop => by
    cases hCT : op.closureTarget? with
    | none =>
        cases hCD : op.closureDescriptor? with
        | none => rfl
        | some desc =>
            have hIn : desc ∈ m.closureDescriptors := by
              rw [hFacts.descriptorsEq]; exact hDescMem op hop desc hCD
            simp [hashSetOfArray'_contains_of_mem _ hIn]
    | some name =>
        have hInT : name ∈ m.closureDispatch := by
          rw [hFacts.dispatchEq]; exact hDispMem op hop name hCT
        cases hCD : op.closureDescriptor? with
        | none =>
            simp [hashSetOfArray'_contains_of_mem _ hInT]
        | some desc =>
            have hInD : desc ∈ m.closureDescriptors := by
              rw [hFacts.descriptorsEq]; exact hDescMem op hop desc hCD
            simp [hashSetOfArray'_contains_of_mem _ hInT, hashSetOfArray'_contains_of_mem _ hInD])]
  dsimp only
  rw [array_forIn_unit_ok_of_all m.exports (fun name hname => by
    rw [hFacts.exportsEq] at hname
    have hInFn : name ∈ m.functions.map (·.name) := by
      rw [hFacts.functionsEq, Array.map_append]
      exact Array.mem_append_left _ hname
    simp [hashSetOfArray'_contains_of_mem _ hInFn])]
  dsimp only
  rw [array_forIn_unit_ok_of_all m.initializers (fun init hinit => by
    obtain ⟨_, _, sig, _, _, _, _, _, hIdx, hP, hR⟩ :=
      loweredModule_initializer_spec hSup hFacts hinit
    simp [hIdx, hP, hR])]

/-! ## Section 5C: General Instruction-Checker, Function, Module, and Tail-Call Coverage -/

local instance : LawfulBEq FVarId where
  rfl := by intro x; cases x with | mk name => exact (show (name == name) = true by simp)
  eq_of_beq := by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg FVarId.mk (eq_of_beq h)

private theorem array_findIdx?_loop_spec {α : Type} (xs : Array α) (p : α → Bool)
    {idx : Nat} (i : Nat) (_ : i ≤ xs.size)
    (hLoop : Array.findIdx?.loop p xs i = some idx) :
    ∃ hLt : idx < xs.size, p (xs[idx]'hLt) = true := by
  unfold Array.findIdx?.loop at hLoop
  by_cases hLt : i < xs.size
  · simp only [hLt, ↓reduceDIte] at hLoop
    by_cases hP : p (xs[i]'hLt) = true
    · simp only [hP, ↓reduceIte, Option.some.injEq] at hLoop
      subst hLoop; exact ⟨hLt, hP⟩
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hLoop
      exact array_findIdx?_loop_spec xs p (i + 1) hLt hLoop
  · simp [hLt] at hLoop
termination_by xs.size - i

private theorem array_findIdx?_spec {α : Type} (xs : Array α) (p : α → Bool) {idx : Nat}
    (h : xs.findIdx? p = some idx) :
    ∃ hLt : idx < xs.size, p (xs[idx]'hLt) = true :=
  array_findIdx?_loop_spec xs p 0 (Nat.zero_le _) h

private theorem leanCompatible_refl (k : AbiKind) : k.leanCompatible k = true := by
  cases k <;> rfl

private theorem array_toList_singleton {α : Type} (x : α) : #[x].toList = [x] := rfl

private theorem leanCompatible_trans {a b c : AbiKind}
    (h1 : a.leanCompatible b = true) (h2 : b.leanCompatible c = true) :
    a.leanCompatible c = true := by
  cases a <;> cases b <;> cases c <;>
    simp_all [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike]

private theorem leanCompatible_isObjectLike_tobject {a : AbiKind}
    (h : a.isObjectLike = true) : a.leanCompatible .tobject = true := by
  cases a <;> simp_all [AbiKind.isObjectLike, AbiKind.leanCompatible, AbiKind.refines]

private theorem leanCompatible_closureProjection (k : AbiKind) :
    (closureProjectionKind k).leanCompatible k = true := by
  cases k <;> rfl

private theorem stackMatches_of_forall {actual expected : OperandStack}
    (hLen : actual.length = expected.length)
    (hElem : ∀ i (h1 : i < actual.length) (h2 : i < expected.length),
      actual[i].leanCompatible expected[i] = true) :
    stackMatches actual expected = true := by
  unfold stackMatches
  simp only [Bool.and_eq_true, beq_iff_eq, hLen, true_and]
  rw [List.all_eq_true]
  intro pair hMem
  obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hMem
  rw [List.length_zip, hLen, Nat.min_self] at hi
  rw [List.getElem_zip] at hEq
  subst hEq
  exact hElem i (hLen.symm ▸ hi) hi

private theorem stackMatches_refl (s : OperandStack) : stackMatches s s = true :=
  stackMatches_of_forall rfl (fun i hi _ => leanCompatible_refl s[i])

private theorem stackEquivalent_refl (s : OperandStack) : stackEquivalent s s = true := by
  simp [stackEquivalent, stackMatches_refl]

private theorem stackMatches_singleton {a e : AbiKind} (h : a.leanCompatible e = true) :
    stackMatches [a] [e] = true := by
  simp [stackMatches, h]

private theorem stackMatches_append {a1 a2 e1 e2 : OperandStack}
    (h1 : stackMatches a1 e1 = true) (h2 : stackMatches a2 e2 = true) :
    stackMatches (a1 ++ a2) (e1 ++ e2) = true := by
  unfold stackMatches at h1 h2 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  rw [List.zip_append h1.1, List.all_append, h1.2, h2.2]; rfl

private theorem popKinds_append_of_matches (fn : Name) (stk actual expected : OperandStack)
    (hM : stackMatches actual expected = true) :
    popKinds fn (stk ++ actual) expected = .ok stk := by
  have hLen : actual.length = expected.length := by
    unfold stackMatches at hM
    simp only [Bool.and_eq_true, beq_iff_eq] at hM
    exact hM.1
  have hNotLt : ¬ (stk ++ actual).length < expected.length := by simp [hLen]
  have hSub : (stk ++ actual).length - expected.length = stk.length := by simp [hLen]
  unfold popKinds
  simp only [hNotLt, ↓reduceIte, hSub, List.take_left, List.drop_left, hM,
    pure, Except.pure]

private theorem mapM_popKinds_append (fn : Name) (stack? : Option OperandStack)
    (actual expected : OperandStack) (hM : stackMatches actual expected = true) :
    (stack?.map (· ++ actual)).mapM (fun s => popKinds fn s expected) = .ok stack? := by
  cases stack? with
  | none => rfl
  | some stk =>
      simp only [Option.map_some, Option.mapM_some, popKinds_append_of_matches fn stk actual expected hM,
        Functor.map, Except.map]

private theorem mapM_popKinds_push (fn : Name) (stack? : Option OperandStack)
    (actual expected results : OperandStack) (hM : stackMatches actual expected = true) :
    (stack?.map (· ++ actual)).mapM (fun s => do
      let rem ← popKinds fn s expected
      return rem ++ results) = .ok (stack?.map (· ++ results)) := by
  cases stack? with
  | none => rfl
  | some stk =>
      simp only [Option.map_some, Option.mapM_some, Bind.bind, Except.bind, pure, Except.pure,
        popKinds_append_of_matches fn stk actual expected hM, Functor.map, Except.map]

private theorem option_map_append_assoc (stack? : Option OperandStack) (a b : OperandStack) :
    (stack?.map (· ++ a)).map (· ++ b) = stack?.map (· ++ (a ++ b)) := by
  cases stack? with
  | none => rfl
  | some stk => simp [List.append_assoc]

private theorem option_map_append_nil (stack? : Option OperandStack) :
    stack?.map (· ++ []) = stack? := by
  cases stack? <;> simp

private theorem checkInstructions_append (ctx : CheckContext) (s1 : Option OperandStack)
    (is1 is2 : List Instruction) (f1 f2 : Flow)
    (h1 : checkInstructions ctx s1 is1 = .ok f1)
    (h2 : checkInstructions ctx f1.fallthrough is2 = .ok f2) :
    checkInstructions ctx s1 (is1 ++ is2) =
      .ok { fallthrough := f2.fallthrough, branches := f1.branches ++ f2.branches } := by
  induction is1 generalizing s1 f1 with
  | nil =>
      rw [checkInstructions_nil] at h1; cases h1
      simpa using h2
  | cons i rest ih =>
      rw [checkInstructions_cons] at h1
      cases hI : checkInstruction ctx s1 i with
      | error _ => simp [hI, Bind.bind, Except.bind] at h1
      | ok fi =>
          cases hR : checkInstructions ctx fi.fallthrough rest with
          | error _ => simp [hI, hR, Bind.bind, Except.bind] at h1
          | ok fr =>
              simp only [hI, hR, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1
              subst h1
              rw [List.cons_append, checkInstructions_cons]
              simp only [hI, Bind.bind, Except.bind]
              rw [ih fi.fallthrough fr hR h2]
              simp [pure, Except.pure, List.append_assoc]

private theorem checkInstructions_singleton (ctx : CheckContext) (s : Option OperandStack)
    (i : Instruction) (f : Flow)
    (h : checkInstruction ctx s i = .ok f) :
    checkInstructions ctx s [i] = .ok f := by
  rw [checkInstructions_cons, h]
  simp [checkInstructions_nil, Bind.bind, Except.bind, pure, Except.pure]

private theorem checkInstruction_i32Const (ctx : CheckContext) (s : Option OperandStack)
    (k : AbiKind) (v : UInt32) (hVT : k.valueType = .i32) :
    checkInstruction ctx s (.i32Const k v) = .ok { fallthrough := s.map (· ++ [k]), branches := [] } := by
  have hEq : (ValueType.i32 == ValueType.i32) = true := rfl
  simp [checkInstruction, hVT, hEq, pure, Except.pure]

private theorem checkInstruction_i64Const (ctx : CheckContext) (s : Option OperandStack)
    (k : AbiKind) (v : UInt64) (hVT : k.valueType = .i64) :
    checkInstruction ctx s (.i64Const k v) = .ok { fallthrough := s.map (· ++ [k]), branches := [] } := by
  have hEq : (ValueType.i64 == ValueType.i64) = true := rfl
  simp [checkInstruction, hVT, hEq, pure, Except.pure]

private theorem checkInstruction_localGet (ctx : CheckContext) (s : Option OperandStack)
    (fv : FVarId) (k : AbiKind) (hLoc : ctx.localKind? fv = some k) :
    checkInstruction ctx s (.localGet fv) = .ok { fallthrough := s.map (· ++ [k]), branches := [] } := by
  rw [symbolicValidatorLocalGet, hLoc]

private theorem checkInstruction_localGetObject (ctx : CheckContext) (s : Option OperandStack)
    (fv : FVarId) (hLoc : ctx.localKind? fv = some .tobject) :
    checkInstruction ctx s (.localGetObject fv) = .ok { fallthrough := s.map (· ++ [.object]), branches := [] } := by
  simp [checkInstruction, hLoc, pure, Except.pure]

private theorem checkInstruction_localSet (ctx : CheckContext) (s : Option OperandStack)
    (fv : FVarId) (actual expected : AbiKind)
    (hLoc : ctx.localKind? fv = some expected)
    (hCompat : actual.leanCompatible expected = true) :
    checkInstruction ctx (s.map (· ++ [actual])) (.localSet fv) =
      .ok { fallthrough := s, branches := [] } := by
  rw [symbolicValidatorLocalSet, hLoc]
  simp only [Bind.bind, Except.bind, pure, Except.pure,
    mapM_popKinds_append ctx.function.name s [actual] [expected] (stackMatches_singleton hCompat)]

private theorem checkInstruction_localSet_none (ctx : CheckContext) (fv : FVarId) (k : AbiKind)
    (hLoc : ctx.localKind? fv = some k) :
    checkInstruction ctx none (.localSet fv) = .ok { fallthrough := none, branches := [] } := by
  rw [symbolicValidatorLocalSet, hLoc]; rfl

private theorem checkInstruction_globalGet (ctx : CheckContext) (s : Option OperandStack)
    (idx : Nat) (k : AbiKind) (hG : ctx.globalKinds[idx]? = some k) :
    checkInstruction ctx s (.globalGet idx k) =
      .ok { fallthrough := s.map (· ++ [k]), branches := [] } := by
  simp [checkInstruction, hG, pure, Except.pure]

private theorem checkInstruction_globalSet (ctx : CheckContext) (s : Option OperandStack)
    (idx : Nat) (k : AbiKind) (hG : ctx.globalKinds[idx]? = some k) :
    checkInstruction ctx (s.map (· ++ [k])) (.globalSet idx k) =
      .ok { fallthrough := s, branches := [] } := by
  cases s with
  | none => simp [checkInstruction, hG, Bind.bind, Except.bind, pure, Except.pure]
  | some stk =>
      simp only [checkInstruction, hG, beq_self_eq_true, ↓reduceIte, Option.map_some,
        Option.mapM_some, Bind.bind, Except.bind, pure, Except.pure,
        popKinds_append_of_matches ctx.function.name stk [k] [k]
          (stackMatches_singleton (leanCompatible_refl k)),
        Functor.map, Except.map]

private theorem checkInstruction_call (ctx : CheckContext) (s : Option OperandStack)
    (target : CallTarget) (sig : Signature) (actual : OperandStack)
    (hCall : ctx.callSignature? target = some sig)
    (hM : stackMatches actual sig.params.toList = true) :
    checkInstruction ctx (s.map (· ++ actual)) (.call target) =
      .ok { fallthrough := s.map (· ++ sig.results.toList), branches := [] } := by
  rw [symbolicValidatorCall, hCall]
  cases s with
  | none => rfl
  | some stk =>
      simp only [Option.map_some, Option.mapM_some, Bind.bind, Except.bind, pure, Except.pure,
        popKinds_append_of_matches ctx.function.name stk actual sig.params.toList hM,
        Functor.map, Except.map]

private theorem checkInstruction_i32Eq_uint8 (ctx : CheckContext) (s : Option OperandStack) :
    checkInstruction ctx (s.map (· ++ [AbiKind.uint8, .uint8])) .i32Eq =
      .ok { fallthrough := s.map (· ++ [AbiKind.uint32]), branches := [] } := by
  cases s with
  | none => rfl
  | some stk =>
      have hNotLt : ¬ (stk ++ [AbiKind.uint8, .uint8]).length < 2 := by simp
      have hSub : (stk ++ [AbiKind.uint8, .uint8]).length - 2 = stk.length := by simp
      have hCond : (AbiKind.uint8.valueType == .i32 && AbiKind.uint8.valueType == .i32 &&
          AbiKind.uint8.refines .uint8 && AbiKind.uint8.refines .uint8) = true := rfl
      simp only [checkInstruction, Option.map_some, Option.mapM_some, hNotLt, ↓reduceIte, hSub,
        List.take_left, List.drop_left, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hCond, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem checkInstruction_i64Eq_uint64 (ctx : CheckContext) (s : Option OperandStack) :
    checkInstruction ctx (s.map (· ++ [AbiKind.uint64, .uint64])) .i64Eq =
      .ok { fallthrough := s.map (· ++ [AbiKind.uint32]), branches := [] } := by
  cases s with
  | none => rfl
  | some stk =>
      have hNotLt : ¬ (stk ++ [AbiKind.uint64, .uint64]).length < 2 := by simp
      have hSub : (stk ++ [AbiKind.uint64, .uint64]).length - 2 = stk.length := by simp
      change (do
        let stack? ← (some (stk ++ [AbiKind.uint64, .uint64])).mapM fun (stack : OperandStack) => do
          if stack.length < 2 then
            throw (SymbolicError.stackUnderflow ctx.function.name [.uint64, .uint64])
          let remaining := stack.take (stack.length - 2)
          let operands := stack.drop (stack.length - 2)
          unless operands.all (·.valueType == ValueType.i64) do
            throw (SymbolicError.stackMismatch ctx.function.name [.uint64, .uint64] operands)
          return remaining ++ [AbiKind.uint32]
        return ({ fallthrough := stack? } : Flow)) = _
      have hAll : ([AbiKind.uint64, .uint64].all (·.valueType == .i64)) = true := rfl
      simp only [Option.mapM_some, hNotLt, ↓reduceIte, hSub, List.take_left, List.drop_left,
        hAll, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      rfl

private theorem checkInstruction_ifElse_branches (ctx : CheckContext) (s : Option OperandStack)
    (thenI elseI : List Instruction) (flT flE : Option OperandStack) (brT brE : List FVarId)
    (hT : checkInstructions ctx s thenI = .ok { fallthrough := flT, branches := brT })
    (hE : checkInstructions ctx s elseI = .ok { fallthrough := flE, branches := brE })
    (hFT : flT = s ∨ flT = none) (hFE : flE = s ∨ flE = none) :
    ∃ fl, checkInstruction ctx (s.map (· ++ [.uint32])) (.ifElse thenI elseI) =
      .ok { fallthrough := fl, branches := brT ++ brE } ∧
      (fl = s ∨ fl = none) ∧
      (flT = none → flE = none → fl = none) := by
  have hPop := mapM_popKinds_append ctx.function.name s [.uint32] [.uint32]
    (stackMatches_singleton (leanCompatible_refl .uint32))
  simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure, hPop, hT, hE]
  cases s with
  | none =>
      rcases hFT with rfl | rfl <;> rcases hFE with rfl | rfl
      all_goals exact ⟨none, by simp [mergeFallthrough, pure, Except.pure], Or.inl rfl, fun _ _ => rfl⟩
  | some stk =>
      rcases hFT with rfl | rfl <;> rcases hFE with rfl | rfl
      · exact ⟨some stk, by simp [mergeFallthrough, stackEquivalent_refl, pure, Except.pure],
          Or.inl rfl, fun h _ => by cases h⟩
      · exact ⟨some stk, by simp [mergeFallthrough, stackEquivalent_refl, pure, Except.pure],
          Or.inl rfl, fun h _ => by cases h⟩
      · exact ⟨some stk, by simp [mergeFallthrough, stackEquivalent_refl, pure, Except.pure],
          Or.inl rfl, fun _ h => by cases h⟩
      · exact ⟨none, by simp [mergeFallthrough, pure, Except.pure], Or.inr rfl, fun _ _ => rfl⟩

private theorem instrOps_mono {P Q : RuntimeOp → Prop} (hImp : ∀ op, P op → Q op) :
    ∀ (i : Instruction), InstrOps P i → InstrOps Q i
  | .call (.runtime op), h => hImp op h
  | .block _ body, h => instrsOps_mono hImp body h
  | .loop _ body, h => instrsOps_mono hImp body h
  | .ifElse t e, ⟨ht, he⟩ => ⟨instrsOps_mono hImp t ht, instrsOps_mono hImp e he⟩
  | .i32Const .., _ | .i64Const .., _ | .f32Const _, _ | .f64Const _, _
  | .localGet _, _ | .localGetObject _, _ | .localSet _, _ | .globalGet .., _
  | .globalSet .., _ | .call (.declaration _), _
  | .i32Eqz, _ | .i32Eq, _ | .i32Ne, _ | .i32LtS, _ | .i32LtU, _ | .i32GtS, _ | .i32GtU, _
  | .i32LeS, _ | .i32LeU, _ | .i32GeS, _ | .i32GeU, _ | .i32Clz, _ | .i32Ctz, _ | .i32Popcnt, _
  | .i32Add, _ | .i32Sub, _ | .i32Mul, _ | .i32DivS, _ | .i32DivU, _ | .i32RemS, _ | .i32RemU, _
  | .i32And, _ | .i32Or, _ | .i32Xor, _ | .i32Shl, _ | .i32ShrU, _ | .i32ShrS, _
  | .i32Rotl, _ | .i32Rotr, _
  | .i64Eqz, _ | .i64Eq, _ | .i64Ne, _ | .i64LtS, _ | .i64LtU, _ | .i64GtS, _ | .i64GtU, _
  | .i64LeS, _ | .i64LeU, _ | .i64GeS, _ | .i64GeU, _ | .i64Clz, _ | .i64Ctz, _ | .i64Popcnt, _
  | .i64Add, _ | .i64Sub, _ | .i64Mul, _ | .i64DivS, _ | .i64DivU, _ | .i64RemS, _ | .i64RemU, _
  | .i64And, _ | .i64Or, _ | .i64Xor, _ | .i64Shl, _ | .i64ShrU, _ | .i64ShrS, _
  | .i64Rotl, _ | .i64Rotr, _
  | .f32Eq, _ | .f32Ne, _ | .f32Lt, _ | .f32Gt, _ | .f32Le, _ | .f32Ge, _
  | .f32Abs, _ | .f32Neg, _ | .f32Ceil, _ | .f32Floor, _ | .f32Trunc, _ | .f32Nearest, _
  | .f32Sqrt, _ | .f32Add, _ | .f32Sub, _ | .f32Mul, _ | .f32Div, _ | .f32Min, _ | .f32Max, _
  | .f32Copysign, _
  | .f64Eq, _ | .f64Ne, _ | .f64Lt, _ | .f64Gt, _ | .f64Le, _ | .f64Ge, _
  | .f64Abs, _ | .f64Neg, _ | .f64Ceil, _ | .f64Floor, _ | .f64Trunc, _ | .f64Nearest, _
  | .f64Sqrt, _ | .f64Add, _ | .f64Sub, _ | .f64Mul, _ | .f64Div, _ | .f64Min, _ | .f64Max, _
  | .f64Copysign, _
  | .i32Load .., _ | .i32Load8S .., _ | .i32Load8U .., _ | .i32Load16S .., _ | .i32Load16U .., _
  | .i64Load .., _ | .i64Load8S .., _ | .i64Load8U .., _ | .i64Load16S .., _ | .i64Load16U .., _
  | .i64Load32S .., _ | .i64Load32U .., _ | .f32Load _, _ | .f64Load _, _
  | .i32Store8 .., _ | .i32Store16 .., _ | .i32Store .., _
  | .i64Store8 .., _ | .i64Store16 .., _ | .i64Store32 .., _ | .i64Store .., _
  | .f32Store _, _ | .f64Store _, _ | .memorySize, _ | .memoryGrow, _
  | .i32WrapI64 _, _ | .i64ExtendI32S _, _ | .i64ExtendI32U _, _
  | .i32Extend8S _, _ | .i32Extend16S _, _
  | .i64Extend8S _, _ | .i64Extend16S _, _ | .i64Extend32S _, _
  | .f32ConvertI32S, _ | .f32ConvertI32U, _ | .f32ConvertI64S, _ | .f32ConvertI64U, _
  | .f64ConvertI32S, _ | .f64ConvertI32U, _ | .f64ConvertI64S, _ | .f64ConvertI64U, _
  | .i32TruncF32S _, _ | .i32TruncF32U _, _ | .i32TruncSatF32S _, _ | .i32TruncSatF32U _, _
  | .i32TruncF64S _, _ | .i32TruncF64U _, _ | .i32TruncSatF64S _, _ | .i32TruncSatF64U _, _
  | .i64TruncF32S _, _ | .i64TruncF32U _, _ | .i64TruncSatF32S _, _ | .i64TruncSatF32U _, _
  | .i64TruncF64S _, _ | .i64TruncF64U _, _ | .i64TruncSatF64S _, _ | .i64TruncSatF64U _, _
  | .f32DemoteF64, _ | .f64PromoteF32, _
  | .i32ReinterpretF32 _, _ | .i64ReinterpretF64 _, _
  | .f32ReinterpretI32 _, _ | .f64ReinterpretI64 _, _
  | .br _, _ | .ret, _ | .unreachable, _ => trivial
where
  instrsOps_mono {P Q : RuntimeOp → Prop} (hImp : ∀ op, P op → Q op) :
      ∀ (is : List Instruction), InstrsOps P is → InstrsOps Q is
    | [], _ => trivial
    | i :: rest, ⟨h1, h2⟩ => ⟨instrOps_mono hImp i h1, instrsOps_mono hImp rest h2⟩

private abbrev OpsOk (checkCtx : CheckContext) (instrs : List Instruction) : Prop :=
  InstrsOps (fun op => checkCtx.callSignature? (.runtime op) = some op.signature) instrs

private theorem opsOk_append {ctx : CheckContext} {xs ys : List Instruction} :
    OpsOk ctx (xs ++ ys) ↔ OpsOk ctx xs ∧ OpsOk ctx ys :=
  instrsOps_append

private abbrev ApplyOk (checkCtx : CheckContext) (instrs : List Instruction) : Prop :=
  ∀ n, 1 ≤ n → n ≤ Instruction.applyCountCode instrs →
    checkCtx.callSignature? (.declaration (applyName n)) = some (applySignature n)

private theorem applyCountCode_nil : Instruction.applyCountCode [] = 0 := rfl

private theorem applyCountCode_cons (i : Instruction) (rest : List Instruction) :
    Instruction.applyCountCode (i :: rest) = max i.applyCount (Instruction.applyCountCode rest) := rfl

private theorem applyCountCode_append (xs ys : List Instruction) :
    Instruction.applyCountCode (xs ++ ys) =
      max (Instruction.applyCountCode xs) (Instruction.applyCountCode ys) := by
  induction xs with
  | nil => simp [applyCountCode_nil]
  | cons x rest ih =>
      simp only [List.cons_append, applyCountCode_cons, ih, Nat.max_assoc]

private theorem applyOk_of_le {ctx : CheckContext} {xs ys : List Instruction}
    (h : ApplyOk ctx ys) (hLe : Instruction.applyCountCode xs ≤ Instruction.applyCountCode ys) :
    ApplyOk ctx xs :=
  fun n h1 h2 => h n h1 (Nat.le_trans h2 hLe)

private theorem applyOk_append_left {ctx : CheckContext} {xs ys : List Instruction}
    (h : ApplyOk ctx (xs ++ ys)) : ApplyOk ctx xs :=
  applyOk_of_le h (by rw [applyCountCode_append]; exact Nat.le_max_left _ _)

private theorem applyOk_append_right {ctx : CheckContext} {xs ys : List Instruction}
    (h : ApplyOk ctx (xs ++ ys)) : ApplyOk ctx ys :=
  applyOk_of_le h (by rw [applyCountCode_append]; exact Nat.le_max_right _ _)

private theorem applyOk_cons_tail {ctx : CheckContext} {i : Instruction} {rest : List Instruction}
    (h : ApplyOk ctx (i :: rest)) : ApplyOk ctx rest :=
  applyOk_of_le h (by rw [applyCountCode_cons]; exact Nat.le_max_right _ _)

private theorem applyOk_block {ctx : CheckContext} {label : FVarId} {body : List Instruction}
    {rest : List Instruction} (h : ApplyOk ctx (.block label body :: rest)) :
    ApplyOk ctx body :=
  applyOk_of_le h (by
    rw [applyCountCode_cons]
    exact Nat.le_max_left _ _)

private theorem applyOk_ifElse_then {ctx : CheckContext} {t e rest : List Instruction}
    (h : ApplyOk ctx (.ifElse t e :: rest)) : ApplyOk ctx t :=
  applyOk_of_le h (by
    rw [applyCountCode_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

private theorem applyOk_ifElse_else {ctx : CheckContext} {t e rest : List Instruction}
    (h : ApplyOk ctx (.ifElse t e :: rest)) : ApplyOk ctx e :=
  applyOk_of_le h (by
    rw [applyCountCode_cons]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

private theorem applyCountCode_chainFrom_ge (final : List Instruction)
    (cands : List (List Instruction × List Instruction)) :
    Instruction.applyCountCode final ≤
      Instruction.applyCountCode (compileClosureCandidateChainFrom final cands) := by
  induction cands with
  | nil => exact Nat.le_refl _
  | cons c rest ih =>
      unfold compileClosureCandidateChainFrom
      simp only [List.foldr_cons]
      change Instruction.applyCountCode final ≤
        Instruction.applyCountCode (c.1 ++ [.ifElse c.2 (compileClosureCandidateChainFrom final rest)])
      rw [applyCountCode_append, applyCountCode_cons]
      have h1 : Instruction.applyCountCode (compileClosureCandidateChainFrom final rest) ≤
          Instruction.applyCount (.ifElse c.2 (compileClosureCandidateChainFrom final rest)) :=
        Nat.le_max_right _ _
      exact Nat.le_trans ih (Nat.le_trans h1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

private theorem applyCountCode_foldl_ge (fns : Array Fir.Wasm.Function)
    {f : Fir.Wasm.Function} (hf : f ∈ fns) :
    Instruction.applyCountCode f.body ≤ applyCountOf fns := by
  have go : ∀ (xs : List Fir.Wasm.Function) (acc : Nat),
      acc ≤ xs.foldl (fun n fn => max n (Instruction.applyCountCode fn.body)) acc ∧
      ∀ g ∈ xs, Instruction.applyCountCode g.body ≤
        xs.foldl (fun n fn => max n (Instruction.applyCountCode fn.body)) acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons]
        have ⟨hAcc, hTl⟩ := ih (max acc (Instruction.applyCountCode hd.body))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hAcc, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact Nat.le_trans (Nat.le_max_right _ _) hAcc
        · exact hTl g hg
  unfold applyCountOf
  rw [← Array.foldl_toList]
  exact (go fns.toList 0).2 f (Array.mem_toList_iff.mpr hf)

private structure CheckEnvOk (program : ImpureProgram) (compileCtx : Context)
    (checkCtx : CheckContext) : Prop where
  localAgree : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
    checkCtx.localKind? x = some k
  declCall : ∀ d ∈ program.decls, ∃ sig,
    checkCtx.callSignature? (.declaration d.name) = some sig ∧
    declarationParameterKinds? program d = some sig.params ∧
    (∀ k, effectiveDeclarationResultKind? d = some k → sig.results = #[k]) ∧
    (effectiveDeclarationResultKind? d = none → resultKinds d.type = .ok sig.results)
  cacheGlobal : ∀ idx name target k,
    compileCtx.cachedDeclarations[idx]? = some name →
    program.findDecl? name = some target →
    effectiveDeclarationResultKind? target = some k →
    checkCtx.globalKinds[2 * idx]? = some .uint32 ∧
    checkCtx.globalKinds[2 * idx + 1]? = some k
  candidatesInProgram : match compileCtx.closureCandidates? with
    | none => True
    | some cands => ∀ d ∈ cands, d ∈ program.decls

private theorem checkInstructions_compileArg_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    (hLoc : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
      checkCtx.localKind? x = some k)
    {arg : LCNF.Arg .impure} {ins : List Instruction} {k : AbiKind}
    (hArg : compileArg compileCtx arg = .ok (ins, k))
    (stack? : Option OperandStack) :
    checkInstructions checkCtx stack? ins =
      .ok { fallthrough := stack?.map (· ++ [k]), branches := [] } := by
  cases arg with
  | erased =>
      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hArg
      rcases hArg with ⟨rfl, rfl⟩
      exact checkInstructions_singleton checkCtx stack? _ _
        (checkInstruction_i32Const checkCtx stack? .erased 0 rfl)
  | fvar fv =>
      simp only [compileArg] at hArg
      cases hF : findLocalKind? compileCtx.localKinds fv with
      | none => simp [hF] at hArg
      | some k0 =>
          simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hArg
          rcases hArg with ⟨rfl, rfl⟩
          exact checkInstructions_singleton checkCtx stack? _ _
            (checkInstruction_localGet checkCtx stack? fv k0 (hLoc fv k0 hF))
  | type _ h => nomatch h

private theorem checkInstructions_compileArgs_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    (hLoc : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
      checkCtx.localKind? x = some k)
    {args : Array (LCNF.Arg .impure)} {ins : List Instruction} {ks : Array AbiKind}
    (hArgs : compileArgs compileCtx args = .ok (ins, ks))
    (stack? : Option OperandStack) :
    checkInstructions checkCtx stack? ins =
      .ok { fallthrough := stack?.map (· ++ ks.toList), branches := [] } := by
  have go : ∀ (xs : List (LCNF.Arg .impure)) (accI : List Instruction) (accK : Array AbiKind)
      (resI : List Instruction) (resK : Array AbiKind),
      checkInstructions checkCtx stack? accI =
        .ok { fallthrough := stack?.map (· ++ accK.toList), branches := [] } →
      xs.foldlM (init := (accI, accK)) (fun (is, ks) arg => do
        let (a, k) ← compileArg compileCtx arg
        return (is ++ a, ks.push k)) = .ok (resI, resK) →
      checkInstructions checkCtx stack? resI =
        .ok { fallthrough := stack?.map (· ++ resK.toList), branches := [] } := by
    intro xs
    induction xs with
    | nil =>
        intro accI accK resI resK hAcc hFold
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFold
        rcases hFold with ⟨rfl, rfl⟩; exact hAcc
    | cons a rest ih =>
        intro accI accK resI resK hAcc hFold
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
        cases hA : compileArg compileCtx a with
        | error _ => simp [hA] at hFold
        | ok pair =>
            rcases pair with ⟨aI, aK⟩
            simp only [hA, pure, Except.pure] at hFold
            have hStep := checkInstructions_append checkCtx stack? accI aI _ _
              hAcc (checkInstructions_compileArg_ok hLoc hA (stack?.map (· ++ accK.toList)))
            rw [option_map_append_assoc, List.nil_append, ← Array.toList_push] at hStep
            exact ih (accI ++ aI) (accK.push aK) resI resK hStep hFold
  unfold compileArgs at hArgs
  rw [← Array.foldlM_toList] at hArgs
  exact go args.toList [] #[] ins ks
    (by simp [checkInstructions_nil]) hArgs

private theorem compileArgs_zip_spec
    {compileCtx : Context} {checkCtx : CheckContext}
    (hLoc : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
      checkCtx.localKind? x = some k)
    {args : Array (LCNF.Arg .impure)} {ins : List Instruction} {ks : Array AbiKind}
    (hArgs : compileArgs compileCtx args = .ok (ins, ks)) :
    ins.length = ks.size ∧
    ∀ instr k, (instr, k) ∈ ins.zip ks.toList →
      ∀ s, checkInstruction checkCtx s instr =
        .ok { fallthrough := s.map (· ++ [k]), branches := [] } := by
  have hSingle : ∀ (arg : LCNF.Arg .impure) (aI : List Instruction) (aK : AbiKind),
      compileArg compileCtx arg = .ok (aI, aK) →
      ∃ instr, aI = [instr] ∧
        ∀ s, checkInstruction checkCtx s instr =
          .ok { fallthrough := s.map (· ++ [aK]), branches := [] } := by
    intro arg aI aK hA
    cases arg with
    | erased =>
        simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hA
        rcases hA with ⟨rfl, rfl⟩
        exact ⟨.i32Const .erased 0, rfl, fun s => checkInstruction_i32Const checkCtx s .erased 0 rfl⟩
    | fvar fv =>
        simp only [compileArg] at hA
        cases hF : findLocalKind? compileCtx.localKinds fv with
        | none => simp [hF] at hA
        | some k0 =>
            simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hA
            rcases hA with ⟨rfl, rfl⟩
            exact ⟨.localGet fv, rfl, fun s => checkInstruction_localGet checkCtx s fv k0 (hLoc fv k0 hF)⟩
    | type _ h => nomatch h
  have go : ∀ (xs : List (LCNF.Arg .impure)) (accI : List Instruction) (accK : Array AbiKind)
      (resI : List Instruction) (resK : Array AbiKind),
      accI.length = accK.size →
      (∀ instr k, (instr, k) ∈ accI.zip accK.toList →
        ∀ s, checkInstruction checkCtx s instr =
          .ok { fallthrough := s.map (· ++ [k]), branches := [] }) →
      xs.foldlM (init := (accI, accK)) (fun (is, ks) arg => do
        let (a, k) ← compileArg compileCtx arg
        return (is ++ a, ks.push k)) = .ok (resI, resK) →
      resI.length = resK.size ∧
      ∀ instr k, (instr, k) ∈ resI.zip resK.toList →
        ∀ s, checkInstruction checkCtx s instr =
          .ok { fallthrough := s.map (· ++ [k]), branches := [] } := by
    intro xs
    induction xs with
    | nil =>
        intro accI accK resI resK hLen hZip hFold
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFold
        rcases hFold with ⟨rfl, rfl⟩
        exact ⟨hLen, hZip⟩
    | cons a rest ih =>
        intro accI accK resI resK hLen hZip hFold
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
        cases hA : compileArg compileCtx a with
        | error _ => simp [hA] at hFold
        | ok pair =>
            rcases pair with ⟨aI, aK⟩
            simp only [hA, pure, Except.pure] at hFold
            obtain ⟨instr0, rfl, hI0⟩ := hSingle a aI aK hA
            apply ih (accI ++ [instr0]) (accK.push aK) resI resK (by simp [hLen]) _ hFold
            intro instr k hMem s
            rw [Array.toList_push, List.zip_append (by simpa using hLen)] at hMem
            rcases List.mem_append.mp hMem with hOld | hNew
            · exact hZip instr k hOld s
            · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
                Prod.mk.injEq] at hNew
              rcases hNew with ⟨rfl, rfl⟩
              exact hI0 s
  unfold compileArgs at hArgs
  rw [← Array.foldlM_toList] at hArgs
  exact go args.toList [] #[] ins ks rfl (fun _ _ h => by cases h) hArgs

private theorem checkInstructions_compileDeclarationArgument_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    (hLoc : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
      checkCtx.localKind? x = some k)
    {param : LCNF.Param .impure} {arg : LCNF.Arg .impure}
    {ins : List Instruction} {k : AbiKind}
    (hComp : compileDeclarationArgument compileCtx param arg = .ok (ins, k))
    (stack? : Option OperandStack) :
    checkInstructions checkCtx stack? ins =
      .ok { fallthrough := stack?.map (· ++ [k]), branches := [] } := by
  unfold compileDeclarationArgument at hComp
  simp only [Bind.bind, Except.bind] at hComp
  cases hA : compileArg compileCtx arg with
  | error _ => simp [hA] at hComp
  | ok pair =>
      rcases pair with ⟨aI, aK⟩
      simp only [hA] at hComp
      cases hT : checkedAbiKind? param.type with
      | error _ => simp [hT] at hComp
      | ok opt =>
          cases opt with
          | none =>
              simp only [hT, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
              exact checkInstructions_singleton checkCtx stack? _ _
                (checkInstruction_i32Const checkCtx stack? .erased 0 rfl)
          | some _ =>
              simp only [hT, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
              exact checkInstructions_compileArg_ok hLoc hA stack?

private theorem checkedDeclarationParamKind_eq_of_some
    {program : ImpureProgram} {target : LCNF.Decl .impure}
    {param : LCNF.Param .impure} {k : AbiKind}
    (h : declarationParamKind? program target param = some k) :
    checkedDeclarationParamKind program target param = .ok k := by
  unfold declarationParamKind? at h
  unfold checkedDeclarationParamKind checkedAbiKind?
  cases hA : abiKind? param.type with
  | error _ => simp [hA] at h
  | ok opt =>
      cases opt with
      | none =>
          simp only [hA, Option.some.injEq] at h; subst h; rfl
      | some k0 =>
          simp only [hA] at h
          split at h <;> cases h <;> simp_all [Bind.bind, Except.bind, pure, Except.pure]

private theorem checkInstructions_compileDeclarationArguments_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    (hLoc : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
      checkCtx.localKind? x = some k)
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {ins : List Instruction} {ks expected : Array AbiKind}
    (hComp : compileDeclarationArguments compileCtx target args = .ok (ins, ks))
    (hExp : declarationParameterKinds? compileCtx.program target = some expected)
    (stack? : Option OperandStack) :
    stackMatches ks.toList expected.toList = true ∧
    checkInstructions checkCtx stack? ins =
      .ok { fallthrough := stack?.map (· ++ ks.toList), branches := [] } := by
  unfold compileDeclarationArguments at hComp
  by_cases hNe : (args.size != target.params.size) = true
  · simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hComp
  · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hComp
    have hSzEq : args.size = target.params.size := by
      simpa [bne_iff_ne] using hNe
    rw [← Array.foldlM_toList] at hComp
    have hExpL : target.params.toList.mapM (declarationParamKind? compileCtx.program target) =
        some expected.toList := by
      unfold declarationParameterKinds? at hExp
      rw [← Array.toList_mapM, hExp]; rfl
    have go : ∀ (ps : List (LCNF.Param .impure)) (as : List (LCNF.Arg .impure))
        (es : List AbiKind) (accI : List Instruction) (accK accE : Array AbiKind)
        (resI : List Instruction) (resK : Array AbiKind),
        ps.length = as.length →
        ps.mapM (declarationParamKind? compileCtx.program target) = some es →
        stackMatches accK.toList accE.toList = true →
        checkInstructions checkCtx stack? accI =
          .ok { fallthrough := stack?.map (· ++ accK.toList), branches := [] } →
        (ps.zip as).foldlM (init := (accI, accK)) (fun (is, ks) pair => do
          let expected ← checkedDeclarationParamKind compileCtx.program target pair.fst
          let (argument, actual) ← compileDeclarationArgument compileCtx pair.fst pair.snd
          unless actual.leanCompatible expected do
            throw (CompileError.malformed
              "named-call argument is not Lean-compatible with its parameter ABI")
          return (is ++ argument, ks.push actual)) = .ok (resI, resK) →
        stackMatches resK.toList (accE.toList ++ es) = true ∧
        checkInstructions checkCtx stack? resI =
          .ok { fallthrough := stack?.map (· ++ resK.toList), branches := [] } := by
      intro ps
      induction ps with
      | nil =>
          intro as es accI accK accE resI resK hLen hMap hM hChk hFold
          cases as with
          | cons _ _ => simp at hLen
          | nil =>
              simp only [List.mapM_nil, pure, Option.some.injEq] at hMap; subst hMap
              simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at hFold
              rcases hFold with ⟨rfl, rfl⟩
              simpa using ⟨hM, hChk⟩
      | cons p pRest ih =>
          intro as es accI accK accE resI resK hLen hMap hM hChk hFold
          cases as with
          | nil => simp at hLen
          | cons a aRest =>
              simp only [List.mapM_cons, Bind.bind, Option.bind] at hMap
              cases hPK : declarationParamKind? compileCtx.program target p with
              | none => simp [hPK] at hMap
              | some e0 =>
                  simp only [hPK] at hMap
                  cases hRestM : pRest.mapM (declarationParamKind? compileCtx.program target) with
                  | none => simp [hRestM] at hMap
                  | some eRest =>
                      simp only [hRestM, pure, Option.some.injEq] at hMap; subst hMap
                      have hChkPK := checkedDeclarationParamKind_eq_of_some hPK
                      simp only [List.zip_cons_cons, List.foldlM_cons, hChkPK,
                        Bind.bind, Except.bind] at hFold
                      cases hArg : compileDeclarationArgument compileCtx p a with
                      | error _ => simp [hArg] at hFold
                      | ok pair =>
                          rcases pair with ⟨aI, aK⟩
                          simp only [hArg] at hFold
                          by_cases hC : aK.leanCompatible e0 = true
                          · simp only [hC, ↓reduceIte, pure, Except.pure] at hFold
                            have hM' : stackMatches (accK.push aK).toList (accE.push e0).toList = true := by
                              rw [Array.toList_push, Array.toList_push]
                              exact stackMatches_append hM (stackMatches_singleton hC)
                            have hChk' := checkInstructions_append checkCtx stack? accI aI _ _
                              hChk (checkInstructions_compileDeclarationArgument_ok hLoc hArg
                                (stack?.map (· ++ accK.toList)))
                            rw [option_map_append_assoc, List.nil_append, ← Array.toList_push] at hChk'
                            have ⟨hResM, hResC⟩ := ih aRest eRest (accI ++ aI) (accK.push aK)
                              (accE.push e0) resI resK (by simpa using hLen) hRestM hM' hChk' hFold
                            rw [Array.toList_push, List.append_assoc] at hResM
                            exact ⟨hResM, hResC⟩
                          · simp [hC, throw, throwThe, MonadExceptOf.throw] at hFold
    rw [Array.toList_zip] at hComp
    have ⟨hResM, hResC⟩ := go target.params.toList args.toList expected.toList [] #[] #[] ins ks
      (by simp [hSzEq]) hExpL (stackMatches_refl [])
      (by simp [checkInstructions_nil]) hComp
    simpa using ⟨hResM, hResC⟩

private theorem checkInstructions_compilePartialArguments_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    (hLoc : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
      checkCtx.localKind? x = some k)
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {ins : List Instruction} {ks : Array AbiKind}
    (hComp : compilePartialArguments compileCtx target args = .ok (ins, ks))
    (stack? : Option OperandStack) :
    checkInstructions checkCtx stack? ins =
      .ok { fallthrough := stack?.map (· ++ ks.toList), branches := [] } := by
  unfold compilePartialArguments at hComp
  by_cases hGt : args.size > target.params.size
  · simp [hGt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hComp
  · simp only [hGt, ↓reduceIte, Bind.bind, Except.bind] at hComp
    cases hExp : checkedDeclarationParameterKinds compileCtx.program target with
    | error _ => simp [hExp] at hComp
    | ok expKs =>
        simp only [hExp] at hComp
        rw [← Array.foldlM_toList] at hComp
        have go : ∀ (xs : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
            (accI : List Instruction) (accK : Array AbiKind)
            (resI : List Instruction) (resK : Array AbiKind),
            checkInstructions checkCtx stack? accI =
              .ok { fallthrough := stack?.map (· ++ accK.toList), branches := [] } →
            xs.foldlM (init := (accI, accK)) (fun (is, ks) pair => do
              let (argument, kind) ← compilePartialArgument compileCtx pair.1.1 pair.2 pair.1.2
              return (is ++ argument, ks.push kind)) = .ok (resI, resK) →
            checkInstructions checkCtx stack? resI =
              .ok { fallthrough := stack?.map (· ++ resK.toList), branches := [] } := by
          intro xs
          induction xs with
          | nil =>
              intro accI accK resI resK hChk hFold
              simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFold
              rcases hFold with ⟨rfl, rfl⟩; exact hChk
          | cons item rest ih =>
              intro accI accK resI resK hChk hFold
              simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
              cases hPA : compilePartialArgument compileCtx item.1.1 item.2 item.1.2 with
              | error _ => simp [hPA] at hFold
              | ok pair =>
                  rcases pair with ⟨aI, aK⟩
                  simp only [hPA, pure, Except.pure] at hFold
                  have hDA : compileDeclarationArgument compileCtx item.1.1 item.1.2 = .ok (aI, aK) := by
                    unfold compilePartialArgument at hPA
                    simp only [Bind.bind, Except.bind] at hPA
                    cases hD : compileDeclarationArgument compileCtx item.1.1 item.1.2 with
                    | error _ => simp [hD] at hPA
                    | ok p0 =>
                        rcases p0 with ⟨i0, k0⟩
                        simp only [hD] at hPA
                        by_cases hC : k0.leanCompatible item.2 = true
                        · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPA
                          rcases hPA with ⟨rfl, rfl⟩; rfl
                        · simp [hC, throw, throwThe, MonadExceptOf.throw] at hPA
                  have hChk' := checkInstructions_append checkCtx stack? accI aI _ _
                    hChk (checkInstructions_compileDeclarationArgument_ok hLoc hDA
                      (stack?.map (· ++ accK.toList)))
                  rw [option_map_append_assoc, List.nil_append, ← Array.toList_push] at hChk'
                  exact ih (accI ++ aI) (accK.push aK) resI resK hChk' hFold
        exact go _ [] #[] ins ks
          (by simp [checkInstructions_nil]) hComp

private theorem array_extract_zero_succ {α : Type} (xs : Array α) {n : Nat} (hn : n < xs.size) :
    (xs.extract 0 (n + 1)).toList = (xs.extract 0 n).toList ++ [xs[n]] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.le_of_lt hn), Nat.min_eq_left hn]
  · intro i hi1 hi2
    have hiLt : i < n + 1 := by
      simp [Nat.min_eq_left hn] at hi1; exact hi1
    simp only [Array.getElem_toList, Array.getElem_extract, Nat.zero_add]
    by_cases hIn : i < n
    · have hLtL : i < (xs.extract 0 n).toList.length := by
        simp [Nat.min_eq_left (Nat.le_of_lt hn), hIn]
      rw [List.getElem_append_left hLtL]
      simp
    · have hEq : i = n := by omega
      subst i
      have hLenL : (xs.extract 0 n).toList.length = n := by
        simp [Nat.min_eq_left (Nat.le_of_lt hn)]
      rw [List.getElem_append_right (by omega)]
      simp

private theorem checkInstructions_compileFixedClosureFields_ok
    {checkCtx : CheckContext} {closureId : FVarId} {cloK : AbiKind}
    {target : LCNF.Decl .impure} {arity fixed : Nat} {kinds : Array AbiKind}
    (hClo : checkCtx.localKind? closureId = some cloK)
    (hCloObj : cloK.isObjectLike = true)
    (hLe : fixed ≤ kinds.size)
    (hOps : OpsOk checkCtx (compileFixedClosureFields closureId target arity fixed kinds))
    (stack? : Option OperandStack) :
    ∃ pushed, stackMatches pushed (kinds.extract 0 fixed).toList = true ∧
      checkInstructions checkCtx stack?
        (compileFixedClosureFields closureId target arity fixed kinds) =
        .ok { fallthrough := stack?.map (· ++ pushed), branches := [] } := by
  have go : ∀ n (hn : n ≤ kinds.size),
      OpsOk checkCtx ((List.range n).flatMap
        (compileFixedClosureField closureId target arity fixed kinds)) →
      ∃ pushed, stackMatches pushed (kinds.extract 0 n).toList = true ∧
        checkInstructions checkCtx stack? ((List.range n).flatMap
          (compileFixedClosureField closureId target arity fixed kinds)) =
          .ok { fallthrough := stack?.map (· ++ pushed), branches := [] } := by
    intro n
    induction n with
    | zero =>
        intro _ _
        refine ⟨[], by simp [stackMatches], ?_⟩
        simp [checkInstructions_nil]
    | succ n ih =>
        intro hn hOpsN
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] at hOpsN ⊢
        rw [opsOk_append] at hOpsN
        obtain ⟨pushed, hM, hChk⟩ := ih (Nat.le_of_lt hn) hOpsN.1
        have hGet : kinds[n]? = some (kinds[n]'(by omega)) := Array.getElem?_eq_getElem hn
        have hField : ∃ k', k'.leanCompatible (kinds[n]'(by omega)) = true ∧
            checkInstructions checkCtx (stack?.map (· ++ pushed))
              (compileFixedClosureField closureId target arity fixed kinds n) =
              .ok { fallthrough := (stack?.map (· ++ pushed)).map (· ++ [k']), branches := [] } := by
          unfold compileFixedClosureField at hOpsN ⊢
          rw [hGet] at hOpsN ⊢
          generalize kinds[n]'(by omega) = kn at hOpsN ⊢
          cases kn with
          | erased =>
              refine ⟨.erased, leanCompatible_refl .erased, ?_⟩
              exact checkInstructions_singleton checkCtx _ _ _
                (checkInstruction_i32Const checkCtx _ .erased 0 rfl)
          | object | tagged | tobject | reuseToken | uint8 | uint16 | uint32 | uint64
          | usize | float32 | float =>
              rename_i _
              have hCallSig : checkCtx.callSignature?
                  (.runtime (.closureProj target.name arity fixed n
                    (closureProjectionKind _))) =
                  some (RuntimeOp.closureProj target.name arity fixed n
                    (closureProjectionKind _)).signature := hOpsN.2.2.1
              refine ⟨closureProjectionKind _, leanCompatible_closureProjection _, ?_⟩
              have h1 := checkInstruction_localGet checkCtx (stack?.map (· ++ pushed))
                closureId cloK hClo
              have h2 := checkInstruction_call checkCtx (stack?.map (· ++ pushed))
                (.runtime (.closureProj target.name arity fixed n (closureProjectionKind _)))
                (RuntimeOp.closureProj target.name arity fixed n (closureProjectionKind _)).signature
                [cloK] hCallSig (stackMatches_singleton (leanCompatible_isObjectLike_tobject hCloObj))
              rw [checkInstructions_cons, h1]
              simp only [Bind.bind, Except.bind, List.nil_append]
              rw [checkInstructions_singleton checkCtx _ _ _ h2]
              simp [pure, Except.pure, RuntimeOp.signature]
        obtain ⟨k', hCompat', hFChk⟩ := hField
        have hAll := checkInstructions_append checkCtx stack? _ _ _ _ hChk hFChk
        rw [option_map_append_assoc, List.nil_append] at hAll
        refine ⟨pushed ++ [k'], ?_, hAll⟩
        rw [array_extract_zero_succ kinds hn]
        exact stackMatches_append hM (stackMatches_singleton hCompat')
  exact go fixed hLe hOps

private theorem array_extract_split {α : Type} (xs : Array α) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ xs.size) :
    (xs.extract 0 b).toList = (xs.extract 0 a).toList ++ (xs.extract a b).toList := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hb, Nat.min_eq_left (Nat.le_trans hab hb)]; omega
  · intro i hi1 hi2
    have hiLt : i < b := by simp [Nat.min_eq_left hb] at hi1; exact hi1
    simp only [Array.getElem_toList, Array.getElem_extract, Nat.zero_add]
    by_cases hIa : i < a
    · have hLtL : i < (xs.extract 0 a).toList.length := by
        simp [Nat.min_eq_left (Nat.le_trans hab hb), hIa]
      rw [List.getElem_append_left hLtL]
      simp
    · have hLenL : (xs.extract 0 a).toList.length = a := by
        simp [Nat.min_eq_left (Nat.le_trans hab hb)]
      rw [List.getElem_append_right (by omega)]
      simp only [Array.getElem_toList, Array.getElem_extract, hLenL]
      congr 1; omega

private theorem array_extract_full {α : Type} (xs : Array α) :
    (xs.extract 0 xs.size).toList = xs.toList := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp

private theorem checkInstructions_compileClosureCandidateAt_ok
    {program : ImpureProgram} {compileCtx : Context} {checkCtx : CheckContext}
    {declId closureId : FVarId} {cloK resultKind : AbiKind}
    {argI : List Instruction} {argKs : Array AbiKind}
    {target : LCNF.Decl .impure} {paramKs : Array AbiKind} {fixed : Nat}
    {matcher body : List Instruction}
    (hEnv : CheckEnvOk program compileCtx checkCtx)
    (hTMem : target ∈ program.decls)
    (hPK : declarationParameterKinds? program target = some paramKs)
    (hClo : checkCtx.localKind? closureId = some cloK)
    (hCloObj : cloK.isObjectLike = true)
    (hDeclLoc : checkCtx.localKind? declId = some resultKind)
    (hArgChk : ∀ s, checkInstructions checkCtx s argI =
      .ok { fallthrough := s.map (· ++ argKs.toList), branches := [] })
    (hCand : compileClosureCandidateAt declId closureId resultKind argI argKs
      target paramKs fixed = some (matcher, body))
    (hOpsM : OpsOk checkCtx matcher) (hOpsB : OpsOk checkCtx body)
    (stack? : Option OperandStack) :
    checkInstructions checkCtx stack? matcher =
      .ok { fallthrough := stack?.map (· ++ [.uint32]), branches := [] } ∧
    checkInstructions checkCtx stack? body =
      .ok { fallthrough := stack?, branches := [] } := by
  unfold compileClosureCandidateAt at hCand
  by_cases hBad : (fixed >= paramKs.size || fixed + argKs.size > paramKs.size) = true
  · simp [hBad] at hCand
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hCand
    have hFixLt : fixed < paramKs.size := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBad; omega
    have hNewLe : fixed + argKs.size ≤ paramKs.size := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBad; omega
    by_cases hCompat : kindsLeanCompatible argKs (paramKs.extract fixed (fixed + argKs.size)) = true
    · simp only [hCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCand
      have hArgM : stackMatches argKs.toList (paramKs.extract fixed (fixed + argKs.size)).toList = true := by
        unfold kindsLeanCompatible at hCompat
        simp only [Bool.and_eq_true, beq_iff_eq] at hCompat
        have hLenEq : argKs.toList.length = (paramKs.extract fixed (fixed + argKs.size)).toList.length := by
          simp only [Array.length_toList]; exact hCompat.1
        apply stackMatches_of_forall hLenEq
        intro i hi1 hi2
        have hAll := Array.all_eq_true.mp hCompat.2
        have hiZip : i < (argKs.zip (paramKs.extract fixed (fixed + argKs.size))).size := by
          rw [Array.size_zip]
          refine Nat.lt_min.mpr ⟨by simpa using hi1, ?_⟩
          have h2 := hi2
          simp only [Array.length_toList, Array.size_extract] at h2 ⊢
          omega
        have hEl := hAll i hiZip
        rw [Array.getElem_zip] at hEl
        simpa [Array.getElem_toList] using hEl
      have hMatcherChk : ∀ m, m = [.localGet closureId,
          .call (.runtime (.closureMatches target.name paramKs.size fixed))] →
          OpsOk checkCtx m →
          checkInstructions checkCtx stack? m =
            .ok { fallthrough := stack?.map (· ++ [.uint32]), branches := [] } := by
        intro m hm hOM; subst hm
        have h1 := checkInstruction_localGet checkCtx stack? closureId cloK hClo
        have h2 := checkInstruction_call checkCtx stack?
          (.runtime (.closureMatches target.name paramKs.size fixed))
          (RuntimeOp.closureMatches target.name paramKs.size fixed).signature
          [cloK] hOM.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hCloObj))
        rw [checkInstructions_cons, h1]
        simp only [Bind.bind, Except.bind, List.nil_append]
        rw [checkInstructions_singleton checkCtx _ _ _ h2]
        simp [pure, Except.pure, RuntimeOp.signature]
      by_cases hPartial : fixed + argKs.size < paramKs.size
      · simp only [hPartial, ↓reduceIte] at hCand
        by_cases hResObj : resultKind.isObjectLike = true
        · simp only [hResObj, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hCand
          rcases hCand with ⟨rfl, rfl⟩
          refine ⟨hMatcherChk _ rfl hOpsM, ?_⟩
          rw [opsOk_append, opsOk_append] at hOpsB
          obtain ⟨pushed, hPushM, hFixChk⟩ := checkInstructions_compileFixedClosureFields_ok
            hClo hCloObj (Nat.le_of_lt hFixLt) hOpsB.1.1 stack?
          have hFieldsChk := checkInstructions_append checkCtx stack? _ _ _ _
            hFixChk (hArgChk (stack?.map (· ++ pushed)))
          rw [option_map_append_assoc, List.nil_append] at hFieldsChk
          have hAllM : stackMatches (pushed ++ argKs.toList)
              (paramKs.extract 0 (fixed + argKs.size)).toList = true := by
            rw [array_extract_split paramKs (Nat.le_add_right fixed argKs.size) hNewLe]
            exact stackMatches_append hPushM hArgM
          have hCallChk := checkInstruction_call checkCtx stack?
            (.runtime (.partialApply target.name paramKs.size (fixed + argKs.size)
              (paramKs.extract 0 (fixed + argKs.size)) resultKind))
            (RuntimeOp.partialApply target.name paramKs.size (fixed + argKs.size)
              (paramKs.extract 0 (fixed + argKs.size)) resultKind).signature
            (pushed ++ argKs.toList) hOpsB.2.1 hAllM
          have hSetChk := checkInstruction_localSet checkCtx stack? declId resultKind resultKind
            hDeclLoc (leanCompatible_refl resultKind)
          have hTailChk : checkInstructions checkCtx (stack?.map (· ++ (pushed ++ argKs.toList)))
              [.call (.runtime (.partialApply target.name paramKs.size (fixed + argKs.size)
                (paramKs.extract 0 (fixed + argKs.size)) resultKind)),
               .localSet declId] = .ok { fallthrough := stack?, branches := [] } := by
            rw [checkInstructions_cons, hCallChk]
            simp only [RuntimeOp.signature, array_toList_singleton, Bind.bind, Except.bind,
              List.nil_append]
            rw [checkInstructions_singleton checkCtx _ _ _ hSetChk]
            rfl
          simpa [List.nil_append] using
            checkInstructions_append checkCtx stack? _ _ _ _ hFieldsChk hTailChk
        · simp [hResObj] at hCand
      · simp only [hPartial, ↓reduceIte, Bind.bind, Option.bind] at hCand
        cases hTR : effectiveDeclarationResultKind? target with
        | none => simp [hTR] at hCand
        | some targetRes =>
            simp only [hTR] at hCand
            by_cases hRC : targetRes.leanCompatible resultKind = true
            · simp only [hRC, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hCand
              rcases hCand with ⟨rfl, rfl⟩
              refine ⟨hMatcherChk _ rfl hOpsM, ?_⟩
              rw [opsOk_append, opsOk_append] at hOpsB
              obtain ⟨pushed, hPushM, hFixChk⟩ := checkInstructions_compileFixedClosureFields_ok
                hClo hCloObj (Nat.le_of_lt hFixLt) hOpsB.1.1 stack?
              have hFieldsChk := checkInstructions_append checkCtx stack? _ _ _ _
                hFixChk (hArgChk (stack?.map (· ++ pushed)))
              rw [option_map_append_assoc, List.nil_append] at hFieldsChk
              have hEqSz : fixed + argKs.size = paramKs.size := by omega
              have hAllM : stackMatches (pushed ++ argKs.toList) paramKs.toList = true := by
                rw [← array_extract_full paramKs, ← hEqSz,
                  array_extract_split paramKs (Nat.le_add_right fixed argKs.size) hNewLe]
                exact stackMatches_append hPushM hArgM
              obtain ⟨sig, hSigCall, hSigPK, hSigRes, _⟩ := hEnv.declCall target hTMem
              rw [hPK] at hSigPK; cases hSigPK
              have hSigR := hSigRes targetRes hTR
              have hCallChk := checkInstruction_call checkCtx stack?
                (.declaration target.name) sig (pushed ++ argKs.toList) hSigCall hAllM
              have hSetChk := checkInstruction_localSet checkCtx stack? declId targetRes resultKind
                hDeclLoc hRC
              have hTailChk : checkInstructions checkCtx (stack?.map (· ++ (pushed ++ argKs.toList)))
                  [.call (.declaration target.name), .localSet declId] =
                    .ok { fallthrough := stack?, branches := [] } := by
                rw [checkInstructions_cons, hCallChk]
                simp only [hSigR, array_toList_singleton, Bind.bind, Except.bind, List.nil_append]
                rw [checkInstructions_singleton checkCtx _ _ _ hSetChk]
                rfl
              simpa [List.nil_append] using
                checkInstructions_append checkCtx stack? _ _ _ _ hFieldsChk hTailChk
            · simp [hRC] at hCand
    · simp [hCompat] at hCand

private theorem checkInstructions_compileClosureCandidateChainFrom_ok
    {checkCtx : CheckContext}
    (final : List Instruction)
    (candidates : List (List Instruction × List Instruction))
    (stack? : Option OperandStack)
    (hFinal : OpsOk checkCtx final →
      ∃ fl, checkInstructions checkCtx stack? final =
        .ok { fallthrough := fl, branches := [] } ∧ (fl = stack? ∨ fl = none))
    (hCands : ∀ c ∈ candidates,
      OpsOk checkCtx c.1 → OpsOk checkCtx c.2 →
      checkInstructions checkCtx stack? c.1 =
        .ok { fallthrough := stack?.map (· ++ [.uint32]), branches := [] } ∧
      checkInstructions checkCtx stack? c.2 =
        .ok { fallthrough := stack?, branches := [] })
    (hOps : OpsOk checkCtx (compileClosureCandidateChainFrom final candidates)) :
    ∃ fl, checkInstructions checkCtx stack? (compileClosureCandidateChainFrom final candidates) =
      .ok { fallthrough := fl, branches := [] } ∧ (fl = stack? ∨ fl = none) := by
  induction candidates with
  | nil => exact hFinal hOps
  | cons c rest ih =>
      simp only [compileClosureCandidateChainFrom, List.foldr_cons] at hOps ⊢
      rw [opsOk_append] at hOps
      have ⟨hMChk, hBChk⟩ := hCands c List.mem_cons_self hOps.1 hOps.2.1.1
      obtain ⟨flRest, hRestChk, hRestEq⟩ := ih
        (fun x hx => hCands x (List.mem_cons_of_mem _ hx)) hOps.2.1.2
      obtain ⟨flIf, hIfChk, hIfEq, _⟩ := checkInstruction_ifElse_branches checkCtx stack?
        c.2 (compileClosureCandidateChainFrom final rest) stack? flRest [] []
        hBChk hRestChk (Or.inl rfl) hRestEq
      have hAll := checkInstructions_append checkCtx stack? c.1
        [.ifElse c.2 (compileClosureCandidateChainFrom final rest)] _ _ hMChk
        (checkInstructions_singleton checkCtx _ _ _ hIfChk)
      simp only [List.nil_append] at hAll
      exact ⟨flIf, hAll, hIfEq⟩

private theorem checkInstructions_compileClosureCandidateChain_ok
    {checkCtx : CheckContext}
    (candidates : List (List Instruction × List Instruction))
    (stack? : Option OperandStack)
    (hCands : ∀ c ∈ candidates,
      OpsOk checkCtx c.1 → OpsOk checkCtx c.2 →
      checkInstructions checkCtx stack? c.1 =
        .ok { fallthrough := stack?.map (· ++ [.uint32]), branches := [] } ∧
      checkInstructions checkCtx stack? c.2 =
        .ok { fallthrough := stack?, branches := [] })
    (hOps : OpsOk checkCtx (compileClosureCandidateChain candidates)) :
    ∃ fl, checkInstructions checkCtx stack? (compileClosureCandidateChain candidates) =
      .ok { fallthrough := fl, branches := [] } ∧ (fl = stack? ∨ fl = none) := by
  rw [compileClosureCandidateChain_eq] at hOps ⊢
  exact checkInstructions_compileClosureCandidateChainFrom_ok [.unreachable] candidates stack?
    (fun _ => ⟨none, by simp [checkInstructions_cons, checkInstruction, checkInstructions_nil,
      Bind.bind, Except.bind, pure, Except.pure], Or.inr rfl⟩)
    hCands hOps

private theorem checkInstructions_compileClosureFallback_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    {declId closureId : FVarId} {cloK resultKind : AbiKind}
    {argI : List Instruction} {argKs : Array AbiKind}
    (hClo : checkCtx.localKind? closureId = some cloK)
    (hCloObj : cloK.isObjectLike = true)
    (hDeclLoc : checkCtx.localKind? declId = some resultKind)
    (hArgLen : argI.length = argKs.size)
    (hArgZip : ∀ instr k, (instr, k) ∈ argI.zip argKs.toList →
      ∀ s, checkInstruction checkCtx s instr =
        .ok { fallthrough := s.map (· ++ [k]), branches := [] })
    (hApply : ApplyOk checkCtx
      (compileClosureFallback compileCtx declId closureId resultKind argI argKs))
    (stack? : Option OperandStack) :
    ∃ fl, checkInstructions checkCtx stack?
        (compileClosureFallback compileCtx declId closureId resultKind argI argKs) =
      .ok { fallthrough := fl, branches := [] } ∧ (fl = stack? ∨ fl = none) := by
  unfold compileClosureFallback at hApply ⊢
  split at hApply
  · next hNeeds =>
      simp only [hNeeds, ↓reduceIte]
      have hNeedsParts := hNeeds
      unfold needsApply at hNeedsParts
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNeedsParts
      have hArgPos : 1 ≤ argKs.size := by
        have hNe : argKs.size ≠ 0 := fun h0 => by
          have hEmp : argKs.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr h0
          rw [hEmp] at hNeedsParts
          cases hNeedsParts.1.1.1.1
        omega
      have hAllField : ∀ k ∈ argKs.toList, k.isObjectField = true := fun k hk =>
        Array.all_eq_true'.mp hNeedsParts.1.1.1.2 k (Array.mem_toList_iff.mp hk)
      have hResObj : resultKind.isObjectLike = true := hNeedsParts.1.1.2
      have hCallSig : checkCtx.callSignature? (.declaration (applyName argKs.size)) =
          some (applySignature argKs.size) := by
        apply hApply argKs.size hArgPos
        rw [applyCountCode_append, applyCountCode_cons]
        have hAt : Instruction.applyCount (.call (.declaration (applyName argKs.size))) = argKs.size := by
          simp [Instruction.applyCount]
        exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq hAt.symm) (Nat.le_max_left _ _))
          (Nat.le_max_right _ _)
      have hMapChk : ∀ (pairs : List (Instruction × AbiKind)) (s : Option OperandStack),
          (∀ p ∈ pairs, p.2.isObjectField = true) →
          (∀ p ∈ pairs, ∀ s', checkInstruction checkCtx s' p.1 =
            .ok { fallthrough := s'.map (· ++ [p.2]), branches := [] }) →
          ∃ pushed, pushed.length = pairs.length ∧
            stackMatches pushed (List.replicate pairs.length .tobject) = true ∧
            checkInstructions checkCtx s (pairs.map fun (instruction, kind) =>
              if kind == .erased then .i32Const .tobject 0 else instruction) =
              .ok { fallthrough := s.map (· ++ pushed), branches := [] } := by
        intro pairs
        induction pairs with
        | nil =>
            intro s _ _
            exact ⟨[], rfl, rfl, by simp [checkInstructions_nil]⟩
        | cons p rest ih =>
            intro s hF hC
            have hPF := hF p List.mem_cons_self
            have hPC := hC p List.mem_cons_self
            have ⟨k1, hK1Compat, hOne⟩ : ∃ k1, k1.leanCompatible .tobject = true ∧
                checkInstruction checkCtx s (if p.2 == .erased then .i32Const .tobject 0 else p.1) =
                  .ok { fallthrough := s.map (· ++ [k1]), branches := [] } := by
              by_cases hE : (p.2 == .erased) = true
              · simp only [hE, ↓reduceIte]
                exact ⟨.tobject, leanCompatible_refl .tobject,
                  checkInstruction_i32Const checkCtx s .tobject 0 rfl⟩
              · simp only [hE, Bool.false_eq_true, ↓reduceIte]
                have hObj : p.2.isObjectLike = true := by
                  cases hk : p.2 <;> simp_all [AbiKind.isObjectField, AbiKind.isObjectLike]
                exact ⟨p.2, leanCompatible_isObjectLike_tobject hObj, hPC s⟩
            obtain ⟨restPush, hRLen, hRMatch, hRChk⟩ :=
              ih (s.map (· ++ [k1]))
                (fun q hq => hF q (List.mem_cons_of_mem _ hq))
                (fun q hq => hC q (List.mem_cons_of_mem _ hq))
            refine ⟨k1 :: restPush, by simp [hRLen], ?_, ?_⟩
            · simp only [List.length_cons, List.replicate_succ]
              exact stackMatches_append (a1 := [k1]) (e1 := [.tobject])
                (stackMatches_singleton hK1Compat) hRMatch
            · simp only [List.map_cons, checkInstructions_cons, hOne, Bind.bind, Except.bind,
                pure, Except.pure, List.nil_append, hRChk, option_map_append_assoc,
                List.cons_append]
      have hZipLen : (argI.zip argKs.toList).length = argKs.size := by
        rw [List.length_zip, hArgLen, Array.length_toList, Nat.min_self]
      have hZipFields : ∀ p ∈ argI.zip argKs.toList, p.2.isObjectField = true := by
        intro p hp
        exact hAllField p.2 (List.of_mem_zip hp).2
      have hCloChk := checkInstruction_localGet checkCtx stack? closureId cloK hClo
      obtain ⟨pushed, hPushLen, hPushMatch, hArgsChk⟩ :=
        hMapChk (argI.zip argKs.toList) (stack?.map (· ++ [cloK])) hZipFields
          (fun p hp => hArgZip p.1 p.2 hp)
      have hPreChk : checkInstructions checkCtx stack?
          ([.localGet closureId] ++
            (argI.zip argKs.toList).map (fun (instruction, kind) =>
              if kind == .erased then .i32Const .tobject 0 else instruction)) =
          .ok { fallthrough := stack?.map (· ++ (cloK :: pushed)), branches := [] } := by
        have h1 := checkInstructions_append checkCtx stack? [.localGet closureId] _ _ _
          (checkInstructions_singleton checkCtx stack? _ _ hCloChk) hArgsChk
        rw [option_map_append_assoc, List.nil_append] at h1
        simpa [List.cons_append] using h1
      have hSigParams : (applySignature argKs.size).params.toList =
          .tobject :: List.replicate argKs.size .tobject := by
        unfold applySignature
        simp [Array.toList_append]
      have hAllMatch : stackMatches (cloK :: pushed) (applySignature argKs.size).params.toList = true := by
        rw [hSigParams]
        exact stackMatches_append (a1 := [cloK]) (e1 := [.tobject])
          (stackMatches_singleton (leanCompatible_isObjectLike_tobject hCloObj))
          (hZipLen ▸ hPushMatch)
      have hCallChk := checkInstruction_call checkCtx stack?
        (.declaration (applyName argKs.size)) (applySignature argKs.size) (cloK :: pushed)
        hCallSig hAllMatch
      have hTobjCompat : AbiKind.tobject.leanCompatible resultKind = true := by
        cases resultKind <;> simp_all [AbiKind.leanCompatible, AbiKind.isObjectLike, AbiKind.refines]
      have hSetChk := checkInstruction_localSet checkCtx stack? declId .tobject resultKind
        hDeclLoc hTobjCompat
      have hTailChk : checkInstructions checkCtx (stack?.map (· ++ (cloK :: pushed)))
          [.call (.declaration (applyName argKs.size)), .localSet declId] =
          .ok { fallthrough := stack?, branches := [] } := by
        rw [checkInstructions_cons, hCallChk]
        simp only [applySignature, array_toList_singleton, Bind.bind, Except.bind, List.nil_append]
        rw [checkInstructions_singleton checkCtx _ _ _ hSetChk]
        rfl
      refine ⟨stack?, ?_, Or.inl rfl⟩
      simpa [List.nil_append] using
        checkInstructions_append checkCtx stack? _ _ _ _ hPreChk hTailChk
  · next hNeeds =>
      simp only [hNeeds, Bool.false_eq_true, ↓reduceIte]
      exact ⟨none, by simp [checkInstructions_cons, checkInstruction, checkInstructions_nil,
        Bind.bind, Except.bind, pure, Except.pure], Or.inr rfl⟩

private theorem checkInstructions_compileClosureDispatch_ok
    {program : ImpureProgram} {compileCtx : Context} {checkCtx : CheckContext}
    {declId closureId : FVarId} {cloK resultKind : AbiKind}
    {argI : List Instruction} {argKs : Array AbiKind}
    (hEnv : CheckEnvOk program compileCtx checkCtx)
    (hProgEq : compileCtx.program = program)
    (hClo : checkCtx.localKind? closureId = some cloK)
    (hCloObj : cloK.isObjectLike = true)
    (hDeclLoc : checkCtx.localKind? declId = some resultKind)
    (hArgChk : ∀ s, checkInstructions checkCtx s argI =
      .ok { fallthrough := s.map (· ++ argKs.toList), branches := [] })
    (hArgLen : argI.length = argKs.size)
    (hArgZip : ∀ instr k, (instr, k) ∈ argI.zip argKs.toList →
      ∀ s, checkInstruction checkCtx s instr =
        .ok { fallthrough := s.map (· ++ [k]), branches := [] })
    (hOps : OpsOk checkCtx (compileClosureDispatch compileCtx declId closureId resultKind argI argKs))
    (hApply : ApplyOk checkCtx (compileClosureDispatch compileCtx declId closureId resultKind argI argKs))
    (stack? : Option OperandStack) :
    ∃ fl, checkInstructions checkCtx stack?
        (compileClosureDispatch compileCtx declId closureId resultKind argI argKs) =
      .ok { fallthrough := fl, branches := [] } ∧
      (fl = stack?.map (· ++ [resultKind]) ∨ fl = none) := by
  unfold compileClosureDispatch at hOps hApply ⊢
  dsimp only at hOps hApply ⊢
  rw [opsOk_append] at hOps
  have hApplyChain : ApplyOk checkCtx
      (compileClosureCandidateChainFrom
        (compileClosureFallback compileCtx declId closureId resultKind argI argKs)
        (compileCtx.closureTargets.toList.flatMap fun target =>
          compileClosureCandidatesForTarget compileCtx.program declId closureId resultKind
            argI argKs target)) :=
    applyOk_append_left hApply
  have hApplyFb : ApplyOk checkCtx
      (compileClosureFallback compileCtx declId closureId resultKind argI argKs) :=
    applyOk_of_le hApplyChain (applyCountCode_chainFrom_ge _ _)
  have hAllCands : ∀ c ∈ (compileCtx.closureTargets.toList.flatMap fun target =>
      compileClosureCandidatesForTarget compileCtx.program declId closureId resultKind
        argI argKs target),
      OpsOk checkCtx c.1 → OpsOk checkCtx c.2 →
      checkInstructions checkCtx stack? c.1 =
        .ok { fallthrough := stack?.map (· ++ [.uint32]), branches := [] } ∧
      checkInstructions checkCtx stack? c.2 =
        .ok { fallthrough := stack?, branches := [] } := by
    intro c hc hOM hOB
    obtain ⟨target, hTMemL, hCinT⟩ := List.mem_flatMap.mp hc
    have hTMem : target ∈ program.decls := by
      have hC := hEnv.candidatesInProgram
      unfold Context.closureTargets at hTMemL
      cases hCC : compileCtx.closureCandidates? with
      | none =>
          simp only [hCC] at hTMemL
          rw [← hProgEq]; exact Array.mem_toList_iff.mp hTMemL
      | some cands =>
          simp only [hCC] at hTMemL hC
          exact hC target (Array.mem_toList_iff.mp hTMemL)
    unfold compileClosureCandidatesForTarget at hCinT
    cases hPK : declarationParameterKinds? compileCtx.program target with
    | none => simp [hPK] at hCinT
    | some paramKs =>
        simp only [hPK] at hCinT
        by_cases hBad : (argKs.isEmpty || argKs.size > paramKs.size) = true
        · simp [hBad] at hCinT
        · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hCinT
          obtain ⟨fixed, _, hCand⟩ := List.mem_filterMap.mp hCinT
          exact checkInstructions_compileClosureCandidateAt_ok hEnv hTMem (hProgEq ▸ hPK)
            hClo hCloObj hDeclLoc hArgChk hCand hOM hOB stack?
  obtain ⟨flChain, hChainChk, hChainEq⟩ :=
    checkInstructions_compileClosureCandidateChainFrom_ok _ _ stack?
      (fun _ => checkInstructions_compileClosureFallback_ok hClo hCloObj hDeclLoc
        hArgLen hArgZip hApplyFb stack?)
      hAllCands hOps.1
  have hGetChk := checkInstructions_singleton checkCtx flChain (.localGet declId) _
    (checkInstruction_localGet checkCtx flChain declId resultKind hDeclLoc)
  have hAll := checkInstructions_append checkCtx stack? _ [.localGet declId] _ _ hChainChk hGetChk
  simp only [List.nil_append] at hAll
  refine ⟨flChain.map (· ++ [resultKind]), hAll, ?_⟩
  rcases hChainEq with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem checkInstructions_compileLetValue_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    {scopedLocals : LocalKinds} {decl : LCNF.LetDecl .impure}
    {effKind : AbiKind} {valI : List Instruction}
    (hSup : supportedLetDeclKind? compileCtx.program scopedLocals decl = some effKind)
    (hAgree : LocalKindsAgree compileCtx.localKinds scopedLocals)
    (hEnv : CheckEnvOk compileCtx.program compileCtx checkCtx)
    (hDeclLoc : checkCtx.localKind? decl.fvarId = some effKind)
    (hComp : compileLetValue compileCtx decl = .ok valI)
    (hOps : OpsOk checkCtx valI)
    (hApply : ApplyOk checkCtx valI)
    (stack? : Option OperandStack) :
    ∃ pushKind fl,
      pushKind.leanCompatible effKind = true ∧
      checkInstructions checkCtx stack? valI =
        .ok { fallthrough := fl, branches := [] } ∧
      (fl = stack?.map (· ++ [pushKind]) ∨ fl = none) := by
  obtain ⟨⟨rawKind, hRaw⟩, hEff⟩ := letValueKind_and_effective_of_supported hSup
  unfold compileLetValue at hComp
  simp only [hRaw, Bind.bind, Except.bind] at hComp
  generalize hVal : decl.value = letVal
  cases letVal with
  | lit literal =>
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some dk =>
          simp only [hDT] at hSup
          split at hSup
          · next hAccInv =>
              have hDkEq : dk = effKind := Option.some.inj hSup
              subst dk
              have hRawEq : rawKind = effKind := by
                simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
                  pure, Except.pure, Except.ok.injEq] at hEff
                exact hEff
              subst rawKind
              have hAcc := AbiKind.acceptsLiteral_of_acceptsLiteralInvariant hAccInv
              simp only [hVal, hAcc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hComp
              subst hComp
              cases literal with
              | uint8 v =>
                  have hK : effKind = .uint8 := by
                    simpa [AbiKind.acceptsLiteral, literalKind] using hAcc
                  subst hK
                  exact ⟨.uint8, _, leanCompatible_refl _,
                    checkInstructions_singleton checkCtx stack? _ _
                      (checkInstruction_i32Const checkCtx stack? .uint8 _ rfl), Or.inl rfl⟩
              | uint16 v =>
                  have hK : effKind = .uint16 := by
                    simpa [AbiKind.acceptsLiteral, literalKind] using hAcc
                  subst hK
                  exact ⟨.uint16, _, leanCompatible_refl _,
                    checkInstructions_singleton checkCtx stack? _ _
                      (checkInstruction_i32Const checkCtx stack? .uint16 _ rfl), Or.inl rfl⟩
              | uint32 v =>
                  have hK : effKind = .uint32 := by
                    simpa [AbiKind.acceptsLiteral, literalKind] using hAcc
                  subst hK
                  exact ⟨.uint32, _, leanCompatible_refl _,
                    checkInstructions_singleton checkCtx stack? _ _
                      (checkInstruction_i32Const checkCtx stack? .uint32 _ rfl), Or.inl rfl⟩
              | uint64 v =>
                  have hK : effKind = .uint64 := by
                    simpa [AbiKind.acceptsLiteral, literalKind] using hAcc
                  subst hK
                  exact ⟨.uint64, _, leanCompatible_refl _,
                    checkInstructions_singleton checkCtx stack? _ _
                      (checkInstruction_i64Const checkCtx stack? .uint64 _ rfl), Or.inl rfl⟩
              | usize v =>
                  have hK : effKind = .usize := by
                    simpa [AbiKind.acceptsLiteral, literalKind] using hAcc
                  subst hK
                  exact ⟨.usize, _, leanCompatible_refl _,
                    checkInstructions_singleton checkCtx stack? _ _
                      (checkInstruction_i32Const checkCtx stack? .usize _ rfl), Or.inl rfl⟩
              | nat v =>
                  simp only [compileLiteral] at hOps ⊢
                  have hC := checkInstruction_call checkCtx stack?
                    (.runtime (.literal (.nat v) effKind))
                    (RuntimeOp.literal (.nat v) effKind).signature [] hOps.1 (stackMatches_refl [])
                  rw [option_map_append_nil] at hC
                  exact ⟨effKind, _, leanCompatible_refl _,
                    checkInstructions_singleton checkCtx stack? _ _ (by simpa [RuntimeOp.signature] using hC),
                    Or.inl rfl⟩
              | str v =>
                  simp only [compileLiteral] at hOps ⊢
                  have hC := checkInstruction_call checkCtx stack?
                    (.runtime (.literal (.str v) effKind))
                    (RuntimeOp.literal (.str v) effKind).signature [] hOps.1 (stackMatches_refl [])
                  rw [option_map_append_nil] at hC
                  exact ⟨effKind, _, leanCompatible_refl _,
                    checkInstructions_singleton checkCtx stack? _ _ (by simpa [RuntimeOp.signature] using hC),
                    Or.inl rfl⟩
          · cases hSup
  | erased =>
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some dk =>
          simp only [hDT] at hSup
          split at hSup
          · next hEq =>
              have hDkEq : dk = effKind := Option.some.inj hSup
              subst dk
              have hE : effKind = .erased := eq_of_beq hEq; subst hE
              simp only [hVal, pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
              exact ⟨.erased, _, leanCompatible_refl _,
                checkInstructions_singleton checkCtx stack? _ _
                  (checkInstruction_i32Const checkCtx stack? .erased 0 rfl), Or.inl rfl⟩
          · cases hSup
  | proj _ _ _ h | const _ _ _ h => nomatch h
  | fvar fvarId args =>
      simp only [supportedLetDeclKind?, hVal, supportedClosureCall, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some dk =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some cloK =>
              simp only [hFL] at hSup
              cases hAK : args.mapM (supportedArgKind? scopedLocals) with
              | none => simp [hAK] at hSup
              | some _ =>
                  simp only [hAK] at hSup
                  have hCloGlob := hAgree fvarId cloK hFL
                  have hCloChk := hEnv.localAgree fvarId cloK hCloGlob
                  have hGetL : getLocal compileCtx fvarId = .ok (.localGet fvarId, cloK) := by
                    simp [getLocal, hCloGlob]
                  simp only [hVal, hGetL] at hComp
                  cases hCA : compileArgs compileCtx args with
                  | error _ => simp [hCA] at hComp
                  | ok pair =>
                      rcases pair with ⟨argI, argKs⟩
                      simp only [hCA] at hComp
                      by_cases hEmp : args.isEmpty = true
                      · simp only [hEmp, ↓reduceIte] at hSup hComp
                        split at hSup
                        · next hRef =>
                            cases hSup
                            simp only [pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
                            exact ⟨cloK, _, AbiKind.leanCompatible_of_refines hRef,
                              checkInstructions_singleton checkCtx stack? _ _
                                (checkInstruction_localGet checkCtx stack? fvarId cloK hCloChk),
                              Or.inl rfl⟩
                        · cases hSup
                      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hSup hComp
                        split at hSup
                        · next hCC =>
                            have hDkEq : dk = effKind := Option.some.inj hSup
                            subst dk
                            have hCloObj : cloK.isObjectLike = true :=
                              (Bool.and_eq_true _ _ |>.mp hCC).1
                            have hRawEq : rawKind = effKind := by
                              simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
                                pure, Except.pure, Except.ok.injEq] at hEff
                              exact hEff
                            subst rawKind
                            simp only [pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
                            have ⟨hArgLen, hArgZip⟩ := compileArgs_zip_spec hEnv.localAgree hCA
                            obtain ⟨fl, hChk, hFl⟩ := checkInstructions_compileClosureDispatch_ok
                              hEnv rfl hCloChk hCloObj hDeclLoc
                              (fun s => checkInstructions_compileArgs_ok hEnv.localAgree hCA s)
                              hArgLen hArgZip hOps hApply stack?
                            exact ⟨effKind, fl, leanCompatible_refl _, hChk, hFl⟩
                        · cases hSup
  | ctor info args =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [hVal] at hComp
      by_cases hFits : constructorTagFitsI32 info = true
      · simp only [hFits, ↓reduceIte] at hComp
        cases hCA : compileArgs compileCtx args with
        | error _ => simp [hCA] at hComp
        | ok pair =>
            rcases pair with ⟨argI, argKs⟩
            simp only [hCA, pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
            rw [opsOk_append] at hOps
            have h1 := checkInstructions_compileArgs_ok hEnv.localAgree hCA stack?
            have h2 := checkInstruction_call checkCtx stack?
              (.runtime (.allocCtor info argKs effKind))
              (RuntimeOp.allocCtor info argKs effKind).signature
              argKs.toList hOps.2.1 (stackMatches_refl _)
            have hAll := checkInstructions_append checkCtx stack? argI _ _ _ h1
              (checkInstructions_singleton checkCtx _ _ _ h2)
            exact ⟨effKind, _, leanCompatible_refl _,
              by simpa [RuntimeOp.signature] using hAll, Or.inl rfl⟩
      · simp [hFits, throw, throwThe, MonadExceptOf.throw] at hComp
  | oproj index fvarId =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some _ =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some objK =>
              simp only [hFL] at hSup
              split at hSup
              · next hCond =>
                  have hObjLike : objK.isObjectLike = true := by
                    have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hCond).1).2
                    cases objK <;> simp_all [AbiKind.isObjectLike]
                  have hObjG := hAgree fvarId objK hFL
                  have hObjC := hEnv.localAgree fvarId objK hObjG
                  simp only [hVal, getLocal, hObjG, pure, Except.pure, Except.ok.injEq] at hComp
                  subst hComp
                  have h1 := checkInstruction_localGet checkCtx stack? fvarId objK hObjC
                  have h2 := checkInstruction_call checkCtx stack?
                    (.runtime (.objectProj index effKind))
                    (RuntimeOp.objectProj index effKind).signature
                    [objK] hOps.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hObjLike))
                  rw [checkInstructions_cons, h1]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_singleton checkCtx _ _ _ h2]
                  exact ⟨effKind, _, leanCompatible_refl _,
                    by simp [pure, Except.pure, RuntimeOp.signature], Or.inl rfl⟩
              · cases hSup
  | uproj index fvarId =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some dk =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some objK =>
              simp only [hFL] at hSup
              split at hSup
              · next hCond =>
                  have hDkEq : dk = effKind := Option.some.inj hSup
                  subst dk
                  have hObjLike : objK.isObjectLike = true := by
                    have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hCond).1).2
                    cases objK <;> simp_all [AbiKind.isObjectLike]
                  have hUsize : effKind = .usize := eq_of_beq (Bool.and_eq_true _ _ |>.mp hCond).2
                  subst hUsize
                  have hObjG := hAgree fvarId objK hFL
                  have hObjC := hEnv.localAgree fvarId objK hObjG
                  simp only [hVal, getLocal, hObjG, beq_self_eq_true, ↓reduceIte,
                    pure, Except.pure, Except.ok.injEq] at hComp
                  subst hComp
                  have h1 := checkInstruction_localGet checkCtx stack? fvarId objK hObjC
                  have h2 := checkInstruction_call checkCtx stack?
                    (.runtime (.usizeProj index)) (RuntimeOp.usizeProj index).signature
                    [objK] hOps.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hObjLike))
                  rw [checkInstructions_cons, h1]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_singleton checkCtx _ _ _ h2]
                  exact ⟨.usize, _, leanCompatible_refl _,
                    by simp [pure, Except.pure, RuntimeOp.signature], Or.inl rfl⟩
              · cases hSup
  | sproj width offset fvarId =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some _ =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some objK =>
              simp only [hFL] at hSup
              split at hSup
              · next hCond =>
                  have hObjLike : objK.isObjectLike = true := by
                    have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hCond).1).2
                    cases objK <;> simp_all [AbiKind.isObjectLike]
                  have hObjG := hAgree fvarId objK hFL
                  have hObjC := hEnv.localAgree fvarId objK hObjG
                  simp only [hVal, getLocal, hObjG, pure, Except.pure, Except.ok.injEq] at hComp
                  subst hComp
                  have h1 := checkInstruction_localGet checkCtx stack? fvarId objK hObjC
                  have h2 := checkInstruction_call checkCtx stack?
                    (.runtime (.scalarProj width offset effKind))
                    (RuntimeOp.scalarProj width offset effKind).signature
                    [objK] hOps.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hObjLike))
                  rw [checkInstructions_cons, h1]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_singleton checkCtx _ _ _ h2]
                  exact ⟨effKind, _, leanCompatible_refl _,
                    by simp [pure, Except.pure, RuntimeOp.signature], Or.inl rfl⟩
              · cases hSup
  | fap name args =>
      simp only [hVal] at hComp
      cases hFind : compileCtx.program.findDecl? name with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hComp
      | some target =>
          simp only [hFind] at hComp
          have hFindL : compileCtx.program.decls.toList.find? (·.name == name) = some target := by
            unfold Program.findDecl? at hFind; rw [← Array.find?_toList] at hFind; exact hFind
          have hTMem : target ∈ compileCtx.program.decls :=
            Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFindL)
          have hTName : target.name = name :=
            eq_of_beq (List.find?_some (p := fun d : LCNF.Decl .impure => d.name == name) hFindL)
          obtain ⟨sig, hSigCall, hSigPK, hSigRes, _⟩ := hEnv.declCall target hTMem
          rw [hTName] at hSigCall
          have hTR : effectiveDeclarationResultKind? target = some effKind := by
            simp only [effectiveLetValueKind, hRaw, hVal, hFind, Bind.bind, Except.bind] at hEff
            cases hE : effectiveDeclarationResultKind? target with
            | none => simp [hE, throw, throwThe, MonadExceptOf.throw] at hEff
            | some tr =>
                simp only [hE] at hEff
                by_cases hC : tr.leanCompatible rawKind = true
                · simp only [hC, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hEff
                  rw [hEff]
                · simp [hC, throw, throwThe, MonadExceptOf.throw] at hEff
          have hSigR := hSigRes effKind hTR
          by_cases hCached : (args.isEmpty && target.params.isEmpty) = true
          · simp only [hCached, ↓reduceIte, hTR] at hComp
            cases hCI : compileCtx.cachedDeclarations.findIdx? (· == name) with
            | none => simp [hCI, throw, throwThe, MonadExceptOf.throw] at hComp
            | some cacheIdx =>
                simp only [hCI, pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
                have hCElem : compileCtx.cachedDeclarations[cacheIdx]? = some name := by
                  obtain ⟨hLt, hPred⟩ := array_findIdx?_spec compileCtx.cachedDeclarations (· == name) hCI
                  rw [Array.getElem?_eq_getElem hLt]
                  exact congrArg some (eq_of_beq hPred)
                have ⟨hGFlag, hGVal⟩ := hEnv.cacheGlobal cacheIdx name target effKind
                  hCElem hFind hTR
                have hSigP : sig.params = #[] := by
                  have hPEmp : target.params = #[] := Array.isEmpty_iff.mp
                    (Bool.and_eq_true _ _ |>.mp hCached).2
                  unfold declarationParameterKinds? at hSigPK
                  rw [hPEmp] at hSigPK
                  simp only [Array.mapM_empty, pure, Option.some.injEq] at hSigPK
                  exact hSigPK.symm
                have hCSig : checkCtx.callSignature? (.runtime (.cacheSet name effKind)) =
                    some (RuntimeOp.cacheSet name effKind).signature := hOps.2.1.2.2.1
                have hElseChk : checkInstructions checkCtx stack?
                    [.call (.declaration name),
                     .call (.runtime (.cacheSet name effKind)),
                     .globalSet (2 * cacheIdx + 1) effKind,
                     .i32Const .uint32 1,
                     .globalSet (2 * cacheIdx) .uint32] =
                    .ok { fallthrough := stack?, branches := [] } := by
                  have h1 := checkInstruction_call checkCtx stack? (.declaration name) sig []
                    hSigCall (by simp [hSigP, stackMatches])
                  rw [option_map_append_nil, hSigR] at h1
                  have h2 := checkInstruction_call checkCtx stack?
                    (.runtime (.cacheSet name effKind))
                    (RuntimeOp.cacheSet name effKind).signature [effKind]
                    hCSig (stackMatches_singleton (leanCompatible_refl effKind))
                  have h3 := checkInstruction_globalSet checkCtx stack? (2 * cacheIdx + 1) effKind hGVal
                  have h4 := checkInstruction_i32Const checkCtx stack? .uint32 1 rfl
                  have h5 := checkInstruction_globalSet checkCtx stack? (2 * cacheIdx) .uint32 hGFlag
                  rw [checkInstructions_cons, h1]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_cons, h2]
                  simp only [RuntimeOp.signature, array_toList_singleton, Bind.bind, Except.bind,
                    List.nil_append]
                  rw [checkInstructions_cons, h3]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_cons, h4]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_singleton checkCtx _ _ _ h5]
                  rfl
                have hG1 := checkInstruction_globalGet checkCtx stack? (2 * cacheIdx) .uint32 hGFlag
                obtain ⟨flIf, hIfChk, hIfEq, _⟩ := checkInstruction_ifElse_branches checkCtx stack?
                  [] _ stack? stack? [] [] (checkInstructions_nil checkCtx stack?) hElseChk
                  (Or.inl rfl) (Or.inl rfl)
                have hFlEq : flIf = stack? := by
                  rcases hIfEq with rfl | hN
                  · rfl
                  · cases stack? with
                    | none => exact hN
                    | some stk =>
                        have hPop := mapM_popKinds_append checkCtx.function.name (some stk)
                          [.uint32] [.uint32] (stackMatches_singleton (leanCompatible_refl .uint32))
                        simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure,
                          hPop, checkInstructions_nil, hElseChk, mergeFallthrough,
                          stackEquivalent_refl, ↓reduceIte, Except.ok.injEq] at hIfChk
                        cases hIfChk; cases hN
                subst flIf
                have hG2 := checkInstruction_globalGet checkCtx stack? (2 * cacheIdx + 1) effKind hGVal
                rw [checkInstructions_cons, hG1]
                simp only [Bind.bind, Except.bind, List.nil_append]
                rw [checkInstructions_cons, hIfChk]
                simp only [Bind.bind, Except.bind, List.nil_append]
                rw [checkInstructions_singleton checkCtx _ _ _ hG2]
                exact ⟨effKind, _, leanCompatible_refl _, rfl, Or.inl rfl⟩
          · simp only [hCached, Bool.false_eq_true, ↓reduceIte] at hComp
            cases hDA : compileDeclarationArguments compileCtx target args with
            | error _ => simp [hDA] at hComp
            | ok pair =>
                rcases pair with ⟨argI, argKs⟩
                simp only [hDA, pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
                have ⟨hM, h1⟩ := checkInstructions_compileDeclarationArguments_ok
                  hEnv.localAgree hDA hSigPK stack?
                have h2 := checkInstruction_call checkCtx stack? (.declaration name) sig
                  argKs.toList hSigCall hM
                have hAll := checkInstructions_append checkCtx stack? argI _ _ _ h1
                  (checkInstructions_singleton checkCtx _ _ _ h2)
                exact ⟨effKind, _, leanCompatible_refl _,
                  by simpa [hSigR] using hAll, Or.inl rfl⟩
  | pap name args =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [hVal] at hComp
      cases hFind : compileCtx.program.findDecl? name with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hComp
      | some target =>
          simp only [hFind] at hComp
          by_cases hGe : args.size ≥ target.params.size
          · simp [hGe, throw, throwThe, MonadExceptOf.throw] at hComp
          · simp only [hGe, ↓reduceIte] at hComp
            cases hPA : compilePartialArguments compileCtx target args with
            | error _ => simp [hPA] at hComp
            | ok pair =>
                rcases pair with ⟨argI, argKs⟩
                simp only [hPA, pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
                rw [opsOk_append] at hOps
                have h1 := checkInstructions_compilePartialArguments_ok hEnv.localAgree hPA stack?
                have h2 := checkInstruction_call checkCtx stack?
                  (.runtime (.partialApply name target.params.size args.size argKs effKind))
                  (RuntimeOp.partialApply name target.params.size args.size argKs effKind).signature
                  argKs.toList hOps.2.1 (stackMatches_refl _)
                have hAll := checkInstructions_append checkCtx stack? argI _ _ _ h1
                  (checkInstructions_singleton checkCtx _ _ _ h2)
                exact ⟨effKind, _, leanCompatible_refl _,
                  by simpa [RuntimeOp.signature] using hAll, Or.inl rfl⟩
  | reset count fvarId =>
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some _ =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some objK =>
              simp only [hFL] at hSup
              split at hSup
              · next hObjLike =>
                  cases hSup
                  have hObjG := hAgree fvarId objK hFL
                  have hObjC := hEnv.localAgree fvarId objK hObjG
                  simp only [hVal, getLocal, hObjG, pure, Except.pure, Except.ok.injEq] at hComp
                  subst hComp
                  have h1 := checkInstruction_localGet checkCtx stack? fvarId objK hObjC
                  have h2 := checkInstruction_call checkCtx stack?
                    (.runtime (.reset count)) (RuntimeOp.reset count).signature
                    [objK] hOps.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hObjLike))
                  rw [checkInstructions_cons, h1]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_singleton checkCtx _ _ _ h2]
                  exact ⟨.reuseToken, _, leanCompatible_refl _,
                    by simp [pure, Except.pure, RuntimeOp.signature], Or.inl rfl⟩
              · cases hSup
  | reuse fvarId info updateHeader args =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some _ =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some tokK =>
              simp only [hFL] at hSup
              cases hAK : args.mapM (supportedArgKind? scopedLocals) with
              | none => simp [hAK] at hSup
              | some _ =>
                  simp only [hAK] at hSup
                  split at hSup
                  · next hCond =>
                      have hTokEq : tokK = .reuseToken :=
                        eq_of_beq (Bool.and_eq_true _ _ |>.mp
                          (Bool.and_eq_true _ _ |>.mp
                            (Bool.and_eq_true _ _ |>.mp
                              (Bool.and_eq_true _ _ |>.mp hCond).1).1).1).1
                      subst hTokEq
                      have hTokG := hAgree fvarId .reuseToken hFL
                      have hTokC := hEnv.localAgree fvarId .reuseToken hTokG
                      simp only [hVal, getLocal, hTokG] at hComp
                      cases hCA : compileArgs compileCtx args with
                      | error _ => simp [hCA] at hComp
                      | ok pair =>
                          rcases pair with ⟨argI, argKs⟩
                          simp only [hCA, pure, Except.pure, Except.ok.injEq] at hComp
                          subst hComp
                          rw [List.cons_append] at hOps
                          have hOpsCall := (opsOk_append.mp hOps.2).2.1
                          have h1 := checkInstruction_localGet checkCtx stack? fvarId .reuseToken hTokC
                          have h2 := checkInstructions_compileArgs_ok hEnv.localAgree hCA
                            (stack?.map (· ++ [.reuseToken]))
                          rw [option_map_append_assoc] at h2
                          have h12 : checkInstructions checkCtx stack? (.localGet fvarId :: argI) =
                              .ok { fallthrough := stack?.map (· ++ (.reuseToken :: argKs.toList)),
                                    branches := [] } := by
                            rw [checkInstructions_cons, h1]
                            simp only [Bind.bind, Except.bind, List.nil_append]
                            simp only [List.cons_append, List.nil_append] at h2
                            rw [h2]; rfl
                          have h3 := checkInstruction_call checkCtx stack?
                            (.runtime (.reuse info updateHeader argKs effKind))
                            (RuntimeOp.reuse info updateHeader argKs effKind).signature
                            (.reuseToken :: argKs.toList) hOpsCall (by
                              simpa [RuntimeOp.signature] using
                                stackMatches_refl (.reuseToken :: argKs.toList))
                          have hAll := checkInstructions_append checkCtx stack?
                            (.localGet fvarId :: argI) _ _ _ h12
                            (checkInstructions_singleton checkCtx _ _ _ h3)
                          exact ⟨effKind, _, leanCompatible_refl _,
                            by simpa [RuntimeOp.signature] using hAll, Or.inl rfl⟩
                  · cases hSup
  | box type fvarId =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [hVal] at hComp
      cases hGL : getLocal compileCtx fvarId with
      | error _ => simp [hGL] at hComp
      | ok pair =>
          rcases pair with ⟨sIns, sKind⟩
          simp only [hGL] at hComp
          cases hAK : checkedAbiKind type with
          | error _ => simp [hAK] at hComp
          | ok annK =>
              simp only [hAK] at hComp
              by_cases hNe : (annK != sKind) = true
              · simp [hNe, throw, throwThe, MonadExceptOf.throw] at hComp
              · simp only [hNe, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
                  Except.ok.injEq] at hComp
                subst hComp
                have ⟨hSIns, hSF⟩ : sIns = .localGet fvarId ∧
                    findLocalKind? compileCtx.localKinds fvarId = some sKind := by
                  unfold getLocal at hGL
                  cases hF : findLocalKind? compileCtx.localKinds fvarId with
                  | none => simp [hF] at hGL
                  | some k0 =>
                      simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hGL
                      rcases hGL with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
                subst hSIns
                have hSC := hEnv.localAgree fvarId sKind hSF
                have h1 := checkInstruction_localGet checkCtx stack? fvarId sKind hSC
                have h2 := checkInstruction_call checkCtx stack?
                  (.runtime (.box sKind effKind)) (RuntimeOp.box sKind effKind).signature
                  [sKind] hOps.2.1 (stackMatches_singleton (leanCompatible_refl sKind))
                rw [checkInstructions_cons, h1]
                simp only [Bind.bind, Except.bind, List.nil_append]
                rw [checkInstructions_singleton checkCtx _ _ _ h2]
                exact ⟨effKind, _, leanCompatible_refl _,
                  by simp [pure, Except.pure, RuntimeOp.signature], Or.inl rfl⟩
  | unbox fvarId =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some _ =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some objK =>
              simp only [hFL] at hSup
              split at hSup
              · next hCond =>
                  have hObjLike : objK.isObjectLike = true :=
                    (Bool.and_eq_true _ _ |>.mp hCond).1
                  have hObjG := hAgree fvarId objK hFL
                  have hObjC := hEnv.localAgree fvarId objK hObjG
                  simp only [hVal, getLocal, hObjG, pure, Except.pure, Except.ok.injEq] at hComp
                  subst hComp
                  have h1 := checkInstruction_localGet checkCtx stack? fvarId objK hObjC
                  have h2 := checkInstruction_call checkCtx stack?
                    (.runtime (.unbox effKind)) (RuntimeOp.unbox effKind).signature
                    [objK] hOps.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hObjLike))
                  rw [checkInstructions_cons, h1]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_singleton checkCtx _ _ _ h2]
                  exact ⟨effKind, _, leanCompatible_refl _,
                    by simp [pure, Except.pure, RuntimeOp.signature], Or.inl rfl⟩
              · cases hSup
  | isShared fvarId =>
      have hRawEq : rawKind = effKind := by
        simp only [effectiveLetValueKind, hRaw, hVal, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hEff
        exact hEff
      subst rawKind
      simp only [supportedLetDeclKind?, hVal, Bind.bind, Option.bind] at hSup
      cases hDT : abiValueKind? decl.type with
      | none => simp [hDT] at hSup
      | some dk =>
          simp only [hDT] at hSup
          cases hFL : findLocalKind? scopedLocals fvarId with
          | none => simp [hFL] at hSup
          | some objK =>
              simp only [hFL] at hSup
              split at hSup
              · next hCond =>
                  have hDkEq : dk = effKind := Option.some.inj hSup
                  subst dk
                  have hObjLike : objK.isObjectLike = true :=
                    (Bool.and_eq_true _ _ |>.mp hCond).1
                  have hU8 : effKind = .uint8 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hCond).2
                  subst hU8
                  have hObjG := hAgree fvarId objK hFL
                  have hObjC := hEnv.localAgree fvarId objK hObjG
                  simp only [hVal, getLocal, hObjG, beq_self_eq_true, ↓reduceIte,
                    pure, Except.pure, Except.ok.injEq] at hComp
                  subst hComp
                  have h1 := checkInstruction_localGet checkCtx stack? fvarId objK hObjC
                  have h2 := checkInstruction_call checkCtx stack?
                    (.runtime .isShared) RuntimeOp.isShared.signature
                    [objK] hOps.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hObjLike))
                  rw [checkInstructions_cons, h1]
                  simp only [Bind.bind, Except.bind, List.nil_append]
                  rw [checkInstructions_singleton checkCtx _ _ _ h2]
                  exact ⟨.uint8, _, leanCompatible_refl _,
                    by simp [pure, Except.pure, RuntimeOp.signature], Or.inl rfl⟩
              · cases hSup

private theorem checkInstructions_localSets_reverse (checkCtx : CheckContext)
    (params : List (LCNF.Param .impure)) (actuals : List AbiKind)
    (hLen : params.length = actuals.length)
    (hElem : ∀ i (hi : i < params.length) (hj : i < actuals.length),
      ∃ exp, checkCtx.localKind? params[i].fvarId = some exp ∧
        actuals[i].leanCompatible exp = true)
    (stack? : Option OperandStack) :
    checkInstructions checkCtx (stack?.map (· ++ actuals))
      (params.reverse.map fun p => .localSet p.fvarId) =
      .ok { fallthrough := stack?, branches := [] } := by
  induction params generalizing actuals stack? with
  | nil =>
      cases actuals with
      | nil => simp [checkInstructions_nil]
      | cons _ _ => simp at hLen
  | cons p rest ih =>
      cases actuals with
      | nil => simp at hLen
      | cons a aRest =>
          obtain ⟨exp0, hLoc0, hC0⟩ := hElem 0 (by simp) (by simp)
          have hRest := ih aRest (by simpa using hLen) (fun i hi hj =>
            hElem (i + 1) (by simp; omega) (by simp; omega))
            (stack?.map (· ++ [a]))
          rw [option_map_append_assoc] at hRest
          have hSet0 := checkInstruction_localSet checkCtx stack? p.fvarId a exp0 hLoc0 hC0
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
          have hAll := checkInstructions_append checkCtx (stack?.map (· ++ (a :: aRest)))
            (rest.reverse.map fun p => .localSet p.fvarId) [.localSet p.fvarId] _ _
            (by simpa using hRest) (checkInstructions_singleton checkCtx _ _ _ hSet0)
          simpa using hAll

private theorem checkedJoinParamKind_eq_of_some
    {jDecl : LCNF.FunDecl .impure} {p : LCNF.Param .impure} {k : AbiKind}
    (h : joinParamAbiKind? jDecl p = some k) :
    checkedJoinParamKind jDecl p = .ok k := by
  unfold joinParamAbiKind? at h
  unfold checkedJoinParamKind checkedAbiKind abiKind
  cases hA : abiKind? p.type with
  | error _ => simp [hA] at h
  | ok opt =>
      cases opt with
      | none => simp [hA] at h
      | some k0 =>
          simp only [hA] at h
          split at h <;> cases h <;> simp_all [Bind.bind, Except.bind, pure, Except.pure]

private theorem checkInstructions_compileJump_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    {fvarId : FVarId} {args : Array (LCNF.Arg .impure)}
    {jDecl : LCNF.FunDecl .impure} {instrs : List Instruction}
    (hLoc : ∀ x k, findLocalKind? compileCtx.localKinds x = some k →
      checkCtx.localKind? x = some k)
    (hFind : findJoinPoint? compileCtx.joins fvarId = some jDecl)
    (hJoinLocals : ∀ p ∈ jDecl.params,
      ∃ k, joinParamAbiKind? jDecl p = some k ∧ checkCtx.localKind? p.fvarId = some k)
    (hComp : compileJump compileCtx fvarId args = .ok instrs)
    {stack? : Option OperandStack}
    (hStack : stack? = some [] ∨ stack? = none)
    (hLabel : ∃ tgt, checkCtx.findLabel? fvarId = some tgt ∧
      (stack? = some [] → tgt.stack? = some [])) :
    ∃ brs, checkInstructions checkCtx stack? instrs =
      .ok { fallthrough := none, branches := brs } ∧
      ∀ l ∈ brs, l.name = fvarId.name := by
  unfold compileJump at hComp
  rw [hFind] at hComp
  by_cases hNe : (args.size != jDecl.params.size) = true
  · simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hComp
  · simp only [hNe, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hComp
    have hSzEq : args.size = jDecl.params.size := by simpa [bne_iff_ne] using hNe
    let stepFn : List Instruction → (LCNF.Param .impure × LCNF.Arg .impure) →
        Except CompileError (List Instruction) := fun instructions pair => do
      let expected ← checkedJoinParamKind jDecl pair.fst
      let (argument, actual) ←
        match pair.snd, expected with
        | .erased, .object => pure ([Instruction.i32Const AbiKind.object 0], AbiKind.object)
        | arg@(.fvar fv), .object => do
            let compiled@(_, actual) ← compileArg compileCtx arg
            if actual == AbiKind.tobject && guardedObjectJoinParam jDecl pair.fst then
              pure ([Instruction.localGetObject fv], AbiKind.object)
            else
              pure compiled
        | arg, _ => compileArg compileCtx arg
      unless actual.leanCompatible expected do
        throw (CompileError.malformed
          "jump argument is not Lean-compatible with its join parameter ABI")
      return instructions ++ argument
    rw [← Array.foldlM_toList, Array.toList_zip] at hComp
    rw [list_foldlM_congr (g := stepFn) (fun instructions pair _ => by
      rcases pair with ⟨param, arg⟩
      dsimp only [stepFn]
      cases checkedJoinParamKind jDecl param with
      | error _ => rfl
      | ok exp =>
          cases arg with
          | erased =>
              cases exp with
              | object => rfl
              | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
              | usize | float32 | float =>
                  cases hCA : compileArg compileCtx .erased with
                  | error _ => simp [hCA, Bind.bind, Except.bind]
                  | ok res =>
                      rcases res with ⟨ins, act⟩
                      simp only [hCA, Bind.bind, Except.bind, pure, Except.pure,
                        throw, throwThe, MonadExceptOf.throw]
          | fvar fv =>
              cases exp with
              | object =>
                  cases hCA : compileArg compileCtx (.fvar fv) with
                  | error _ => simp [hCA, Bind.bind, Except.bind]
                  | ok res =>
                      rcases res with ⟨ins, act⟩
                      simp only [hCA, Bind.bind, Except.bind, pure, Except.pure,
                        throw, throwThe, MonadExceptOf.throw]
              | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
              | usize | float32 | float =>
                  cases hCA : compileArg compileCtx (.fvar fv) with
                  | error _ => simp [hCA, Bind.bind, Except.bind]
                  | ok res =>
                      rcases res with ⟨ins, act⟩
                      simp only [hCA, Bind.bind, Except.bind, pure, Except.pure,
                        throw, throwThe, MonadExceptOf.throw]
          | type _ h => nomatch h)] at hComp
    cases hFold : (jDecl.params.toList.zip args.toList).foldlM stepFn [] with
    | error _ => simp [hFold] at hComp
    | ok argInstrs =>
        simp only [hFold, pure, Except.pure, Except.ok.injEq] at hComp; subst hComp
        have go : ∀ (ps : List (LCNF.Param .impure)) (as : List (LCNF.Arg .impure))
            (accI : List Instruction) (accA : List AbiKind) (resI : List Instruction),
            ps.length = as.length →
            (∀ p ∈ ps, ∃ k, joinParamAbiKind? jDecl p = some k ∧
              checkCtx.localKind? p.fvarId = some k) →
            checkInstructions checkCtx stack? accI =
              .ok { fallthrough := stack?.map (· ++ accA), branches := [] } →
            (ps.zip as).foldlM stepFn accI = .ok resI →
            ∃ added, ps.length = added.length ∧
              (∀ i (hi : i < ps.length) (hj : i < added.length),
                ∃ exp, checkCtx.localKind? ps[i].fvarId = some exp ∧
                  added[i].leanCompatible exp = true) ∧
              checkInstructions checkCtx stack? resI =
                .ok { fallthrough := stack?.map (· ++ (accA ++ added)), branches := [] } := by
          intro ps
          induction ps with
          | nil =>
              intro as accI accA resI hLen _ hChk hF
              cases as with
              | cons _ _ => simp at hLen
              | nil =>
                  simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure,
                    Except.ok.injEq] at hF
                  subst hF
                  exact ⟨[], rfl, fun _ hi => by simp at hi, by simpa using hChk⟩
          | cons p pRest ih =>
              intro as accI accA resI hLen hJL hChk hF
              cases as with
              | nil => simp at hLen
              | cons a aRest =>
                  obtain ⟨exp0, hJP0, hLoc0⟩ := hJL p List.mem_cons_self
                  have hChkJP0 := checkedJoinParamKind_eq_of_some hJP0
                  simp only [List.zip_cons_cons, List.foldlM_cons, Bind.bind, Except.bind] at hF
                  have hStep : ∃ aI aK,
                      aK.leanCompatible exp0 = true ∧
                      checkInstructions checkCtx (stack?.map (· ++ accA)) aI =
                        .ok { fallthrough := (stack?.map (· ++ accA)).map (· ++ [aK]),
                              branches := [] } ∧
                      (pRest.zip aRest).foldlM stepFn (accI ++ aI) = .ok resI := by
                    cases a with
                    | type _ h => nomatch h
                    | erased =>
                        by_cases hObj : exp0 = .object
                        · subst hObj
                          have hS : stepFn accI (p, .erased) = .ok (accI ++ [.i32Const .object 0]) := by
                            dsimp only [stepFn]; rw [hChkJP0]
                            simp [Bind.bind, Except.bind, pure, Except.pure, leanCompatible_refl]
                          rw [hS] at hF
                          exact ⟨[.i32Const .object 0], .object, leanCompatible_refl _,
                            checkInstructions_singleton checkCtx _ _ _
                              (checkInstruction_i32Const checkCtx _ .object 0 rfl), hF⟩
                        · have hS : stepFn accI (p, .erased) = (do
                              let (aI, aK) ← compileArg compileCtx .erased
                              unless aK.leanCompatible exp0 do
                                throw (CompileError.malformed
                                  "jump argument is not Lean-compatible with its join parameter ABI")
                              return accI ++ aI) := by
                            dsimp only [stepFn]; rw [hChkJP0]
                            cases exp0 <;> first | exact False.elim (hObj rfl) | rfl
                          rw [hS] at hF
                          cases hCA : compileArg compileCtx .erased with
                          | error _ => simp [hCA, Bind.bind, Except.bind] at hF
                          | ok pair =>
                              rcases pair with ⟨aI, aK⟩
                              simp only [hCA, Bind.bind, Except.bind] at hF
                              by_cases hC : aK.leanCompatible exp0 = true
                              · simp only [hC, ↓reduceIte, pure, Except.pure] at hF
                                exact ⟨aI, aK, hC, checkInstructions_compileArg_ok hLoc hCA _, hF⟩
                              · simp [hC, throw, throwThe, MonadExceptOf.throw] at hF
                    | fvar fv =>
                        by_cases hObj : exp0 = .object
                        · subst hObj
                          simp only [stepFn, hChkJP0, Bind.bind, Except.bind] at hF
                          cases hCA : compileArg compileCtx (.fvar fv) with
                          | error _ => simp [hCA] at hF
                          | ok pair =>
                              rcases pair with ⟨aI, aK⟩
                              simp only [hCA] at hF
                              by_cases hG : (aK == .tobject && guardedObjectJoinParam jDecl p) = true
                              · simp only [hG, ↓reduceIte, pure, Except.pure, leanCompatible_refl] at hF
                                have hAK : aK = .tobject :=
                                  eq_of_beq (Bool.and_eq_true _ _ |>.mp hG).1
                                subst hAK
                                have hFvL : findLocalKind? compileCtx.localKinds fv = some .tobject := by
                                  unfold compileArg at hCA
                                  cases hF0 : findLocalKind? compileCtx.localKinds fv with
                                  | none => simp [hF0] at hCA
                                  | some k0 =>
                                      simp only [hF0, Except.ok.injEq, Prod.mk.injEq] at hCA
                                      rw [hCA.2]
                                exact ⟨[.localGetObject fv], .object, leanCompatible_refl _,
                                  checkInstructions_singleton checkCtx _ _ _
                                    (checkInstruction_localGetObject checkCtx _ fv (hLoc fv .tobject hFvL)),
                                  hF⟩
                              · simp only [hG, Bool.false_eq_true, ↓reduceIte,
                                  pure, Except.pure] at hF
                                by_cases hC : aK.leanCompatible .object = true
                                · simp only [hC, ↓reduceIte] at hF
                                  exact ⟨aI, aK, hC, checkInstructions_compileArg_ok hLoc hCA _, hF⟩
                                · simp [hC, throw, throwThe, MonadExceptOf.throw] at hF
                        · have hS : stepFn accI (p, .fvar fv) = (do
                              let (aI, aK) ← compileArg compileCtx (.fvar fv)
                              unless aK.leanCompatible exp0 do
                                throw (CompileError.malformed
                                  "jump argument is not Lean-compatible with its join parameter ABI")
                              return accI ++ aI) := by
                            dsimp only [stepFn]; rw [hChkJP0]
                            cases exp0 <;> first | exact False.elim (hObj rfl) | rfl
                          rw [hS] at hF
                          cases hCA : compileArg compileCtx (.fvar fv) with
                          | error _ => simp [hCA, Bind.bind, Except.bind] at hF
                          | ok pair =>
                              rcases pair with ⟨aI, aK⟩
                              simp only [hCA, Bind.bind, Except.bind] at hF
                              by_cases hC : aK.leanCompatible exp0 = true
                              · simp only [hC, ↓reduceIte, pure, Except.pure] at hF
                                exact ⟨aI, aK, hC, checkInstructions_compileArg_ok hLoc hCA _, hF⟩
                              · simp [hC, throw, throwThe, MonadExceptOf.throw] at hF
                  obtain ⟨aI, aK, hCompat0, hAChk, hRestF⟩ := hStep
                  have hAcc' := checkInstructions_append checkCtx stack? accI aI _ _ hChk hAChk
                  rw [option_map_append_assoc, List.nil_append] at hAcc'
                  obtain ⟨restAdded, hRestLen, hRestElem, hRestChk⟩ :=
                    ih aRest (accI ++ aI) (accA ++ [aK]) resI (by simpa using hLen)
                      (fun q hq => hJL q (List.mem_cons_of_mem _ hq)) hAcc' hRestF
                  refine ⟨aK :: restAdded, by simp [hRestLen], ?_, ?_⟩
                  · intro i hi hj
                    cases i with
                    | zero => exact ⟨exp0, hLoc0, hCompat0⟩
                    | succ i' => exact hRestElem i' (by simpa using hi) (by simpa using hj)
                  · simpa [List.append_assoc] using hRestChk
        obtain ⟨added, hAddLen, hAddElem, hArgsChk⟩ :=
          go jDecl.params.toList args.toList [] [] argInstrs (by simp [hSzEq])
            (fun p hp => hJoinLocals p (Array.mem_toList_iff.mp hp))
            (by simp [checkInstructions_nil]) hFold
        simp only [List.nil_append] at hArgsChk
        have hAssignsChk := checkInstructions_localSets_reverse checkCtx jDecl.params.toList
          added hAddLen hAddElem stack?
        have hBrChk : ∃ brs, checkInstruction checkCtx stack? (.br fvarId) =
            .ok { fallthrough := none, branches := brs } ∧
            ∀ l ∈ brs, l.name = fvarId.name := by
          obtain ⟨tgt, hTgt, hTgtS⟩ := hLabel
          rcases hStack with rfl | rfl
          · have hTS := hTgtS rfl
            refine ⟨[fvarId], ?_, fun l hl => by simp at hl; subst hl; rfl⟩
            simp [checkInstruction, hTgt, hTS, stackEquivalent_refl, pure, Except.pure]
          · refine ⟨[], ?_, fun _ h => by cases h⟩
            simp [checkInstruction, hTgt, pure, Except.pure]
        obtain ⟨brs, hBr, hBrMem⟩ := hBrChk
        have h12 := checkInstructions_append checkCtx stack? argInstrs _ _ _ hArgsChk hAssignsChk
        have h123 := checkInstructions_append checkCtx stack? _ [.br fvarId] _ _ h12
          (checkInstructions_singleton checkCtx stack? (.br fvarId) _ hBr)
        exact ⟨brs, by simpa using h123, hBrMem⟩

private theorem checkInstructions_caseTagTest_ok
    {checkCtx : CheckContext} {discr : FVarId} {dk : AbiKind}
    {mode : CaseDiscriminatorMode} {info : LCNF.CtorInfo}
    (hDiscr : checkCtx.localKind? discr = some dk)
    (hMode : supportedCaseDiscriminatorMode? dk = some mode)
    (hOps : OpsOk checkCtx (caseTagTest mode discr info))
    (stack? : Option OperandStack) :
    checkInstructions checkCtx stack? (caseTagTest mode discr info ++ [caseTagEq mode]) =
      .ok { fallthrough := stack?.map (· ++ [.uint32]), branches := [] } := by
  cases mode with
  | objectTag =>
      have hObjLike : dk.isObjectLike = true := by
        cases dk <;> simp_all [supportedCaseDiscriminatorMode?, AbiKind.isObjectLike]
      simp only [caseTagTest, caseTagEq] at hOps ⊢
      have h1 := checkInstruction_localGet checkCtx stack? discr dk hDiscr
      have h2 := checkInstruction_call checkCtx stack? (.runtime .getTag) RuntimeOp.getTag.signature
        [dk] hOps.2.1 (stackMatches_singleton (leanCompatible_isObjectLike_tobject hObjLike))
      have h3 := checkInstruction_i64Const checkCtx (stack?.map (· ++ [.uint64]))
        .uint64 (UInt64.ofNat info.cidx) rfl
      rw [option_map_append_assoc] at h3
      have h4 := checkInstruction_i64Eq_uint64 checkCtx stack?
      rw [List.cons_append, checkInstructions_cons, h1]
      simp only [Bind.bind, Except.bind, List.nil_append]
      rw [List.cons_append, checkInstructions_cons, h2]
      simp only [RuntimeOp.signature, array_toList_singleton, Bind.bind, Except.bind, List.nil_append]
      rw [List.cons_append, checkInstructions_cons, h3]
      simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
      rw [checkInstructions_singleton checkCtx _ _ _ h4]
      rfl
  | scalarUInt8 =>
      have hU8 : dk = .uint8 := by
        cases dk <;> simp_all [supportedCaseDiscriminatorMode?]
      subst hU8
      simp only [caseTagTest, caseTagEq]
      have h1 := checkInstruction_localGet checkCtx stack? discr .uint8 hDiscr
      have h2 := checkInstruction_i32Const checkCtx (stack?.map (· ++ [.uint8]))
        .uint8 (UInt32.ofNat info.cidx) rfl
      rw [option_map_append_assoc] at h2
      have h3 := checkInstruction_i32Eq_uint8 checkCtx stack?
      rw [List.cons_append, checkInstructions_cons, h1]
      simp only [Bind.bind, Except.bind, List.nil_append]
      rw [List.cons_append, checkInstructions_cons, h2]
      simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
      rw [checkInstructions_singleton checkCtx _ _ _ h3]
      rfl

private theorem checkInstructions_compileCaseChain_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    {discr : FVarId} {dk : AbiKind} {mode : CaseDiscriminatorMode}
    {alts : List (LCNF.Alt .impure)} {fallback body : List Instruction}
    {allowedJoins : List Name}
    (hDiscr : checkCtx.localKind? discr = some dk)
    (hMode : supportedCaseDiscriminatorMode? dk = some mode)
    (hChain : compileCaseChainWith (compileCode compileCtx) mode discr alts fallback = .ok body)
    (hOps : OpsOk checkCtx body)
    (hApply : ApplyOk checkCtx body)
    {stack? : Option OperandStack}
    (hFallback : OpsOk checkCtx fallback → ApplyOk checkCtx fallback →
      ∃ flow, checkInstructions checkCtx stack? fallback = .ok flow ∧
        flow.fallthrough = none ∧ ∀ l ∈ flow.branches, l.name ∈ allowedJoins)
    (hAlts : ∀ info code, .ctorAlt info code ∈ alts →
      ∀ ins, compileCode compileCtx code = .ok ins → OpsOk checkCtx ins → ApplyOk checkCtx ins →
        ∃ flow, checkInstructions checkCtx stack? ins = .ok flow ∧
          flow.fallthrough = none ∧ ∀ l ∈ flow.branches, l.name ∈ allowedJoins) :
    ∃ flow, checkInstructions checkCtx stack? body = .ok flow ∧
      flow.fallthrough = none ∧ ∀ l ∈ flow.branches, l.name ∈ allowedJoins := by
  induction alts generalizing body with
  | nil =>
      simp only [compileCaseChainWith, compileCaseChainWithM, pure, Except.pure,
        Except.ok.injEq] at hChain
      subst hChain
      exact hFallback hOps hApply
  | cons alt rest ih =>
      cases alt with
      | alt _ _ _ h => nomatch h
      | default code =>
          unfold compileCaseChainWith at hChain
          rw [compileCaseChainWithM.eq_def] at hChain
          exact ih hChain hOps hApply (fun info c hmem => hAlts info c (List.mem_cons_of_mem _ hmem))
      | ctorAlt info code =>
          unfold compileCaseChainWith at hChain
          rw [compileCaseChainWithM.eq_def] at hChain
          by_cases hFits : caseConstructorTagFits mode info = true
          · simp only [hFits, ↓reduceIte, Bind.bind, Except.bind] at hChain
            cases hThen : compileCode compileCtx code with
            | error _ => simp [hThen] at hChain
            | ok thenI =>
                simp only [hThen] at hChain
                cases hElse : compileCaseChainWithM (compileCode compileCtx) mode discr rest fallback with
                | error _ => simp [hElse] at hChain
                | ok elseI =>
                    simp only [hElse, pure, Except.pure, Except.ok.injEq] at hChain
                    subst hChain
                    rw [opsOk_append] at hOps
                    have hApplyTail := applyOk_cons_tail (applyOk_append_right hApply)
                    obtain ⟨tFlow, hTChk, hTFall, hTBr⟩ :=
                      hAlts info code List.mem_cons_self thenI hThen hOps.2.2.1.1
                        (applyOk_ifElse_then hApplyTail)
                    obtain ⟨eFlow, hEChk, hEFall, hEBr⟩ :=
                      ih hElse hOps.2.2.1.2 (applyOk_ifElse_else hApplyTail)
                        (fun i c hm => hAlts i c (List.mem_cons_of_mem _ hm))
                    have hTag := checkInstructions_caseTagTest_ok hDiscr hMode hOps.1 stack?
                    obtain ⟨flIf, hIfChk, _, hIfNone⟩ := checkInstruction_ifElse_branches checkCtx stack?
                      thenI elseI tFlow.fallthrough eFlow.fallthrough tFlow.branches eFlow.branches
                      (by cases tFlow; exact hTChk) (by cases eFlow; exact hEChk)
                      (Or.inr hTFall) (Or.inr hEFall)
                    have hFlN := hIfNone hTFall hEFall
                    subst hFlN
                    have hAll := checkInstructions_append checkCtx stack?
                      (caseTagTest mode discr info ++ [caseTagEq mode])
                      [.ifElse thenI elseI] _ _ hTag
                      (checkInstructions_singleton checkCtx _ _ _ hIfChk)
                    have hEqList : caseTagTest mode discr info ++ [caseTagEq mode, .ifElse thenI elseI] =
                        (caseTagTest mode discr info ++ [caseTagEq mode]) ++ [.ifElse thenI elseI] := by
                      simp [List.append_assoc]
                    rw [hEqList]
                    refine ⟨_, hAll, rfl, ?_⟩
                    intro l hl
                    simp only [List.nil_append] at hl
                    rcases List.mem_append.mp hl with h1 | h2
                    · exact hTBr l h1
                    · exact hEBr l h2
          · simp [hFits, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hChain

private theorem collectLocalKindInsertionsAlts_names_sublist
    (alts : List (LCNF.Alt .impure)) (ins : List (FVarId × AbiKind))
    (h : collectLocalKindInsertionsAlts alts = .ok ins) :
    (ins.map Prod.fst).Sublist (ImpureHygiene.altsBinders alts) := by
  induction alts generalizing ins with
  | nil =>
      simp only [collectLocalKindInsertionsAlts, Except.ok.injEq] at h; subst h; simp
  | cons a rest ih =>
      simp only [collectLocalKindInsertionsAlts, Bind.bind, Except.bind, pure, Except.pure] at h
      cases h1 : collectLocalKindInsertions a.getCode with
      | error _ => simp [h1] at h
      | ok ins1 =>
          simp only [h1] at h
          cases h2 : collectLocalKindInsertionsAlts rest with
          | error _ => simp [h2] at h
          | ok ins2 =>
              simp only [h2, Except.ok.injEq] at h; subst h
              rw [List.map_append, ImpureHygiene.altsBinders]
              exact List.Sublist.append (collectLocalKindInsertions_names_sublist _ _ h1) (ih _ h2)

private theorem collectEffectiveLocalKindUpdatesAlts_names_sublist
    (program : ImpureProgram) (alts : List (LCNF.Alt .impure))
    (ins upd : List (FVarId × AbiKind))
    (hRaw : collectLocalKindInsertionsAlts alts = .ok ins)
    (hEff : collectEffectiveLocalKindUpdatesAlts program alts = .ok upd) :
    (upd.map Prod.fst).Sublist (ins.map Prod.fst) := by
  induction alts generalizing ins upd with
  | nil =>
      simp only [collectLocalKindInsertionsAlts, Except.ok.injEq] at hRaw; subst hRaw
      simp only [collectEffectiveLocalKindUpdatesAlts, Except.ok.injEq] at hEff; subst hEff
      simp
  | cons a rest ih =>
      simp only [collectLocalKindInsertionsAlts, Bind.bind, Except.bind, pure, Except.pure] at hRaw
      cases h1 : collectLocalKindInsertions a.getCode with
      | error _ => simp [h1] at hRaw
      | ok ins1 =>
          simp only [h1] at hRaw
          cases h2 : collectLocalKindInsertionsAlts rest with
          | error _ => simp [h2] at hRaw
          | ok ins2 =>
              simp only [h2, Except.ok.injEq] at hRaw; subst hRaw
              simp only [collectEffectiveLocalKindUpdatesAlts, Bind.bind, Except.bind,
                pure, Except.pure] at hEff
              cases h3 : collectEffectiveLocalKindUpdates program a.getCode with
              | error _ => simp [h3] at hEff
              | ok upd1 =>
                  simp only [h3] at hEff
                  cases h4 : collectEffectiveLocalKindUpdatesAlts program rest with
                  | error _ => simp [h4] at hEff
                  | ok upd2 =>
                      simp only [h4, Except.ok.injEq] at hEff; subst hEff
                      rw [List.map_append, List.map_append]
                      exact List.Sublist.append
                        (collectEffectiveLocalKindUpdates_names_sublist program _ _ _ h1 h3)
                        (ih _ _ h2 h4)

mutual

private theorem checkInstructions_compileCode_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    {scopedLocals : LocalKinds} {expectedResult : Option AbiKind}
    {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts}
    {scope : ImpureHygiene.Scope} {code : LCNF.Code .impure}
    {ins upd : List (FVarId × AbiKind)} {instrs : List Instruction}
    (hSup : supportedCodeWithJoins compileCtx.program compileCtx.joins scopedLocals expectedResult
      facts sharing code = true)
    (hDirect : DirectErasedJumpsCode compileCtx.program compileCtx.joins scopedLocals code)
    (hAgree : LocalKindsAgree compileCtx.localKinds scopedLocals)
    (hRaw : collectLocalKindInsertions code = .ok ins)
    (hEff : collectEffectiveLocalKindUpdates compileCtx.program code = .ok upd)
    (hLocUpd : ∀ x k, (x, k) ∈ upd → findLocalKind? compileCtx.localKinds x = some k)
    (hLocJp : ∀ x k, (x, k) ∈ ins → (∀ u ∈ upd, u.fst.name ≠ x.name) →
      findLocalKind? compileCtx.localKinds x = some k)
    (hHyg : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders code))
    (hCached : ∀ name, HasNullaryFap name code → name ∈ compileCtx.cachedDeclarations)
    (hNoErased : ∀ name target, HasNullaryFap name code →
      compileCtx.program.findDecl? name = some target →
      effectiveDeclarationResultKind? target ≠ some .erased)
    (hScoped : ImpureHygiene.codeScoped scope code = true)
    (hEnv : CheckEnvOk compileCtx.program compileCtx checkCtx)
    (hJoins : ∀ j ∈ compileCtx.joins, ∀ p ∈ j.2.params,
      ∃ k, joinParamAbiKind? j.2 p = some k ∧ checkCtx.localKind? p.fvarId = some k)
    (hResCompat : ∀ k, expectedResult = some k →
      ∃ r, checkCtx.function.results = #[r] ∧ k.leanCompatible r = true)
    (hComp : compileCode compileCtx code = .ok instrs)
    (hOps : OpsOk checkCtx instrs)
    (hApply : ApplyOk checkCtx instrs)
    {stack? : Option OperandStack}
    (hStack : stack? = some [] ∨ stack? = none)
    (hLabels : ∀ j ∈ scope.joins, ∃ tgt, checkCtx.findLabel? j = some tgt ∧
      (stack? = some [] → tgt.stack? = some [])) :
    ∃ flow, checkInstructions checkCtx stack? instrs = .ok flow ∧
      flow.fallthrough = none ∧
      ∀ l ∈ flow.branches, l.name ∈ scope.joins.map (·.name) := by
  match code with
  | .let decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hLetK : supportedLetDeclKind? compileCtx.program scopedLocals decl with
      | none => simp [hLetK] at hSup
      | some kind =>
          simp only [hLetK] at hSup
          simp only [DirectErasedJumpsCode, hLetK] at hDirect
          obtain ⟨⟨rk, hRK⟩, hEK⟩ := letValueKind_and_effective_of_supported hLetK
          simp only [collectLocalKindInsertions, hRK, Bind.bind, Except.bind, pure, Except.pure] at hRaw
          cases hRIns : collectLocalKindInsertions continuation with
          | error _ => simp [hRIns] at hRaw
          | ok restIns =>
              simp only [hRIns, Except.ok.injEq] at hRaw; subst hRaw
              simp only [collectEffectiveLocalKindUpdates, hEK, Bind.bind, Except.bind,
                pure, Except.pure] at hEff
              cases hREff : collectEffectiveLocalKindUpdates compileCtx.program continuation with
              | error _ => simp [hREff] at hEff
              | ok restUpd =>
                  simp only [hREff, Except.ok.injEq] at hEff; subst hEff
                  have hDeclBind : findLocalKind? compileCtx.localKinds decl.fvarId = some kind :=
                    hLocUpd decl.fvarId kind List.mem_cons_self
                  have hDeclChk := hEnv.localAgree decl.fvarId kind hDeclBind
                  have hAgree' := localKindsAgree_insert hAgree hDeclBind
                  simp only [ImpureHygiene.codeBinders] at hHyg
                  have hHygCont := ImpureHygiene.BinderNamesUnique.of_cons hHyg
                  have hHygHead := (List.pairwise_cons.mp hHyg).1
                  have hRInsSub := collectLocalKindInsertions_names_sublist continuation restIns hRIns
                  have hLocJp' : ∀ x k, (x, k) ∈ restIns →
                      (∀ u ∈ restUpd, u.fst.name ≠ x.name) →
                      findLocalKind? compileCtx.localKinds x = some k := by
                    intro x k hx hAv
                    apply hLocJp x k (List.mem_cons_of_mem _ hx)
                    intro u hu
                    rcases List.mem_cons.mp hu with rfl | hu
                    · exact hHygHead x (hRInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩))
                    · exact hAv u hu
                  have hCachedLet : ∀ name args, decl.value = .fap name args →
                      args.isEmpty = true → name ∈ compileCtx.cachedDeclarations :=
                    fun name args hv he =>
                      hCached name (by rw [HasNullaryFap]; exact Or.inl ⟨args, hv, he⟩)
                  have hNoErasedLet : ∀ name args target, decl.value = .fap name args →
                      args.isEmpty = true → compileCtx.program.findDecl? name = some target →
                      effectiveDeclarationResultKind? target ≠ some .erased :=
                    fun name args target hv he hF =>
                      hNoErased name target (by rw [HasNullaryFap]; exact Or.inl ⟨args, hv, he⟩) hF
                  obtain ⟨valI, hValI, _, _⟩ :=
                    compileLetValue_ok_of_supported hLetK hAgree hCachedLet hNoErasedLet
                  obtain ⟨restI, hRestI, _, _, _⟩ :=
                    compileCode_ok_of_supported hSup hDirect hAgree' hRIns hREff
                      (fun x k hx => hLocUpd x k (List.mem_cons_of_mem _ hx)) hLocJp' hHygCont
                      (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inr hn))
                      (fun name target hn hF =>
                        hNoErased name target (by rw [HasNullaryFap]; exact Or.inr hn) hF)
                  have hEqI : instrs = valI ++ [.localSet decl.fvarId] ++ restI :=
                    Except.ok.inj (hComp.symm.trans (compileCode_let hValI hRestI))
                  subst hEqI
                  rw [opsOk_append, opsOk_append] at hOps
                  obtain ⟨pushK, flVal, hPushC, hValChk, hValFl⟩ :=
                    checkInstructions_compileLetValue_ok hLetK hAgree hEnv hDeclChk
                      hValI hOps.1.1 (applyOk_append_left (applyOk_append_left hApply)) stack?
                  have hScopedCont : ImpureHygiene.codeScoped
                      { scope with vars := decl.fvarId :: scope.vars } continuation = true := by
                    simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
                    exact hScoped.2
                  have ⟨flAfterSet, hSetChk, hAfterStack, hLabelsAfter⟩ :
                      ∃ flS, checkInstruction checkCtx flVal (.localSet decl.fvarId) =
                        .ok { fallthrough := flS, branches := [] } ∧
                        (flS = some [] ∨ flS = none) ∧
                        (∀ j ∈ scope.joins, ∃ tgt, checkCtx.findLabel? j = some tgt ∧
                          (flS = some [] → tgt.stack? = some [])) := by
                    rcases hValFl with rfl | rfl
                    · exact ⟨stack?, checkInstruction_localSet checkCtx stack? decl.fvarId
                        pushK kind hDeclChk hPushC, hStack, hLabels⟩
                    · exact ⟨none, checkInstruction_localSet_none checkCtx decl.fvarId kind
                        hDeclChk, Or.inr rfl, fun j hj => by
                          obtain ⟨tgt, hT, _⟩ := hLabels j hj
                          exact ⟨tgt, hT, fun h => by cases h⟩⟩
                  obtain ⟨restFlow, hRestChk, hRestFall, hRestBr⟩ :=
                    checkInstructions_compileCode_ok hSup hDirect hAgree' hRIns hREff
                      (fun x k hx => hLocUpd x k (List.mem_cons_of_mem _ hx)) hLocJp' hHygCont
                      (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inr hn))
                      (fun name target hn hF =>
                        hNoErased name target (by rw [HasNullaryFap]; exact Or.inr hn) hF)
                      hScopedCont hEnv hJoins hResCompat hRestI hOps.2
                      (applyOk_append_right hApply) hAfterStack hLabelsAfter
                  have h12 := checkInstructions_append checkCtx stack? valI
                    [.localSet decl.fvarId] _ _ hValChk
                    (checkInstructions_singleton checkCtx flVal _ _ hSetChk)
                  have h123 := checkInstructions_append checkCtx stack? _ restI _ _
                    h12 hRestChk
                  exact ⟨_, h123, hRestFall, by simpa using hRestBr⟩
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · next bodyLocals hFold =>
          simp only [Bool.and_eq_true] at hSup
          simp only [DirectErasedJumpsCode, hFold] at hDirect
          simp only [collectLocalKindInsertions, Bind.bind, Except.bind, pure, Except.pure] at hRaw
          cases hPRows : collectJoinParamKindInsertions decl decl.params.toList with
          | error _ => simp [hPRows] at hRaw
          | ok pRows =>
              simp only [hPRows] at hRaw
              cases hBIns : collectLocalKindInsertions decl.value with
              | error _ => simp [hBIns] at hRaw
              | ok bIns =>
                  simp only [hBIns] at hRaw
                  cases hCIns : collectLocalKindInsertions continuation with
                  | error _ => simp [hCIns] at hRaw
                  | ok cIns =>
                      simp only [hCIns] at hRaw; cases hRaw
                      simp only [collectEffectiveLocalKindUpdates, Bind.bind, Except.bind,
                        pure, Except.pure] at hEff
                      cases hBUpd : collectEffectiveLocalKindUpdates compileCtx.program decl.value with
                      | error _ => simp [hBUpd] at hEff
                      | ok bUpd =>
                          simp only [hBUpd] at hEff
                          cases hCUpd : collectEffectiveLocalKindUpdates compileCtx.program continuation with
                          | error _ => simp [hCUpd] at hEff
                          | ok cUpd =>
                              simp only [hCUpd] at hEff; cases hEff
                              simp only [ImpureHygiene.codeBinders] at hHyg
                              have hHygRest := ImpureHygiene.BinderNamesUnique.of_cons hHyg
                              have ⟨hParamAndBody, hContHyg, hPBDisjC⟩ :=
                                binderNamesUnique_split_append hHygRest
                              have ⟨_, hBodyHyg, hPDisjB⟩ :=
                                binderNamesUnique_split_append hParamAndBody
                              have hPNames : pRows.map Prod.fst = ImpureHygiene.paramIds decl.params :=
                                collectJoinParamKindInsertions_names decl decl.params.toList pRows hPRows
                              have hBInsSub := collectLocalKindInsertions_names_sublist decl.value bIns hBIns
                              have hCInsSub := collectLocalKindInsertions_names_sublist continuation cIns hCIns
                              have hBUpdSub := (collectEffectiveLocalKindUpdates_names_sublist
                                compileCtx.program decl.value bIns bUpd hBIns hBUpd).trans hBInsSub
                              have hCUpdSub := (collectEffectiveLocalKindUpdates_names_sublist
                                compileCtx.program continuation cIns cUpd hCIns hCUpd).trans hCInsSub
                              have hPBound : ∀ x k, (x, k) ∈ pRows →
                                  findLocalKind? compileCtx.localKinds x = some k := by
                                intro x k hx
                                apply hLocJp x k (by simp [hx])
                                intro u hu
                                have hxP : x ∈ ImpureHygiene.paramIds decl.params := by
                                  rw [← hPNames]; exact List.mem_map.mpr ⟨(x, k), hx, rfl⟩
                                rcases List.mem_append.mp hu with huB | huC
                                · have huInB : u.fst ∈ ImpureHygiene.codeBinders decl.value :=
                                    hBUpdSub.mem (List.mem_map.mpr ⟨u, huB, rfl⟩)
                                  exact (hPDisjB x hxP u.fst huInB).symm
                                · have huInC : u.fst ∈ ImpureHygiene.codeBinders continuation :=
                                    hCUpdSub.mem (List.mem_map.mpr ⟨u, huC, rfl⟩)
                                  exact (hPBDisjC x (List.mem_append_left _ hxP) u.fst huInC).symm
                              rw [← Array.foldlM_toList] at hFold
                              have hBodyAgree := localKindsAgree_joinParams hAgree hFold hPRows hPBound
                              have hDeclParamMem : ∀ p ∈ decl.params,
                                  ∃ k, joinParamAbiKind? decl p = some k ∧
                                    checkCtx.localKind? p.fvarId = some k := by
                                have goP : ∀ (ps : List (LCNF.Param .impure)) (rows : List (FVarId × AbiKind)),
                                    collectJoinParamKindInsertions decl ps = .ok rows →
                                    (∀ x k, (x, k) ∈ rows → findLocalKind? compileCtx.localKinds x = some k) →
                                    ∀ p ∈ ps, ∃ k, joinParamAbiKind? decl p = some k ∧
                                      checkCtx.localKind? p.fvarId = some k := by
                                  intro ps
                                  induction ps with
                                  | nil => intro _ _ _ _ h; cases h
                                  | cons q qs ih =>
                                      intro rows hR hB p hp
                                      simp only [collectJoinParamKindInsertions, Bind.bind, Except.bind] at hR
                                      cases hJK : checkedJoinParamKind decl q with
                                      | error _ => simp [hJK] at hR
                                      | ok k0 =>
                                          simp only [hJK] at hR
                                          cases hRest : collectJoinParamKindInsertions decl qs with
                                          | error _ => simp [hRest] at hR
                                          | ok rRest =>
                                              simp only [hRest, pure, Except.pure, Except.ok.injEq] at hR
                                              subst hR
                                              rcases List.mem_cons.mp hp with rfl | hp
                                              · have hJP : joinParamAbiKind? decl p = some k0 := by
                                                  unfold checkedJoinParamKind checkedAbiKind abiKind at hJK
                                                  unfold joinParamAbiKind?
                                                  cases hA : abiKind? p.type with
                                                  | error _ =>
                                                      simp [hA, Bind.bind, Except.bind, throw, throwThe,
                                                        MonadExceptOf.throw] at hJK
                                                  | ok opt =>
                                                      cases opt with
                                                      | none =>
                                                          simp [hA, Bind.bind, Except.bind, throw, throwThe,
                                                            MonadExceptOf.throw] at hJK
                                                      | some k1 =>
                                                          simp only [hA, Bind.bind, Except.bind,
                                                            pure, Except.pure, Except.ok.injEq] at hJK
                                                          dsimp only
                                                          by_cases hC : (k1 == .tobject && guardedObjectJoinParam decl p) = true
                                                          · simp only [hC, ↓reduceIte] at hJK ⊢
                                                            exact congrArg some hJK
                                                          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hJK ⊢
                                                            exact congrArg some hJK
                                                exact ⟨k0, hJP, hEnv.localAgree p.fvarId k0
                                                  (hB p.fvarId k0 List.mem_cons_self)⟩
                                              · exact ih rRest hRest (fun x k hx => hB x k (List.mem_cons_of_mem _ hx)) p hp
                                intro p hp
                                exact goP decl.params.toList pRows hPRows hPBound p (Array.mem_toList_iff.mpr hp)
                              let ctx' : Context := { compileCtx with joins := (decl.fvarId, decl) :: compileCtx.joins }
                              have hJoins' : ∀ j ∈ ctx'.joins, ∀ p ∈ j.2.params,
                                  ∃ k, joinParamAbiKind? j.2 p = some k ∧ checkCtx.localKind? p.fvarId = some k := by
                                intro j hj
                                rcases List.mem_cons.mp hj with rfl | hj
                                · exact hDeclParamMem
                                · exact hJoins j hj
                              have hEnv' : CheckEnvOk ctx'.program ctx' checkCtx :=
                                ⟨hEnv.localAgree, hEnv.declCall, hEnv.cacheGlobal, hEnv.candidatesInProgram⟩
                              have hLocJpB : ∀ x k, (x, k) ∈ bIns → (∀ u ∈ bUpd, u.fst.name ≠ x.name) →
                                  findLocalKind? ctx'.localKinds x = some k := by
                                intro x k hx hAv
                                apply hLocJp x k (by simp [hx])
                                intro u hu
                                rcases List.mem_append.mp hu with huB | huC
                                · exact hAv u huB
                                · have hxB : x ∈ ImpureHygiene.codeBinders decl.value :=
                                    hBInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                                  have huC' : u.fst ∈ ImpureHygiene.codeBinders continuation :=
                                    hCUpdSub.mem (List.mem_map.mpr ⟨u, huC, rfl⟩)
                                  exact (hPBDisjC x (List.mem_append_right _ hxB) u.fst huC').symm
                              have hLocJpC : ∀ x k, (x, k) ∈ cIns → (∀ u ∈ cUpd, u.fst.name ≠ x.name) →
                                  findLocalKind? ctx'.localKinds x = some k := by
                                intro x k hx hAv
                                apply hLocJp x k (by simp [hx])
                                intro u hu
                                rcases List.mem_append.mp hu with huB | huC
                                · have hxC : x ∈ ImpureHygiene.codeBinders continuation :=
                                    hCInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                                  have huB' : u.fst ∈ ImpureHygiene.codeBinders decl.value :=
                                    hBUpdSub.mem (List.mem_map.mpr ⟨u, huB, rfl⟩)
                                  exact hPBDisjC u.fst (List.mem_append_right _ huB') x hxC
                                · exact hAv u huC
                              obtain ⟨bodyI, hBodyI, _, _, _⟩ :=
                                compileCode_ok_of_supported (ctx := ctx') hSup.1.2 hDirect.1 hBodyAgree
                                  hBIns hBUpd (fun x k hx => hLocUpd x k (List.mem_append_left _ hx))
                                  hLocJpB hBodyHyg
                                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inl hn))
                                  (fun name target hn hF =>
                                    hNoErased name target (by rw [HasNullaryFap]; exact Or.inl hn) hF)
                              obtain ⟨entryI, hEntryI, _, _, _⟩ :=
                                compileCode_ok_of_supported (ctx := ctx') hSup.2 hDirect.2 hAgree
                                  hCIns hCUpd (fun x k hx => hLocUpd x k (List.mem_append_right _ hx))
                                  hLocJpC hContHyg
                                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inr hn))
                                  (fun name target hn hF =>
                                    hNoErased name target (by rw [HasNullaryFap]; exact Or.inr hn) hF)
                              have hEqI : instrs = [.block decl.fvarId entryI] ++ bodyI :=
                                Except.ok.inj (hComp.symm.trans (compileCode_jp hEntryI hBodyI))
                              subst hEqI
                              rw [opsOk_append] at hOps
                              simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
                              let nested : CheckContext :=
                                { checkCtx with labels := { fvarId := decl.fvarId, stack? } :: checkCtx.labels }
                              have hLabelsNested : ∀ j ∈ decl.fvarId :: scope.joins,
                                  ∃ tgt, nested.findLabel? j = some tgt ∧
                                    (stack? = some [] → tgt.stack? = some []) := by
                                intro j hj
                                unfold CheckContext.findLabel?
                                dsimp only [nested]
                                rw [List.find?_cons]
                                by_cases hEqN : (decl.fvarId.name == j.name) = true
                                · simp only [hEqN]
                                  exact ⟨{ fvarId := decl.fvarId, stack? }, rfl, fun hs => hs⟩
                                · simp only [hEqN]
                                  rcases List.mem_cons.mp hj with rfl | hj
                                  · simp at hEqN
                                  · exact hLabels j hj
                              have hEnvNested : CheckEnvOk ctx'.program ctx' nested :=
                                ⟨hEnv.localAgree, hEnv.declCall, hEnv.cacheGlobal, hEnv.candidatesInProgram⟩
                              obtain ⟨eFlow, hEChk, hEFall, hEBr⟩ :=
                                checkInstructions_compileCode_ok (compileCtx := ctx') (checkCtx := nested)
                                  hSup.2 hDirect.2 hAgree hCIns hCUpd
                                  (fun x k hx => hLocUpd x k (List.mem_append_right _ hx))
                                  hLocJpC hContHyg
                                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inr hn))
                                  (fun name target hn hF =>
                                    hNoErased name target (by rw [HasNullaryFap]; exact Or.inr hn) hF)
                                  hScoped.2 hEnvNested hJoins' hResCompat hEntryI hOps.1.1
                                  (applyOk_block (applyOk_append_left hApply)) hStack hLabelsNested
                              let caught := eFlow.branches.any (·.name == decl.fvarId.name)
                              let blkFall := if caught then stack? else none
                              let blkBr := eFlow.branches.filter (·.name != decl.fvarId.name)
                              have hBlockChk : checkInstruction checkCtx stack? (.block decl.fvarId entryI) =
                                  .ok { fallthrough := blkFall, branches := blkBr } := by
                                unfold checkInstruction
                                dsimp only
                                rw [show checkInstructions { checkCtx with labels :=
                                  { fvarId := decl.fvarId, stack? } :: checkCtx.labels } stack? entryI =
                                  .ok eFlow from hEChk]
                                simp only [hEFall, Bool.false_or, Bind.bind, Except.bind,
                                  pure, Except.pure]
                                cases stack? <;> rfl
                              have hBlkStack : blkFall = some [] ∨ blkFall = none := by
                                dsimp only [blkFall]; split; exact hStack; exact Or.inr rfl
                              have hBlkLabels : ∀ j ∈ scope.joins, ∃ tgt, checkCtx.findLabel? j = some tgt ∧
                                  (blkFall = some [] → tgt.stack? = some []) := by
                                intro j hj
                                obtain ⟨tgt, hT, hTS⟩ := hLabels j hj
                                refine ⟨tgt, hT, fun hF => hTS ?_⟩
                                dsimp only [blkFall] at hF
                                split at hF
                                · exact hF
                                · cases hF
                              have hResBody : ∀ k, abiValueKind? decl.type = some k →
                                  ∃ r, checkCtx.function.results = #[r] ∧ k.leanCompatible r = true := by
                                intro k hk
                                have hRC := hSup.1.1.2
                                unfold resultKindCompatible at hRC
                                rw [hk] at hRC
                                cases hER : expectedResult with
                                | none => simp [hER] at hRC
                                | some er =>
                                    rw [hER] at hRC
                                    obtain ⟨r, hFR, hErR⟩ := hResCompat er hER
                                    exact ⟨r, hFR, leanCompatible_trans hRC hErR⟩
                              obtain ⟨bFlow, hBChk, hBFall, hBBr⟩ :=
                                checkInstructions_compileCode_ok (compileCtx := ctx') (checkCtx := checkCtx)
                                  hSup.1.2 hDirect.1 hBodyAgree hBIns hBUpd
                                  (fun x k hx => hLocUpd x k (List.mem_append_left _ hx))
                                  hLocJpB hBodyHyg
                                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact Or.inl hn))
                                  (fun name target hn hF =>
                                    hNoErased name target (by rw [HasNullaryFap]; exact Or.inl hn) hF)
                                  hScoped.1.2 hEnv' hJoins' hResBody hBodyI hOps.2
                                  (applyOk_append_right hApply) hBlkStack hBlkLabels
                              have hAll := checkInstructions_append checkCtx stack?
                                [.block decl.fvarId entryI] bodyI _ _
                                (checkInstructions_singleton checkCtx stack? _ _ hBlockChk) hBChk
                              refine ⟨_, hAll, hBFall, ?_⟩
                              intro l hl
                              rcases List.mem_append.mp hl with h1 | h2
                              · have ⟨hIn, hNe⟩ := List.mem_filter.mp h1
                                have hInM := hEBr l hIn
                                simp only [List.map_cons, List.mem_cons] at hInM
                                rcases hInM with hEq | hRest
                                · simp [hEq] at hNe
                                · exact hRest
                              · exact hBBr l h2
      · cases hSup
  | .jmp fvarId args =>
      simp only [supportedCodeWithJoins] at hSup
      cases hFind : findJoinPoint? compileCtx.joins fvarId with
      | none => simp [hFind] at hSup
      | some jDecl =>
          have hJMem : ∃ j ∈ compileCtx.joins, j.2 = jDecl := by
            have go : ∀ js : JoinPoints, findJoinPoint? js fvarId = some jDecl →
                ∃ j ∈ js, j.2 = jDecl := by
              intro js; induction js with
              | nil => intro h; cases h
              | cons hd tl ih =>
                  intro h; unfold findJoinPoint? at h
                  split at h
                  · cases h; exact ⟨hd, List.mem_cons_self, rfl⟩
                  · obtain ⟨j, hj, he⟩ := ih h; exact ⟨j, List.mem_cons_of_mem _ hj, he⟩
            exact go compileCtx.joins hFind
          obtain ⟨j, hjMem, hjEq⟩ := hJMem
          have hJLocs : ∀ p ∈ jDecl.params,
              ∃ k, joinParamAbiKind? jDecl p = some k ∧ checkCtx.localKind? p.fvarId = some k :=
            hjEq ▸ hJoins j hjMem
          have hInScope : fvarId ∈ scope.joins := by
            simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
            exact List.contains_iff_mem.mp hScoped.1
          obtain ⟨jmpI, hJmpI, _, _⟩ := compileJump_ok_of_supported hFind
            (Bool.and_eq_true _ _ |>.mp (by simpa [hFind] using hSup)).2 hAgree
          have hEqI : instrs = jmpI := Except.ok.inj (hComp.symm.trans (compileCode_jmp hJmpI))
          subst hEqI
          obtain ⟨brs, hChk, hBrs⟩ := checkInstructions_compileJump_ok hEnv.localAgree hFind
            hJLocs hJmpI hStack (hLabels fvarId hInScope)
          refine ⟨_, hChk, rfl, fun l hl => ?_⟩
          rw [hBrs l hl]
          exact List.mem_map.mpr ⟨fvarId, hInScope, rfl⟩
  | .cases cases =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      cases hFL : findLocalKind? scopedLocals cases.discr with
      | none => simp [hFL] at hSup
      | some dk =>
          simp only [hFL] at hSup
          cases hMode : supportedCaseDiscriminatorMode? dk with
          | none => simp [hMode] at hSup
          | some mode =>
              simp only [hMode] at hSup
              simp only [DirectErasedJumpsCode] at hDirect
              simp only [collectLocalKindInsertions] at hRaw
              simp only [collectEffectiveLocalKindUpdates] at hEff
              simp only [ImpureHygiene.codeBinders] at hHyg
              have hModeEq := caseDiscriminatorMode_of_supported hFL hMode hAgree
              have hDiscrC := hEnv.localAgree cases.discr dk (hAgree cases.discr dk hFL)
              have hScopedAlts : ImpureHygiene.altsScoped scope cases.alts.toList = true := by
                simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
                exact hScoped.2
              have hAltsDone := checkInstructions_compileAlts_ok hSup.2 hDirect hAgree hRaw hEff
                hLocUpd hLocJp hHyg
                (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                hScopedAlts hEnv hJoins hResCompat hStack hLabels
              obtain ⟨fallback, hFb, _, chain, hCh, _, _, _⟩ :=
                compileAlts_ok_of_supported hSup.2 hSup.1.2 hDirect hAgree hRaw hEff
                  hLocUpd hLocJp hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                  (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                  hModeEq
              have hBodyEq : instrs = chain :=
                Except.ok.inj (hComp.symm.trans (compileCode_cases hFb hCh))
              subst hBodyEq
              rw [compileCaseChain, hModeEq] at hCh
              apply checkInstructions_compileCaseChain_ok hDiscrC hMode hCh hOps hApply
              · intro hOpsFb hApplyFb
                unfold compileCaseFallback compileCaseFallbackWithM at hFb
                cases hFindD : cases.alts.toList.find? isDefaultAlt with
                | none =>
                    simp only [hFindD, pure, Except.pure, Except.ok.injEq] at hFb; subst hFb
                    exact ⟨{ fallthrough := none, branches := [] },
                      by simp [checkInstructions_cons, checkInstruction, checkInstructions_nil,
                        Bind.bind, Except.bind, pure, Except.pure],
                      rfl, fun _ h => by cases h⟩
                | some alt =>
                    cases alt with
                    | alt _ _ _ h => nomatch h
                    | ctorAlt _ _ =>
                        simp only [hFindD, pure, Except.pure, Except.ok.injEq] at hFb; subst hFb
                        exact ⟨{ fallthrough := none, branches := [] },
                          by simp [checkInstructions_cons, checkInstruction, checkInstructions_nil,
                            Bind.bind, Except.bind, pure, Except.pure],
                          rfl, fun _ h => by cases h⟩
                    | default dCode =>
                        simp only [hFindD] at hFb
                        exact hAltsDone (.default dCode) (List.mem_of_find?_eq_some hFindD)
                          fallback hFb hOpsFb hApplyFb
              · intro info c hMem ins hC hO hA
                exact hAltsDone (.ctorAlt info c) hMem ins hC hO hA
  | .return fvarId =>
      unfold supportedCodeWithJoins at hSup
      cases hFL : findLocalKind? scopedLocals fvarId with
      | none => simp [hFL] at hSup
      | some actual =>
          cases hER : expectedResult with
          | none => simp [hFL, hER] at hSup
          | some exp =>
              simp only [hFL, hER] at hSup
              have hG := hAgree fvarId actual hFL
              have hC := hEnv.localAgree fvarId actual hG
              have hGetL : getLocal compileCtx fvarId = .ok (.localGet fvarId, actual) := by
                simp [getLocal, hG]
              have hEqI : instrs = [.localGet fvarId, .ret] :=
                Except.ok.inj (hComp.symm.trans (compileCode_return hGetL))
              subst hEqI
              obtain ⟨r, hFR, hExpR⟩ := hResCompat exp hER
              have hActR := leanCompatible_trans hSup hExpR
              have h1 := checkInstruction_localGet checkCtx stack? fvarId actual hC
              have h2 : checkInstruction checkCtx (stack?.map (· ++ [actual])) .ret =
                  .ok { fallthrough := none, branches := [] } := by
                rw [symbolicValidatorReturn]
                rcases hStack with rfl | rfl
                · simp [hFR, stackMatches_singleton hActR]
                · rfl
              rw [checkInstructions_cons, h1]
              simp only [Bind.bind, Except.bind, List.nil_append]
              rw [checkInstructions_singleton checkCtx _ _ _ h2]
              exact ⟨_, rfl, rfl, fun _ h => by cases h⟩
  | .unreach _ =>
      have hEqI : instrs = [.unreachable] :=
        Except.ok.inj (hComp.symm.trans (compileCode_unreach compileCtx _))
      subst hEqI
      exact ⟨{ fallthrough := none, branches := [] },
        by simp [checkInstructions_cons, checkInstruction, checkInstructions_nil,
          Bind.bind, Except.bind, pure, Except.pure],
        rfl, fun _ h => by cases h⟩
  | .oset objectId index arg continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hFO : findLocalKind? scopedLocals objectId with
      | none => simp [hFO] at hSup
      | some ok =>
          cases ok with
          | object =>
              cases hFA : supportedArgKind? scopedLocals arg with
              | none => simp [hFO, hFA] at hSup
              | some fk =>
                  simp only [hFO, hFA, Bool.and_eq_true] at hSup
                  have hObjG := hAgree objectId .object hFO
                  have hObjC := hEnv.localAgree objectId .object hObjG
                  have hGetO : getLocal compileCtx objectId = .ok (.localGet objectId, .object) := by
                    simp [getLocal, hObjG]
                  obtain ⟨fI, hFI, _⟩ := compileArg_ok_of_supported hFA hAgree
                  simp only [DirectErasedJumpsCode] at hDirect
                  simp only [collectLocalKindInsertions] at hRaw
                  simp only [collectEffectiveLocalKindUpdates] at hEff
                  simp only [ImpureHygiene.codeBinders] at hHyg
                  obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup.2 hDirect hAgree
                    hRaw hEff hLocUpd hLocJp hHyg
                    (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                    (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                  have hEqI : instrs = .localGet objectId :: fI ++
                      [.call (.runtime (.objectSet index fk))] ++ rI :=
                    Except.ok.inj (hComp.symm.trans (compileCode_oset hGetO hFI hRI))
                  subst hEqI
                  rw [List.cons_append, List.cons_append] at hOps
                  have hOpsBody := opsOk_append.mp hOps.2
                  have hOpsCall : checkCtx.callSignature? (.runtime (.objectSet index fk)) =
                      some (RuntimeOp.objectSet index fk).signature :=
                    (opsOk_append.mp hOpsBody.1).2.1
                  have h1 := checkInstruction_localGet checkCtx stack? objectId .object hObjC
                  have h2 := checkInstructions_compileArg_ok hEnv.localAgree hFI
                    (stack?.map (· ++ [.object]))
                  rw [option_map_append_assoc] at h2
                  simp only [List.cons_append, List.nil_append] at h2
                  have h3 := checkInstruction_call checkCtx stack?
                    (.runtime (.objectSet index fk)) (RuntimeOp.objectSet index fk).signature
                    [.object, fk] hOpsCall (stackMatches_refl _)
                  rw [RuntimeOp.signature, Array.toList_empty, option_map_append_nil] at h3
                  have hPre : checkInstructions checkCtx stack?
                      (.localGet objectId :: fI ++ [.call (.runtime (.objectSet index fk))]) =
                      .ok { fallthrough := stack?, branches := [] } := by
                    have h12 : checkInstructions checkCtx stack? (.localGet objectId :: fI) =
                        .ok { fallthrough := stack?.map (· ++ [.object, fk]), branches := [] } := by
                      rw [checkInstructions_cons, h1]
                      simp only [Bind.bind, Except.bind, List.nil_append]
                      rw [h2]; rfl
                    simpa using checkInstructions_append checkCtx stack? (.localGet objectId :: fI)
                      [.call (.runtime (.objectSet index fk))] _ _ h12
                      (checkInstructions_singleton checkCtx _ _ _ h3)
                  simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
                  obtain ⟨rFlow, hRChk, hRFall, hRBr⟩ :=
                    checkInstructions_compileCode_ok hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp
                      hHyg
                      (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                      (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                      hScoped.2 hEnv hJoins hResCompat hRI hOpsBody.2
                      (applyOk_append_right hApply) hStack hLabels
                  have hAll := checkInstructions_append checkCtx stack? _ rI _ _ hPre hRChk
                  exact ⟨_, hAll, hRFall, by simpa using hRBr⟩
          | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
          | usize | float32 | float => simp [hFO] at hSup
  | .uset objectId index fieldId continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true, beq_iff_eq] at hSup
      have hObjG := hAgree objectId .object hSup.1.1.2
      have hFldG := hAgree fieldId .usize hSup.1.2
      have hObjC := hEnv.localAgree objectId .object hObjG
      have hFldC := hEnv.localAgree fieldId .usize hFldG
      have hGetO : getLocal compileCtx objectId = .ok (.localGet objectId, .object) := by
        simp [getLocal, hObjG]
      have hGetF : getLocal compileCtx fieldId = .ok (.localGet fieldId, .usize) := by
        simp [getLocal, hFldG]
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup.2 hDirect hAgree
        hRaw hEff hLocUpd hLocJp hHyg
        (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
        (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
      have hEqI : instrs = [.localGet objectId, .localGet fieldId,
          .call (.runtime (.usizeSet index))] ++ rI :=
        Except.ok.inj (hComp.symm.trans (compileCode_uset hGetO hGetF hRI))
      subst hEqI
      rw [opsOk_append] at hOps
      have h1 := checkInstruction_localGet checkCtx stack? objectId .object hObjC
      have h2 := checkInstruction_localGet checkCtx (stack?.map (· ++ [.object])) fieldId .usize hFldC
      rw [option_map_append_assoc] at h2
      simp only [List.cons_append, List.nil_append] at h2
      have h3 := checkInstruction_call checkCtx stack? (.runtime (.usizeSet index))
        (RuntimeOp.usizeSet index).signature [.object, .usize] hOps.1.2.2.1 (stackMatches_refl _)
      rw [RuntimeOp.signature, Array.toList_empty, option_map_append_nil] at h3
      have hPre : checkInstructions checkCtx stack?
          [.localGet objectId, .localGet fieldId, .call (.runtime (.usizeSet index))] =
          .ok { fallthrough := stack?, branches := [] } := by
        rw [checkInstructions_cons, h1]; simp only [Bind.bind, Except.bind, List.nil_append]
        rw [checkInstructions_cons, h2]; simp only [Bind.bind, Except.bind, List.nil_append]
        rw [checkInstructions_singleton checkCtx _ _ _ h3]; rfl
      simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
      obtain ⟨rFlow, hRChk, hRFall, hRBr⟩ :=
        checkInstructions_compileCode_ok hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp
          hHyg
          (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
          (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
          hScoped.2 hEnv hJoins hResCompat hRI hOps.2 (applyOk_append_right hApply) hStack hLabels
      exact ⟨_, checkInstructions_append checkCtx stack? _ rI _ _ hPre hRChk,
        hRFall, by simpa using hRBr⟩
  | .sset objectId width offset fieldId type continuation =>
      simp only [supportedCodeWithJoins] at hSup
      cases hFO : findLocalKind? scopedLocals objectId with
      | none => simp [hFO] at hSup
      | some ok =>
          cases ok with
          | object =>
              cases hFF : findLocalKind? scopedLocals fieldId with
              | none => simp [hFO, hFF] at hSup
              | some fk =>
                  cases hFT : abiValueKind? type with
                  | none => simp [hFO, hFF, hFT] at hSup
                  | some _ =>
                      simp only [hFO, hFF, hFT, Bool.and_eq_true] at hSup
                      have hObjG := hAgree objectId .object hFO
                      have hFldG := hAgree fieldId fk hFF
                      have hObjC := hEnv.localAgree objectId .object hObjG
                      have hFldC := hEnv.localAgree fieldId fk hFldG
                      have hGetO : getLocal compileCtx objectId = .ok (.localGet objectId, .object) := by
                        simp [getLocal, hObjG]
                      have hGetF : getLocal compileCtx fieldId = .ok (.localGet fieldId, fk) := by
                        simp [getLocal, hFldG]
                      simp only [DirectErasedJumpsCode] at hDirect
                      simp only [collectLocalKindInsertions] at hRaw
                      simp only [collectEffectiveLocalKindUpdates] at hEff
                      simp only [ImpureHygiene.codeBinders] at hHyg
                      obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup.2 hDirect hAgree
                        hRaw hEff hLocUpd hLocJp hHyg
                        (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                        (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                      have hEqI : instrs = [.localGet objectId, .localGet fieldId,
                          .call (.runtime (.scalarSet width offset fk))] ++ rI :=
                        Except.ok.inj (hComp.symm.trans (compileCode_sset hGetO hGetF hRI))
                      subst hEqI
                      rw [opsOk_append] at hOps
                      have h1 := checkInstruction_localGet checkCtx stack? objectId .object hObjC
                      have h2 := checkInstruction_localGet checkCtx (stack?.map (· ++ [.object]))
                        fieldId fk hFldC
                      rw [option_map_append_assoc] at h2
                      simp only [List.cons_append, List.nil_append] at h2
                      have h3 := checkInstruction_call checkCtx stack?
                        (.runtime (.scalarSet width offset fk))
                        (RuntimeOp.scalarSet width offset fk).signature [.object, fk]
                        hOps.1.2.2.1 (stackMatches_refl _)
                      rw [RuntimeOp.signature, Array.toList_empty, option_map_append_nil] at h3
                      have hPre : checkInstructions checkCtx stack?
                          [.localGet objectId, .localGet fieldId,
                           .call (.runtime (.scalarSet width offset fk))] =
                          .ok { fallthrough := stack?, branches := [] } := by
                        rw [checkInstructions_cons, h1]; simp only [Bind.bind, Except.bind, List.nil_append]
                        rw [checkInstructions_cons, h2]; simp only [Bind.bind, Except.bind, List.nil_append]
                        rw [checkInstructions_singleton checkCtx _ _ _ h3]; rfl
                      simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
                      obtain ⟨rFlow, hRChk, hRFall, hRBr⟩ :=
                        checkInstructions_compileCode_ok hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp
                          hHyg
                          (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                          (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                          hScoped.2 hEnv hJoins hResCompat hRI hOps.2
                          (applyOk_append_right hApply) hStack hLabels
                      exact ⟨_, checkInstructions_append checkCtx stack? _ rI _ _ hPre hRChk,
                        hRFall, by simpa using hRBr⟩
          | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64
          | usize | float32 | float => simp [hFO] at hSup
  | .setTag objectId tag continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true, beq_iff_eq] at hSup
      have hObjG := hAgree objectId .object hSup.1.2
      have hObjC := hEnv.localAgree objectId .object hObjG
      have hGetO : getLocal compileCtx objectId = .ok (.localGet objectId, .object) := by
        simp [getLocal, hObjG]
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup.2 hDirect hAgree
        hRaw hEff hLocUpd hLocJp hHyg
        (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
        (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
      have hEqI : instrs = [.localGet objectId, .call (.runtime (.setTag tag))] ++ rI :=
        Except.ok.inj (hComp.symm.trans (compileCode_setTag hGetO hRI))
      subst hEqI
      rw [opsOk_append] at hOps
      have h1 := checkInstruction_localGet checkCtx stack? objectId .object hObjC
      have h2 := checkInstruction_call checkCtx stack? (.runtime (.setTag tag))
        (RuntimeOp.setTag tag).signature [.object] hOps.1.2.1 (stackMatches_refl _)
      rw [RuntimeOp.signature, Array.toList_empty, option_map_append_nil] at h2
      have hPre : checkInstructions checkCtx stack?
          [.localGet objectId, .call (.runtime (.setTag tag))] =
          .ok { fallthrough := stack?, branches := [] } := by
        rw [checkInstructions_cons, h1]; simp only [Bind.bind, Except.bind, List.nil_append]
        rw [checkInstructions_singleton checkCtx _ _ _ h2]; rfl
      simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
      obtain ⟨rFlow, hRChk, hRFall, hRBr⟩ :=
        checkInstructions_compileCode_ok hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp
          hHyg
          (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
          (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
          hScoped.2 hEnv hJoins hResCompat hRI hOps.2 (applyOk_append_right hApply) hStack hLabels
      exact ⟨_, checkInstructions_append checkCtx stack? _ rI _ _ hPre hRChk,
        hRFall, by simpa using hRBr⟩
  | .inc objectId amount check persistent continuation =>
      simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup hDirect hAgree
            hRaw hEff hLocUpd hLocJp hHyg
            (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
            (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
          have hEqI : instrs = rI :=
            Except.ok.inj (hComp.symm.trans (compileCode_inc_persistent hRI))
          subst hEqI
          exact checkInstructions_compileCode_ok hSup hDirect hAgree hRaw hEff hLocUpd hLocJp
            hHyg
            (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
            (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
            hScoped.2 hEnv hJoins hResCompat hRI hOps hApply hStack hLabels
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          cases hFO : findLocalKind? scopedLocals objectId with
          | none => simp [hFO] at hSup
          | some objK =>
              simp only [hFO, Option.any_some] at hSup
              have hObjG := hAgree objectId objK hFO
              have hObjC := hEnv.localAgree objectId objK hObjG
              have hGetO : getLocal compileCtx objectId = .ok (.localGet objectId, objK) := by
                simp [getLocal, hObjG]
              obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup.2 hDirect hAgree
                hRaw hEff hLocUpd hLocJp hHyg
                (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
              have hEqI : instrs = [.localGet objectId, .call (.runtime (.inc amount check))] ++ rI :=
                Except.ok.inj (hComp.symm.trans (compileCode_inc hGetO hRI))
              subst hEqI
              rw [opsOk_append] at hOps
              have h1 := checkInstruction_localGet checkCtx stack? objectId objK hObjC
              have h2 := checkInstruction_call checkCtx stack? (.runtime (.inc amount check))
                (RuntimeOp.inc amount check).signature [objK] hOps.1.2.1
                (stackMatches_singleton (leanCompatible_isObjectLike_tobject hSup.1))
              rw [RuntimeOp.signature, Array.toList_empty, option_map_append_nil] at h2
              have hPre : checkInstructions checkCtx stack?
                  [.localGet objectId, .call (.runtime (.inc amount check))] =
                  .ok { fallthrough := stack?, branches := [] } := by
                rw [checkInstructions_cons, h1]; simp only [Bind.bind, Except.bind, List.nil_append]
                rw [checkInstructions_singleton checkCtx _ _ _ h2]; rfl
              obtain ⟨rFlow, hRChk, hRFall, hRBr⟩ :=
                checkInstructions_compileCode_ok hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp
                  hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                  (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                  hScoped.2 hEnv hJoins hResCompat hRI hOps.2 (applyOk_append_right hApply) hStack hLabels
              exact ⟨_, checkInstructions_append checkCtx stack? _ rI _ _ hPre hRChk,
                hRFall, by simpa using hRBr⟩
  | .dec objectId amount check persistent objectFields? continuation =>
      simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg
      cases persistent with
      | true =>
          simp only [supportedCodeWithJoins, ↓reduceIte] at hSup
          obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup hDirect hAgree
            hRaw hEff hLocUpd hLocJp hHyg
            (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
            (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
          have hEqI : instrs = rI :=
            Except.ok.inj (hComp.symm.trans (compileCode_dec_persistent hRI))
          subst hEqI
          exact checkInstructions_compileCode_ok hSup hDirect hAgree hRaw hEff hLocUpd hLocJp
            hHyg
            (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
            (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
            hScoped.2 hEnv hJoins hResCompat hRI hOps hApply hStack hLabels
      | false =>
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          cases hFO : findLocalKind? scopedLocals objectId with
          | none => simp [hFO] at hSup
          | some objK =>
              simp only [hFO, Option.any_some] at hSup
              have hObjG := hAgree objectId objK hFO
              have hObjC := hEnv.localAgree objectId objK hObjG
              have hGetO : getLocal compileCtx objectId = .ok (.localGet objectId, objK) := by
                simp [getLocal, hObjG]
              obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup.2 hDirect hAgree
                hRaw hEff hLocUpd hLocJp hHyg
                (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
              have hEqI : instrs = [.localGet objectId,
                  .call (.runtime (.dec amount check objectFields?))] ++ rI :=
                Except.ok.inj (hComp.symm.trans (compileCode_dec hGetO hRI))
              subst hEqI
              rw [opsOk_append] at hOps
              have h1 := checkInstruction_localGet checkCtx stack? objectId objK hObjC
              have h2 := checkInstruction_call checkCtx stack?
                (.runtime (.dec amount check objectFields?))
                (RuntimeOp.dec amount check objectFields?).signature [objK] hOps.1.2.1
                (stackMatches_singleton (leanCompatible_isObjectLike_tobject hSup.1))
              rw [RuntimeOp.signature, Array.toList_empty, option_map_append_nil] at h2
              have hPre : checkInstructions checkCtx stack?
                  [.localGet objectId, .call (.runtime (.dec amount check objectFields?))] =
                  .ok { fallthrough := stack?, branches := [] } := by
                rw [checkInstructions_cons, h1]; simp only [Bind.bind, Except.bind, List.nil_append]
                rw [checkInstructions_singleton checkCtx _ _ _ h2]; rfl
              obtain ⟨rFlow, hRChk, hRFall, hRBr⟩ :=
                checkInstructions_compileCode_ok hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp
                  hHyg
                  (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
                  (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
                  hScoped.2 hEnv hJoins hResCompat hRI hOps.2 (applyOk_append_right hApply) hStack hLabels
              exact ⟨_, checkInstructions_append checkCtx stack? _ rI _ _ hPre hRChk,
                hRFall, by simpa using hRBr⟩
  | .del objectId continuation =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true, beq_iff_eq] at hSup
      have hObjG := hAgree objectId .object hSup.1
      have hObjC := hEnv.localAgree objectId .object hObjG
      have hGetO : getLocal compileCtx objectId = .ok (.localGet objectId, .object) := by
        simp [getLocal, hObjG]
      simp only [DirectErasedJumpsCode] at hDirect
      simp only [collectLocalKindInsertions] at hRaw
      simp only [collectEffectiveLocalKindUpdates] at hEff
      simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨rI, hRI, _, _, _⟩ := compileCode_ok_of_supported hSup.2 hDirect hAgree
        hRaw hEff hLocUpd hLocJp hHyg
        (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
        (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
      have hEqI : instrs = [.localGet objectId, .call (.runtime .delete)] ++ rI :=
        Except.ok.inj (hComp.symm.trans (compileCode_delete hGetO hRI))
      subst hEqI
      rw [opsOk_append] at hOps
      have h1 := checkInstruction_localGet checkCtx stack? objectId .object hObjC
      have h2 := checkInstruction_call checkCtx stack? (.runtime .delete)
        RuntimeOp.delete.signature [.object] hOps.1.2.1 (stackMatches_refl _)
      rw [RuntimeOp.signature, Array.toList_empty, option_map_append_nil] at h2
      have hPre : checkInstructions checkCtx stack?
          [.localGet objectId, .call (.runtime .delete)] =
          .ok { fallthrough := stack?, branches := [] } := by
        rw [checkInstructions_cons, h1]; simp only [Bind.bind, Except.bind, List.nil_append]
        rw [checkInstructions_singleton checkCtx _ _ _ h2]; rfl
      simp only [ImpureHygiene.codeScoped, Bool.and_eq_true] at hScoped
      obtain ⟨rFlow, hRChk, hRFall, hRBr⟩ :=
        checkInstructions_compileCode_ok hSup.2 hDirect hAgree hRaw hEff hLocUpd hLocJp
          hHyg
          (fun name hn => hCached name (by rw [HasNullaryFap]; exact hn))
          (fun name target hn hF => hNoErased name target (by rw [HasNullaryFap]; exact hn) hF)
          hScoped.2 hEnv hJoins hResCompat hRI hOps.2 (applyOk_append_right hApply) hStack hLabels
      exact ⟨_, checkInstructions_append checkCtx stack? _ rI _ _ hPre hRChk,
        hRFall, by simpa using hRBr⟩
termination_by sizeOf code
decreasing_by
  all_goals simp_wf <;> try omega
  all_goals first
    | apply directErased_caseAlts_sizeOf_lt
    | apply directErased_funDeclValue_sizeOf_lt

private theorem checkInstructions_compileAlts_ok
    {compileCtx : Context} {checkCtx : CheckContext}
    {scopedLocals : LocalKinds} {expectedResult : Option AbiKind}
    {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts}
    {mode : CaseDiscriminatorMode} {discr : FVarId}
    {scope : ImpureHygiene.Scope} {alts : List (LCNF.Alt .impure)}
    {ins upd : List (FVarId × AbiKind)}
    (hSup : supportedAltsWithJoins compileCtx.program compileCtx.joins scopedLocals expectedResult
      facts sharing mode discr alts = true)
    (hDirect : DirectErasedJumpsAlts compileCtx.program compileCtx.joins scopedLocals alts)
    (hAgree : LocalKindsAgree compileCtx.localKinds scopedLocals)
    (hRaw : collectLocalKindInsertionsAlts alts = .ok ins)
    (hEff : collectEffectiveLocalKindUpdatesAlts compileCtx.program alts = .ok upd)
    (hLocUpd : ∀ x k, (x, k) ∈ upd → findLocalKind? compileCtx.localKinds x = some k)
    (hLocJp : ∀ x k, (x, k) ∈ ins → (∀ u ∈ upd, u.fst.name ≠ x.name) →
      findLocalKind? compileCtx.localKinds x = some k)
    (hHyg : ImpureHygiene.BinderNamesUnique (ImpureHygiene.altsBinders alts))
    (hCached : ∀ name, HasNullaryFapAlts name alts → name ∈ compileCtx.cachedDeclarations)
    (hNoErased : ∀ name target, HasNullaryFapAlts name alts →
      compileCtx.program.findDecl? name = some target →
      effectiveDeclarationResultKind? target ≠ some .erased)
    (hScoped : ImpureHygiene.altsScoped scope alts = true)
    (hEnv : CheckEnvOk compileCtx.program compileCtx checkCtx)
    (hJoins : ∀ j ∈ compileCtx.joins, ∀ p ∈ j.2.params,
      ∃ k, joinParamAbiKind? j.2 p = some k ∧ checkCtx.localKind? p.fvarId = some k)
    (hResCompat : ∀ k, expectedResult = some k →
      ∃ r, checkCtx.function.results = #[r] ∧ k.leanCompatible r = true)
    {stack? : Option OperandStack}
    (hStack : stack? = some [] ∨ stack? = none)
    (hLabels : ∀ j ∈ scope.joins, ∃ tgt, checkCtx.findLabel? j = some tgt ∧
      (stack? = some [] → tgt.stack? = some [])) :
    ∀ alt ∈ alts, ∀ altI, compileCode compileCtx alt.getCode = .ok altI →
      OpsOk checkCtx altI → ApplyOk checkCtx altI →
      ∃ flow, checkInstructions checkCtx stack? altI = .ok flow ∧
        flow.fallthrough = none ∧
        ∀ l ∈ flow.branches, l.name ∈ scope.joins.map (·.name) := by
  match alts with
  | [] => intro _ h; cases h
  | .alt _ _ _ h :: _ => nomatch h
  | .ctorAlt info code :: rest =>
      simp only [collectLocalKindInsertionsAlts, LCNF.Alt.getCode, Bind.bind, Except.bind,
        pure, Except.pure] at hRaw
      cases hAIns : collectLocalKindInsertions code with
      | error _ => simp [hAIns] at hRaw
      | ok aIns =>
          simp only [hAIns] at hRaw
          cases hRIns : collectLocalKindInsertionsAlts rest with
          | error _ => simp [hRIns] at hRaw
          | ok rIns =>
              simp only [hRIns] at hRaw; cases hRaw
              simp only [collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode, Bind.bind,
                Except.bind, pure, Except.pure] at hEff
              cases hAUpd : collectEffectiveLocalKindUpdates compileCtx.program code with
              | error _ => simp [hAUpd] at hEff
              | ok aUpd =>
                  simp only [hAUpd] at hEff
                  cases hRUpd : collectEffectiveLocalKindUpdatesAlts compileCtx.program rest with
                  | error _ => simp [hRUpd] at hEff
                  | ok rUpd =>
                      simp only [hRUpd] at hEff; cases hEff
                      simp only [ImpureHygiene.altsBinders, LCNF.Alt.getCode] at hHyg
                      have ⟨hAHyg, hRHyg, hADisjR⟩ := binderNamesUnique_split_append hHyg
                      have hAInsSub := collectLocalKindInsertions_names_sublist code aIns hAIns
                      have hRInsSub := collectLocalKindInsertionsAlts_names_sublist rest rIns hRIns
                      have hAUpdSub := (collectEffectiveLocalKindUpdates_names_sublist
                        compileCtx.program code aIns aUpd hAIns hAUpd).trans hAInsSub
                      have hRUpdSub := (collectEffectiveLocalKindUpdatesAlts_names_sublist
                        compileCtx.program rest rIns rUpd hRIns hRUpd).trans hRInsSub
                      have hLocJpA : ∀ x k, (x, k) ∈ aIns → (∀ u ∈ aUpd, u.fst.name ≠ x.name) →
                          findLocalKind? compileCtx.localKinds x = some k := by
                        intro x k hx hAv
                        apply hLocJp x k (List.mem_append_left _ hx)
                        intro u hu
                        rcases List.mem_append.mp hu with huA | huR
                        · exact hAv u huA
                        · exact (hADisjR x (hAInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩))
                            u.fst (hRUpdSub.mem (List.mem_map.mpr ⟨u, huR, rfl⟩))).symm
                      have hLocJpR : ∀ x k, (x, k) ∈ rIns → (∀ u ∈ rUpd, u.fst.name ≠ x.name) →
                          findLocalKind? compileCtx.localKinds x = some k := by
                        intro x k hx hAv
                        apply hLocJp x k (List.mem_append_right _ hx)
                        intro u hu
                        rcases List.mem_append.mp hu with huA | huR
                        · exact hADisjR u.fst (hAUpdSub.mem (List.mem_map.mpr ⟨u, huA, rfl⟩))
                            x (hRInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩))
                        · exact hAv u huR
                      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
                      simp only [DirectErasedJumpsAlts] at hDirect
                      simp only [ImpureHygiene.altsScoped, Bool.and_eq_true] at hScoped
                      intro x hx altI hComp hOps hApply
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact checkInstructions_compileCode_ok hSup.1.2 hDirect.1 hAgree
                          hAIns hAUpd (fun x k h => hLocUpd x k (List.mem_append_left _ h))
                          hLocJpA hAHyg
                          (fun name hn => hCached name (by rw [HasNullaryFapAlts]; exact Or.inl hn))
                          (fun name target hn hF =>
                            hNoErased name target (by rw [HasNullaryFapAlts]; exact Or.inl hn) hF)
                          hScoped.1 hEnv hJoins hResCompat hComp hOps hApply hStack hLabels
                      · exact checkInstructions_compileAlts_ok hSup.2 hDirect.2 hAgree
                          hRIns hRUpd (fun x k h => hLocUpd x k (List.mem_append_right _ h))
                          hLocJpR hRHyg
                          (fun name hn => hCached name (by rw [HasNullaryFapAlts]; exact Or.inr hn))
                          (fun name target hn hF =>
                            hNoErased name target (by rw [HasNullaryFapAlts]; exact Or.inr hn) hF)
                          hScoped.2 hEnv hJoins hResCompat hStack hLabels x hx altI hComp hOps hApply
  | .default code :: rest =>
      simp only [collectLocalKindInsertionsAlts, LCNF.Alt.getCode, Bind.bind, Except.bind,
        pure, Except.pure] at hRaw
      cases hAIns : collectLocalKindInsertions code with
      | error _ => simp [hAIns] at hRaw
      | ok aIns =>
          simp only [hAIns] at hRaw
          cases hRIns : collectLocalKindInsertionsAlts rest with
          | error _ => simp [hRIns] at hRaw
          | ok rIns =>
              simp only [hRIns] at hRaw; cases hRaw
              simp only [collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode, Bind.bind,
                Except.bind, pure, Except.pure] at hEff
              cases hAUpd : collectEffectiveLocalKindUpdates compileCtx.program code with
              | error _ => simp [hAUpd] at hEff
              | ok aUpd =>
                  simp only [hAUpd] at hEff
                  cases hRUpd : collectEffectiveLocalKindUpdatesAlts compileCtx.program rest with
                  | error _ => simp [hRUpd] at hEff
                  | ok rUpd =>
                      simp only [hRUpd] at hEff; cases hEff
                      simp only [ImpureHygiene.altsBinders, LCNF.Alt.getCode] at hHyg
                      have ⟨hAHyg, hRHyg, hADisjR⟩ := binderNamesUnique_split_append hHyg
                      have hAInsSub := collectLocalKindInsertions_names_sublist code aIns hAIns
                      have hRInsSub := collectLocalKindInsertionsAlts_names_sublist rest rIns hRIns
                      have hAUpdSub := (collectEffectiveLocalKindUpdates_names_sublist
                        compileCtx.program code aIns aUpd hAIns hAUpd).trans hAInsSub
                      have hRUpdSub := (collectEffectiveLocalKindUpdatesAlts_names_sublist
                        compileCtx.program rest rIns rUpd hRIns hRUpd).trans hRInsSub
                      have hLocJpA : ∀ x k, (x, k) ∈ aIns → (∀ u ∈ aUpd, u.fst.name ≠ x.name) →
                          findLocalKind? compileCtx.localKinds x = some k := by
                        intro x k hx hAv
                        apply hLocJp x k (List.mem_append_left _ hx)
                        intro u hu
                        rcases List.mem_append.mp hu with huA | huR
                        · exact hAv u huA
                        · exact (hADisjR x (hAInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩))
                            u.fst (hRUpdSub.mem (List.mem_map.mpr ⟨u, huR, rfl⟩))).symm
                      have hLocJpR : ∀ x k, (x, k) ∈ rIns → (∀ u ∈ rUpd, u.fst.name ≠ x.name) →
                          findLocalKind? compileCtx.localKinds x = some k := by
                        intro x k hx hAv
                        apply hLocJp x k (List.mem_append_right _ hx)
                        intro u hu
                        rcases List.mem_append.mp hu with huA | huR
                        · exact hADisjR u.fst (hAUpdSub.mem (List.mem_map.mpr ⟨u, huA, rfl⟩))
                            x (hRInsSub.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩))
                        · exact hAv u huR
                      simp only [supportedAltsWithJoins, Bool.and_eq_true] at hSup
                      simp only [DirectErasedJumpsAlts] at hDirect
                      simp only [ImpureHygiene.altsScoped, Bool.and_eq_true] at hScoped
                      intro x hx altI hComp hOps hApply
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact checkInstructions_compileCode_ok hSup.1 hDirect.1 hAgree
                          hAIns hAUpd (fun x k h => hLocUpd x k (List.mem_append_left _ h))
                          hLocJpA hAHyg
                          (fun name hn => hCached name (by rw [HasNullaryFapAlts]; exact Or.inl hn))
                          (fun name target hn hF =>
                            hNoErased name target (by rw [HasNullaryFapAlts]; exact Or.inl hn) hF)
                          hScoped.1 hEnv hJoins hResCompat hComp hOps hApply hStack hLabels
                      · exact checkInstructions_compileAlts_ok hSup.2 hDirect.2 hAgree
                          hRIns hRUpd (fun x k h => hLocUpd x k (List.mem_append_right _ h))
                          hLocJpR hRHyg
                          (fun name hn => hCached name (by rw [HasNullaryFapAlts]; exact Or.inr hn))
                          (fun name target hn hF =>
                            hNoErased name target (by rw [HasNullaryFapAlts]; exact Or.inr hn) hF)
                          hScoped.2 hEnv hJoins hResCompat hStack hLabels x hx altI hComp hOps hApply
termination_by sizeOf alts
decreasing_by
  all_goals simp_wf <;> omega

end

private theorem indexLocalKinds_get?
    (locals : LocalKinds) (initial : Std.HashMap Name AbiKind) (query : FVarId)
    (hUniq : (locals.map fun row => row.fst.name).Nodup) :
    (locals.foldl (fun map row => map.insert row.fst.name row.snd) initial).get? query.name =
      match findLocalKind? locals query with
      | some k => some k
      | none => initial.get? query.name := by
  induction locals generalizing initial with
  | nil => simp [findLocalKind?]
  | cons entry rest ih =>
      obtain ⟨cand, k⟩ := entry
      have hU := List.nodup_cons.mp hUniq
      simp only [List.foldl_cons]
      rw [ih (initial.insert cand.name k) hU.2]
      by_cases hSame : cand.name = query.name
      · have hRestNone : findLocalKind? rest query = none := by
          have go : ∀ l : LocalKinds, (∀ e ∈ l, e.fst.name ≠ query.name) →
              findLocalKind? l query = none := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons e r ihr =>
                intro hA
                have hNe : (e.fst.name == query.name) = false :=
                  beq_eq_false_iff_ne.mpr (hA e List.mem_cons_self)
                simp [findLocalKind?, hNe, ihr fun y hy => hA y (List.mem_cons_of_mem _ hy)]
          exact go rest fun e he hEq =>
            hU.1 (List.mem_map.mpr ⟨e, he, hEq.trans hSame.symm⟩)
        simp [findLocalKind?, hSame, hRestNone]
      · have hNe : (cand.name == query.name) = false := beq_eq_false_iff_ne.mpr hSame
        cases hF : findLocalKind? rest query with
        | some fk => simp [findLocalKind?, hNe, hF]
        | none =>
            simp only [findLocalKind?, hNe, hF]
            rw [Std.HashMap.get?_insert]
            simp [hNe]

private theorem validationContext_localKind?_of_nodup
    (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (x : FVarId)
    (hUniq : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup) :
    (validationContext m.checkIndex m fn).localKind? x =
      findLocalKind? (fn.params.toList ++ fn.locals.toList) x := by
  have hNamesUniq : (((fn.params ++ fn.locals).toList).map fun r => r.fst.name).Nodup := by
    have go : ∀ l : List (FVarId × AbiKind), (l.map Prod.fst).Nodup →
        (l.map fun r => r.fst.name).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons hd tl ih =>
          intro h
          have h' := List.nodup_cons.mp h
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h'.2⟩
          obtain ⟨e, he, hEq⟩ := List.mem_map.mp hm
          have hFv : e.fst = hd.fst := by
            rcases e with ⟨⟨en⟩, _⟩; rcases hd with ⟨⟨hn⟩, _⟩
            dsimp only at hEq; subst hEq; rfl
          exact h'.1 (List.mem_map.mpr ⟨e, he, hFv⟩)
    exact go _ (by simpa [Array.toList_map] using hUniq)
  unfold validationContext CheckContext.localKind?
  dsimp only
  rw [← Array.foldl_toList]
  rw [indexLocalKinds_get? _ _ x hNamesUniq]
  have hEmp : (Std.HashMap.emptyWithCapacity (fn.params ++ fn.locals).size :
      Std.HashMap Name AbiKind).get? x.name = none := by simp
  rw [hEmp, Array.toList_append]
  cases findLocalKind? (fn.params.toList ++ fn.locals.toList) x <;> rfl

private theorem applyFunction_localIds_nodup (program : ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    let fn := applyFunction program targets n
    ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup := by
  dsimp only [applyFunction]
  simp only [Array.map_append, Array.toList_append, Array.toList_map, Array.toList_range,
    List.map_map]
  have hArgs : (List.map (fun i => applyArgId i) (List.range n)).Nodup := by
    exact List.Pairwise.map (fun i => applyArgId i)
      (fun a b (hNe : a ≠ b) hEq => by
        have hNameEq := congrArg FVarId.name hEq
        simp only [applyArgId] at hNameEq
        cases hNameEq
        exact hNe rfl)
      List.nodup_range
  have hTail : ([applyResultId, applyErasedId] : List FVarId).Nodup := by
    simp [applyResultId, applyErasedId]
  have hCloArgs : ([applyClosureId] ++ (List.range n).map applyArgId).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨by simp, hArgs, ?_⟩
    intro a ha b hb hEq
    simp only [List.mem_singleton] at ha; subst ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    have hN := congrArg FVarId.name hEq
    simp [applyClosureId, applyArgId] at hN
  have hDisj : ∀ a ∈ [applyClosureId] ++ (List.range n).map applyArgId,
      ∀ b ∈ [applyResultId, applyErasedId], a ≠ b := by
    intro a ha b hb hEq
    subst hEq
    rcases List.mem_append.mp ha with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1
      simp [applyClosureId, applyResultId, applyErasedId] at hb
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      rcases List.mem_cons.mp hb with hR | hE
      · have hN := congrArg FVarId.name hR; simp [applyArgId, applyResultId] at hN
      · simp only [List.mem_singleton] at hE
        have hN := congrArg FVarId.name hE; simp [applyArgId, applyErasedId] at hN
  simpa [Function.comp_def] using List.nodup_append.mpr ⟨hCloArgs, hTail, hDisj⟩

private theorem findLocalKind?_applyFunction (program : ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    let rows := (applyFunction program targets n).params.toList ++
      (applyFunction program targets n).locals.toList
    findLocalKind? rows applyClosureId = some .tobject ∧
    findLocalKind? rows applyResultId = some .tobject ∧
    findLocalKind? rows applyErasedId = some .erased ∧
    ∀ i, i < n → findLocalKind? rows (applyArgId i) = some .tobject := by
  have hArgList : ∀ (ks : List Nat) (x : FVarId),
      (∀ i ∈ ks, (applyArgId i).name ≠ x.name) →
      findLocalKind? (ks.map fun i => (applyArgId i, AbiKind.tobject)) x = none := by
    intro ks
    induction ks with
    | nil => intro _ _; rfl
    | cons k rest ih =>
        intro x hNe
        have h1 : ((applyArgId k).name == x.name) = false :=
          beq_eq_false_iff_ne.mpr (hNe k List.mem_cons_self)
        simp [findLocalKind?, h1, ih x (fun j hj => hNe j (List.mem_cons_of_mem _ hj))]
  have hArgHit : ∀ (ks : List Nat) (i : Nat), i ∈ ks →
      findLocalKind? (ks.map fun j => (applyArgId j, AbiKind.tobject)) (applyArgId i) =
        some .tobject := by
    intro ks
    induction ks with
    | nil => intro _ h; cases h
    | cons k rest ih =>
        intro i hi
        by_cases hEq : k = i
        · subst hEq; simp [findLocalKind?]
        · have hNe : ((applyArgId k).name == (applyArgId i).name) = false := by
            apply beq_eq_false_iff_ne.mpr
            intro h; simp [applyArgId] at h; exact hEq h
          rcases List.mem_cons.mp hi with rfl | hi
          · exact False.elim (hEq rfl)
          · simp [findLocalKind?, hNe, ih i hi]
  dsimp only [applyFunction]
  rw [Array.toList_append, Array.toList_map, Array.toList_range]
  refine ⟨by simp [findLocalKind?], ?_, ?_, ?_⟩
  · rw [List.append_assoc, findLocalKind?_append,
      show findLocalKind? [(applyClosureId, AbiKind.tobject)] applyResultId = none by
        simp [findLocalKind?, applyClosureId, applyResultId],
      findLocalKind?_append,
      hArgList (List.range n) applyResultId (fun i _ h => by simp [applyArgId, applyResultId] at h)]
    simp [findLocalKind?]
  · rw [List.append_assoc, findLocalKind?_append,
      show findLocalKind? [(applyClosureId, AbiKind.tobject)] applyErasedId = none by
        simp [findLocalKind?, applyClosureId, applyErasedId],
      findLocalKind?_append,
      hArgList (List.range n) applyErasedId (fun i _ h => by simp [applyArgId, applyErasedId] at h)]
    simp [findLocalKind?, applyResultId, applyErasedId]
  · intro i hi
    rw [List.append_assoc, findLocalKind?_append,
      show findLocalKind? [(applyClosureId, AbiKind.tobject)] (applyArgId i) = none by
        simp [findLocalKind?, applyClosureId, applyArgId],
      findLocalKind?_append,
      hArgHit (List.range n) i (List.mem_range.mpr hi)]

private theorem checkInstructions_applyArguments_ok
    {checkCtx : CheckContext} {n : Nat}
    (hArgLoc : ∀ i, i < n → checkCtx.localKind? (applyArgId i) = some .tobject)
    {expected : Array AbiKind} {code : List Instruction} {kinds : Array AbiKind}
    (hLen : expected.size ≤ n)
    (hArgs : applyArguments expected = some (code, kinds))
    (stack? : Option OperandStack) :
    checkInstructions checkCtx stack? code =
      .ok { fallthrough := stack?.map (· ++ kinds.toList), branches := [] } := by
  unfold applyArguments at hArgs
  simp only [Bind.bind, Option.bind, pure] at hArgs
  cases hM : expected.toList.zipIdx.mapM (fun x => applyArgument x.1 x.2) with
  | none => simp [hM] at hArgs
  | some pairs =>
      simp only [hM, Option.some.injEq, Prod.mk.injEq] at hArgs
      rcases hArgs with ⟨rfl, rfl⟩
      have go : ∀ (xs : List (AbiKind × Nat)) (ps : List (Instruction × AbiKind))
          (s : Option OperandStack),
          (∀ x ∈ xs, x.2 < n) →
          xs.mapM (fun x => applyArgument x.1 x.2) = some ps →
          checkInstructions checkCtx s (ps.map Prod.fst) =
            .ok { fallthrough := s.map (· ++ ps.map Prod.snd), branches := [] } := by
        intro xs
        induction xs with
        | nil =>
            intro ps s _ hm
            simp only [List.mapM_nil, pure, Option.some.injEq] at hm
            subst hm; simp [checkInstructions_nil]
        | cons hd tl ih =>
            intro ps s hBound hm
            simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hm
            cases ha : applyArgument hd.1 hd.2 with
            | none => simp [ha] at hm
            | some p =>
                simp only [ha] at hm
                cases hrest : tl.mapM (fun x => applyArgument x.1 x.2) with
                | none => simp [hrest] at hm
                | some rest =>
                    simp only [hrest, Option.some.injEq] at hm
                    subst hm
                    have hOne : checkInstruction checkCtx s p.1 =
                        .ok { fallthrough := s.map (· ++ [p.2]), branches := [] } := by
                      unfold applyArgument at ha
                      split at ha
                      · cases ha
                        exact checkInstruction_i32Const checkCtx s .erased 0 rfl
                      · split at ha
                        · cases ha
                          exact checkInstruction_localGet checkCtx s (applyArgId hd.2) .tobject
                            (hArgLoc hd.2 (hBound hd List.mem_cons_self))
                        · cases ha
                    have hRest := ih rest (s.map (· ++ [p.2]))
                      (fun x hx => hBound x (List.mem_cons_of_mem _ hx)) hrest
                    simp only [List.map_cons, checkInstructions_cons, hOne, Bind.bind,
                      Except.bind, pure, Except.pure, List.nil_append, hRest,
                      option_map_append_assoc, List.cons_append]
      simpa using go expected.toList.zipIdx pairs stack? (fun x hx => by
        have hLt := (List.mem_zipIdx hx).2
        simp only [Nat.zero_add, Array.length_toList] at hLt
        omega) hM

private theorem validateFunction_applyFunction_ok
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hFacts : LoweredModuleFacts program m declared extImports)
    {k : Nat} (hk : k < applyCountOf declared) :
    Fir.Wasm.validateFunction m (applyFunction program program.decls (k + 1)) = .ok () := by
  let n := k + 1
  let fn := applyFunction program program.decls n
  have hAppMem : fn ∈ applyFunctions program program.decls declared := by
    unfold applyFunctions
    dsimp only
    rw [Array.mem_map]
    exact ⟨k, Array.mem_iff_getElem.mpr ⟨k, by simpa [applyCountOf] using hk, by simp⟩, rfl⟩
  have hFnMem : fn ∈ m.functions := by
    rw [hFacts.functionsEq]; exact Array.mem_append_right _ hAppMem
  have hLocNodup := applyFunction_localIds_nodup program program.decls n
  have hLabEmpty := (applyFunction_ops_and_labels program program.decls n).2
  have hLabNodup : (collectLabels fn.body).Nodup := by rw [hLabEmpty]; exact List.nodup_nil
  let checkCtx : CheckContext := validationContext m.checkIndex m fn
  have ⟨hFindClo, hFindRes, hFindEr, hFindArg⟩ :=
    findLocalKind?_applyFunction program program.decls n
  have hClo : checkCtx.localKind? applyClosureId = some .tobject := by
    rw [validationContext_localKind?_of_nodup m fn applyClosureId hLocNodup]; exact hFindClo
  have hRes : checkCtx.localKind? applyResultId = some .tobject := by
    rw [validationContext_localKind?_of_nodup m fn applyResultId hLocNodup]; exact hFindRes
  have hEr : checkCtx.localKind? applyErasedId = some .erased := by
    rw [validationContext_localKind?_of_nodup m fn applyErasedId hLocNodup]; exact hFindEr
  have hArgLoc : ∀ i, i < n → checkCtx.localKind? (applyArgId i) = some .tobject := fun i hi => by
    rw [validationContext_localKind?_of_nodup m fn (applyArgId i) hLocNodup]; exact hFindArg i hi
  let dummyCtx : Context := {
    program, localKinds := [], joins := [], cachedDeclarations := #[], closureCandidates? := none }
  have hEnv : CheckEnvOk program dummyCtx checkCtx := by
    refine ⟨(fun _ _ h => by cases h), ?_, (fun _ _ _ _ h => by cases h), trivial⟩
    intro d' hd'
    obtain ⟨sig, _, hIdx, hPK, hES, hEN⟩ := loweredModule_decl_signature hFacts hd'
    exact ⟨sig, hIdx, hPK, hES, hEN⟩
  have hOpsCheck : OpsOk checkCtx fn.body := by
    apply instrOps_mono.instrsOps_mono _ fn.body (hFacts.fnOpsInModule fn hFnMem)
    intro op hop
    obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp hop
    have hImpMem : runtimeImport i op ∈ m.imports := by
      rw [hFacts.importsEq]
      apply Array.mem_append_left
      apply Array.mem_iff_getElem.mpr
      exact ⟨i, by simpa using hi, by simp [hEq]⟩
    exact checkIndex_runtime_callSignature? m op ⟨runtimeImport i op, hImpMem, rfl⟩
  have hBodyEq : fn.body =
      compileClosureCandidateChain (applyCandidates program program.decls n) ++
        [.localGet applyResultId, .ret] := rfl
  have hOpsSplit := opsOk_append.mp (hBodyEq ▸ hOpsCheck)
  have hRangeArgs : ∀ (taken count : Nat) (s : Option OperandStack),
      taken + count ≤ n →
      checkInstructions checkCtx s
        ((List.range count).map fun i => .localGet (applyArgId (taken + i))) =
        .ok { fallthrough := s.map (· ++ List.replicate count .tobject), branches := [] } := by
    intro taken count
    induction count with
    | zero => intro s _; simp [checkInstructions_nil]
    | succ c ih =>
        intro s hB
        rw [List.range_succ, List.map_append, List.map_singleton]
        have hPre := ih s (by omega)
        have hLast := checkInstruction_localGet checkCtx (s.map (· ++ List.replicate c .tobject))
          (applyArgId (taken + c)) .tobject (hArgLoc (taken + c) (by omega))
        have hAll := checkInstructions_append checkCtx s _ _ _ _ hPre
          (checkInstructions_singleton checkCtx _ _ _ hLast)
        rw [option_map_append_assoc, List.nil_append, ← List.replicate_succ'] at hAll
        exact hAll
  have hCands : ∀ c ∈ applyCandidates program program.decls n,
      OpsOk checkCtx c.1 → OpsOk checkCtx c.2 →
      checkInstructions checkCtx (some []) c.1 =
        .ok { fallthrough := (some []).map (· ++ [.uint32]), branches := [] } ∧
      checkInstructions checkCtx (some []) c.2 =
        .ok { fallthrough := some [], branches := [] } := by
    intro c hc hOM hOB
    unfold applyCandidates at hc
    obtain ⟨target, hTMemL, hMem⟩ := List.mem_flatMap.mp hc
    have hTMem : target ∈ program.decls := Array.mem_toList_iff.mp hTMemL
    cases hPK : declarationParameterKinds? program target with
    | none => simp [hPK] at hMem
    | some paramKinds =>
        simp only [hPK] at hMem
        obtain ⟨fixed, hFixR, hCand⟩ := List.mem_filterMap.mp hMem
        have hFixLt : fixed < paramKinds.size := List.mem_range.mp hFixR
        unfold applyCandidateAt at hCand
        dsimp only at hCand
        simp only [Bind.bind, Option.bind] at hCand
        generalize hTaken : min n (paramKinds.size - fixed) = taken at hCand
        have hExtractLe : (paramKinds.extract fixed (fixed + taken)).size ≤ n := by
          simp only [Array.size_extract]; omega
        cases hArgs : applyArguments (paramKinds.extract fixed (fixed + taken)) with
        | none => simp [hArgs] at hCand
        | some pair =>
            rcases pair with ⟨code, kinds⟩
            simp only [hArgs] at hCand
            have hArgChk : ∀ s, checkInstructions checkCtx s code =
                .ok { fallthrough := s.map (· ++ kinds.toList), branches := [] } :=
              fun s => checkInstructions_applyArguments_ok hArgLoc hExtractLe hArgs s
            by_cases hErCase : ((fixed + taken == paramKinds.size) &&
                (effectiveDeclarationResultKind? target == some .erased)) = true
            · simp only [hErCase, ↓reduceIte] at hCand
              by_cases hLt : taken < n
              · simp [hLt] at hCand
              · simp only [hLt, ↓reduceIte] at hCand
                cases hCC : compileClosureCandidateAt applyErasedId applyClosureId .erased
                    code kinds target paramKinds fixed with
                | none => simp [hCC] at hCand
                | some mb =>
                    rcases mb with ⟨m0, b0⟩
                    simp only [hCC, pure, Option.some.injEq] at hCand
                    subst hCand
                    dsimp only at hOM hOB ⊢
                    rw [opsOk_append] at hOB
                    have ⟨hMChk, hB0Chk⟩ := checkInstructions_compileClosureCandidateAt_ok
                      hEnv hTMem hPK hClo rfl hEr hArgChk hCC hOM hOB.1 (some [])
                    have hConst := checkInstruction_i32Const checkCtx (some []) .tobject 0 rfl
                    have hSet := checkInstruction_localSet checkCtx (some []) applyResultId
                      .tobject .tobject hRes (leanCompatible_refl .tobject)
                    have hTail : checkInstructions checkCtx (some [])
                        [.i32Const .tobject 0, .localSet applyResultId] =
                        .ok { fallthrough := some [], branches := [] } := by
                      rw [checkInstructions_cons, hConst]
                      simp only [Bind.bind, Except.bind, List.nil_append]
                      rw [checkInstructions_singleton checkCtx _ _ _ hSet]; rfl
                    exact ⟨hMChk, by simpa [List.nil_append] using
                      checkInstructions_append checkCtx (some []) b0 _ _ _ hB0Chk hTail⟩
            · simp only [hErCase, Bool.false_eq_true, ↓reduceIte] at hCand
              cases hCC : compileClosureCandidateAt applyResultId applyClosureId .tobject
                  code kinds target paramKinds fixed with
              | none => simp [hCC] at hCand
              | some mb =>
                  rcases mb with ⟨m0, b0⟩
                  simp only [hCC] at hCand
                  by_cases hLt : taken < n
                  · simp only [hLt, ↓reduceIte, pure, Option.some.injEq] at hCand
                    subst hCand
                    dsimp only at hOM hOB ⊢
                    rw [opsOk_append, opsOk_append, opsOk_append] at hOB
                    have ⟨hMChk, hB0Chk⟩ := checkInstructions_compileClosureCandidateAt_ok
                      hEnv hTMem hPK hClo rfl hRes hArgChk hCC hOM hOB.1.1.1 (some [])
                    have hTakenPos : 1 ≤ taken := by omega
                    have hRemPos : 1 ≤ n - taken := by omega
                    have hRemLe : n - taken ≤ applyCountOf declared := by omega
                    have hRemSig : checkCtx.callSignature? (.declaration (applyName (n - taken))) =
                        some (applySignature (n - taken)) :=
                      loweredModule_apply_signature hFacts hRemPos hRemLe
                    have hGetR := checkInstruction_localGet checkCtx (some []) applyResultId .tobject hRes
                    have hGetArgs := hRangeArgs taken (n - taken) (some [.tobject]) (by omega)
                    have hSigParams : (applySignature (n - taken)).params.toList =
                        .tobject :: List.replicate (n - taken) .tobject := by
                      unfold applySignature; simp [Array.toList_append]
                    have hCall : checkInstruction checkCtx
                        (some (.tobject :: List.replicate (n - taken) .tobject))
                        (.call (.declaration (applyName (n - taken)))) =
                        .ok { fallthrough := some (applySignature (n - taken)).results.toList, branches := [] } := by
                      simpa using checkInstruction_call checkCtx (some [])
                        (.declaration (applyName (n - taken))) (applySignature (n - taken))
                        (.tobject :: List.replicate (n - taken) .tobject) hRemSig
                        (by rw [hSigParams]; exact stackMatches_refl _)
                    have hSet : checkInstruction checkCtx (some [.tobject])
                        (.localSet applyResultId) =
                        .ok { fallthrough := some [], branches := [] } := by
                      simpa using checkInstruction_localSet checkCtx (some []) applyResultId
                        .tobject .tobject hRes (leanCompatible_refl .tobject)
                    have hStep1 := checkInstructions_append checkCtx (some []) b0 [.localGet applyResultId] _ _
                      hB0Chk (checkInstructions_singleton checkCtx _ _ _ hGetR)
                    have hStep2 := checkInstructions_append checkCtx (some []) _ _ _ _ hStep1 hGetArgs
                    have hTail : checkInstructions checkCtx
                        (some (.tobject :: List.replicate (n - taken) .tobject))
                        [.call (.declaration (applyName (n - taken))), .localSet applyResultId] =
                        .ok { fallthrough := some [], branches := [] } := by
                      rw [checkInstructions_cons, hCall]
                      simp only [applySignature, array_toList_singleton, Bind.bind, Except.bind,
                        List.nil_append]
                      rw [checkInstructions_singleton checkCtx _ _ _ hSet]; rfl
                    have hStep3 := checkInstructions_append checkCtx (some []) _ _ _ _ hStep2 hTail
                    exact ⟨hMChk, by simpa [List.nil_append] using hStep3⟩
                  · simp only [hLt, ↓reduceIte, pure, Option.some.injEq] at hCand
                    subst hCand
                    exact checkInstructions_compileClosureCandidateAt_ok
                      hEnv hTMem hPK hClo rfl hRes hArgChk hCC hOM hOB (some [])
  obtain ⟨flChain, hChainChk, hChainEq⟩ :=
    checkInstructions_compileClosureCandidateChain_ok (applyCandidates program program.decls n)
      (some []) hCands hOpsSplit.1
  have hRetSeq : checkInstructions checkCtx flChain [.localGet applyResultId, .ret] =
      .ok { fallthrough := none, branches := [] } := by
    have hGet := checkInstruction_localGet checkCtx flChain applyResultId .tobject hRes
    have hRet : checkInstruction checkCtx (flChain.map (· ++ [.tobject])) .ret =
        .ok { fallthrough := none, branches := [] } := by
      rw [symbolicValidatorReturn]
      rcases hChainEq with rfl | rfl
      · simp [checkCtx, validationContext, fn, applyFunction, stackMatches_singleton (leanCompatible_refl .tobject)]
      · rfl
    rw [checkInstructions_cons, hGet]
    simp only [Bind.bind, Except.bind, List.nil_append]
    rw [checkInstructions_singleton checkCtx _ _ _ hRet]; rfl
  have hFull := checkInstructions_append checkCtx (some [])
    (compileClosureCandidateChain (applyCandidates program program.decls n))
    [.localGet applyResultId, .ret] _ _ hChainChk hRetSeq
  exact validateFunction_ok_of_nodup m fn hLocNodup hLabNodup
    { fallthrough := none, branches := [] } (by simpa [hBodyEq] using hFull) rfl
    (fun _ h => by cases h)

private theorem validateFunction_ok_of_lower
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    {declared : Array Fir.Wasm.Function} {extImports : Array Fir.Wasm.Import}
    (hSup : WasmSupported program)
    (hNoErased : NoErasedCachedCalls program)
    (hDirect : DirectErasedJumpsProgram program)
    (hFacts : LoweredModuleFacts program m declared extImports)
    {fn : Fir.Wasm.Function} (hFnMem : fn ∈ m.functions) :
    Fir.Wasm.validateFunction m fn = .ok () := by
  have hSplit := Array.mem_append.mp (hFacts.functionsEq ▸ hFnMem)
  rcases hSplit with hDeclMem | hAppMem
  · obtain ⟨d, hdMem, code, hVal, hLowD, _, _, hResSome, _, hLabNodup⟩ :=
      hFacts.declaredFromDecl fn hDeclMem
    have hLocNodup := Coverage.lowerDecl_supported_code_localIds_nodup hSup hdMem hVal hLowD
    obtain ⟨params, collected, refined, body, results, hParams, hCollect, hRefine, hBody,
        _, _, hFnParams, _, hFnLocals, hFnBody⟩ :=
      Coverage.lowerDecl_code_success_fields hVal hLowD
    have hSupD : supportedDecl program d = true := by
      simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
      exact (Array.all_eq_true'.mp hSup.1.1) d hdMem
    simp only [supportedDecl, Bool.and_eq_true] at hSupD
    have hHygD := hSupD.1
    have hSupBody := hSupD.2.2
    rw [hVal] at hSupBody
    cases hSP : addSupportedDeclarationParams? program d with
    | none => simp [hSP] at hSupBody
    | some pLocals =>
        simp only [hSP, supportedCode] at hSupBody
        have hAllUniq := declHygienic_to_binderNamesUnique hVal hHygD
        have ⟨hParamHyg, hHygCode, hPDisjC⟩ := binderNamesUnique_split_append hAllUniq
        obtain ⟨hAddP, ⟨_, _, hPFst, _⟩, _⟩ := addDeclarationParams_of_supported hSP hParamHyg
        have hParamsEq : params = pLocals := Except.ok.inj (hParams.symm.trans hAddP)
        subst hParamsEq
        obtain ⟨⟨ins, hIns⟩, ⟨upd, hUpd⟩⟩ :=
          collectLocals_and_effective_of_supported program [] params
            (effectiveDeclarationResultKind? d) [] [] code hSupBody
        have hColEq : collected = applyLocalKindInsertions [] ins := by
          have hC0 : collectLocals [] code = .ok (applyLocalKindInsertions [] ins) := by
            simp [collectLocals, hIns, Bind.bind, Except.bind, pure, Except.pure]
          exact Except.ok.inj (hCollect.symm.trans hC0)
        have hRefEq : refined = applyEffectiveLocalKindUpdates collected upd := by
          have hR0 : refineNamedCallLocalKinds program collected code =
              .ok (applyEffectiveLocalKindUpdates collected upd) := by
            simp [refineNamedCallLocalKinds, hUpd, Bind.bind, Except.bind, pure, Except.pure]
          exact Except.ok.inj (hRefine.symm.trans hR0)
        have hPNamesEq : params.reverse.map Prod.fst = ImpureHygiene.paramIds d.params := by
          simpa [ImpureHygiene.paramIds] using hPFst
        have hPLocalsNamesNodup : (params.map fun row => row.fst.name).Nodup := by
          have hPN : (params.reverse.map fun row => row.fst.name).Nodup := by
            have h1 := List.Pairwise.map (fun x : FVarId => x.name) (fun _ _ h => h) hParamHyg
            rw [← hPNamesEq, List.map_map] at h1
            exact h1
          have h2 := List.pairwise_reverse.mpr (hPN.imp fun h => h.symm)
          rw [← List.map_reverse] at h2
          simpa [List.Nodup] using h2
        have hAgree : LocalKindsAgree (params.reverse ++ refined.reverse) params := by
          intro x k hx
          rw [findLocalKind?_append, findLocalKind?_reverse_of_names_nodup params x hPLocalsNamesNodup, hx]
        have hCross : ∀ row ∈ params, ∀ b ∈ ImpureHygiene.codeBinders code, row.fst.name ≠ b.name := by
          intro row hRow b hb
          have hInP : row.fst ∈ ImpureHygiene.paramIds d.params := by
            rw [← hPNamesEq]
            exact List.mem_map.mpr ⟨row, List.mem_reverse.mpr hRow, rfl⟩
          exact hPDisjC row.fst hInP b hb
        have ⟨hLocUpd, hLocJp⟩ :=
          declLocalKinds_of_refined params collected refined code ins upd hIns hUpd hColEq hRefEq
            hCross hHygCode
        have hScopedCode : ImpureHygiene.codeScoped
            { vars := ImpureHygiene.paramIds d.params, joins := [] } code = true := by
          simp only [ImpureHygiene.declHygienic, hVal, Bool.and_eq_true] at hHygD
          exact hHygD.2
        have hDirectCode : DirectErasedJumpsCode program [] params code := by
          have hD := hDirect d hdMem
          rw [hVal] at hD
          exact hD params hSP
        let compileCtx : Context := {
          program
          localKinds := params.reverse ++ refined.reverse
          joins := []
          cachedDeclarations := m.initializers
          closureCandidates? := none }
        let checkCtx : CheckContext := validationContext m.checkIndex m fn
        have hRowsEq : fn.params.toList ++ fn.locals.toList = params.reverse ++ refined.reverse := by
          simp [hFnParams, hFnLocals]
        have hEnv : CheckEnvOk program compileCtx checkCtx := by
          refine ⟨?_, ?_, ?_, trivial⟩
          · intro x k hx
            rw [validationContext_localKind?_of_nodup m fn x hLocNodup, hRowsEq]
            exact hx
          · intro d' hd'
            obtain ⟨sig, _, hIdx, hPK, hES, hEN⟩ := loweredModule_decl_signature hFacts hd'
            exact ⟨sig, hIdx, hPK, hES, hEN⟩
          · intro idx name target k hCI hFind hEff
            exact globalKinds_cache_of_lower hSup hFacts hCI hFind hEff
        have hOpsCheck : OpsOk checkCtx fn.body := by
          apply instrOps_mono.instrsOps_mono _ fn.body (hFacts.fnOpsInModule fn hFnMem)
          intro op hop
          obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp hop
          have hImpMem : runtimeImport i op ∈ m.imports := by
            rw [hFacts.importsEq]
            apply Array.mem_append_left
            apply Array.mem_iff_getElem.mpr
            exact ⟨i, by simpa using hi, by simp [hEq]⟩
          exact checkIndex_runtime_callSignature? m op ⟨runtimeImport i op, hImpMem, rfl⟩
        have hApplyCheck : ApplyOk checkCtx fn.body := by
          intro n hPos hLe
          exact loweredModule_apply_signature hFacts hPos
            (Nat.le_trans hLe (applyCountCode_foldl_ge declared hDeclMem))
        have hResCompat : ∀ k, effectiveDeclarationResultKind? d = some k →
            ∃ r, checkCtx.function.results = #[r] ∧ k.leanCompatible r = true := by
          intro k hk
          exact ⟨k, hResSome k hk, leanCompatible_refl k⟩
        have hCached : ∀ name, HasNullaryFap name code → name ∈ compileCtx.cachedDeclarations := by
          intro name hn
          dsimp only [compileCtx]
          rw [hFacts.initsEq]
          exact (cachedDeclarationNames_spec program).1 name |>.mpr ⟨d, hdMem, code, hVal, hn⟩
        have hNoEr : ∀ name target, HasNullaryFap name code →
            program.findDecl? name = some target →
            effectiveDeclarationResultKind? target ≠ some .erased :=
          fun name target hn hFind =>
            hNoErased name (by rw [← hFacts.initsEq]; exact hCached name hn) target hFind
        obtain ⟨flow, hChk, hFall, hBr⟩ :=
          checkInstructions_compileCode_ok (compileCtx := compileCtx) (checkCtx := checkCtx)
            (scope := { vars := ImpureHygiene.paramIds d.params, joins := [] })
            hSupBody hDirectCode hAgree hIns hUpd hLocUpd hLocJp hHygCode
            hCached hNoEr hScopedCode hEnv (fun _ h => by cases h) hResCompat
            (hFnBody ▸ hBody) hOpsCheck hApplyCheck (Or.inl rfl) (fun _ h => by cases h)
        have hNoBr : flow.branches.head? = none := by
          cases hB : flow.branches with
          | nil => rfl
          | cons b _ =>
              have hM := hBr b (by rw [hB]; exact List.mem_cons_self)
              simp at hM
        exact validateFunction_ok_of_nodup m fn hLocNodup hLabNodup flow hChk hNoBr
          (fun _ h => by rw [hFall] at h; cases h)
  · unfold applyFunctions at hAppMem
    dsimp only at hAppMem
    obtain ⟨k, hkMem, rfl⟩ := Array.mem_map.mp hAppMem
    have hkLt : k < applyCountOf declared := by
      obtain ⟨j, hj, hEq⟩ := Array.mem_iff_getElem.mp hkMem
      simp only [Array.getElem_range] at hEq
      subst hEq
      simpa [applyCountOf] using hj
    exact validateFunction_applyFunction_ok hFacts hkLt

/-! ## Section 6: Public General Lowering, Validation, and Tail-Call Coverage Theorems -/

/-- Every `WasmSupported`, name-unique program whose lowering succeeds produces
a symbolic Wasm module accepted by `Fir.Wasm.validateModule` (including all
generated apply functions). -/
theorem validateModule_ok_of_lower
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    (hSup : WasmSupported program)
    (hNames : program.NamesUnique)
    (hLow : Fir.Wasm.lower program = .ok m) :
    Fir.Wasm.validateModule m = .ok () := by
  have hNoErased := noErasedCachedCalls_of_wasmSupported hSup
  have hDirect := directErasedJumpsProgram_of_wasmSupported hSup
  obtain ⟨declared, extImports, hFacts⟩ :=
    loweredModuleFacts_of_lower hSup hNames hNoErased hDirect hLow
  exact validateModule_ok_of_parts
    (validateModuleShape_ok_of_lower hSup hFacts)
    (lazyCacheInitializersValid_of_lower hSup hFacts)
    (fun fn hfn => validateFunction_ok_of_lower hSup hNoErased hDirect hFacts hfn)

/-- End-to-end symbolic lowering, validation, and checked tail-call elimination
coverage for every `WasmSupported`, name-unique program. -/
theorem lowerWithTailCalls_ok_of_supported
    {program : ImpureProgram}
    (hSup : WasmSupported program)
    (hNames : program.NamesUnique) :
    ∃ raw lowered,
      Fir.Wasm.lower program = .ok raw ∧
      Fir.Wasm.validateModule raw = .ok () ∧
      Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered ∧
      Fir.Wasm.validateModule lowered = .ok () := by
  obtain ⟨raw, hLow⟩ := lower_ok_of_supported hSup
  have hValRaw := validateModule_ok_of_lower hSup hNames hLow
  have hTail := Coverage.lowerWithTailCalls_eq_of_valid hLow hValRaw
  exact ⟨raw, _, hLow, hValRaw, hTail, Coverage.validateModule_of_lowerWithTailCalls_success hTail⟩

/-- Unconditional end-to-end symbolic lowering, validation, and checked
tail-call elimination coverage for any `Accepted` and `SupportedEntries` module. -/
theorem lowerWithTailCalls_ok_of_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries) :
    ∃ raw lowered,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Wasm.validateModule raw = .ok () ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.validateModule lowered = .ok () :=
  lowerWithTailCalls_ok_of_supported hSup.1 (Coverage.accepted_program_names_unique hAcc)

end Fir.Compiler.GeneralCoverage
