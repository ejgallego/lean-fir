import Fir.Compiler.GeneralCoverage
import Fir.Wasm.Examples

/-!
# Counterexample programs for `GeneralCoverage`

Three accepted programs that `WasmSupported` must reject, because
`Fir.Wasm.lower` fails on them. The proofs run the ownership checker and the
lowering on concrete programs in the kernel.

This file is not a Lean module. The computations go through definitions that
Lean core hides from modules, such as the comparison of names. Do not import
it from a module.
-/

namespace Fir.Compiler.GeneralCoverage

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.Coverage Fir.Wasm

/-! ### Formal counterexamples for the three `WasmSupported` vs `lower` gaps -/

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
  refine .of_tier1 ?_ (by decide +kernel)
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
  have hNames : erasedCachedProgram.decls.all (fun decl => (applyArity? decl.name).isNone) = true := by
    decide +kernel
  simp only [hApp, Array.append_empty, hNames, ↓reduceIte]
  have hOps : collectRuntimeOps fs = #[.cacheSet `deadConst .erased] := by
    simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fs,
      Std.HashSet.contains_emptyWithCapacity]
  rw [hOps]
  have hAdd : addDeclaredCacheOps #[`deadConst] fs #[.cacheSet `deadConst .erased] =
      #[.cacheSet `deadConst .erased] := rfl
  rw [hAdd]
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
  refine .of_tier1 ?_ (by decide +kernel)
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
  refine .of_tier1 ?_ (by decide +kernel)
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
      applyCollisionProgram.decls.all (fun decl => (applyArity? decl.name).isNone) = false := by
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

/-! ### Executable validation without local closure provenance -/

open Fir.LeanIR.InterpreterExamples

-- The returned default is a closure. The call consumes the message, then
-- the caller drops its reference and applies the returned reference.
private def throughPanic : ImpureProgram :=
  { decls := #[{ abiClosureFirstDecl with value := .code (.dec y 1 true false none (.return x)) },
      decl `panicCore #[param x erasedType, { param y tobjectType with borrow := true },
        param z objType] tobjectType (.extern { entries := [.opaque] }),
      decl `main #[param p objType, param x tobjectType, param y tobjectType] tobjectType (.code <|
        .let (letDecl c objType (.pap `abiClosureFirst #[.fvar x])) <|
        .let (letDecl u tobjectType (.fap `panicCore #[.erased, .fvar c, .fvar p])) <|
        .dec c 1 false false none <|
        .let (letDecl r tobjectType (.fvar u #[.fvar y])) <|
        .return r)] }

private def oversizedReuse : ImpureProgram :=
  { decls := #[decl `main #[] tobjectType (.code <|
      .let (letDecl x tobjectType (.lit (.nat 70))) <|
      .let (letDecl p objType (.ctor { pairInfo with size := 1 } #[.fvar x])) <|
      .let (letDecl r objType (.reset 1 p)) <|
      .let (letDecl z objType
        (.reuse r { pairInfo with size := 3 } false #[.fvar x, .fvar x, .fvar x])) <|
      .return z)] }

private def validatedLowering (p : ImpureProgram) : Bool :=
  match lowerSupported p with
  | .error _ => false
  | .ok m => (validateModule m).isOk

#guard validatedLowering dictionaryPureUnderApplyProgram
#guard !closureFlowSafeProgram dictionaryPureUnderApplyProgram
#guard validatedLowering abiClosureOversaturatedProgram
#guard !closureFlowSafeProgram abiClosureOversaturatedProgram
#guard match lowerSupported abiClosureOversaturatedProgram with
  | .ok m => m.functions.any (·.name == applyName 2) &&
    m.functions.any fun f => f.name == `main && Instruction.applyCountCode f.body == 2
  | _ => false
#guard validatedLowering throughPanic
#guard !closureFlowSafeProgram throughPanic
#guard !(validateSupported scalarClosureCallProgram).isOk
#guard !(validateSupported unsupportedTypeProgram).isOk
#guard !(validateSupported erasedCachedProgram).isOk
#guard !(validateSupported fvarErasedJumpProgram).isOk
#guard !(validateSupported applyCollisionProgram).isOk
#guard validatedLowering abiResetReuseProgram
#guard oversizedReuse.decls.all (supportedDecl oversizedReuse)
#guard !reuseCapacitySafeProgram oversizedReuse
#guard !(validateSupported oversizedReuse).isOk

#guard (Contract.compileBinaryArtifact throughPanic #[`main]).isOk
#guard (Contract.compileBinaryArtifact abiClosureOversaturatedProgram #[`main]).isOk
#guard (Contract.compileBinaryArtifact dictionaryPureUnderApplyProgram #[`dictionaryPureApply]).isOk

private def checkPanic := Spec.Module.ofProgram throughPanic (metadata := fun _ => {})

-- Strict inclusion even after intersecting with Accepted and requiring a
-- real, resident-only binary export. The conclusion concerns admission.
set_option maxHeartbeats 2000000 in
example : Contract.Accepted checkPanic `main ∧ ValidatedBinary throughPanic #[`main] ∧
    ¬ WasmSupported throughPanic := by
  have acc : Contract.Accepted checkPanic `main := by
    refine ⟨?_, Unrefined.unrefined_of_program (by decide_cbv)⟩
    have typed : Spec.checkModule .bits32 checkPanic = true := by cbv
    unfold Spec.checkTier1Wide
    cases checked : Spec.checkTier1Closures .bits32 checkPanic `main with
    | ok => rfl
    | error =>
      simp only [typed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have cert : (Spec.RC.certifyClosures true .bits32 checkPanic `main).isOk = true := by
        decide +kernel
      cases h : Spec.RC.certifyClosures true .bits32 checkPanic `main with
      | ok => rfl
      | error => simp [h, Except.isOk, Except.toBool] at cert
  refine ⟨acc, ⟨⟨?_, by decide, ?_⟩, ?_⟩, ?_⟩
  · exact (validated_iff _).mpr (by cbv)
  · intro e he
    simp at he
    subst e
    exact ⟨throughPanic.decls[2], by simp [throughPanic], rfl, _, rfl⟩
  · intro d hd attr v
    simp only [throughPanic, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · cases v
    · decide +kernel
    · cases v
  · intro h
    simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at h
    have no : closureFlowSafeProgram throughPanic = false := by decide +kernel
    exact Bool.false_ne_true (no.symm.trans h.1.2)

end Fir.Compiler.GeneralCoverage
