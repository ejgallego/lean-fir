import Lean.Elab.Command
import Fir.Compiler.EncodeCoverage
import Fir.Wasm.InstructionLaws
import Fir.Wasm.Emit.ResidentPanicReport
import Fir.Wasm.Emit.ResidentLinker
import Fir.Wasm.Emit.ResidentDeadCode
import Fir.Wasm.Emit.ResidentCallSite
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Fir.Compiler.LinkCoverage.Regressions
import Fir.Compiler.LinkCoverage.CallSites

/-!
# Stage 4 of `Covers (binaryBackend)`: Resident Linker, Panic-Report & Dead-Code Coverage

This module audits and proves the resident-linking stage of
`Fir.Compiler.Contract.compileBinaryArtifact` (`ResidentPanicReport.link`,
`ResidentLinker.linkModule`, `ResidentDeadCode.pruneToExports`,
`ResidentPanicReport.installFunctions` / `installBounds` / `reserveRange`)
purely within `Fir/` (zero `FirTalos` imports):

1. **Part 1 — Regression cases for `Covers (binaryBackend)`:**
   Checks source admission, helper generation and name separation for the
   programs that exposed the four original gaps.
   - `probeNameCounterexample_fixed` (FIXED regression for
     `bugs/FIR-BUG-wasm-none-binary-linker-rewrite-probe-name.md`):
     `Symbol.binaryPlain` now escapes `"_fir_"` names, so
     `_fir_resident_link_rewrite_probe` links and compiles cleanly;
   - `bigOprojCounterexample_rejected`, `bigSprojCounterexample_rejected`,
     `bigOsetCounterexample_rejected`, & `bigSsetCounterexample_rejected`
     (FIXED regressions for `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
     `WasmSupported` now rejects `.oproj`/`.sproj`/`.oset`/`.sset` byte offsets
     `≥ UInt32.size`;
   - `reserveLocals_ok_of_prepared`, `reserveLocals_available_ok_of_prepared`, &
     `reservedLocalCounterexample_fixed` (FIXED regressions for
     `bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md`):
     `BinaryNames.prepare` now escapes `_fir_` and `inline` local `FVarId`s so
     `ResidentCallSite.reserveLocals` never fails with `Error.reservedLocal`;
   - `constructorField_helpers` proves the selector, name and ABI obligations
     for all six constructor field operations. The two USize examples check
     the full compiler including import closure and encoding.
2. **Part 2 — General Link-Boundary & Pre-Step Coverage:**
   Proves `place_floorReportBytes_empty`, `validatePolicy_closedApplicationAvailable_ok`,
   `sourceTailCalls_closedApplicationAvailable_ok`, `linkModule_postconditions_of_ok`,
   `link_postconditions_of_ok`, `compileBinaryArtifact_of_link_ok`,
   `installFunctions_ok_of_prepared`, `route_after_installFunctions_ok`, and
   `validateRewrites_closedApplicationAvailable_ok`.
3. **Part 3 — General Dead-Code Pruning & Panic-Report Finalization Coverage:**
   Proves `pruneToExports_ok_of_closed_noInit_valid` and
   `reserveRange_ok_of_linked_noBounds`.
4. **Part 4 — Constructive End-to-End `compileBinaryArtifact` Coverage:**
   Proves `compileBinaryArtifact_ok_of_closed_scalar_accepted` constructively
   through the entire `lowerWithTailCalls → BinaryNames.prepare →
   ResidentPanicReport.link → encode → compileBinaryArtifact` pipeline for every
   multi-function, recursive, runtime-op-free `Accepted ∧ binaryBackend.Supported`
   program (discharging `validateModule = .ok ()`, `memory.isSome`,
   `runtimeOperations.isEmpty`, `imports = #[]`, and export/definition readiness).
-/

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

/-- **Positive Regression (Gap 3 FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md`):**
With `BinaryNames.prepare` escaping `_fir_` and `inline` local `FVarId`s,
`reservedLocalCounterexampleModule` (whose parameter is `⟨`_fir_inline_getTag_object⟩`)
now passes `ResidentCallSite.reserveLocals`, links cleanly through `ResidentPanicReport.link`,
and compiles cleanly through `compileBinaryArtifact`. -/
theorem reservedLocalCounterexample_fixed {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted reservedLocalCounterexampleModule `main ∧
    (binaryBackend lookupExport).Supported reservedLocalCounterexampleModule.program #[`main] ∧
    (∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls reservedLocalCounterexampleModule.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare source)
          (#[`main].map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      binaryName `main ∈ linked.exports) ∧
    ((∃ art : BinaryArtifact,
        compileBinaryArtifact reservedLocalCounterexampleModule.program #[`main] = .ok art ∧
        Fir.Wasm.validateModule art.linked = .ok () ∧
        binaryName `main ∈ art.linked.exports) ∨
      ∃ n, compileBinaryArtifact reservedLocalCounterexampleModule.program #[`main] =
        .error (binaryTooLargeError n)) := by
  have ⟨hAcc, hWasmSup⟩ := reservedLocalCounterexample_accepted
  have hSupEntries : SupportedEntries reservedLocalCounterexampleModule.program #[`main] := by
    refine ⟨hWasmSup, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨reservedLocalCounterexampleDecl,
      by simp [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram],
      rfl, _, rfl⟩
  have hResExt : ∀ d ∈ reservedLocalCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → residentExtern d = true := by
    intro d hd attr hExt
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hNoPanic : ∀ d ∈ reservedLocalCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → Spec.isPanicCore d.name attr = false := by
    intro d hd attr hExt
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hSup : (binaryBackend lookupExport).Supported reservedLocalCounterexampleModule.program #[`main] :=
    ⟨validatedEntries_of_supported hSupEntries, hResExt⟩
  have hNoErased : NoErasedCachedCalls reservedLocalCounterexampleModule.program := by
    intro d hd _ _
    have hCache : cachedDeclarationNames reservedLocalCounterexampleProgram = #[] := by decide +kernel
    change d ∈ cachedDeclarationNames reservedLocalCounterexampleProgram at hd
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram reservedLocalCounterexampleModule.program := by
    intro d hd
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode, DirectErasedJumpsAlts, LCNF.Cases.alts]
    constructor
    · split <;> trivial
    · split <;> trivial
  have hNoApply : NoApplyNameCollision reservedLocalCounterexampleModule.program := by
    intro d hd
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; rfl
  obtain ⟨raw, lowered, installed, _, hLow, hTail, hInst, hValI, _, _, _, _⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc (Fir.Compiler.validatedEntries_of_supported hSupEntries) hResExt hNoPanic hNoErased hDirect hNoApply
  let xRaw : FVarId := ⟨`_fir_inline_getTag_object⟩
  let xEsc : FVarId := binaryLocalName xRaw
  let fn : Function := {
    name := `main
    params := #[(xRaw, .tobject)]
    results := #[.uint32]
    locals := #[(⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32)]
    body := [
      .localGet xRaw,
      .call (.runtime .getTag),
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
  let rawC : Fir.Wasm.Module := {
    imports := #[Fir.Wasm.runtimeImport 0 .getTag]
    functions := #[fn]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[.getTag] }
  have hLowC : Fir.Wasm.lower reservedLocalCounterexampleModule.program = .ok rawC := by
    change Fir.Wasm.lower reservedLocalCounterexampleProgram = .ok rawC
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates reservedLocalCounterexampleProgram #[] none
          reservedLocalCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq
          (code := .cases ⟨`Bool, LCNF.ImpureType.uint32, xRaw, #[
            .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩
              (.let { fvarId := ⟨`r0⟩, binderName := `r0, type := LCNF.ImpureType.uint32,
                      value := .lit (.uint32 0) } (.return ⟨`r0⟩)),
            .default
              (.let { fvarId := ⟨`r1⟩, binderName := `r1, type := LCNF.ImpureType.uint32,
                      value := .lit (.uint32 1) } (.return ⟨`r1⟩))]⟩)
          (params := [(xRaw, .tobject)])
          (collected := [(⟨`r1⟩, .uint32), (⟨`r0⟩, .uint32)])
          (refined := [(⟨`r1⟩, .uint32), (⟨`r0⟩, .uint32)])
          (resKind := .uint32)
          rfl
          (by have hCK : checkedAbiKind? LCNF.ImpureType.tobject = .ok (some AbiKind.tobject) := rfl
              have hNErased : erasedOnlyParameter reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
                  { fvarId := xRaw, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } = false := by
                simp [erasedOnlyParameter, fvarUsesOnlyAtErasedParameters, lwFvarUsesOnlyAux,
                  reservedLocalCounterexampleDecl, LCNF.Cases.discr, sameFVar, xRaw]
              have hDPK : checkedDeclarationParamKind reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
                  { fvarId := xRaw, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } =
                  .ok .tobject := by
                unfold checkedDeclarationParamKind
                simp [hCK, hNErased, Bind.bind, Except.bind, pure, Except.pure]
              unfold addDeclarationParams
              rw [← Array.foldlM_toList]
              rw [show reservedLocalCounterexampleDecl.params.toList =
                [{ fvarId := xRaw, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true }] from rfl]
              simp [hDPK, insertLocal, Bind.bind, Except.bind, pure, Except.pure])
          (by
            have h1 : checkedAbiKind LCNF.ImpureType.uint32 = .ok .uint32 := rfl
            simp only [collectLocals, collectLocalKindInsertions, LCNF.Cases.alts,
              collectLocalKindInsertionsAlts, LCNF.Alt.getCode,
              applyLocalKindInsertions, letValueKind, h1, Bind.bind, Except.bind, pure, Except.pure]
            rfl)
          (by
            simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates, LCNF.Cases.alts,
              collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode,
              applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure]; rfl)
          (by unfold compileCode finishCompileResult
              rw [compileCodeCore.eq_def]
              simp only [LCNF.Cases.alts, LCNF.Cases.discr,
                compileCaseFallbackWithM, compileCaseChainWithM, isDefaultAlt, List.find?,
                caseTagTest, caseTagEq, caseConstructorTagFits,
                Bind.bind, pure, List.reverse]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames reservedLocalCounterexampleProgram = #[] := by decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([reservedLocalCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([reservedLocalCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, reservedLocalCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      obtain rfl : f = reservedLocalCounterexampleDecl := by simpa [reservedLocalCounterexampleProgram] using hf
      decide +kernel
    · intro o ho
      have hOps1 : collectRuntimeOps #[fn] = #[.getTag] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn]
      have hApp0 : applyFunctions reservedLocalCounterexampleProgram reservedLocalCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, Instruction.applyCountCode, Instruction.applyCount]
      have hCache : cachedDeclarationNames reservedLocalCounterexampleProgram = #[] := by decide +kernel
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, hCache, Fir.Wasm.addDeclaredCacheOps_empty, hOps1,
        List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; rfl
    · have hOps1 : collectRuntimeOps #[fn] = #[.getTag] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn]
      have hApp0 : applyFunctions reservedLocalCounterexampleProgram reservedLocalCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, Fir.Wasm.loweredModule,
        hOps1, Array.append_empty]
      have hCache : cachedDeclarationNames reservedLocalCounterexampleProgram = #[] := by decide +kernel
      have hCD : collectClosureDispatch #[.getTag] = #[] := by
        unfold collectClosureDispatch; rw [← Array.foldl_toList]; simp [RuntimeOp.closureTarget?]
      have hCDs : collectClosureDescriptors #[.getTag] = #[] := by
        unfold collectClosureDescriptors; rw [← Array.foldl_toList]; simp [RuntimeOp.closureDescriptor?]
      have hImpMap : #[.getTag].mapIdx Fir.Wasm.runtimeImport = #[Fir.Wasm.runtimeImport 0 .getTag] := rfl
      have hExpMap : #[fn].map (·.name) = #[`main] := by simp [fn]
      simp only [hCache, Fir.Wasm.addDeclaredCacheOps_empty, hCD, hCDs, hImpMap, hExpMap, rawC]
  have hRawEq : raw = rawC := Except.ok.inj (hLow.symm.trans hLowC)
  subst hRawEq
  have hNoSelfFn : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i := by
    intro i hi
    simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hLowEq : lowered = rawC := by
    have ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff reservedLocalCounterexampleModule.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = rawC := Except.ok.inj (hL'.symm.trans hLowC)
    have hT2 := Coverage.lowerWithTailCalls_eq_of_valid hLowC (hEqR ▸ hVR')
    have hEqL := Except.ok.inj (hTail.symm.trans hT2)
    rw [hEqL]
    have hMap1 : rawC.functions.map (fun f => (TailCall.rewriteFunction f).1) = rawC.functions := by
      apply Array.ext'
      simp only [rawC, Array.toList_map, List.map_cons, List.map_nil,
        tailCall_rewriteFunction_eq_of_no_self fn hNoSelfFn]
    simp [hMap1]
  subst hLowEq
  -- `BinaryNames.prepare rawC` escapes `xRaw = ⟨`_fir_inline_getTag_object⟩` to `xEsc`!
  have hR0Self : binaryLocalName ⟨`r0⟩ = ⟨`r0⟩ := binaryLocalName_eq_self r0_binaryLocalPlain
  have hR1Self : binaryLocalName ⟨`r1⟩ = ⟨`r1⟩ := binaryLocalName_eq_self r1_binaryLocalPlain
  have hXRawNotPlain : binaryLocalPlain xRaw.name = false := by
    unfold binaryLocalPlain
    have hToStr : xRaw.name.toString = "_fir_inline_getTag_object" :=
      simple_id_toString "_fir_inline_getTag_object" (by decide) (by decide) (by decide +kernel)
    rw [hToStr]
    have hPre : "_fir_inline_getTag_object".startsWith "_fir_" = true := by decide +kernel
    simp [hPre]
  let fnPrep : Function := {
    name := `main
    params := #[(xEsc, .tobject)]
    results := #[.uint32]
    locals := #[(⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32)]
    body := [
      .localGet xEsc,
      .call (.runtime .getTag),
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
  let prepC : Fir.Wasm.Module := { rawC with functions := #[fnPrep] }
  have hPrepEq : BinaryNames.prepare rawC = prepC := by
    unfold BinaryNames.prepare
    have hTbl : bnTable rawC = {} := by
      unfold bnTable
      rw [← Array.foldl_toList]
      simp only [rawC, fn, List.foldl_cons, List.foldl_nil, bnRegister, main_binaryPlain, ↓reduceIte]
    have hNotPlain : rawC.functions.all bnFunctionLocalsPlain = false := by
      rw [← Array.all_toList]
      simp [rawC, fn, bnFunctionLocalsPlain, hXRawNotPlain]
    simp only [hTbl, hNotPlain, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    unfold bnRewrite
    simp [rawC, prepC, fn, fnPrep, bnInstructions, hR0Self, hR1Self, xEsc,
      Fir.Wasm.runtimeImport, bnOperation]
  let instC : Fir.Wasm.Module := {
    prepC with
    functions := #[fnPrep, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := #[`main, ResidentPanicReport.resetName]
    memory := some ResidentRuntime.residentMemory }
  have hInstEq : installed = instC := by
    have hValP : Fir.Wasm.validateModule prepC = .ok () := by
      rw [← hPrepEq]
      unfold ResidentPanicReport.installFunctions rprValidateInput at hInst
      cases hV : Fir.Wasm.validateModule (BinaryNames.prepare rawC) with
      | ok _ => rfl
      | error _ => simp [hV, Except.mapError, Bind.bind, Except.bind] at hInst
    have hI2 := (installFunctions_ok_of_valid_no_panic hValP rfl rfl
      (fun imp himp => by
        simp only [prepC, rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        subst himp; exact ResidentPanicReport.isPanicImport_runtimeImport _ _)
      (fun imp himp => by
        simp only [prepC, rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        subst himp; simp [Fir.Wasm.runtimeImport, Import.declaration?])
      (fun f hf => by
        simp only [prepC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf; exact ⟨by decide, by decide, by decide⟩)
      (fun e he => by
        simp only [prepC, rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact simple_name_toString_ne_memory "main" (by decide))).1
    rw [hPrepEq] at hInst
    exact congrArg Prod.fst (Except.ok.inj (hInst.symm.trans hI2))
  subst hInstEq
  have hMainBin : binaryName `main = `main := by unfold binaryName; rw [main_binaryPlain]; rfl
  let policy := ResidentLinker.closedApplicationAvailablePolicy prepC (#[`main].map binaryName)
  let rprPolicy : ResidentLinker.Policy :=
    { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }
  let pubExports : Array Name :=
    (#[`main].map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  have hValPol : rlValidatePolicy rprPolicy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok prepC (by simp)
  have hStepsList : rprPolicy.steps.toList =
      [.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
      ResidentLinker.closedApplicationFamilySteps, prepC, rawC]
  have hRewGetTag : rlAvailableCallSiteRewrites rprPolicy.steps instC = ResidentRuntime.callSiteRewrites := by
    unfold rlAvailableCallSiteRewrites
    have hNoExt : instC.imports.filterMap (·.declaration?) = #[] := by
      simp [instC, prepC, rawC, Fir.Wasm.runtimeImport, Import.declaration?]
    rw [hNoExt]
    let restSteps : List ResidentLinker.Step :=
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable]
    have hRestNoMatch : ∀ s ∈ restSteps,
        ∀ r ∈ rlCallSiteRewritesForStep s,
          (match r.target with
           | .declaration declaration => (#[] : Array Name).contains declaration
           | .runtime operation => instC.runtimeOperations.contains operation) = false := by
      intro s hs r hr
      cases hRT : r.target with
      | runtime ro =>
          exfalso
          have hNoRt : (rlCallSiteRewritesForStep s).all (fun rw_ =>
              match rw_.target with | .declaration _ => true | .runtime _ => false) = true := by
            simp only [restSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl <;> (unfold rlCallSiteRewritesForStep; decide +kernel)
          have hB := Array.all_eq_true'.mp hNoRt r hr
          rw [hRT] at hB; cases hB
      | declaration d => simp
    apply Array.ext'
    rw [Array.toList_filter, Array.toList_flatMap, hStepsList]
    have hRestEq : [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters, .cacheSets,
        .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
        .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
        .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
        .natShiftAvailable, .platformAvailable, .usizeAvailable,
        .stringOperationsAvailable, .hashAvailable, .nameAvailable,
        .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] = restSteps := rfl
    rw [List.flatMap_cons, hRestEq, List.filter_append]
    have hStepGetTag : rlCallSiteRewritesForStep .getTag = ResidentRuntime.callSiteRewrites := rfl
    rw [(List.filter_eq_nil_iff (l := List.flatMap (fun a => (rlCallSiteRewritesForStep a).toList) restSteps)).mpr (fun r hr => by
      obtain ⟨s, hs, hrIn⟩ := List.mem_flatMap.mp hr
      have hF := hRestNoMatch s hs r (Array.mem_toList_iff.mp hrIn)
      intro hT; exact Bool.false_ne_true (hF.symm.trans hT))]
    rw [List.append_nil, hStepGetTag]
    simp only [ResidentRuntime.callSiteRewrites, rrGetTagCS, instC, prepC, rawC,
      List.filter_cons, List.filter_nil, ← Array.contains_toList, List.contains_cons,
      beq_self_eq_true, Bool.true_or, ↓reduceIte]
  have hValRewGetTag : ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites instC = .ok () := by
    unfold ResidentCallSite.validateRewrites; dsimp only
    have hZ : (ResidentRuntime.callSiteRewrites.zipIdx).toList = [(rrGetTagCS, 0)] := rfl
    rw [← Array.forIn_toList, hZ]
    simp only [List.forIn_cons, List.forIn_nil, rrGetTagCS,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity,
      Bind.bind, Except.bind, pure, Except.pure]
    have hSig : instC.callSignature? (.runtime .getTag) =
        some { params := #[.tobject], results := #[.uint64] } := by
      simp [Module.callSignature?, instC, prepC, rawC, Fir.Wasm.runtimeImport, RuntimeOp.signature]
    rw [hSig]; simp
  have hRefineId : instC.functions.map (ResidentCallSite.refineFunctionLocals ResidentRuntime.callSiteRewrites) =
      instC.functions := by
    apply Array.ext'; rw [Array.toList_map]
    exact list_map_eq_self_of_forall _ _ (fun f _ => refineFunctionLocals_getTag f)
  have hOpsInst : collectRuntimeOps instC.functions = #[.getTag] := by
    have hFn1 : collectRuntimeOps #[fnPrep] = #[.getTag] := by
      simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fnPrep]
    change collectRuntimeOps (#[fnPrep] ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]) = #[.getTag]
    rw [collectRuntimeOps_append_no_ops #[fnPrep] _ (fun f hf => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact appendFunction_no_runtime_ops
      · exact resetFunction_no_runtime_ops)]
    exact hFn1
  have hSpecId : ResidentRelease.specializeCheckedDecrements instC = instC := by
    unfold ResidentRelease.specializeCheckedDecrements
    have hFns : instC.functions.map ResidentRelease.specializeCheckedDecrementFunction = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold ResidentRelease.specializeCheckedDecrementFunction
      have hBody : rrSpecDecInstrs (ResidentRelease.droppableKinds f) f.body = f.body := by
        apply specializeCheckedDecrementInstructions_no_dec
        simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · intro i hi; simp only [fnPrep, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoCheckedDecInstr]
        · exact appendFunction_no_checked_dec
        · exact resetFunction_no_checked_dec
      rw [hBody]
    simp only [hFns, hOpsInst]; rfl
  have hNoSelfFnPrep : ∀ i ∈ fnPrep.body, NoDirectSelfCall fnPrep.name i := by
    intro i hi
    simp only [fnPrep, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hSTC : rlSourceTailCalls rprPolicy.steps instC = .ok instC := by
    change rlSourceTailCalls (closedReportPolicy prepC (#[`main].map binaryName)).steps instC = .ok instC
    rw [sourceTailCalls_closedApplicationAvailable_ok prepC instC (#[`main].map binaryName)]
    have hNoTC : instC.functions.map (fun f => (TailCall.rewriteFunction f).1) = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      apply tailCall_rewriteFunction_eq_of_no_self
      simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact hNoSelfFnPrep
      · exact appendFunction_no_self_call
      · exact resetFunction_no_self_call
    rw [hNoTC]
  -- Plan 1 (`#[.getTag, ..., .tagSetters]`) NOW SUCCEEDS because `xEsc` avoids `_fir_inline_getTag_*`!
  let plan1Steps : Array ResidentLinker.Step :=
    #[.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters]
  let b0 : List Instruction := rrGetTagCS.body.map (rrRewriteRtInstr .getTag ResidentRuntime.getTagName)
  let fnPlan1 : Function := {
    fnPrep with
    locals := fnPrep.locals ++ rrGetTagCS.locals
    body := [.localGet xEsc] ++ b0 ++ [
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
  let userFns1 : Array Function :=
    #[fnPlan1, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor, ResidentRuntime.getTagFunction]
  let mPlan1 : Fir.Wasm.Module := {
    instC with
    imports := #[]
    functions := userFns1 ++ plan1Helpers
    exports := instC.exports.push ResidentRuntime.getTagName ++ ResidentAllocator.helperNames
    runtimeOperations := #[]
    globals := #[rprHeapStartGlobal] }
  have hXEscSep := binaryLocalName_separate xRaw
  have hXEscNeObj : xEsc ≠ ⟨`_fir_inline_getTag_object⟩ := by
    intro hEq
    have hNo : xEsc.name.toString.startsWith "_fir_" = false := hXEscSep.1
    rw [hEq] at hNo
    have hToStr : (`_fir_inline_getTag_object : Name).toString = "_fir_inline_getTag_object" :=
      simple_id_toString "_fir_inline_getTag_object" (by decide) (by decide) (by decide +kernel)
    rw [hToStr] at hNo; exact absurd hNo (by decide +kernel)
  have hXEscNeRes : xEsc ≠ ⟨`_fir_inline_getTag_result⟩ := by
    intro hEq
    have hNo : xEsc.name.toString.startsWith "_fir_" = false := hXEscSep.1
    rw [hEq] at hNo
    have hToStr : (`_fir_inline_getTag_result : Name).toString = "_fir_inline_getTag_result" :=
      simple_id_toString "_fir_inline_getTag_result" (by decide) (by decide) (by decide +kernel)
    rw [hToStr] at hNo; exact absurd hNo (by decide +kernel)
  have hXEscNeR0 : xEsc ≠ ⟨`r0⟩ := by
    intro hEq
    have hR : xRaw = ⟨`r0⟩ := binaryLocalName_inj (hEq.trans hR0Self.symm)
    exact absurd hR (by decide)
  have hXEscNeR1 : xEsc ≠ ⟨`r1⟩ := by
    intro hEq
    have hR : xRaw = ⟨`r1⟩ := binaryLocalName_inj (hEq.trans hR1Self.symm)
    exact absurd hR (by decide)
  have hPlan1Ok : rlApplyPersistentPlan plan1Steps instC = .ok mPlan1 := by
    let skeletons := instC.functions.map fun f => { f with body := [] }
    let targets : Array CallTarget := #[.runtime .getTag]
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := [.block (rlRewriteProbeLabel 0) [.call (.runtime .getTag)]] }
    let m0 : Fir.Wasm.Module := { instC with functions := skeletons.push probe }
    let probeCS : Function := {
      probe with
      locals := rrGetTagCS.locals
      body := [.block (rlRewriteProbeLabel 0) rrGetTagCS.body] }
    let probe' : Function := rrRewriteRtFn .getTag ResidentRuntime.getTagName probeCS
    let pm1 : Fir.Wasm.Module := {
      m0 with
      imports := #[]
      functions := (skeletons.push probe').push ResidentRuntime.getTagFunction
      exports := m0.exports.push ResidentRuntime.getTagName
      runtimeOperations := #[] }
    have hStep0 : rlApplyStep false .getTag m0 = .ok pm1 := by
      unfold rlApplyStep rlTransform; dsimp only
      unfold ResidentRuntime.internalizeGetTag rrInternalizeOpCS
      have hRewModFns : ResidentCallSite.rewriteModuleFunctions ResidentRuntime.callSiteRewrites m0 =
          .ok (skeletons.push probeCS) := by
        unfold ResidentCallSite.rewriteModuleFunctions
        have hValM0 : ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites m0 = .ok () := by
          unfold ResidentCallSite.validateRewrites; dsimp only
          have hZ : (ResidentRuntime.callSiteRewrites.zipIdx).toList = [(rrGetTagCS, 0)] := rfl
          rw [← Array.forIn_toList, hZ]
          simp only [List.forIn_cons, List.forIn_nil, rrGetTagCS,
            Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity,
            Bind.bind, Except.bind, pure, Except.pure]
          have hSig : m0.callSignature? (.runtime .getTag) =
              some { params := #[.tobject], results := #[.uint64] } := by
            simp [Module.callSignature?, m0, instC, prepC, rawC, Fir.Wasm.runtimeImport, RuntimeOp.signature]
          rw [hSig]; simp
        rw [hValM0]; simp only [Bind.bind, Except.bind]
        have hSkelOk : ∀ f ∈ skeletons, rcsRewriteFn ResidentRuntime.callSiteRewrites f = .ok f := by
          intro f hf
          obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf
          unfold rcsRewriteFn
          rw [refineFunctionLocals_getTag]; dsimp only
          rw [rcsReserveLocals_ok_of_no_calls ResidentRuntime.callSiteRewrites { g with body := [] }
            (fun _ _ => by simp)]
          simp [Bind.bind, Except.bind, pure, Except.pure, rcsRewriteInstrs]
        have hProbeOk : rcsRewriteFn ResidentRuntime.callSiteRewrites probe = .ok probeCS := by
          unfold rcsRewriteFn
          rw [refineFunctionLocals_getTag]; dsimp only
          have hResP : ResidentCallSite.reserveLocals ResidentRuntime.callSiteRewrites probe =
              .ok { probe with locals := rrGetTagCS.locals } := by
            unfold ResidentCallSite.reserveLocals; dsimp only
            rw [← Array.forIn_toList]
            simp only [ResidentRuntime.callSiteRewrites, List.forIn_cons,
              List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
            have hCalls : probe.body.any (rcsInstrCalls rrGetTagCS.target) = true := by
              simp [probe, rrGetTagCS, rcsInstrCalls]
            rw [hCalls]; simp only [↓reduceIte, probe, Array.empty_append]
            have hLocsList : rrGetTagCS.locals.toList =
                [(⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] := rfl
            rw [← Array.forIn_toList, hLocsList]
            simp only [List.forIn_cons, List.forIn_nil, Array.any_empty, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte, Array.find?_empty, Bind.bind, Except.bind, pure, Except.pure]
            have hNeLoc : (({ name := `_fir_inline_getTag_object } : FVarId) ==
                { name := `_fir_inline_getTag_result }) = false := by decide
            simp [hNeLoc, rrGetTagCS]; exact ⟨rfl, rfl⟩
          rw [hResP]; simp only [Bind.bind, Except.bind, pure, Except.pure]
          have hBodyP : rcsRewriteInstrs ResidentRuntime.callSiteRewrites probe.body =
              [.block (rlRewriteProbeLabel 0) rrGetTagCS.body] := by
            simp [rcsRewriteInstrs, rcsRewriteInstr, probe, ResidentRuntime.callSiteRewrites, rrGetTagCS]
          simp [hBodyP, probeCS]
        have hM0Fns : m0.functions = skeletons ++ #[probe] := by
          simp only [m0]; rw [Array.push_eq_append]
        rw [hM0Fns]
        rw [array_mapM_except_eq_ok (skeletons ++ #[probe]) _ (fun f => if f.name == rlRewriteProbeName then probeCS else f)
          (fun f hf => by
            rw [Array.mem_append] at hf
            rcases hf with hS | hP
            · have hNeP : (f.name == rlRewriteProbeName) = false := by
                obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hS
                simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;>
                  simp [fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
                    ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName]
              simp [hNeP, hSkelOk f hS]
            · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hP
              subst hP; simp [probe, hProbeOk])]
        apply congrArg Except.ok
        rw [Array.map_append, Array.push_eq_append]
        have hSkelMap : skeletons.map (fun f => if f.name == rlRewriteProbeName then probeCS else f) = skeletons := by
          apply Array.ext'; rw [Array.toList_map]
          apply list_map_eq_self_of_forall; intro f hf
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hf)
          have hNeP : (g.name == rlRewriteProbeName) = false := by
            have hg' := Array.mem_toList_iff.mp hg
            simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl | rfl <;>
              simp [fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
                ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName]
          simp [hNeP]
        have hProbeMap : #[probe].map (fun f => if f.name == rlRewriteProbeName then probeCS else f) = #[probeCS] := by
          simp [probe]
        rw [hSkelMap, hProbeMap]
      rw [hRewModFns]
      simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte,
        Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
      unfold rrInternalizeOpUnchecked
      have hSkelRew : skeletons.map (rrRewriteRtFn .getTag ResidentRuntime.getTagName) = skeletons := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f hf
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hf); rfl
      have hFindNone : (skeletons.push probe').find? (·.name == ResidentRuntime.getTagName) = none := by
        rw [Array.find?_eq_none]; intro f hf
        simp only [skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with ⟨g, (rfl | rfl | rfl), rfl⟩ | rfl <;>
          simp [fnPrep, probe', rrRewriteRtFn, probeCS, probe, ResidentPanicReport.appendFunction,
            ResidentPanicReport.resetFunction, ResidentPanicReport.appendName,
            ResidentPanicReport.resetName, rlRewriteProbeName, ResidentRuntime.getTagName]
      have hProbe'NoRt0 : ∀ i ∈ probe'.body, LinkerNoRuntimeOpInstr i :=
        noRuntimeOpInstr_of_noRtListBool probe'.body (by
          simp [probe', rrRewriteRtFn, rrRewriteRtInstr, Instruction.mapCalls, probeCS, rrGetTagCS, rrGetTagBody,
            noRtListBool, noRtInstrBool])
      have hGetTagNoRt0 : ∀ i ∈ ResidentRuntime.getTagFunction.body, LinkerNoRuntimeOpInstr i :=
        noRuntimeOpInstr_of_noRtListBool ResidentRuntime.getTagFunction.body (by decide +kernel)
      have hOpsFinal0 : collectRuntimeOps ((skeletons.push probe').push ResidentRuntime.getTagFunction) = #[] := by
        apply collectRuntimeOps_eq_empty_of_no_ops; intro f hf
        simp only [skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (⟨_, _, rfl⟩ | rfl) | rfl
        · intro _ h; cases h
        · exact hProbe'NoRt0
        · exact hGetTagNoRt0
      have hAddExp0 : Fir.Wasm.addUnique m0.exports ResidentRuntime.getTagName =
          m0.exports.push ResidentRuntime.getTagName := by
        unfold Fir.Wasm.addUnique
        have hNotE : m0.exports.contains ResidentRuntime.getTagName = false := by
          rw [← Array.contains_toList]
          simp [m0, instC, ResidentPanicReport.resetName, ResidentRuntime.getTagName]
        simp only [hNotE, Bool.false_eq_true, ↓reduceIte]
      have hOpsRew0 : collectRuntimeOps (skeletons.push probeCS) = #[.getTag] := by
        have hSkelNo : ∀ f ∈ skeletons, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
          intro f hf i hi; obtain ⟨_, _, rfl⟩ := Array.mem_map.mp hf; cases hi
        rw [Array.push_eq_append, collectRuntimeOps_prepend_no_ops skeletons #[probeCS] hSkelNo]
        unfold collectRuntimeOps collectRuntimeOpsFrom; dsimp only
        rw [← Array.foldl_toList]
        simp [probeCS, rrGetTagCS, rrGetTagBody, collectRuntimeOpsFrom.collectInstruction]
      have hHasGT0 : (collectRuntimeOps (skeletons.push probeCS)).contains .getTag = true := by
        rw [hOpsRew0, ← Array.contains_toList]; simp
      have hNoImpGT0 : m0.imports.any (·.declaration? == some ResidentRuntime.getTagName) = false := by
        rw [← Array.any_toList]; rfl
      have hExtM0 : m0.imports.filter (·.operation?.isNone) = #[] := by
        simp [m0, instC, prepC, rawC, Fir.Wasm.runtimeImport, Import.operation?]
      simp only [hHasGT0, hNoImpGT0, Bool.false_eq_true, ↓reduceIte,
        show m0.memory = some ResidentRuntime.residentMemory from rfl,
        beq_self_eq_true, Array.map_push, hSkelRew, Bind.bind, Except.bind, pure, Except.pure]
      rw [hFindNone]; simp only []; rw [hOpsFinal0]
      simp only [hExtM0, hAddExp0, Array.mapIdx_empty, Array.append_empty]; rfl
    have hProbe'NoRt : ∀ i ∈ probe'.body, LinkerNoRuntimeOpInstr i :=
      noRuntimeOpInstr_of_noRtListBool probe'.body (by
        simp [probe', rrRewriteRtFn, rrRewriteRtInstr, Instruction.mapCalls, probeCS, rrGetTagCS, rrGetTagBody,
          noRtListBool, noRtInstrBool])
    have hGetTagNoRt : ∀ i ∈ ResidentRuntime.getTagFunction.body, LinkerNoRuntimeOpInstr i :=
      noRuntimeOpInstr_of_noRtListBool ResidentRuntime.getTagFunction.body (by decide +kernel)
    have hOpsPm1 : collectRuntimeOps pm1.functions = #[] := by
      apply collectRuntimeOps_eq_empty_of_no_ops; intro f hf
      simp only [pm1, skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (⟨_, _, rfl⟩ | rfl) | rfl
      · intro _ h; cases h
      · exact hProbe'NoRt
      · exact hGetTagNoRt
    have hNoCDPm1 : ∀ f ∈ pm1.functions, ∀ i ∈ f.body, NoCheckedDecInstr i := fun f hf i hi =>
      noCheckedDecInstr_of_noRuntimeOpInstr (sizeOf i) i (Nat.le_refl _)
        (noRuntimeOpInstr_of_collectRuntimeOps_empty hOpsPm1 f hf i hi)
    have hFnDisjPm1 : ∀ f ∈ pm1.functions, f.name ∉ residentInstalledHelperNames.toList := by
      intro f hf
      simp only [pm1, skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (⟨g, (rfl | rfl | rfl), rfl⟩ | rfl) | rfl
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
      · exact residentInstalledHelperNames_facts.2.2.1
      · exact residentInstalledHelperNames_facts.2.2.2.1
      · exact residentInstalledHelperNames_facts.2.2.2.2.2.1
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
    have hExpDisjPm1 : ∀ e ∈ pm1.exports, e ∉ residentInstalledHelperNames.toList := by
      intro e he
      simp only [pm1, m0, instC, Array.mem_push, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl) | rfl
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
      · exact residentInstalledHelperNames_facts.2.2.2.1
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
    have hFold12 := plan1_fold12_unhandled_ops pm1 #[] rfl rfl hOpsPm1 rfl rfl rfl rfl
      (fun _ h => by simp at h) hNoCDPm1 hFnDisjPm1 hExpDisjPm1
    let mRel : Fir.Wasm.Module := {
      pm1 with
      functions := pm1.functions ++ plan1Helpers
      exports := pm1.exports ++ ResidentAllocator.helperNames
      memory := some ResidentRuntime.residentMemory
      globals := #[rprHeapStartGlobal] }
    have hAllSteps : rlApplySteps false plan1Steps.toList m0 = .ok mRel := by
      simp only [plan1Steps, rlApplySteps, Bind.bind, Except.bind]
      rw [hStep0]; dsimp only; exact hFold12
    unfold rlApplyPersistentPlan
    have hNotProbe : instC.functions.any (·.name == rlRewriteProbeName) = false := by
      simp [instC, fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
        ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName]
    have hNoExt : instC.imports.filterMap (·.declaration?) = #[] := by
      simp [instC, prepC, rawC, Fir.Wasm.runtimeImport, Import.declaration?]
    have hTargetsEq : instC.runtimeOperations.map CallTarget.runtime = targets := by
      apply Array.ext'; rw [Array.toList_map]; rfl
    simp only [hNotProbe, hNoExt, hTargetsEq, show plan1Steps.isEmpty = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Array.filter_empty, Array.map_empty, Array.append_empty]
    change (rlApplySteps false plan1Steps.toList m0 >>= fun planned => _) = _
    rw [hAllSteps]; simp only [Bind.bind, Except.bind]
    have hPrefLe : (instC.functions.map fun f => { f with body := [] }).size + 1 ≤ mRel.functions.size := by
      simp [mRel, pm1, skeletons, instC]; omega
    simp only [hPrefLe, ↓reduceIte]
    have hAt : ∀ index, index < skeletons.size →
        mRel.functions[index]! = skeletons[index]! ∧ skeletons[index]!.body = [] := by
      intro index hLt
      have hLt1 : index < (skeletons.push probe').size := by simp; omega
      have hLt2 : index < pm1.functions.size := by simp [pm1]; omega
      have hLt3 : index < mRel.functions.size := by simp [mRel, pm1]; omega
      constructor
      · simp only [getElem!_pos, hLt, hLt3, mRel, pm1]
        rw [Array.getElem_append_left hLt2, Array.getElem_push_lt hLt1, Array.getElem_push_lt hLt]
      · simp only [getElem!_pos, hLt, skeletons, Array.getElem_map]
    rw [forIn_range_except_ok (h := fun index hLt => by
      have ⟨hEqFn, hBEmpty⟩ := hAt index hLt
      simp only [hEqFn, hBEmpty, skeletons, beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte]; rfl)]
    dsimp only
    have hProbeAt : mRel.functions[skeletons.size]! = probe' := by
      have hLt1 : skeletons.size < (skeletons.push probe').size := by simp
      have hLt2 : skeletons.size < pm1.functions.size := by simp [pm1]; omega
      have hLt3 : skeletons.size < mRel.functions.size := by simp [mRel, pm1]; omega
      simp only [getElem!_pos, hLt3, mRel, pm1]
      rw [Array.getElem_append_left hLt2, Array.getElem_push_lt hLt1, Array.getElem_push_eq]
    rw [hProbeAt]
    have hB0 : probe'.body = [.block (rlRewriteProbeLabel 0) b0] := by
      simp [probe', rrRewriteRtFn, rrRewriteRtInstr, Instruction.mapCalls, probeCS, b0]
    have hProbeName : probe'.name = rlRewriteProbeName := rfl
    have hProbeLen : probe'.body.length = targets.size := by rw [hB0]; rfl
    simp only [hProbeName, hProbeLen, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hZip : ((targets.zip probe'.body.toArray).zipIdx).toList =
        [((.runtime .getTag, Instruction.block (rlRewriteProbeLabel 0) b0), 0)] := by
      rw [hB0]; simp [targets]
    rw [← Array.forIn_toList, hZip]
    simp only [List.forIn_cons, List.forIn_nil, beq_self_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
    have hCSR : rlAvailableCallSiteRewrites plan1Steps instC = ResidentRuntime.callSiteRewrites := by
      unfold rlAvailableCallSiteRewrites
      rw [hNoExt]
      have hRestNo : ∀ s ∈ ([.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
          .closureMatches, .constructors, .immediateNaturals, .partialApplications,
          .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step),
          rlCallSiteRewritesForStep s = #[] := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hPlan1List : plan1Steps.toList = .getTag ::
          [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
           .closureMatches, .constructors, .immediateNaturals, .partialApplications,
           .setters, .increments, .releases, .tagSetters] := rfl
      have hTailE : List.flatMap (fun a => (rlCallSiteRewritesForStep a).toList)
          [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
           .closureMatches, .constructors, .immediateNaturals, .partialApplications,
           .setters, .increments, .releases, .tagSetters] = [] := by
        rw [List.flatMap_eq_nil_iff]; intro s hs; rw [hRestNo s hs]
      apply Array.ext'
      rw [Array.toList_filter, Array.toList_flatMap, hPlan1List, List.flatMap_cons, hTailE, List.append_nil]
      rw [show rlCallSiteRewritesForStep .getTag = ResidentRuntime.callSiteRewrites from rfl]
      simp only [ResidentRuntime.callSiteRewrites, rrGetTagCS, instC, prepC, rawC,
        List.filter_cons, List.filter_nil, ← Array.contains_toList, List.contains_cons,
        beq_self_eq_true, Bool.true_or, ↓reduceIte]
    rw [hCSR, hValRewGetTag]; simp only [Except.mapError]
    -- Now `fnPrep` SUCCEEDS in `ResidentCallSite.reserveLocals` and `rlRewriteFunctionBatch`!
    let rm : Std.HashMap CallTarget (List Instruction) :=
      (∅ : Std.HashMap CallTarget (List Instruction)).insert (.runtime .getTag) b0
    let plan1 := rlRewritePlanMk rm ResidentRuntime.callSiteRewrites
    have hRmNotEmpty : rm.isEmpty = false := by
      simp [rm, Std.HashMap.isEmpty_insert]
    have hReserveFnPrep : ResidentCallSite.reserveLocals ResidentRuntime.callSiteRewrites fnPrep =
        .ok { fnPrep with locals := fnPrep.locals ++ rrGetTagCS.locals } := by
      unfold ResidentCallSite.reserveLocals; dsimp only
      rw [← Array.forIn_toList]
      simp only [ResidentRuntime.callSiteRewrites, List.forIn_cons,
        List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
      have hCalls : fnPrep.body.any (rcsInstrCalls rrGetTagCS.target) = true := by
        simp [fnPrep, rrGetTagCS, rcsInstrCalls]
      rw [hCalls]; simp only [↓reduceIte]
      have hLocsList : rrGetTagCS.locals.toList =
          [(⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] := rfl
      rw [← Array.forIn_toList, hLocsList]
      have hR0Obj : (⟨`r0⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_object⟩ := by decide
      have hR1Obj : (⟨`r1⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_object⟩ := by decide
      have hR0Res : (⟨`r0⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_result⟩ := by decide
      have hR1Res : (⟨`r1⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_result⟩ := by decide
      have hObjRes : (⟨`_fir_inline_getTag_object⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_result⟩ := by decide
      simp [fnPrep, List.forIn_cons, List.forIn_nil, hXEscNeObj, hXEscNeRes,
        hR0Obj, hR1Obj, hR0Res, hR1Res, hObjRes, rrGetTagCS,
        Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨rfl, rfl⟩
    have hBatchFnPrep : rlRewriteFunctionBatch plan1 fnPrep = .ok fnPlan1 := by
      unfold rlRewriteFunctionBatch; dsimp only
      rw [refineFunctionLocals_getTag, hReserveFnPrep]
      simp only [Except.mapError, plan1, hRmNotEmpty, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, Except.bind, pure, Except.pure]
      have hGetGT : rm.getD (.runtime .getTag) [.call (.runtime .getTag)] = b0 := by
        simp [rm]
      have hFlat : rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) fnPrep.body = fnPlan1.body := by
        unfold rlRewriteInstrsBatch
        simp only [fnPrep, fnPlan1, List.flatMap_cons, List.flatMap_nil, rlRewriteInstrBatch, hGetGT]
        unfold rlRewriteInstrsBatch
        simp only [List.flatMap_cons, List.flatMap_nil, rlRewriteInstrBatch, List.cons_append,
          List.nil_append, List.append_nil]
      rw [hFlat]
    have hBatchNoOps : ∀ f : Function, (∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) →
        rlRewriteFunctionBatch plan1 f = .ok f := by
      intro f hf
      unfold rlRewriteFunctionBatch; dsimp only
      rw [refineFunctionLocals_getTag]
      rw [rcsReserveLocals_ok_of_no_calls ResidentRuntime.callSiteRewrites f (fun r hr => by
        have hT : r.target = .runtime .getTag := by
          simp only [ResidentRuntime.callSiteRewrites, List.mem_toArray, List.mem_cons,
            List.not_mem_nil, or_false] at hr; subst hr; rfl
        rw [hT]
        cases hA : f.body.any (rcsInstrCalls (.runtime .getTag)) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hC⟩ := List.any_eq_true.mp hA
            have hNo : ∀ (n : Nat) (x : Instruction), sizeOf x ≤ n → LinkerNoRuntimeOpInstr x →
                rcsInstrCalls (.runtime .getTag) x = false := by
              intro n; induction n with
              | zero => intro x hSz; cases x <;> simp at hSz
              | succ k ih =>
                  intro x hSz hx
                  cases x with
                  | call t => cases t with | runtime _ => unfold LinkerNoRuntimeOpInstr at hx; exact hx.elim | declaration _ => unfold rcsInstrCalls; rfl
                  | block _ b | loop _ b =>
                      unfold LinkerNoRuntimeOpInstr at hx
                      simp only [rcsInstrCalls]
                      cases hAb : b.any (rcsInstrCalls (.runtime .getTag)) with
                      | false => rfl
                      | true =>
                          obtain ⟨y, hy, hyC⟩ := List.any_eq_true.mp hAb
                          have := ih y (by have := List.sizeOf_lt_of_mem hy; simp at hSz; omega) (hx y hy)
                          rw [this] at hyC; cases hyC
                  | ifElse t e =>
                      unfold LinkerNoRuntimeOpInstr at hx
                      simp only [rcsInstrCalls, Bool.or_eq_false_iff]
                      constructor <;> (
                        cases hAb : List.any _ (rcsInstrCalls (.runtime .getTag)) with
                        | false => rfl
                        | true =>
                            obtain ⟨y, hy, hyC⟩ := List.any_eq_true.mp hAb
                            have := ih y (by have := List.sizeOf_lt_of_mem hy; simp at hSz; omega)
                              (by first | exact hx.1 y hy | exact hx.2 y hy)
                            rw [this] at hyC; cases hyC)
                  | _ => unfold rcsInstrCalls; rfl
            rw [hNo (sizeOf i) i (Nat.le_refl _) (hf i hi)] at hC; cases hC)]
      simp only [Except.mapError, plan1, hRmNotEmpty, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, Except.bind, pure, Except.pure]
      have hRewNoRtBatch : rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) f.body = f.body := by
        have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → LinkerNoRuntimeOpInstr i →
            rlRewriteInstrBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) i = [i] := by
          intro n; induction n with
          | zero => intro i h; cases i <;> simp at h
          | succ k ih =>
              have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k → (∀ x ∈ xs, LinkerNoRuntimeOpInstr x) →
                  rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) xs = xs := by
                intro xs; induction xs with
                | nil => intro _ _; unfold rlRewriteInstrsBatch; rfl
                | cons a tl ihL =>
                    intro hSz hNo
                    unfold rlRewriteInstrsBatch
                    rw [List.flatMap_cons, ih a (by simp at hSz; omega) (hNo a List.mem_cons_self),
                      List.cons_append, List.nil_append]
                    have hTail := ihL (by simp at hSz; omega) (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
                    unfold rlRewriteInstrsBatch at hTail
                    exact congrArg (a :: ·) hTail
              intro i hSz hNo
              cases i with
              | call t =>
                  cases t with
                  | runtime _ => unfold LinkerNoRuntimeOpInstr at hNo; exact hNo.elim
                  | declaration d =>
                      have hN : rm[CallTarget.declaration d]? = none := by
                        have hNe : (CallTarget.runtime .getTag == CallTarget.declaration d) = false := rfl
                        simp [rm, hNe]
                      unfold rlRewriteInstrBatch
                      simp [Std.HashMap.getD_eq_getD_getElem?, hN]
              | block l b => unfold LinkerNoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch; rw [goL b (by simp at hSz; omega) hNo]
              | loop l b => unfold LinkerNoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch; rw [goL b (by simp at hSz; omega) hNo]
              | ifElse t e =>
                  unfold LinkerNoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch
                  rw [goL t (by simp at hSz; omega) hNo.1, goL e (by simp at hSz; omega) hNo.2]
              | _ => unfold rlRewriteInstrBatch; rfl
        have goTop : ∀ xs, (∀ x ∈ xs, LinkerNoRuntimeOpInstr x) →
            rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) xs = xs := by
          intro xs; induction xs with
          | nil => intro _; unfold rlRewriteInstrsBatch; rfl
          | cons a tl ihL =>
              intro hNo
              unfold rlRewriteInstrsBatch
              rw [List.flatMap_cons, go (sizeOf a) a (Nat.le_refl _) (hNo a List.mem_cons_self),
                List.cons_append, List.nil_append]
              have hTail := ihL (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
              unfold rlRewriteInstrsBatch at hTail
              exact congrArg (a :: ·) hTail
        exact goTop f.body hf
      rw [hRewNoRtBatch]
    have hMapBatch : instC.functions.mapM (rlRewriteFunctionBatch plan1) =
        .ok #[fnPlan1, ResidentPanicReport.appendFunction floorReportDescriptor,
              ResidentPanicReport.resetFunction floorReportDescriptor] := by
      change ([fnPrep, ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toArray).mapM _ = _
      rw [List.mapM_toArray]
      simp only [List.mapM_cons, List.mapM_nil, hBatchFnPrep,
        hBatchNoOps _ appendFunction_no_runtime_ops, hBatchNoOps _ resetFunction_no_runtime_ops,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hB0Two : ∃ a b rest, b0 = a :: b :: rest := by
      simp only [b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, Instruction.mapCalls, List.map_cons, List.map_nil]
      exact ⟨_, _, _, rfl⟩
    obtain ⟨a, b, rest, hB0Eq⟩ := hB0Two
    rw [hB0Eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hB0Eq]
    change (instC.functions.mapM (rlRewriteFunctionBatch plan1) >>= fun rewrittenFunctions => _) = _
    rw [hMapBatch]
    simp only [Bind.bind, Except.bind]
    have hTailExtract : mRel.functions.extract (skeletons.size + 1) mRel.functions.size =
        #[ResidentRuntime.getTagFunction] ++ plan1Helpers := by
      have hMRelFns : mRel.functions = (skeletons.push probe') ++ (#[ResidentRuntime.getTagFunction] ++ plan1Helpers) := by
        simp only [mRel, pm1, Array.push_eq_append, Array.append_assoc]
      have hSz : (skeletons.push probe').size = skeletons.size + 1 := by simp
      rw [hMRelFns, ← hSz]
      exact array_extract_append_right (skeletons.push probe') (#[ResidentRuntime.getTagFunction] ++ plan1Helpers)
    have hSkelSz : (instC.functions.map fun f => { f with body := [] }).size = skeletons.size := rfl
    rw [hSkelSz, hTailExtract]
    have hFnPlan1NoRt : ∀ i ∈ fnPlan1.body, LinkerNoRuntimeOpInstr i :=
      noRuntimeOpInstr_of_noRtListBool fnPlan1.body (by
        simp [fnPlan1, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, Instruction.mapCalls, noRtListBool, noRtInstrBool])
    have hOpsFinal : collectRuntimeOps ((#[fnPlan1, ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor] ++
        (#[ResidentRuntime.getTagFunction] ++ plan1Helpers))) = #[] := by
      apply collectRuntimeOps_eq_empty_of_no_ops; intro f hf
      simp only [Array.mem_append, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl | rfl) | (rfl | hP1)
      · exact hFnPlan1NoRt
      · exact appendFunction_no_runtime_ops
      · exact resetFunction_no_runtime_ops
      · exact hGetTagNoRt
      · exact noRuntimeOpInstr_of_noRtListBool f.body
          (List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hP1))
    rw [hOpsFinal]
    simp [mPlan1, userFns1, mRel, pm1, m0, instC]
  -- Plan 2 + helperTailCalls on `mPlan1` (`ops = #[]`, `userFns1` + `plan1Helpers`):
  have hUserFns1NoRt : ∀ f ∈ userFns1, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
    intro f hf
    simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact noRuntimeOpInstr_of_noRtListBool fnPlan1.body (by
        simp [fnPlan1, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, Instruction.mapCalls, noRtListBool, noRtInstrBool])
    · exact appendFunction_no_runtime_ops
    · exact resetFunction_no_runtime_ops
    · exact noRuntimeOpInstr_of_noRtListBool ResidentRuntime.getTagFunction.body (by decide +kernel)
  have hOpsUser1 : collectRuntimeOps userFns1 = #[] :=
    collectRuntimeOps_eq_empty_of_no_ops userFns1 hUserFns1NoRt
  have ⟨m2, extraHelpers, hPlan2, hFns2, hExtraNd, hExtraAlloc, _, hExtraNoRtCalls,
      hImp2, hOps2, hInit2, hGlob2, hMem2, hData2, hCDs2, hCD2, hExp2⟩ :=
    plan2_and_tail_unhandled_ops userFns1 #[] mPlan1 #[]
      (by simp [mPlan1, plan1Helpers]) rfl rfl hOpsUser1 rfl rfl rfl
      (fun _ h => by simp at h)
      (fun f hf => by
        simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;>
          simp [fnPlan1, fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
            ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName,
            ResidentRuntime.getTagFunction, ResidentRuntime.getTagName])
      (fun f hf => by
        simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
        · exact residentInstalledHelperNames_facts.2.2.1
        · exact residentInstalledHelperNames_facts.2.2.2.1
        · rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
      (fun e he => by
        simp only [mPlan1, instC, Array.mem_append, Array.mem_push, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ((rfl | rfl) | rfl) | hAl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · simp only [ResidentAllocator.helperNames, List.mem_toArray, List.mem_cons,
            List.not_mem_nil, or_false] at hAl
          rcases hAl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
      ⟨by simp, fun _ h => by simp at h⟩
  -- `helperTailCalls 3` = `helperTailCalls 4` because function 3 is `getTagFunction` (no self-calls)!
  have hStepsPlannedOk : rlApplyStepsPlanned instC.functions.size rprPolicy.steps.toList #[] instC = .ok m2 := by
    rw [hStepsList]
    exact rlApplyStepsPlanned_getTag_tail_eq_of_at3 instC mPlan1 m2 userFns1 extraHelpers
      hPlan1Ok hPlan2 hFns2 rfl
  -- Dead-code pruning on `m2`
  have hPubExportsLit : pubExports =
      #[`main, ResidentAllocator.frontierName, ResidentAllocator.setFrontierName,
        ResidentAllocator.rewindName, ResidentAllocator.allocateName,
        ResidentPanicReport.resetName] := by
    simp [pubExports, ResidentLinker.allocatorExports, hMainBin]
  let S : Name → Prop := fun nm => nm ∈ pubExports ∨ nm = ResidentRuntime.getTagName
  have hExtraNames :
      (extraHelpers.map (·.name)).toList.Nodup ∧
      ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔ nm ∈ residentInstalledHelperNames.toList :=
    ⟨hExtraNd.1, fun nm => by simpa using hExtraNd.2 nm⟩
  have hUserFns1Nd : (userFns1.map (·.name)).toList.Nodup := by
    rw [Array.toList_map]
    simp only [userFns1, List.map_cons, List.map_nil, fnPlan1, fnPrep,
      ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
      ResidentRuntime.getTagFunction]
    decide
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup := by
    rw [hFns2, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨hUserFns1Nd, hExtraNames.1, fun x hx y hy hEq => ?_⟩
    subst hEq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
    have hf' := Array.mem_toList_iff.mp hf
    have hInR := (hExtraNames.2 f.name).mp hy
    simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl
    · rw [residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
    · exact absurd hInR residentInstalledHelperNames_facts.2.2.1
    · exact absurd hInR residentInstalledHelperNames_facts.2.2.2.1
    · rw [residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
  have hM2NoOps : ∀ f ∈ m2.functions, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
    intro f hf
    rw [hFns2, Array.mem_append] at hf
    rcases hf with hU | hEx
    · exact hUserFns1NoRt f hU
    · exact noRuntimeOpInstr_of_noRtListBool f.body (hExtraNoRtCalls f hEx).1
  have hFnPlan1Calls : rdcFunctionCalls fnPlan1 [] = [ResidentRuntime.getTagName] := by
    simp [rdcFunctionCalls, rdcInstructionCalls, fnPlan1, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, Instruction.mapCalls]
  have hGetTagCalls : rdcFunctionCalls ResidentRuntime.getTagFunction [] = [] := by decide +kernel
  have hAppendCalls : rdcFunctionCalls (ResidentPanicReport.appendFunction floorReportDescriptor) [] = [] := by
    decide +kernel
  have hResetCalls : rdcFunctionCalls (ResidentPanicReport.resetFunction floorReportDescriptor) [] = [] := by
    decide +kernel
  have hExpSubM2 : ∀ e ∈ pubExports, e ∈ m2.exports := by
    intro e he
    apply hExp2 e
    rw [hPubExportsLit] at he
    simp only [mPlan1, instC, Array.mem_append, Array.mem_push, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inl (Or.inl (Or.inr rfl))
  have hExpDefM2 : ∀ e ∈ pubExports, e ∈ m2.functions.map (·.name) := by
    intro e he
    rw [hFns2, Array.map_append, Array.mem_append]
    rw [hPubExportsLit] at he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact Array.mem_map.mpr ⟨fnPlan1, by simp [userFns1], rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.2, rfl⟩
    · left; exact Array.mem_map.mpr ⟨ResidentPanicReport.resetFunction floorReportDescriptor,
        by simp [userFns1], rfl⟩
  have hCallsDefM2 : ∀ f ∈ m2.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m2.functions.map (·.name) := by
    intro f hf c hc
    rw [hFns2, Array.mem_append] at hf
    rw [hFns2, Array.map_append, Array.mem_append]
    rcases hf with hU | hEx
    · simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · rw [hFnPlan1Calls] at hc; simp only [List.mem_singleton] at hc; subst hc
        left; exact Array.mem_map.mpr ⟨ResidentRuntime.getTagFunction, by simp [userFns1], rfl⟩
      · rw [hAppendCalls] at hc; cases hc
      · rw [hResetCalls] at hc; cases hc
      · rw [hGetTagCalls] at hc; cases hc
    · right
      have hSub := rdcFunctionCalls_subset_of_callsInList residentInstalledHelperNames.toList f
        (hExtraNoRtCalls f hEx).2 c hc
      exact Array.mem_toList_iff.mp (Array.toList_map ▸ (hExtraNames.2 c).mpr hSub)
  have hSFnM2 : ∀ f ∈ m2.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c := by
    intro f hf hSf c hc
    rw [hFns2, Array.mem_append] at hf
    rcases hf with hU | hEx
    · simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · rw [hFnPlan1Calls] at hc; simp only [List.mem_singleton] at hc; subst hc
        exact Or.inr rfl
      · rw [hAppendCalls] at hc; cases hc
      · rw [hResetCalls] at hc; cases hc
      · rw [hGetTagCalls] at hc; cases hc
    · have hEqOneOf4 : f = ResidentAllocator.frontierFunction 0 ∨
          f = ResidentAllocator.setFrontierFunction 0 ∨
          f = ResidentAllocator.rewindFunction 0 ∨
          f = ResidentAllocator.allocateFunction 0 := by
        have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
          fun g hg hNm => linker_fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
        rcases hSf with hPub | hGT
        · rw [hPubExportsLit] at hPub
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
          rcases hPub with h1 | h2 | h3 | h4 | h5 | h6
          · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
            rw [h1, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
          · exact Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm))
          · exact Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm)))
          · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm))))
          · exact Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm))))
          · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
            exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          rw [hGT, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
      rcases hEqOneOf4 with rfl | rfl | rfl | rfl
      · rw [plan1Helpers_facts.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.2] at hc; cases hc
  obtain ⟨pruned, hPruneOk, hPrunedExp, hPrunedImp, hPrunedOps, hPrunedInit,
      hPrunedMem, hPrunedGlob, hPrunedData, hPrunedFnsSub, hPrunedExpSurv, hPrunedClosed,
      hPrunedFnNd, hPrunedCDsEq0, hPrunedCDDispatch0, _⟩ :=
    pruneToExports_ok_of_closed_noInit S hImp2 hInit2 hM2FnNd hM2NoOps
      hExpSubM2 hExpDefM2 hCallsDefM2 (fun _ he => Or.inl he) hSFnM2
  have hPrunedClassify : ∀ f ∈ pruned.functions,
      f = fnPlan1 ∨
      f = ResidentPanicReport.resetFunction floorReportDescriptor ∨
      f = ResidentRuntime.getTagFunction ∨
      f = ResidentAllocator.frontierFunction 0 ∨
      f = ResidentAllocator.setFrontierFunction 0 ∨
      f = ResidentAllocator.rewindFunction 0 ∨
      f = ResidentAllocator.allocateFunction 0 := by
    intro f hf
    obtain ⟨hInM2, hSf⟩ := hPrunedFnsSub f hf
    rw [hFns2, Array.mem_append] at hInM2
    rcases hInM2 with hU | hEx
    · simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        rcases hSf with hPub | hGT
        · rw [hPubExportsLit] at hPub
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
          rcases hPub with h | h | h | h | h | h <;> exact absurd h (by decide)
        · exact absurd hGT (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
        fun g hg hNm => linker_fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
      rcases hSf with hPub | hGT
      · rw [hPubExportsLit] at hPub
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
        rcases hPub with h1 | h2 | h3 | h4 | h5 | h6
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          rw [h1, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm)))))))
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
      · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        rw [hGT, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
  have hFnPlan1InPruned : fnPlan1 ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv `main (by rw [hPubExportsLit]; simp)
    rcases hPrunedClassify g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
  have hGetTagInPruned : ResidentRuntime.getTagFunction ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedClosed fnPlan1 hFnPlan1InPruned ResidentRuntime.getTagName
      (by rw [hFnPlan1Calls]; simp)
    rcases hPrunedClassify g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact hg
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
  have hPrunedMemEq : pruned.memory = some ResidentRuntime.residentMemory := hPrunedMem.trans hMem2
  have hPrunedGlobEq : pruned.globals = #[rprHeapStartGlobal] := hPrunedGlob.trans hGlob2
  have hPrunedDataEq : pruned.dataSegments = #[] := hPrunedData.trans hData2
  have hPrunedCDsEq : pruned.closureDescriptors = #[] := hPrunedCDsEq0.trans hCDs2
  have hPrunedCDDispatchEq : pruned.closureDispatch = #[] := hPrunedCDDispatch0.trans hCD2
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hPrunedFnNd
    · rw [hPrunedCDDispatchEq]; simp
    · simp [hPrunedCDsEq]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · have hOps0 : collectRuntimeOps pruned.functions = #[] :=
        collectRuntimeOps_eq_empty_of_no_ops pruned.functions
          (fun f hf => hM2NoOps f (hPrunedFnsSub f hf).1)
      apply runtimeOperationsValid_of_cover; simp [hPrunedOps, hOps0, runtimeOperationsCover]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · rw [hPrunedImp, hPrunedOps]; rfl
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simpa using hPrunedFnNd
    · rw [hPrunedExp, hPubExportsLit]; decide
    · intro e he
      rw [hPrunedExp] at he
      obtain ⟨f, hf, hNm⟩ := hPrunedExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · rw [hPrunedMemEq]
      refine ⟨by decide, (fun _ h => by cases h), ?_, by rw [hPrunedDataEq]; intro d hd; simp at hd⟩
      intro expName hEN e he
      have hENEq : expName = "memory" := by simpa [ResidentRuntime.residentMemory] using hEN.symm
      subst hENEq
      rw [hPrunedExp, hPubExportsLit] at he
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact simple_name_toString_ne_memory "main" (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact resetName_toString_ne_memory
    · rw [hPrunedInit]; simp
    · intro init hinit; rw [hPrunedInit] at hinit; simp at hinit
    · simp [Module.lazyCacheInitializersValid, hPrunedInit, listAllUnique]
    · intro g hg; rw [hPrunedGlobEq] at hg
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; rfl
    · have hPrunedMemSome : pruned.memory.isSome = true := by rw [hPrunedMemEq]; rfl
      have hPrunedGlob0 : pruned.globalKinds[0]? = some .uint32 := by
        simp [Module.globalKinds, Module.cacheGlobalKinds, hPrunedInit, hPrunedGlobEq]; rfl
      intro f hf
      rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- `validateFunction pruned fnPlan1 = .ok ()`
        have hGetTagSig : pruned.checkIndex.callSignature? (.declaration ResidentRuntime.getTagName) =
            some { params := #[.tobject], results := #[.uint64] } := by
          rw [checkIndex_decl_of_empty_imports pruned hPrunedImp hPrunedFnNd ResidentRuntime.getTagName]
          have hFindGT : pruned.functions.toList.find? (·.name == ResidentRuntime.getTagName) =
              some ResidentRuntime.getTagFunction := by
            have hNE : pruned.functions.toList.find? (·.name == ResidentRuntime.getTagName) ≠ none := by
              intro hN
              exact List.find?_eq_none.mp hN ResidentRuntime.getTagFunction
                (Array.mem_toList_iff.mpr hGetTagInPruned) (by simp [ResidentRuntime.getTagFunction])
            cases hF : pruned.functions.toList.find? (·.name == ResidentRuntime.getTagName) with
            | none => exact absurd hF hNE
            | some g =>
                have hMemG := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
                have hNmG := beq_iff_eq.mp (List.find?_some (p := fun (y : Function) =>
                  y.name == ResidentRuntime.getTagName) hF)
                exact congrArg some (linker_fn_eq_of_name_eq_of_nodup hPrunedFnNd hMemG hGetTagInPruned hNmG)
          rw [hFindGT]
          simp [Function.signature, ResidentRuntime.getTagFunction]
        exact validateFunction_inlinedGetTagMain hPrunedMemSome hGetTagSig
          hXEscNeR0 hXEscNeR1 hXEscNeObj hXEscNeRes
      · exact validateFunction_resetFunction hPrunedMemSome
      · exact validateFunction_getTagFunction hPrunedMemSome
      · exact validateFunction_frontierFunction hPrunedGlob0
      · exact validateFunction_setFrontierFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_rewindFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_allocateFunction hPrunedMemSome hPrunedGlob0
  -- `rlCheckPostconditions rprPolicy pruned = .ok ()`
  have hPostCond : rlCheckPostconditions rprPolicy pruned = .ok () := by
    unfold rlCheckPostconditions
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      hValPruned, hPrunedMemEq, hPrunedImp, hPrunedOps, hPrunedExp, pubExports,
      pure, Except.pure]
  -- Assemble `ResidentLinker.linkModule rprPolicy instC = .ok pruned`
  have hLinkModOk : ResidentLinker.linkModule rprPolicy instC = .ok pruned := by
    unfold ResidentLinker.linkModule
    rw [hValPol]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hValI]
    change (CachedExport.route instC pubExports |>.mapError Source.CompileError.manifest) >>= (fun mod => _) = _
    rw [route_empty_initializers (by rfl : instC.initializers = #[])]
    simp only [Except.mapError, Bind.bind, Except.bind]
    rw [hRewGetTag, hValRewGetTag]
    simp only [hRefineId]
    have hRelIn : rprPolicy.steps.contains .releases = true := by
      rw [← Array.contains_toList, hStepsList]; decide
    rw [hRelIn]; simp only [↓reduceIte]
    have hModId : ({ instC with functions := instC.functions } : Fir.Wasm.Module) = instC := rfl
    rw [hModId, hSpecId, hSTC]; dsimp only
    rw [hValI]
    have hValEach : rprPolicy.validateEachStep = false := rfl
    rw [hValEach]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hStepsPlannedOk]; dsimp only
    have hPub : rprPolicy.publicExports = some pubExports := rfl
    rw [hPub]; dsimp only
    unfold rlTransform; dsimp only; rw [hPruneOk]
    simp only [Except.mapError]
    rw [hPostCond]
  -- Apply `reserveRange_ok_of_linked_noBounds`!
  have hAllocInPruned :
      ResidentAllocator.frontierFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.setFrontierFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.rewindFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.allocateFunction 0 ∈ pruned.functions := by
    have hHasByName : ∀ (fn : Function), fn ∈ extraHelpers → fn.name ∈ ResidentLinker.allocatorExports →
        fn ∈ pruned.functions := by
      intro fn hfn hInExp
      obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv fn.name (by
        simp only [pubExports, Array.mem_push, Array.mem_append]; exact Or.inl (Or.inr hInExp))
      have hGInM2 := (hPrunedFnsSub g hg).1
      have hFInM2 : fn ∈ m2.functions := by rw [hFns2, Array.mem_append]; exact Or.inr hfn
      have hGF : g = fn := linker_fn_eq_of_name_eq_of_nodup hM2FnNd hGInM2 hFInM2 hNm
      exact hGF ▸ hg
    exact ⟨hHasByName _ hExtraAlloc.1 (by simp [ResidentAllocator.frontierFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.1 (by simp [ResidentAllocator.setFrontierFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.2.1 (by simp [ResidentAllocator.rewindFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.2.2 (by simp [ResidentAllocator.allocateFunction, ResidentLinker.allocatorExports])⟩
  have hRprMatch : ∀ f ∈ pruned.functions,
      (f.name = ResidentPanicReport.appendName → f = ResidentPanicReport.appendFunction floorReportDescriptor) ∧
      f.name ≠ ResidentPanicReport.appendBoundsName ∧
      (f.name = ResidentPanicReport.resetName → f = ResidentPanicReport.resetFunction floorReportDescriptor) := by
    intro f hf
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun h => absurd h (by decide), by decide, fun h => ?_⟩
    · exact absurd h (by decide)
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hNoFallback : ∀ f ∈ pruned.functions, f.name ∉ ResidentFallback.helperNames := by
    intro f hf hIn
    have hInLit : f.name = `fir_ext_panicCore := by
      have hMemL := Array.mem_toList_iff.mpr hIn
      rw [rfb_and_rarr_ext_eval.1] at hMemL
      simpa using hMemL
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert hInLit <;> decide
  have hNoBounds : ∀ f ∈ pruned.functions,
      ∀ bf ∈ ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName), f.name ≠ bf.name := by
    intro f hf bf hbf hEq
    have hBoundsNames : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
        [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
         `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
      have hRaw : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
          [ResidentArray.externalName `Array.get!InternalBorrowed,
           ResidentArray.externalName `Array.get!Internal,
           ResidentArray.externalName `Array.set!,
           ResidentArray.externalName `Array.get!InternalBorrowed,
           ResidentArray.externalName `Array.get!Internal,
           ResidentArray.externalName `Array.set!] := rfl
      rw [hRaw, rfb_and_rarr_ext_eval.2.1, rfb_and_rarr_ext_eval.2.2.1, rfb_and_rarr_ext_eval.2.2.2]
    have hInLit : f.name ∈ [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal,
        `fir_ext_Array_set!] := by
      have hMem : bf.name ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) :=
        List.mem_map.mpr ⟨bf, Array.mem_toList_iff.mpr hbf, rfl⟩
      rw [hBoundsNames] at hMem
      have hMem' := hEq ▸ hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem' ⊢
      rcases hMem' with h | h | h | h | h | h <;> simp [h]
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert hInLit <;> decide
  obtain ⟨hBoundsId, final, hResOk, hValFinal, hFinalMem, hFinalImp, hFinalOps, hFinalExp, _⟩ :=
    reserveRange_ok_of_linked_noBounds hValPruned hPrunedOps hPrunedMemEq hPrunedDataEq
      hPrunedInit hPrunedGlobEq (by rw [hPrunedExp]; simp [pubExports])
      hRprMatch hNoFallback hNoBounds hAllocInPruned
  have hLinkFull : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare rawC) (#[`main].map binaryName))
      (BinaryNames.prepare rawC) = .ok (final, floorReportDescriptor) := by
    unfold ResidentPanicReport.link
    rw [hInst]; simp only [Bind.bind, Except.bind, hPrepEq]
    have hPolEq : ({ policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } :
        ResidentLinker.Policy) = rprPolicy := rfl
    rw [hPolEq, hLinkModOk]
    simp only [Except.mapError, hBoundsId, hResOk, pure, Except.pure]
  have hMainInFinalExp : binaryName `main ∈ final.exports := by
    rw [hFinalExp, hPrunedExp, hPubExportsLit, hMainBin]; simp
  have hComp := compileBinaryArtifact_of_link_ok hTail hLinkFull
  refine ⟨hAcc, hSup, ⟨rawC, final, hTail, hLinkFull, hValFinal, hFinalImp.trans hPrunedImp,
    hFinalOps, hMainInFinalExp⟩, ?_⟩
  rcases hComp with ⟨art, hArt, hArtLinked, _⟩ | hErr
  · exact Or.inl ⟨art, hArt, hArtLinked ▸ hValFinal, hArtLinked ▸ hMainInFinalExp⟩
  · exact Or.inr hErr

end Fir.Compiler.LinkCoverage
