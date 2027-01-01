import Fir.Compiler.LinkCoverage.Definitions

/-! The linking policy, source tail calls and what linking establishes. -/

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

/-! ## Part 2A: Policy, Source-Tail-Call, & Postcondition Closure Theorems -/

/-- `ResidentLinker.validatePolicy` succeeds unconditionally on
`closedReportPolicy m entries` whenever `entries.toList.Nodup`. -/
theorem validatePolicy_closedApplicationAvailable_ok
    (m : Fir.Wasm.Module) {entries : Array Name} (hNd : entries.toList.Nodup) :
    rlValidatePolicy (closedReportPolicy m entries) = .ok () := by
  have hSteps :
      rlHasDuplicates (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps) = false ∧
      rlIncompatiblePair (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps)
        .numericStrict .numericAvailable = false ∧
      rlIncompatiblePair (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps)
        .floatStrict .floatAvailable = false ∧
      ¬ (((ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).filter
        fun step => step == .arraysStrict || step == .arraysAvailable ||
          step == .arraysTrustedStrict || step == .arraysTrustedAvailable).size > 1) ∧
      ¬ (((ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).filter
        fun step => step == .byteArraysAvailable || step == .byteArraysTrustedAvailable).size > 1) ∧
      rlIncompatiblePair (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps)
        .natModStrict .natModAvailable = false := by
    unfold ResidentLinker.availableCommonSteps
    generalize m.runtimeOperations.contains .getTag = b1
    generalize m.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> decide +kernel
  have hPubNd := rlHasDuplicates_false_of_nodup (publicExports_nodup hNd)
  have hNonEmpty :
      ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName).isEmpty = false := by
    simp [Array.isEmpty]
  unfold rlValidatePolicy closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
  dsimp only [Option.map]
  simp only [hSteps.1, hSteps.2.1, hSteps.2.2.1, hSteps.2.2.2.2.2, hPubNd, hNonEmpty,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right hSteps.2.2.2.1, ite_eq_right hSteps.2.2.2.2.1]

/-- `ResidentLinker.sourceTailCalls` always succeeds on
`closedReportPolicy m entries` (it uses `.directSelfTailCallsAvailable`, not
`.directSelfTailCallsRequired`). -/
theorem sourceTailCalls_closedApplicationAvailable_ok
    (src mod : Fir.Wasm.Module) (entries : Array Name) :
    rlSourceTailCalls (closedReportPolicy src entries).steps mod =
      .ok { mod with functions := mod.functions.map fun f => (TailCall.rewriteFunction f).1 } := by
  have hAny : (closedReportPolicy src entries).steps.any rlIsTailCallStep = true := by
    unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
      ResidentLinker.availableCommonSteps
    dsimp only
    generalize src.runtimeOperations.contains .getTag = b1
    generalize src.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> decide +kernel
  have hNoReq : (closedReportPolicy src entries).steps.contains .directSelfTailCallsRequired = false := by
    unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
      ResidentLinker.availableCommonSteps
    dsimp only
    generalize src.runtimeOperations.contains .getTag = b1
    generalize src.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> decide +kernel
  unfold rlSourceTailCalls
  simp only [hAny, hNoReq, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    TailCall.eliminateDirectSelfCalls, Bind.bind, Except.bind, Except.mapError,
    pure, Except.pure, TailCall.rewriteFold]

private theorem checkPostconditions_all
    {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    (hOk : rlCheckPostconditions policy m = .ok ()) :
    Fir.Wasm.validateModule m = .ok () ∧
    (policy.requireResidentMemory = true → m.memory = some ResidentRuntime.residentMemory) ∧
    (policy.requireZeroImports = true → m.imports = #[]) ∧
    (policy.requireNoRuntimeOperations = true → m.runtimeOperations = #[]) ∧
    (∀ exps, policy.publicExports = some exps → m.exports = exps) := by
  unfold rlCheckPostconditions at hOk
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hOk
  cases hVal : Fir.Wasm.validateModule m with
  | error e => simp [hVal] at hOk
  | ok u =>
      cases u
      simp only [hVal] at hOk
      split at hOk; · cases hOk
      rename_i hMem
      split at hOk; · cases hOk
      rename_i hImp
      have hRest : ∀ (hX :
          (if (policy.requireNoRuntimeOperations && !m.runtimeOperations.isEmpty) = true then
            Except.error (Source.CompileError.manifest
              s!"resident linker left {m.runtimeOperations.size} runtime operation(s)")
          else
            match policy.publicExports with
            | some exports =>
                if (m.exports == exports) = true then Except.ok ()
                else Except.error (Source.CompileError.manifest
                  s!"resident linker produced exports {repr m.exports}, expected {repr exports}")
            | _ => Except.ok ()) = .ok ()),
          (policy.requireNoRuntimeOperations = true → m.runtimeOperations = #[]) ∧
          (∀ exps, policy.publicExports = some exps → m.exports = exps) := by
        intro hX
        split at hX; · cases hX
        rename_i hOps
        refine ⟨?_, ?_⟩
        · intro hReq
          have hNE : m.runtimeOperations.isEmpty = true := by
            cases hE : m.runtimeOperations.isEmpty with
            | true => rfl
            | false => simp [hReq, hE] at hOps
          exact Array.isEmpty_iff.mp hNE
        · intro exps hExp
          simp only [hExp] at hX
          split at hX
          · exact eq_of_beq ‹_›
          · cases hX
      have hMem' : policy.requireResidentMemory = true → m.memory = some ResidentRuntime.residentMemory := by
        intro hReq
        have hEq : (m.memory == some ResidentRuntime.residentMemory) = true := by
          cases hB : (m.memory == some ResidentRuntime.residentMemory) with
          | true => rfl
          | false => simp [hReq, bne, hB] at hMem
        exact eq_of_beq hEq
      have hImp' : policy.requireZeroImports = true → m.imports = #[] := by
        intro hReq
        have hNE : m.imports.isEmpty = true := by
          cases hE : m.imports.isEmpty with
          | true => rfl
          | false => simp [hReq, hE] at hImp
        exact Array.isEmpty_iff.mp hNE
      cases hAl : policy.allowedExternalImports with
      | none =>
          simp only [hAl] at hOk
          obtain ⟨hOps', hExp'⟩ := hRest hOk
          exact ⟨rfl, hMem', hImp', hOps', hExp'⟩
      | some decls =>
          simp only [hAl] at hOk
          split at hOk; · cases hOk
          obtain ⟨hOps', hExp'⟩ := hRest hOk
          exact ⟨rfl, hMem', hImp', hOps', hExp'⟩

/-- Any successful `ResidentLinker.linkModule` under `closedReportPolicy`
guarantees symbolic validation, resident memory, zero imports, zero runtime
operations, and exact export/definition readiness for every `e ∈ entries`. -/
theorem linkModule_postconditions_of_ok
    {src m linked : Fir.Wasm.Module} {entries : Array Name}
    (hLink : ResidentLinker.linkModule (closedReportPolicy src entries) m = .ok linked) :
    Fir.Wasm.validateModule linked = .ok () ∧
    linked.memory = some ResidentRuntime.residentMemory ∧
    linked.imports = #[] ∧
    linked.runtimeOperations = #[] ∧
    linked.exports =
      (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName ∧
    (∀ e ∈ entries,
      binaryName e ∈ linked.exports ∧
      ∃ fn ∈ linked.functions, fn.name = binaryName e) := by
  have hPost : rlCheckPostconditions (closedReportPolicy src entries) linked = .ok () := by
    unfold ResidentLinker.linkModule at hLink
    simp only [Bind.bind, Except.bind, Except.mapError, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hLink
    repeat' first
      | split at hLink
      | cases hLink
    all_goals assumption
  obtain ⟨hVal, hMem, hImp, hOps, hExp⟩ := checkPostconditions_all hPost
  have hMemEq := hMem rfl
  have hImpEq := hImp rfl
  have hOpsEq := hOps rfl
  have hExpEq := hExp _ rfl
  refine ⟨hVal, hMemEq, hImpEq, hOpsEq, hExpEq, ?_⟩
  intro e he
  have hInExp : binaryName e ∈ linked.exports := by
    rw [hExpEq]
    exact Array.mem_push.mpr (Or.inl (Array.mem_append.mpr (Or.inl (Array.mem_map_of_mem he))))
  have ⟨hShape, _, _⟩ := ecValidateModuleParts hVal
  have hDef := ecExportsInFunctions hShape (binaryName e) hInExp
  obtain ⟨fn, hFn, hName⟩ := Array.mem_map.mp hDef
  exact ⟨hInExp, fn, hFn, hName⟩

private theorem rprValidateOutput_inv {m out : Fir.Wasm.Module}
    (h : rprValidateOutput m = .ok out) :
    Fir.Wasm.validateModule m = .ok () ∧ out = m := by
  unfold rprValidateOutput at h
  cases hV : Fir.Wasm.validateModule m with
  | error e => simp [hV, Except.map, Except.mapError] at h
  | ok u =>
      cases u
      simp only [hV, Except.map, Except.mapError, Except.ok.injEq] at h
      exact ⟨rfl, h.symm⟩

private theorem installBounds_preserves_metadata
    (desc : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    (ResidentPanicReport.installBounds desc m).imports = m.imports ∧
    (ResidentPanicReport.installBounds desc m).exports = m.exports ∧
    (ResidentPanicReport.installBounds desc m).runtimeOperations = m.runtimeOperations ∧
    (ResidentPanicReport.installBounds desc m).memory = m.memory := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem reserveRange_postconditions
    {desc : ResidentPanicReport.Descriptor} {m final : Fir.Wasm.Module}
    (h : ResidentPanicReport.reserveRange desc m = .ok final) :
    Fir.Wasm.validateModule final = .ok () ∧
    final.memory.isSome = true ∧
    final.imports = m.imports ∧
    final.runtimeOperations = m.runtimeOperations ∧
    final.exports = m.exports := by
  unfold ResidentPanicReport.reserveRange at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' first
    | split at h
    | cases h
  all_goals
    obtain ⟨hV, rfl⟩ := rprValidateOutput_inv h
    exact ⟨hV, rfl, rfl, rfl, rfl⟩

/-- Any successful `ResidentPanicReport.link` under
`closedApplicationAvailablePolicy` guarantees all postconditions required by
`compileBinaryArtifact`: symbolic validation, `memory.isSome = true`,
`runtimeOperations = #[]`, `imports = #[]`, and export/definition readiness for
every `e ∈ entries`. -/
theorem link_postconditions_of_ok
    {prepared linked : Fir.Wasm.Module} {entries : Array Name}
    {desc : ResidentPanicReport.Descriptor}
    (hLink : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName))
      prepared = .ok (linked, desc)) :
    Fir.Wasm.validateModule linked = .ok () ∧
    linked.memory.isSome = true ∧
    linked.runtimeOperations = #[] ∧
    linked.imports = #[] ∧
    linked.exports =
      (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName ∧
    (∀ e ∈ entries,
      binaryName e ∈ linked.exports ∧
      ∃ fn ∈ linked.functions, fn.name = binaryName e) := by
  unfold ResidentPanicReport.link at hLink
  simp only [Bind.bind, Except.bind, Except.mapError, pure, Except.pure] at hLink
  cases hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes } prepared with
  | error e => simp [hInst] at hLink
  | ok pInst =>
      obtain ⟨installed, desc'⟩ := pInst
      simp only [hInst] at hLink
      have hPolEq :
          { ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName) with
            publicExports :=
              (ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName)).publicExports.map
                (·.push ResidentPanicReport.resetName) } =
          closedReportPolicy prepared entries := rfl
      rw [hPolEq] at hLink
      cases hRL : ResidentLinker.linkModule (closedReportPolicy prepared entries) installed with
      | error e => simp [hRL] at hLink
      | ok mid =>
          simp only [hRL] at hLink
          cases hRR : ResidentPanicReport.reserveRange desc' (ResidentPanicReport.installBounds desc' mid) with
          | error e => simp [hRR] at hLink
          | ok fin =>
              simp only [hRR, Except.ok.injEq, Prod.mk.injEq] at hLink
              obtain ⟨rfl, rfl⟩ := hLink
              obtain ⟨_, _, hMidImp, hMidOps, hMidExp, _⟩ := linkModule_postconditions_of_ok hRL
              have hIB := installBounds_preserves_metadata desc' mid
              obtain ⟨hFinVal, hFinMem, hFinImp, hFinOps, hFinExp⟩ := reserveRange_postconditions hRR
              have hImpEmpty : fin.imports = #[] := by rw [hFinImp, hIB.1, hMidImp]
              have hOpsEmpty : fin.runtimeOperations = #[] := by rw [hFinOps, hIB.2.2.1, hMidOps]
              have hExpEq : fin.exports =
                  (entries.map binaryName ++ ResidentLinker.allocatorExports).push
                    ResidentPanicReport.resetName := by
                rw [hFinExp, hIB.2.1, hMidExp]
              refine ⟨hFinVal, hFinMem, hOpsEmpty, hImpEmpty, hExpEq, ?_⟩
              intro e he
              have hInExp : binaryName e ∈ fin.exports := by
                rw [hExpEq]
                exact Array.mem_push.mpr (Or.inl (Array.mem_append.mpr (Or.inl (Array.mem_map_of_mem he))))
              have ⟨hShape, _, _⟩ := ecValidateModuleParts hFinVal
              have hDef := ecExportsInFunctions hShape (binaryName e) hInExp
              obtain ⟨fn, hFn, hName⟩ := Array.mem_map.mp hDef
              exact ⟨hInExp, fn, hFn, hName⟩

/-- Composes `link_postconditions_of_ok` with
`EncodeCoverage.compileBinaryArtifact_of_linked_valid`: once
`lowerWithTailCalls` and `ResidentPanicReport.link` succeed,
`compileBinaryArtifact` NEVER fails in its closure checks or binary encoder —
it either produces a `BinaryArtifact` (within `maxBinaryBytes`, with every
`binaryName e` exported and defined) or returns `binaryTooLargeError`. -/
theorem compileBinaryArtifact_of_link_ok
    {program : ImpureProgram} {entries : Array Name}
    {source linked : Fir.Wasm.Module} {desc : ResidentPanicReport.Descriptor}
    (hTail : Fir.Compiler.Contract.lowerWithTailCalls program = .ok source)
    (hLink : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy
        (BinaryNames.prepare source) (entries.map binaryName))
      (BinaryNames.prepare source) = .ok (linked, desc)) :
    (∃ art : BinaryArtifact,
      compileBinaryArtifact program entries = .ok art ∧
      art.linked = linked ∧
      art.source = source ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries,
        binaryName e ∈ art.linked.exports ∧
        ∃ fn ∈ art.linked.functions, fn.name = binaryName e)) ∨
    ∃ n, compileBinaryArtifact program entries = .error (binaryTooLargeError n) := by
  obtain ⟨hVal, hMem, hOps, hImp, _, hAllE⟩ := link_postconditions_of_ok hLink
  have hOpsEmpty : linked.runtimeOperations.isEmpty = true := by simp [hOps]
  have hImpsAll : linked.imports.all (·.operation?.isNone) = true := by simp [hImp]
  rcases EncodeCoverage.compileBinaryArtifact_of_linked_valid
      hTail hLink hVal hMem hOpsEmpty hImpsAll with ⟨art, hArt, hL, hS, hSz⟩ | hLarge
  · left
    exact ⟨art, hArt, hL, hS, hSz, hL ▸ hAllE⟩
  · right
    exact hLarge

end Fir.Compiler.LinkCoverage
