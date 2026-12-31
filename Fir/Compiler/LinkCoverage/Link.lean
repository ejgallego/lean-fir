import Fir.Compiler.LinkCoverage.Policy
import Fir.Compiler.LinkCoverage.PanicBounds
import Fir.Compiler.LinkCoverage.PlanOne
import Fir.Compiler.LinkCoverage.PlanTwo

/-! Linking accepted scalar programs succeeds. -/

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

/-! ## Part 4: Constructive End-to-End `ResidentPanicReport.link` & `compileBinaryArtifact` Coverage -/

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hInj : ∀ a b, f a = f b → a = b) {xs : List α} (hNd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      have ⟨hNotIn, hRest⟩ := List.nodup_cons.mp hNd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hMem => ?_, ih hRest⟩
      obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hMem
      exact hNotIn (hInj b a hEq ▸ hb)

private theorem rdcInstructionCalls_subset_of_check {m : Fir.Wasm.Module} {fn : Function}
    (hImpEmpty : m.imports = #[])
    (hFnNd : (m.functions.map (·.name)).toList.Nodup) :
    ∀ (code : List Instruction) (labels : List LabelTarget) (stIn : Option OperandStack)
      (flow : Flow) (acc : List Name),
      checkInstructions { validationContext m.checkIndex m fn with labels := labels } stIn code = .ok flow →
      (∀ c ∈ acc, c ∈ m.functions.map (·.name)) →
      ∀ c ∈ code.foldl rdcInstructionCalls acc, c ∈ m.functions.map (·.name) := by
  have hStep : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n →
      ∀ (lbs : List LabelTarget) (s0 : Option OperandStack) (fl : Flow) (ac : List Name),
        checkInstruction { validationContext m.checkIndex m fn with labels := lbs } s0 i = .ok fl →
        (∀ x ∈ ac, x ∈ m.functions.map (·.name)) →
        ∀ x ∈ rdcInstructionCalls ac i, x ∈ m.functions.map (·.name) := by
    intro n
    induction n with
    | zero => intro i hSz; cases i <;> simp at hSz
    | succ k ihN =>
        have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k →
            ∀ (lbs : List LabelTarget) (s0 : Option OperandStack) (fl : Flow) (ac : List Name),
              checkInstructions { validationContext m.checkIndex m fn with labels := lbs } s0 xs = .ok fl →
              (∀ x ∈ ac, x ∈ m.functions.map (·.name)) →
              ∀ x ∈ xs.foldl rdcInstructionCalls ac, x ∈ m.functions.map (·.name) := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _ ac _ hAc x hx; exact hAc x hx
          | cons hd tl ihL =>
              intro hSz lbs s0 fl ac hC hAc x hx
              simp only [List.foldl_cons] at hx
              rw [checkInstructions_cons] at hC
              cases h1 : checkInstruction { validationContext m.checkIndex m fn with labels := lbs } s0 hd with
              | error _ => simp [h1, Bind.bind, Except.bind] at hC
              | ok fl1 =>
                  rw [h1] at hC; simp only [Bind.bind, Except.bind] at hC
                  cases h2 : checkInstructions { validationContext m.checkIndex m fn with labels := lbs } fl1.fallthrough tl with
                  | error _ => simp [h2] at hC
                  | ok fl2 =>
                      exact ihL (by simp at hSz; omega) lbs fl1.fallthrough fl2 _ h2
                        (ihN hd (by simp at hSz; omega) lbs s0 fl1 ac h1 hAc) x hx
        intro i hSz lbs s0 fl ac hC hAc x hx
        cases i with
        | call t =>
            cases t with
            | runtime _ => unfold rdcInstructionCalls at hx; exact hAc x hx
            | declaration nm =>
                unfold rdcInstructionCalls at hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hOld
                · simp only [checkInstruction] at hC
                  cases hSig : ({ validationContext m.checkIndex m fn with labels := lbs }).callSignature? (.declaration x) with
                  | none => simp [hSig] at hC
                  | some _ =>
                      change m.checkIndex.callSignature? (.declaration x) = some _ at hSig
                      rw [checkIndex_decl_of_empty_imports m hImpEmpty hFnNd x] at hSig
                      cases hF : m.functions.toList.find? (·.name == x) with
                      | none => simp [hF] at hSig
                      | some g =>
                          have hMemG := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
                          have hEqG := beq_iff_eq.mp (List.find?_some (p := fun (y : Function) => y.name == x) hF)
                          exact Array.mem_map.mpr ⟨g, hMemG, hEqG⟩
                · exact hAc x hOld
        | block lbl b =>
            unfold rdcInstructionCalls at hx
            simp only [checkInstruction] at hC
            cases hB : checkInstructions { validationContext m.checkIndex m fn with labels := { fvarId := lbl, stack? := s0 } :: lbs } s0 b with
            | error _ => simp [hB, Bind.bind, Except.bind] at hC
            | ok fb => exact goL b (by simp at hSz; omega) _ s0 fb ac hB hAc x hx
        | loop lbl b =>
            unfold rdcInstructionCalls at hx
            simp only [checkInstruction] at hC
            cases hB : checkInstructions { validationContext m.checkIndex m fn with labels := { fvarId := lbl, stack? := s0 } :: lbs } s0 b with
            | error _ => simp [hB, Bind.bind, Except.bind] at hC
            | ok fb => exact goL b (by simp at hSz; omega) _ s0 fb ac hB hAc x hx
        | ifElse t e =>
            unfold rdcInstructionCalls at hx
            let ctx : CheckContext := { validationContext m.checkIndex m fn with labels := lbs }
            change checkInstruction ctx s0 (.ifElse t e) = .ok fl at hC
            simp only [checkInstruction] at hC
            cases hBI : (s0.mapM fun stack => popKinds ctx.function.name stack [.uint32]) with
            | error _ => simp [hBI, Bind.bind, Except.bind] at hC
            | ok bi =>
                rw [hBI] at hC; simp only [Bind.bind, Except.bind] at hC
                cases hT : checkInstructions ctx bi t with
                | error _ => simp [hT] at hC
                | ok ft =>
                    rw [hT] at hC; simp only [] at hC
                    cases hE : checkInstructions ctx bi e with
                    | error _ => simp [hE] at hC
                    | ok fe =>
                        exact goL e (by simp at hSz; omega) lbs bi fe _ hE
                          (goL t (by simp at hSz; omega) lbs bi ft ac hT hAc) x hx
        | _ => unfold rdcInstructionCalls at hx; exact hAc x hx
  intro code
  induction code with
  | nil => intro _ _ _ acc _ hAcc c hc; exact hAcc c hc
  | cons instr rest ih =>
      intro labels stIn flow acc hChk hAcc c hc
      simp only [List.foldl_cons] at hc
      rw [checkInstructions_cons] at hChk
      cases hOne : checkInstruction { validationContext m.checkIndex m fn with labels := labels } stIn instr with
      | error _ => simp [hOne, Bind.bind, Except.bind] at hChk
      | ok f1 =>
          rw [hOne] at hChk; simp only [Bind.bind, Except.bind] at hChk
          cases hTail : checkInstructions { validationContext m.checkIndex m fn with labels := labels } f1.fallthrough rest with
          | error _ => simp [hTail] at hChk
          | ok f2 =>
              exact ih labels f1.fallthrough f2 (rdcInstructionCalls acc instr) hTail
                (hStep (sizeOf instr) instr (Nat.le_refl _) labels stIn f1 acc hOne hAcc) c hc

private theorem rdcFunctionCalls_subset_of_valid_closed {m : Fir.Wasm.Module} {fn : Function}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hImpEmpty : m.imports = #[])
    (hFnMem : fn ∈ m.functions) :
    ∀ c ∈ rdcFunctionCalls fn [], c ∈ m.functions.map (·.name) := by
  have ⟨hFnNd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFnsOk⟩ := validateModuleShape_facts hValid
  obtain ⟨_, _, flow, hChk, _, _⟩ := validateFunction_facts (hFnsOk fn hFnMem)
  exact rdcInstructionCalls_subset_of_check hImpEmpty hFnNd fn.body [] (some []) flow [] hChk
    (fun _ h => by cases h)

theorem noCheckedDecInstr_of_noRuntimeOpInstr :
    ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → LinkerNoRuntimeOpInstr i → NoCheckedDecInstr i := by
  intro n
  induction n with
  | zero => intro i hSz; cases i <;> simp at hSz
  | succ k ih =>
      intro i hSz hi
      cases i with
      | call t =>
          cases t with
          | runtime _ => unfold LinkerNoRuntimeOpInstr at hi; exact False.elim hi
          | declaration _ => unfold NoCheckedDecInstr; trivial
      | block _ b =>
          unfold LinkerNoRuntimeOpInstr at hi; unfold NoCheckedDecInstr
          intro x hx
          exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi x hx)
      | loop _ b =>
          unfold LinkerNoRuntimeOpInstr at hi; unfold NoCheckedDecInstr
          intro x hx
          exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi x hx)
      | ifElse t e =>
          unfold LinkerNoRuntimeOpInstr at hi; unfold NoCheckedDecInstr
          exact ⟨fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi.1 x hx),
                 fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi.2 x hx)⟩
      | _ => unfold NoCheckedDecInstr; trivial

/-- **Part 4A — Constructive End-to-End `ResidentPanicReport.link` Coverage (Closed Scalar Programs):**
For EVERY multi-function, possibly recursive, runtime-op-free `Accepted ∧ SupportedEntries`
program without externs, cached initializers, or closure descriptors (with deduplicated
`entries`):
`lowerWithTailCalls`, `BinaryNames.prepare`, and `ResidentPanicReport.link` ALL succeed
constructively, producing a symbolically valid closed module with 2-page resident memory,
empty imports, empty runtime operations, and every `binaryName e` (`e ∈ entries`) exported
and defined. -/
theorem linker_fn_eq_of_name_eq_of_nodup {fns : Array Fir.Wasm.Function}
    (hNd : (fns.map (·.name)).toList.Nodup) {f g : Fir.Wasm.Function}
    (hf : f ∈ fns) (hg : g ∈ fns) (hEq : f.name = g.name) : f = g := by
  obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hf
  obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hg
  have hL : (fns.map (·.name)).toList = fns.toList.map (·.name) := Array.toList_map
  have hNd' : (fns.toList.map (·.name)).Nodup := hL ▸ hNd
  have h1 : i1 < (fns.toList.map (·.name)).length := by simpa using hi1
  have h2 : i2 < (fns.toList.map (·.name)).length := by simpa using hi2
  have hGetEq : (fns.toList.map (·.name))[i1]'h1 = (fns.toList.map (·.name))[i2]'h2 := by
    simp only [List.getElem_map, Array.getElem_toList, hAt1, hAt2, hEq]
  have hIdx := nodup_getElem_inj hNd' h1 h2 hGetEq
  subst hIdx; rw [← hAt1, hAt2]

theorem link_ok_of_closed_scalar_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hNoExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → False)
    (hNoErased : NoErasedCachedCalls m.program)
    (hDirect : DirectErasedJumpsProgram m.program)
    (hNoApply : NoApplyNameCollision m.program)
    (hClosedScalar : ∀ raw, Fir.Wasm.lower m.program = .ok raw →
      raw.runtimeOperations = #[] ∧ raw.initializers = #[] ∧ raw.closureDescriptors = #[])
    (hEntriesNd : entries.toList.Nodup) :
    ∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (entries.map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 } ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      (∀ e ∈ entries,
        binaryName e ∈ linked.exports ∧
        ∃ fn ∈ linked.functions, fn.name = binaryName e) := by
  have hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true :=
    fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)
  have hNoPanic : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → d.name ≠ `panicCore :=
    fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)
  obtain ⟨raw, lowered, installed, routed, hLow, hTail, hInst, hValInst, _, hRouteInst, _, hExpReady⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc hSup hResExt hNoPanic hNoErased hDirect hNoApply
  have ⟨hRawOps, hRawInit, hRawCDs⟩ := hClosedScalar raw hLow
  have hValRaw : Fir.Wasm.validateModule raw = .ok () := by
    obtain ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff m.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = raw := Except.ok.inj (hL'.symm.trans hLow)
    exact hEqR ▸ hVR'
  have hLowEq : lowered =
      { raw with functions := raw.functions.map fun f => (TailCall.rewriteFunction f).1 } :=
    Except.ok.inj (hTail.symm.trans (Coverage.lowerWithTailCalls_eq_of_valid hLow hValRaw))
  obtain ⟨declared, externals, hDeclOk, hExtOk, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  have hExtEmpty : externals = #[] := by
    have hNone : ∀ d ∈ m.program.decls, Fir.Wasm.externalDeclarationRow d = .ok none := by
      intro d hd
      unfold Fir.Wasm.externalDeclarationRow
      cases hV : d.value with
      | code _ => rfl
      | extern attr => exact False.elim (hNoExterns d hd attr hV)
    have hList : m.program.decls.toList.filterMapM Fir.Wasm.externalDeclarationRow = .ok [] := by
      have go : ∀ (xs : List (LCNF.Decl .impure)),
          (∀ d ∈ xs, Fir.Wasm.externalDeclarationRow d = .ok none) →
          xs.filterMapM Fir.Wasm.externalDeclarationRow = .ok [] := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons d rest ih =>
            intro hxs
            simp [List.filterMapM_cons, hxs d List.mem_cons_self,
              ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind]
      exact go m.program.decls.toList (fun d hd => hNone d (Array.mem_toList_iff.mp hd))
    rw [← Array.toArray_toList (xs := m.program.decls), List.filterMapM_toArray] at hExtOk
    rw [hList] at hExtOk
    simp only [Functor.map, Except.map, Except.ok.injEq] at hExtOk
    exact hExtOk.symm
  have hRawImp : raw.imports = #[] := by
    rw [hRawMod]; unfold loweredModule
    have hOps0 : collectRuntimeOps (declared ++ applyFunctions m.program m.program.decls declared) = #[] := by
      have := hRawOps; rw [hRawMod] at this; exact this
    simp [hOps0, hExtEmpty]
  have hLowImp : lowered.imports = #[] := by rw [hLowEq]; exact hRawImp
  have hLowOps : lowered.runtimeOperations = #[] := by rw [hLowEq]; exact hRawOps
  have hLowInit : lowered.initializers = #[] := by rw [hLowEq]; exact hRawInit
  have hLowCDs : lowered.closureDescriptors = #[] := by rw [hLowEq]; exact hRawCDs
  have ⟨hLowMem, hLowData, hLowGlob⟩ := lowerWithTailCalls_memory_data_globals hTail
  let prepared := BinaryNames.prepare lowered
  have hPrepImp : prepared.imports = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowImp]
  have hPrepOps : prepared.runtimeOperations = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowOps]
  have hPrepInit : prepared.initializers = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowInit]
  have hPrepCDs : prepared.closureDescriptors = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowCDs]
  have ⟨hPrepMem, hPrepData, hPrepGlob⟩ := prepare_preserves_memory_data_globals lowered
  have hPrepMemNone : prepared.memory = none := hPrepMem.trans hLowMem
  have hPrepDataEmpty : prepared.dataSegments = #[] := hPrepData.trans hLowData
  have hPrepGlobEmpty : prepared.globals = #[] := hPrepGlob.trans hLowGlob
  -- Function names in `prepared.functions` are all `binaryName _`, never `rlRewriteProbeName`,
  -- and never in `residentInstalledHelperNames`
  have hValLow : Fir.Wasm.validateModule lowered = .ok () := by
    have hNames := Coverage.accepted_program_names_unique hAcc
    obtain ⟨_, l', _, _, hT', hVL'⟩ :=
      GeneralCoverage.lowerWithTailCalls_ok_of_supported hSup.1 hNames
    have hEqL : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
    subst hEqL; exact hVL'
  have ⟨hPrepFnsBin, hPrepExpsBin, _⟩ := prepare_fn_names_and_exports_binary lowered hValLow
  -- Exact structure of `installed` from `installFunctions_ok_of_valid_no_panic`
  have hInstShape : installed = {
      prepared with
      functions := prepared.functions ++
        #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]
      exports := prepared.exports.push ResidentPanicReport.resetName
      memory := some ResidentRuntime.residentMemory } := by
    have hValPrep : Fir.Wasm.validateModule prepared = .ok () := by
      obtain ⟨_, l', _, _, hT', hVP', _, _, _, _, _⟩ :=
        EncodeCoverage.prepared_then_routed_ok_of_accepted hAcc hSup hResExt
      have hEqL : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
      dsimp only [prepared]
      exact hEqL ▸ hVP'
    have hInst2 := (installFunctions_ok_of_valid_no_panic hValPrep hPrepMemNone hPrepDataEmpty
      (fun imp himp => by rw [hPrepImp] at himp; simp at himp)
      (fun imp himp => by rw [hPrepImp] at himp; simp at himp)
      (fun fn hfn => by
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin fn hfn
        rw [hN]
        exact ⟨simple_fir_name_ne_binaryName fn0.name "panic_report_append",
               simple_fir_name_ne_binaryName fn0.name "panic_report_append_bounds",
               simple_fir_name_ne_binaryName fn0.name "panic_report_reset"⟩)
      (fun e he => by
        obtain ⟨n, hN⟩ := hPrepExpsBin e he
        rw [hN]; exact binaryName_ne_memory_str n)).1
    have hPair := Except.ok.inj (hInst.symm.trans hInst2)
    exact congrArg Prod.fst hPair
  have hInstImp : installed.imports = #[] := by rw [hInstShape]; exact hPrepImp
  have hInstOps : installed.runtimeOperations = #[] := by rw [hInstShape]; exact hPrepOps
  have hInstInit : installed.initializers = #[] := by rw [hInstShape]; exact hPrepInit
  have hInstCDs : installed.closureDescriptors = #[] := by rw [hInstShape]; exact hPrepCDs
  have hInstGlob : installed.globals = #[] := by rw [hInstShape]; exact hPrepGlobEmpty
  have hInstData : installed.dataSegments = #[] := by rw [hInstShape]; exact hPrepDataEmpty
  have hInstMem : installed.memory = some ResidentRuntime.residentMemory := by rw [hInstShape]
  have hRoutedEq : routed = installed := by
    have hR0 := route_empty_initializers (m := installed)
      (entries := (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName) hInstInit
    exact Except.ok.inj (hRouteInst.symm.trans hR0)
  subst routed
  have hPrepNoProbe : ∀ f ∈ prepared.functions, f.name ≠ rlRewriteProbeName := by
    intro f hf
    obtain ⟨orig, _, hBin⟩ := hPrepFnsBin f hf
    exact hBin ▸ binaryName_ne_probe orig.name
  -- Now trace `ResidentLinker.linkModule policy installed`
  let policy := ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName)
  let rprPolicy : ResidentLinker.Policy := {
    policy with
    publicExports := some ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName) }
  let pubExports : Array Name :=
    (entries.map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  have hBinNd : (entries.map binaryName).toList.Nodup := by
    rw [Array.toList_map]
    exact nodup_map_of_inj (fun a b h => Fir.Wasm.Symbol.binaryName_inj (congrArg Name.toString h)) hEntriesNd
  have hValPol : rlValidatePolicy rprPolicy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok prepared hEntriesNd
  have hRewEmpty : rlAvailableCallSiteRewrites rprPolicy.steps installed = #[] :=
    availableCallSiteRewrites_empty_of_empty hInstImp hInstOps
  have hRefineId : installed.functions.map (ResidentCallSite.refineFunctionLocals #[]) =
      installed.functions := by
    apply Array.ext'; rw [Array.toList_map]
    exact list_map_eq_self_of_forall _ _ (fun f _ => refineFunctionLocals_empty f)
  have hInstOpsCollect : collectRuntimeOps installed.functions = #[] := by
    have ⟨_, _, _, _, hCov, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := validateModuleShape_facts hValInst
    rw [hInstOps] at hCov
    cases hC : collectRuntimeOps installed.functions with
    | mk xs =>
        cases xs with
        | nil => rfl
        | cons op rest =>
            simp only [runtimeOperationsCover, hC] at hCov
            have hNE : ((#[] : Array RuntimeOp) == { toList := op :: rest }) = false := by
              cases hB : ((#[] : Array RuntimeOp) == { toList := op :: rest }) with
              | false => rfl
              | true =>
                  have := beq_iff_eq.mp hB
                  exact absurd (congrArg Array.size this) (by simp)
            rw [hNE] at hCov
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_cons] at hCov
            have hEmpty : (Std.HashSet.ofList ([] : List RuntimeOp)).contains op = false := by
              rw [Bool.eq_false_iff]; intro hM
              have := Std.HashSet.mem_ofList.mp (Std.HashSet.mem_iff_contains.mpr hM)
              cases this
            rw [hEmpty] at hCov; simp at hCov
  have hInstNoRt : ∀ f ∈ installed.functions, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i :=
    noRuntimeOpInstr_of_collectRuntimeOps_empty hInstOpsCollect
  have hSpecId : ResidentRelease.specializeCheckedDecrements installed = installed := by
    unfold ResidentRelease.specializeCheckedDecrements
    have hFns : installed.functions.map ResidentRelease.specializeCheckedDecrementFunction =
        installed.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold ResidentRelease.specializeCheckedDecrementFunction
      rw [specializeCheckedDecrementInstructions_no_dec _ _ (fun i hi =>
        noCheckedDecInstr_of_noRuntimeOpInstr (sizeOf i) i (Nat.le_refl _)
          (hInstNoRt f (Array.mem_toList_iff.mp hf) i hi))]
    simp only [hFns, hInstOpsCollect, Array.mapIdx_empty, hInstImp, Array.filter_empty, Array.append_empty]
    rw [← hInstImp, ← hInstOps]
  -- `sourceTailCalls` produces `postTC` with `validateModule postTC = .ok ()`
  let postTC : Fir.Wasm.Module := {
    installed with
    functions := installed.functions.map fun f => (TailCall.rewriteFunction f).1 }
  have hSTC : rlSourceTailCalls rprPolicy.steps installed = .ok postTC := by
    exact sourceTailCalls_closedApplicationAvailable_ok prepared installed entries
  have hValPostTC : Fir.Wasm.validateModule postTC = .ok () := by
    obtain ⟨r, _, hF, hVR⟩ := TailCall.eliminateDirectSelfCalls_total installed hValInst
    have hEq : r.module = postTC := by
      unfold TailCall.eliminateDirectSelfCalls at hF
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        TailCall.rewriteFold] at hF
      rw [← hF]
    exact hEq ▸ hVR
  have hPostTCNames : postTC.functions.map (·.name) = installed.functions.map (·.name) :=
    TailCall.rewriteFunctions_preservesNames installed.functions
  have hPostTCOpsCollect : collectRuntimeOps postTC.functions = #[] := by
    rw [show postTC.functions = installed.functions.map fun f => (TailCall.rewriteFunction f).1 from rfl,
      TailCall.collectRuntimeOps_rewriteFunctions]
    exact hInstOpsCollect
  have hPostTCFnsShape : postTC.functions =
      (prepared.functions.map fun f => (TailCall.rewriteFunction f).1) ++
      #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor] := by
    change (installed.functions.map fun f => (TailCall.rewriteFunction f).1) = _
    rw [hInstShape, Array.map_append]
    apply congrArg (Array.append _)
    have hA : (TailCall.rewriteFunction (ResidentPanicReport.appendFunction floorReportDescriptor)).1 =
        ResidentPanicReport.appendFunction floorReportDescriptor :=
      tailCall_rewriteFunction_eq_of_no_self _ appendFunction_no_self_call
    have hR : (TailCall.rewriteFunction (ResidentPanicReport.resetFunction floorReportDescriptor)).1 =
        ResidentPanicReport.resetFunction floorReportDescriptor :=
      tailCall_rewriteFunction_eq_of_no_self _ resetFunction_no_self_call
    apply Array.ext'
    simp only [Array.toList_map, List.map_cons, List.map_nil, hA, hR]
  have hPostTCNoProbe : ∀ f ∈ postTC.functions, f.name ≠ rlRewriteProbeName := by
    intro f hf
    have hIn : f.name ∈ installed.functions.map (·.name) := by
      rw [← hPostTCNames]; exact Array.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hIn
    rw [← hEq]; rw [hInstShape, Array.mem_append] at hg
    rcases hg with hP | hAR
    · exact hPrepNoProbe g hP
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
      rcases hAR with rfl | rfl <;> decide
  have hPostTCFnDisj : ∀ f ∈ postTC.functions, f.name ∉ residentInstalledHelperNames.toList := by
    intro f hf
    have hIn : f.name ∈ installed.functions.map (·.name) := by
      rw [← hPostTCNames]; exact Array.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hIn
    rw [← hEq]; rw [hInstShape, Array.mem_append] at hg
    rcases hg with hP | hAR
    · obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hP
      rw [hN]; exact binaryName_not_in_residentInstalledHelperNames fn0.name
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
      rcases hAR with rfl | rfl
      · exact residentInstalledHelperNames_facts.2.2.1
      · exact residentInstalledHelperNames_facts.2.2.2.1
  have hPostTCExpDisj : ∀ e ∈ postTC.exports, e ∉ residentInstalledHelperNames.toList := by
    intro e he
    change e ∈ installed.exports at he
    rw [hInstShape] at he
    simp only [Array.mem_push] at he
    rcases he with hP | rfl
    · obtain ⟨n, hN⟩ := hPrepExpsBin e hP
      rw [hN]; exact binaryName_not_in_residentInstalledHelperNames n
    · exact residentInstalledHelperNames_facts.2.2.2.1
  -- Steps of `rprPolicy`: exact Plan 1 + `.cacheSets` + Plan 2 + `.directSelfTailCallsAvailable`
  have hStepsList : rprPolicy.steps.toList =
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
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
      ResidentLinker.closedApplicationFamilySteps, hPrepOps]
  -- Run Plan 1 (`plan1_persistent_unhandled_ops`)
  have hPlan1 := plan1_persistent_unhandled_ops postTC #[] hInstImp hInstOps
    hPostTCOpsCollect hInstInit hInstGlob hInstMem hInstCDs
    (fun _ h => by simp at h) hPostTCNoProbe hPostTCFnDisj hPostTCExpDisj
  let m1 : Fir.Wasm.Module := {
    postTC with
    functions := postTC.functions ++ plan1Helpers
    exports := postTC.exports ++ ResidentAllocator.helperNames
    globals := #[rprHeapStartGlobal]
    memory := some ResidentRuntime.residentMemory }
  have hM1ExpDisj : ∀ e ∈ m1.exports,
      e ∉ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
    intro e he
    simp only [m1, Array.mem_append] at he
    rcases he with hOld | hAlloc
    · intro hIn
      apply hPostTCExpDisj e hOld
      simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append] at hIn ⊢
      rcases hIn with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · have hAll : (ResidentAllocator.helperNames.toList.all fun x =>
          !(ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList.contains x) = true := by
        rw [Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]; decide +kernel
      intro hIn
      have h := List.all_eq_true.mp hAll e (Array.mem_toList_iff.mpr hAlloc)
      rw [List.contains_iff_mem.mpr hIn] at h; cases h
  -- Run `.cacheSets` + Plan 2 + `helperTailCalls` (`plan2_and_tail_unhandled_ops`)
  obtain ⟨m2, extraHelpers, hTailPlan, hM2Fns, hExtraNames0, hExtraAlloc, _, hExtraInv,
      hM2Imp, hM2Ops, hM2Init, hM2Glob, hM2Mem, hM2Data, hM2CDs, hM2CD, hM2ExpKeep⟩ :=
    plan2_and_tail_unhandled_ops postTC.functions #[] m1 #[]
      (by simp [m1, plan1Helpers]) hInstImp hInstOps
      hPostTCOpsCollect hInstInit rfl rfl (fun _ h => by simp at h)
      hPostTCNoProbe hPostTCFnDisj hM1ExpDisj ⟨by simp, fun _ h => by simp at h⟩
  have hExtraNames :
      (extraHelpers.map (·.name)).toList.Nodup ∧
      ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔ nm ∈ residentInstalledHelperNames.toList :=
    ⟨hExtraNames0.1, fun nm => by simpa using hExtraNames0.2 nm⟩
  have hStepsPlannedOk : rlApplyStepsPlanned postTC.functions.size rprPolicy.steps.toList #[] postTC =
      .ok m2 := by
    rw [hStepsList]
    simp only [rlApplyStepsPlanned, rlIsTailCallStep, rlRequiresMaterializedBodies,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hTailPlan ⊢
    have hP1Arr : ((((((((((((#[] : Array ResidentLinker.Step).push .getObjTagNatAvailable).push
        .readProjections).push .allocator).push .closureProjections).push .closureMatches).push
        .constructors).push .immediateNaturals).push .partialApplications).push .setters).push
        .increments).push .releases).push .tagSetters =
        #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
          .closureMatches, .constructors, .immediateNaturals, .partialApplications,
          .setters, .increments, .releases, .tagSetters] := rfl
    rw [hP1Arr, hPlan1]
    dsimp only
    exact hTailPlan
  -- Dead-code pruning (`pruneToExports_ok_of_closed_noInit`)
  let S : Name → Prop := fun nm => nm ∈ postTC.functions.map (·.name) ∨ nm ∈ ResidentLinker.allocatorExports
  have ⟨hPostTCFnNd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPostTCFnsOk⟩ :=
    validateModuleShape_facts hValPostTC
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup := by
    rw [hM2Fns, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨hPostTCFnNd, hExtraNames.1, fun x hx y hy hEq => ?_⟩
    subst hEq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
    exact hPostTCFnDisj f (Array.mem_toList_iff.mp hf) ((hExtraNames.2 f.name).mp hy)
  have hM2NoOps : ∀ f ∈ m2.functions, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
    intro f hf
    rw [hM2Fns, Array.mem_append] at hf
    rcases hf with hU | hEx
    · exact noRuntimeOpInstr_of_collectRuntimeOps_empty hPostTCOpsCollect f hU
    · exact noRuntimeOpInstr_of_noRtListBool f.body (hExtraInv f hEx).1
  have hExpSubM2 : ∀ e ∈ pubExports, e ∈ m2.exports := by
    intro e he
    apply hM2ExpKeep e
    simp only [m1, Array.mem_append]
    simp only [pubExports, Array.mem_push, Array.mem_append] at he
    rcases he with (hE | hA) | rfl
    · left
      obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp hE
      exact (hExpReady e0 he0).1
    · right
      have hSub : ∀ x ∈ ResidentLinker.allocatorExports, x ∈ ResidentAllocator.helperNames := by
        intro x hx
        simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [ResidentAllocator.helperNames]
      exact hSub e hA
    · left; change ResidentPanicReport.resetName ∈ installed.exports
      rw [hInstShape]; simp
  have hExpDefM2 : ∀ e ∈ pubExports, e ∈ m2.functions.map (·.name) := by
    intro e he
    rw [hM2Fns, Array.map_append, Array.mem_append]
    simp only [pubExports, Array.mem_push, Array.mem_append] at he
    rcases he with (hE | hA) | rfl
    · left
      obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp hE
      obtain ⟨fn, hfn, hNm⟩ := (hExpReady e0 he0).2
      rw [hPostTCNames]; exact Array.mem_map.mpr ⟨fn, hfn, hNm⟩
    · right
      apply Array.mem_toList_iff.mp
      rw [hExtraNames.2]
      have hIn : ∀ x ∈ ResidentLinker.allocatorExports.toList,
          x ∈ residentInstalledHelperNames.toList := by
        rw [residentInstalledHelperNames_eq_lit]
        have hAll : (ResidentLinker.allocatorExports.toList.all fun x =>
            residentInstalledHelperNamesLit.contains x) = true := by decide +kernel
        intro x hx; exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll x hx)
      exact hIn e (Array.mem_toList_iff.mpr hA)
    · left
      rw [hPostTCFnsShape]; simp [ResidentPanicReport.resetFunction]
  have hCallsDefM2 : ∀ f ∈ m2.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m2.functions.map (·.name) := by
    intro f hf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rw [hM2Fns, Array.map_append, Array.mem_append]
    rcases hf with hU | hEx
    · left; exact rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hU c hc
    · right
      have hSub := rdcFunctionCalls_subset_of_callsInList residentInstalledHelperNames.toList f
        (hExtraInv f hEx).2 c hc
      exact Array.mem_toList_iff.mp (Array.toList_map ▸ (hExtraNames.2 c).mpr hSub)
  have hSFnM2 : ∀ f ∈ m2.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c := by
    intro f hf hSf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rcases hf with hU | hEx
    · left; exact rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hU c hc
    · rcases hSf with hInU | hInAlloc
      · obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hInU
        have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        exact absurd (hEq ▸ hInR) (hPostTCFnDisj g hg)
      · -- `f ∈ extraHelpers` and `f.name ∈ allocatorExports`, so `f` is one of the 4 allocator fns!
        have hEqOneOf4 : f = ResidentAllocator.frontierFunction 0 ∨
            f = ResidentAllocator.setFrontierFunction 0 ∨
            f = ResidentAllocator.rewindFunction 0 ∨
            f = ResidentAllocator.allocateFunction 0 := by
          have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
            fun g hg hNm => linker_fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
          simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
            List.not_mem_nil, or_false] at hInAlloc
          rcases hInAlloc with h1 | h2 | h3 | h4
          · exact Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h1.symm))
          · exact Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h2.symm)))
          · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h3.symm))))
          · exact Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h4.symm))))
        rcases hEqOneOf4 with rfl | rfl | rfl | rfl
        · rw [plan1Helpers_facts.2.2.2.2.2.2.1] at hc; cases hc
        · rw [plan1Helpers_facts.2.2.2.2.2.2.2.1] at hc; cases hc
        · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.1] at hc; cases hc
        · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.2] at hc; cases hc
  obtain ⟨pruned, hPruneOk, hPrunedExp, hPrunedImp, hPrunedOps, hPrunedInit,
      hPrunedMem, hPrunedGlob, hPrunedData, hPrunedFnsSub, hPrunedExpSurv, hPrunedClosed,
      hPrunedFnNd, hPrunedCDsEq0, hPrunedCDDispatch0, _⟩ :=
    pruneToExports_ok_of_closed_noInit S hM2Imp hM2Init hM2FnNd hM2NoOps
      hExpSubM2 hExpDefM2 hCallsDefM2
      (fun e he => by
        simp only [pubExports, Array.mem_push, Array.mem_append] at he
        rcases he with (hE | hA) | rfl
        · left
          obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp hE
          obtain ⟨fn, hfn, hNm⟩ := (hExpReady e0 he0).2
          rw [hPostTCNames]; exact Array.mem_map.mpr ⟨fn, hfn, hNm⟩
        · right; exact hA
        · left; rw [hPostTCFnsShape]; simp [ResidentPanicReport.resetFunction])
      hSFnM2
  -- Classify every `f ∈ pruned.functions` as either in `postTC.functions` or one of the 4 allocator fns
  have hPrunedClassify : ∀ f ∈ pruned.functions,
      f ∈ postTC.functions ∨
      f = ResidentAllocator.frontierFunction 0 ∨
      f = ResidentAllocator.setFrontierFunction 0 ∨
      f = ResidentAllocator.rewindFunction 0 ∨
      f = ResidentAllocator.allocateFunction 0 := by
    intro f hf
    obtain ⟨hInM2, hSf⟩ := hPrunedFnsSub f hf
    rw [hM2Fns, Array.mem_append] at hInM2
    rcases hInM2 with hU | hEx
    · exact Or.inl hU
    · rcases hSf with hInU | hInAlloc
      · obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hInU
        have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        exact absurd (hEq ▸ hInR) (hPostTCFnDisj g hg)
      · right
        have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
          fun g hg hNm => linker_fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
        simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] at hInAlloc
        rcases hInAlloc with h1 | h2 | h3 | h4
        · exact Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h1.symm))
        · exact Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h2.symm)))
        · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h3.symm))))
        · exact Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h4.symm))))
  -- Validate `pruned`!
  have hPubExpNd : pubExports.toList.Nodup := by
    have hAllocNd : ResidentLinker.allocatorExports.toList.Nodup := by decide
    simp only [pubExports, Array.toList_push, Array.toList_append, List.nodup_append]
    refine ⟨⟨hBinNd, hAllocNd, fun x hx y hy hEq => ?_⟩, by simp, fun x hx y hy hEq => ?_⟩
    · subst hEq
      obtain ⟨e0, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
      have hInR : binaryName e0 ∈ residentInstalledHelperNames.toList := by
        rw [residentInstalledHelperNames_eq_lit]
        have hAll : (ResidentLinker.allocatorExports.toList.all fun z =>
            residentInstalledHelperNamesLit.contains z) = true := by decide +kernel
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll _ hy)
      exact binaryName_not_in_residentInstalledHelperNames e0 hInR
    · simp only [List.mem_singleton] at hy; subst hy; subst hEq
      simp only [List.mem_append] at hx
      rcases hx with hE | hA
      · obtain ⟨e0, _, hEqR⟩ := List.mem_map.mp (Array.toList_map ▸ hE)
        exact simple_fir_name_ne_binaryName e0 "panic_report_reset" hEqR
      · revert hA; decide
  have hPrunedMemEq : pruned.memory = some ResidentRuntime.residentMemory := hPrunedMem.trans hM2Mem
  have hPrunedGlobEq : pruned.globals = #[rprHeapStartGlobal] := hPrunedGlob.trans hM2Glob
  have hPrunedDataEq : pruned.dataSegments = #[] := hPrunedData.trans (hM2Data.trans hInstData)
  have hPrunedCDsEq : pruned.closureDescriptors = #[] :=
    hPrunedCDsEq0.trans (hM2CDs.trans hInstCDs)
  have hPrunedCDDispatchNd : pruned.closureDispatch.toList.Nodup := by
    have ⟨_, hCDNd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := validateModuleShape_facts hValPostTC
    exact hPrunedCDDispatch0 ▸ hM2CD ▸ hCDNd
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hPrunedFnNd
    · exact hPrunedCDDispatchNd
    · simp [hPrunedCDsEq]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · have hOps0 : collectRuntimeOps pruned.functions = #[] :=
        collectRuntimeOps_eq_empty_of_no_ops pruned.functions
          (fun f hf => hM2NoOps f (hPrunedFnsSub f hf).1)
      simp [hPrunedOps, hOps0, runtimeOperationsCover]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · rw [hPrunedImp, hPrunedOps]; rfl
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simpa using hPrunedFnNd
    · rw [hPrunedExp]; exact hPubExpNd
    · intro e he
      rw [hPrunedExp] at he
      obtain ⟨f, hf, hNm⟩ := hPrunedExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · rw [hPrunedMemEq]
      refine ⟨by decide, (fun _ h => by cases h), ?_, by rw [hPrunedDataEq]; intro d hd; simp at hd⟩
      intro expName hEN e he
      have hENEq : expName = "memory" := by simpa [ResidentRuntime.residentMemory] using hEN.symm
      subst hENEq
      rw [hPrunedExp] at he
      simp only [pubExports, Array.mem_push, Array.mem_append] at he
      rcases he with (hE | hA) | rfl
      · obtain ⟨e0, _, rfl⟩ := Array.mem_map.mp hE
        exact binaryName_ne_memory_str e0
      · revert hA; intro hA
        simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl <;> exact simple_name_toString_ne_memory _ (by decide)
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
      rcases hPrunedClassify f hf with hInU | rfl | rfl | rfl | rfl
      · -- `f ∈ postTC.functions`: use `checkInstructions_mono_used`!
        obtain ⟨hLocNd, hLabNd, flow, hChk, hBr, hFall⟩ := validateFunction_facts (hPostTCFnsOk f hInU)
        refine validateFunction_ok_of_nodup pruned f hLocNd hLabNd flow ?_ (by simp [hBr]) hFall
        have hCtxEq : (validationContext pruned.checkIndex pruned f) =
            { validationContext pruned.checkIndex pruned f with labels := [] } := rfl
        rw [hCtxEq]
        apply checkInstructions_mono_used (m1 := postTC) (m2 := pruned)
          (fun _ => hPrunedMemSome)
          (fun i k hk => by
            change postTC.globalKinds[i]? = some k at hk
            have hGk : postTC.globalKinds = #[] := by
              simp [postTC, Module.globalKinds, Module.cacheGlobalKinds, hInstInit, hInstGlob]
            rw [hGk] at hk; simp at hk)
          (fun op s hs => by
            simp only [CheckIndex.callSignature?, Module.checkIndex,
              show postTC.imports = #[] from hInstImp, Array.foldl_empty] at hs
            simp at hs)
          f.body [] (some []) flow _ hChk
        intro c hc s hs
        rw [checkIndex_decl_of_empty_imports postTC hInstImp hPostTCFnNd c] at hs
        rw [checkIndex_decl_of_empty_imports pruned hPrunedImp hPrunedFnNd c]
        obtain ⟨g, hgPruned, hNmG⟩ := hPrunedClosed f hf c hc
        have hInPost : g ∈ postTC.functions := by
          rcases hPrunedClassify g hgPruned with hGU | h1 | h2 | h3 | h4
          · exact hGU
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h1, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h2, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h3, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h4, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
        have hFindPost : postTC.functions.toList.find? (·.name == c) = some g := by
          have hNE : postTC.functions.toList.find? (·.name == c) ≠ none := by
            intro hN; exact List.find?_eq_none.mp hN g (Array.mem_toList_iff.mpr hInPost) (by simp [hNmG])
          cases hF : postTC.functions.toList.find? (·.name == c) with
          | none => exact absurd hF hNE
          | some g' =>
              have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
              have hNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hF)
              exact congrArg some (linker_fn_eq_of_name_eq_of_nodup hPostTCFnNd hMem' hInPost (hNm'.trans hNmG.symm))
        have hFindPruned : pruned.functions.toList.find? (·.name == c) = some g := by
          have hNE : pruned.functions.toList.find? (·.name == c) ≠ none := by
            intro hN; exact List.find?_eq_none.mp hN g (Array.mem_toList_iff.mpr hgPruned) (by simp [hNmG])
          cases hF : pruned.functions.toList.find? (·.name == c) with
          | none => exact absurd hF hNE
          | some g' =>
              have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
              have hNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hF)
              exact congrArg some (linker_fn_eq_of_name_eq_of_nodup hPrunedFnNd hMem' hgPruned (hNm'.trans hNmG.symm))
        rw [hFindPost] at hs; rw [hFindPruned]; exact hs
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
  -- Assemble `ResidentLinker.linkModule rprPolicy installed = .ok pruned`
  have hLinkModOk : ResidentLinker.linkModule rprPolicy installed = .ok pruned := by
    unfold ResidentLinker.linkModule
    rw [hValPol]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hValInst]
    change (CachedExport.route installed pubExports |>.mapError Source.CompileError.manifest) >>= (fun mod => _) = _
    rw [route_empty_initializers hInstInit]
    simp only [Except.mapError, Bind.bind, Except.bind]
    rw [hRewEmpty]
    have hVR : ResidentCallSite.validateRewrites #[] installed = .ok () := rfl
    rw [hVR]; simp only [hRefineId]
    have hRelIn : rprPolicy.steps.contains .releases = true := by
      rw [← Array.contains_toList, hStepsList]; decide
    rw [hRelIn]; simp only [↓reduceIte]
    have hModId : ({ installed with functions := installed.functions } : Fir.Wasm.Module) = installed := rfl
    rw [hModId, hSpecId, hSTC]; dsimp only
    rw [hValPostTC]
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
      have hFInM2 : fn ∈ m2.functions := by rw [hM2Fns, Array.mem_append]; exact Or.inr hfn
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
    rcases hPrunedClassify f hf with hU | rfl | rfl | rfl | rfl
    · rw [hPostTCFnsShape, Array.mem_append] at hU
      rcases hU with hP | hAR
      · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hP
        have hNmEq : (TailCall.rewriteFunction g).1.name = g.name := by
          have hS := TailCall.rewriteFunctions_preservesNames #[g]
          simpa using congrArg (fun a => a[0]!) hS
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hg
        rw [hNmEq, hN]
        exact ⟨fun h => absurd h (simple_fir_name_ne_binaryName fn0.name "panic_report_append"),
               simple_fir_name_ne_binaryName fn0.name "panic_report_append_bounds",
               fun h => absurd h (simple_fir_name_ne_binaryName fn0.name "panic_report_reset")⟩
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
        rcases hAR with rfl | rfl
        · exact ⟨fun _ => rfl, by decide, fun h => absurd h (by decide)⟩
        · exact ⟨fun h => absurd h (by decide), by decide, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
  have hNoFallback : ∀ f ∈ pruned.functions, f.name ∉ ResidentFallback.helperNames := by
    intro f hf hIn
    have hInLit : f.name = `fir_ext_panicCore := by
      have hMemL := Array.mem_toList_iff.mpr hIn
      rw [rfb_and_rarr_ext_eval.1] at hMemL
      simpa using hMemL
    rcases hPrunedClassify f hf with hU | rfl | rfl | rfl | rfl
    · rw [hPostTCFnsShape, Array.mem_append] at hU
      rcases hU with hP | hAR
      · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hP
        have hNmEq : (TailCall.rewriteFunction g).1.name = g.name := by
          have hS := TailCall.rewriteFunctions_preservesNames #[g]
          simpa using congrArg (fun a => a[0]!) hS
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hg
        rw [hNmEq, hN] at hInLit
        exact simple_fir_name_ne_binaryName fn0.name "ext_panicCore" hInLit
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
        rcases hAR with rfl | rfl <;> revert hInLit <;> decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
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
    rcases hPrunedClassify f hf with hU | rfl | rfl | rfl | rfl
    · rw [hPostTCFnsShape, Array.mem_append] at hU
      rcases hU with hP | hAR
      · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hP
        have hNmEq : (TailCall.rewriteFunction g).1.name = g.name := by
          have hS := TailCall.rewriteFunctions_preservesNames #[g]
          simpa using congrArg (fun a => a[0]!) hS
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hg
        rw [hNmEq, hN] at hInLit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hInLit
        rcases hInLit with h | h | h
        · exact simple_fir_name_ne_binaryName fn0.name "ext_Array_get!InternalBorrowed" h
        · exact simple_fir_name_ne_binaryName fn0.name "ext_Array_get!Internal" h
        · exact simple_fir_name_ne_binaryName fn0.name "ext_Array_set!" h
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
        rcases hAR with rfl | rfl <;> revert hInLit <;> decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
  obtain ⟨hBoundsId, final, hResOk, hValFinal, hFinalMem, hFinalImp, hFinalOps, hFinalExp, hFinalFns⟩ :=
    reserveRange_ok_of_linked_noBounds hValPruned hPrunedOps hPrunedMemEq hPrunedDataEq
      hPrunedInit hPrunedGlobEq (by rw [hPrunedExp]; simp [pubExports])
      hRprMatch hNoFallback hNoBounds hAllocInPruned
  have hLinkFull : ResidentPanicReport.link { capacity := floorReportBytes } policy prepared =
      .ok (final, floorReportDescriptor) := by
    unfold ResidentPanicReport.link
    rw [hInst]; simp only [Bind.bind, Except.bind]
    have hPolEq : ({ policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } :
        ResidentLinker.Policy) = rprPolicy := rfl
    rw [hPolEq, hLinkModOk]
    simp only [Except.mapError, hBoundsId, hResOk, pure, Except.pure]
  refine ⟨lowered, final, hTail, hLinkFull, hValFinal, hFinalMem, hFinalImp.trans hPrunedImp,
    hFinalOps, fun e he => ?_⟩
  refine ⟨by rw [hFinalExp, hPrunedExp]; simp [pubExports, Array.mem_map.mpr ⟨e, he, rfl⟩], ?_⟩
  obtain ⟨fn, hfn, hNm⟩ := hPrunedExpSurv (binaryName e)
    (by simp [pubExports, Array.mem_map.mpr ⟨e, he, rfl⟩])
  have hInFinal : binaryName e ∈ final.functions.map (·.name) := by
    rw [hFinalFns]; exact Array.mem_map.mpr ⟨fn, hfn, hNm⟩
  exact Array.mem_map.mp hInFinal

end Fir.Compiler.LinkCoverage
