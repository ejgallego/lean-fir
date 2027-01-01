import Fir.Compiler.LinkCoverage.ExtNatInline
import Fir.Compiler.LinkCoverage.ExtFixedWidthByteArray

/-!
# Coverage of the trusted resident Array step

The importer selects the providers and their auxiliary helpers. Each update
site consumes its reserved locals in the same order as the rewrite registry.
The resulting family discharges the general linker and binary coverage
obligations, including reporting after pruning. The final example uses
`Array.set!` to exercise the inline and reporting paths together.
-/

namespace Fir.Compiler.LinkCoverageGeneral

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
open Fir.Compiler.LinkCoverage
open Internal

namespace ArrayCoverage

private theorem arr_decls_facts :
    ResidentArray.availableExternalDeclarations.toList.Nodup ∧
    (ResidentArray.availableExternalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentArray.expectedSignature? d) &&
      (match ResidentArray.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match trustedFns.find? (·.name == ResidentArray.externalName d) with
              | some h => h.signature == sig
              | none => false)
        | none => false) &&
      ResidentArray.helperNames.contains (ResidentArray.externalName d) &&
      (ResidentArray.externalName d != d)) = true := by
  have hNd : ResidentArray.availableExternalDeclarations.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hFnNd : arrPlainFnNames.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hDeclCheck : (ResidentArray.availableExternalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentArray.expectedSignature? d) &&
      (match ResidentArray.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match arrPlainFnNames.findIdx? (· == ExtNames.plainExtName d) with
              | some k => trustedFns[k]!.signature == sig
              | none => false)
        | none => false) &&
      arrPlainHelperNames.contains (ExtNames.plainExtName d) &&
      (ExtNames.plainExtName d != d)) = true := by
    decide +kernel
  refine ⟨hNd, ?_⟩
  rw [List.all_eq_true]; intro d hd
  have hD := List.all_eq_true.mp hDeclCheck d hd
  simp only [Bool.and_eq_true] at hD
  have hExtEq := arr_externalName_eq_plain hd
  rw [arr_helperNames_eq_plain, hExtEq]
  simp only [Bool.and_eq_true, hD.1.1.1.1.1.1.1, hD.1.1.1.1.1.1.2, hD.1.1.1.1.1.2, hD.1.1.1.1.2,
    hD.1.1.1.2, hD.1.2, hD.2, and_true, true_and]
  have hSig := hD.1.1.2
  cases hES : ResidentArray.expectedSignature? d with
  | none => rw [hES] at hSig; cases hSig
  | some sig =>
      rw [hES] at hSig; simp only [Bool.and_eq_true] at hSig
      cases hIdx : arrPlainFnNames.findIdx? (· == ExtNames.plainExtName d) with
      | none => rw [hIdx] at hSig; cases hSig.2
      | some k =>
          rw [hIdx] at hSig
          have hkPlain : k < arrPlainFnNames.size := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact this.1
          have hAtPlain : arrPlainFnNames[k] = ExtNames.plainExtName d := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact beq_iff_eq.mp this.2.1
          have hkFn : k < trustedFns.size := by
            have hSz := congrArg List.length arr_fn_names_eq_plain
            simp only [Array.toList_map, List.length_map, Array.length_toList] at hSz; omega
          have hNmAt : trustedFns[k].name = ExtNames.plainExtName d := by
            have hE := congrArg (fun l => l[k]?) arr_fn_names_eq_plain
            simp only [Array.toList_map, List.getElem?_map, Array.getElem?_toList,
              Array.getElem?_eq_getElem hkFn, Option.map_some,
              Array.getElem?_eq_getElem hkPlain, hAtPlain] at hE
            exact Option.some.inj hE
          have hFind : trustedFns.find? (·.name == ExtNames.plainExtName d) =
              some trustedFns[k] := by
            rw [← Array.find?_toList, ← hNmAt]
            have hNdF : (trustedFns.toList.map (·.name)).Nodup := by
              rw [← Array.toList_map, arr_fn_names_eq_plain]; exact hFnNd
            have h1 := list_find?_of_map_nodup (·.name) trustedFns.toList hNdF k (by simpa using hkFn)
            simp only [Array.getElem_toList] at h1
            exact h1
          rw [hFind]
          have hSigEq := hSig.2
          dsimp only at hSigEq
          rw [getElem!_pos trustedFns k hkFn] at hSigEq
          simp only [Bool.and_eq_true, hSig.1.1, hSig.1.2, hSigEq, and_self]

/-- The selected production inventory, including both inline fallbacks,
has a resident provider with the expected signature for every declaration. -/
theorem array_provider (d : Name) (hd : d ∈ ResidentArray.availableExternalDeclarations.toList) :
    ∃ fn ∈ (rarrFunctionsFor rarrTrustedCalls).toList, fn.name = ResidentArray.externalName d ∧
      ResidentArray.expectedSignature? d = some fn.signature ∧
      ResidentLinker.implements d fn.signature = true := by
  have facts := List.all_eq_true.mp arr_decls_facts.2 d hd
  simp only [Bool.and_eq_true] at facts
  have sigEq := optSig_eq_of_beq _ _ facts.1.1.1.2
  have h := facts.1.1.2
  cases hs : ResidentArray.expectedSignature? d with
  | none => rw [hs] at h; cases h
  | some sig =>
    rw [hs] at h
    simp only [Bool.and_eq_true] at h
    cases hf : trustedFns.find? (·.name == ResidentArray.externalName d) with
    | none => rw [hf] at h; cases h.2
    | some fn =>
      rw [hf] at h
      have eq := sig_eq_of_beq fn.signature sig h.2
      rw [← Array.find?_toList] at hf
      have hn := list_find?_eq_some_prop hf
      refine ⟨fn, List.mem_of_find?_eq_some hf, beq_iff_eq.mp hn, ?_, ?_⟩
      · rw [eq]
      · unfold ResidentLinker.implements
        rw [sigEq, hs, eq]
        exact signature_beq_refl _

def needsHelper (n aux : Name) : Bool :=
  ((n == `fir_ext_Array_emptyWithCapacity || n == `fir_ext_Array_mkEmpty || n == `fir_ext_Array_mk) &&
    aux == ResidentArray.allocateEmptyName) ||
  (n == `fir_ext_Array_toList && aux == ResidentArray.allocateListConsName) ||
  (n == `fir_ext_Array_swap && aux == ResidentArray.swapElementsName)

private def usedHelpers (n : Name) : Array Function :=
  (trustedFns.extract 0 3).filter fun f => needsHelper n f.name

private def reference (n : Name) : Fir.Wasm.Module :=
  { coreExtRefMod with functions := coreExtRefMod.functions ++ usedHelpers n }

private def checks (n : Name) (f : Function) : Bool :=
  f.body.all noRuntimeOpBool && f.body.all noGlobalAccessBool &&
  callsAllFirInstr.callsAllFirList f.body &&
  decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
  decide ((collectLabels f.body).map (·.name)).Nodup &&
  checkFnOk (reference n) f

private theorem checked : ∀ f ∈ trustedFns.toList, checks f.name f = true := by
  have table : ((List.range trustedFns.size).all fun k =>
      checks arrPlainFnNames[k]! trustedFns[k]!) = true := by
    decide +kernel
  intro f hf
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
  have hc := List.all_eq_true.mp table k (List.mem_range.mpr hk)
  have eq := congrArg (fun l => l[k]?) arr_fn_names_eq_plain
  have hk' : k < arrPlainFnNames.size := by
    have := congrArg List.length arr_fn_names_eq_plain
    simp only [Array.length_toList, Array.size_map] at this
    omega
  simp only [Array.toList_map, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hk, Option.map_some, Array.getElem?_eq_getElem hk',
    Option.some.injEq] at eq
  rwa [getElem!_pos trustedFns k hk, getElem!_pos arrPlainFnNames k hk', ← eq] at hc

/-- All 22 provider and auxiliary bodies validate against the core and
only the auxiliary signatures they request. -/
theorem validate_provider (f : Function) (hf : f ∈ (rarrFunctionsFor rarrTrustedCalls).toList)
    (dst : Fir.Wasm.Module) (core : CoreHelpersInModule dst)
    (aux : ∀ g ∈ (rarrFunctionsFor rarrTrustedCalls).toList, needsHelper f.name g.name = true →
      dst.checkIndex.callSignature? (.declaration g.name) = some g.signature) :
    validateFunctionWithIndex dst.checkIndex dst f = .ok () ∧
    (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧ f.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList f.body = true := by
  have hc := checked f hf
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨nr, ng⟩, fir⟩, nd⟩, labs⟩, ok⟩ := hc
  refine ⟨?_, fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp nr i hi), ng, fir⟩
  apply validateFunction_of_checkFnOk (reference f.name) dst f nd labs (fun _ => by simp [core.mem])
    (fun idx k h => by simp [reference, coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at h)
    _ ok
  apply refMod_calls_of_fns _ _ rfl
  intro g hg
  rw [reference, Array.toList_append] at hg
  rcases List.mem_append.mp hg with h | h
  · exact coreExtRefMod_calls dst core g h
  · rw [usedHelpers, Array.toList_filter] at h
    obtain ⟨h, req⟩ := List.mem_filter.mp h
    rw [Array.toList_extract, List.extract, List.drop_zero] at h
    exact aux g (List.mem_of_mem_take h) req

/-! ### A supported call to Array.set! -/

private def setBangDecl : LCNF.Decl .impure := {
  name := `Array.set!
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`ty⟩, binderName := `ty, type := LCNF.ImpureType.erased, borrow := false },
              { fvarId := ⟨`arr⟩, binderName := `arr, type := LCNF.ImpureType.object, borrow := false },
              { fvarId := ⟨`idx⟩, binderName := `idx, type := LCNF.ImpureType.tobject, borrow := true },
              { fvarId := ⟨`val⟩, binderName := `val, type := LCNF.ImpureType.tobject, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def arrWitnessMainCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.object,
         value := .fap `Array.set! #[.erased, .fvar ⟨`a⟩, .fvar ⟨`i⟩, .fvar ⟨`v⟩] }
    (.return ⟨`res⟩)

private def arrWitnessMainDecl : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`a⟩, binderName := `a, type := LCNF.ImpureType.object, borrow := false },
              { fvarId := ⟨`i⟩, binderName := `i, type := LCNF.ImpureType.object, borrow := true },
              { fvarId := ⟨`v⟩, binderName := `v, type := LCNF.ImpureType.object, borrow := false }]
  value := .code arrWitnessMainCode
  inlineAttr? := none }

private def arrayWitnessProgram : ImpureProgram :=
  { decls := #[setBangDecl, arrWitnessMainDecl] }

private def arrayWitnessModule : Spec.Module :=
  Spec.Module.ofProgram arrayWitnessProgram (metadata := fun _ => {})

private theorem arrWitness_bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem arrWitness_bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

/-- A non-vacuous source instance exercising both the inline update and
the reporting cold helper. This establishes the source-side premises. -/
theorem arrayWitness_supported {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted arrayWitnessModule `main ∧
    (binaryBackend lookupExport).Supported arrayWitnessModule.program #[`main] ∧
    (∀ d ∈ arrayWitnessModule.program.decls, ∀ attr, d.value = .extern attr →
      ResidentArray.availableExternalDeclarations.contains d.name = true) := by
  have hHygAll : ∀ d ∈ arrayWitnessProgram.decls, ImpureHygiene.declHygienic d = true := by
    intro d hd
    simp only [arrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [ImpureHygiene.declHygienic, setBangDecl, arrWitnessMainDecl, arrWitnessMainCode, ImpureHygiene.paramIds,
        ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, arrWitness_bindersUnique_go_cons,
        arrWitness_bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
        ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
        LCNF.ImpureType.object, LCNF.ImpureType.tobject, LCNF.ImpureType.erased] <;> decide +kernel
  have hUnref : Unrefined.unrefined arrayWitnessModule `main = true := by
    apply Unrefined.unrefined_of_program
    intro d hd p hp
    simp only [arrayWitnessModule, Spec.Module.ofProgram, arrayWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [setBangDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl
    · simp only [arrWitnessMainDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
  have hMod : Spec.checkModule .bits32 arrayWitnessModule = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC arrayWitnessProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; exact hHygAll
      · rw [Array.all_eq_true']; intro d hd
        simp only [arrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> decide +kernel
    simp only [Spec.checkModule, arrayWitnessModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [arrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel
  have hAcc : Accepted arrayWitnessModule `main := by
    refine ⟨?_, hUnref⟩
    unfold Spec.checkTier1Wide
    cases h1 : Spec.checkTier1Closures .bits32 arrayWitnessModule `main with
    | ok _ => rfl
    | error _ =>
        simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCert : (Spec.RC.certifyClosures true .bits32 arrayWitnessModule `main).isOk = true := by
          decide +kernel
        cases hC1 : Spec.RC.certifyClosures true .bits32 arrayWitnessModule `main with
        | ok _ => rfl
        | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
  have hWasmSup : Fir.Wasm.WasmSupported arrayWitnessProgram := by
    unfold Fir.Wasm.WasmSupported Fir.Wasm.supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    have hH := hHygAll d hd
    simp only [arrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
  have hSupEntries : SupportedEntries arrayWitnessModule.program #[`main] := by
    refine ⟨hWasmSup, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he; subst he
    exact ⟨arrWitnessMainDecl, by simp [arrayWitnessModule, Spec.Module.ofProgram, arrayWitnessProgram], rfl, _, rfl⟩
  have hResExt : ∀ d ∈ arrayWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr → Fir.Compiler.Contract.residentExtern d = true := by
    intro d hd attr hV
    simp only [arrayWitnessModule, Spec.Module.ofProgram, arrayWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · decide +kernel
    · cases hV
  refine ⟨hAcc, ⟨hSupEntries, hResExt⟩, ?_⟩
  intro d hd attr hV
  simp only [arrayWitnessModule, Spec.Module.ofProgram, arrayWitnessProgram,
    List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · decide +kernel
  · cases hV

/-- The selected helper names in `ResidentArray.internalizeSelected`,
in installation order. -/
def selectedNames (ds : Array Name) : Array Name :=
  let names := ds.map ResidentArray.externalName
  let names := if ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty ||
      ds.contains `Array.mk then #[ResidentArray.allocateEmptyName] ++ names else names
  let names := if ds.contains `Array.toList then #[ResidentArray.allocateListConsName] ++ names else names
  if ds.contains `Array.swap then names.push ResidentArray.swapElementsName else names

def selected (ds : Array Name) : Array Function :=
  trustedFns.filter fun f => (selectedNames ds).contains f.name

private theorem names_iff (ds : Array Name) (n : Name) :
    n ∈ (selectedNames ds).toList ↔
      (∃ d ∈ ds.toList, ResidentArray.externalName d = n) ∨
      ((ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty || ds.contains `Array.mk) = true ∧
        n = ResidentArray.allocateEmptyName) ∨
      (ds.contains `Array.toList = true ∧ n = ResidentArray.allocateListConsName) ∨
      (ds.contains `Array.swap = true ∧ n = ResidentArray.swapElementsName) := by
  unfold selectedNames
  generalize (ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty || ds.contains `Array.mk) = a
  generalize ds.contains `Array.toList = b
  generalize ds.contains `Array.swap = c
  cases a <;> cases b <;> cases c <;>
    simp [Array.toList_push, List.mem_map, or_comm, or_left_comm, or_assoc]

private theorem selected_closed (ds : Array Name)
    (sub : ∀ d ∈ ds.toList, d ∈ ResidentArray.availableExternalDeclarations.toList)
    {n aux : Name} (hn : n ∈ (selectedNames ds).toList) (dep : needsHelper n aux = true) :
    aux ∈ (selectedNames ds).toList := by
  rw [names_iff] at hn ⊢
  rcases hn with ⟨d, hd, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have h := sub d hd
    rw [arr_externalName_eq_plain h] at dep
    have inventory : (ResidentArray.availableExternalDeclarations.toList.all fun x =>
        ((ExtNames.plainExtName x == `fir_ext_Array_emptyWithCapacity ||
          ExtNames.plainExtName x == `fir_ext_Array_mkEmpty || ExtNames.plainExtName x == `fir_ext_Array_mk) ==
          (x == `Array.emptyWithCapacity || x == `Array.mkEmpty || x == `Array.mk)) &&
        ((ExtNames.plainExtName x == `fir_ext_Array_toList) == (x == `Array.toList)) &&
        ((ExtNames.plainExtName x == `fir_ext_Array_swap) == (x == `Array.swap))) = true := by
      decide +kernel
    have inv := List.all_eq_true.mp inventory d h
    simp only [Bool.and_eq_true, beq_iff_eq] at inv
    unfold needsHelper at dep
    rw [inv.1.1, inv.1.2, inv.2] at dep
    have hc := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at dep ⊢
    rcases dep with (⟨he, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · right; left
      refine ⟨?_, rfl⟩
      rcases he with (rfl | rfl) | rfl
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr hc)
      · exact Or.inr hc
    · exact Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))
  all_goals simp [needsHelper, ResidentArray.allocateEmptyName,
    ResidentArray.allocateListConsName, ResidentArray.swapElementsName] at dep

/-- Selection is closed under the three auxiliary dependencies. Validation
therefore requires signatures only for the functions that were installed. -/
theorem validate_selected (ds : Array Name)
    (sub : ∀ d ∈ ds.toList, d ∈ ResidentArray.availableExternalDeclarations.toList)
    (dst : Fir.Wasm.Module) (core : CoreHelpersInModule dst)
    (sig : ∀ f ∈ (selected ds).toList, dst.checkIndex.callSignature? (.declaration f.name) = some f.signature) :
    (∀ d ∈ ds.toList, ∃ f ∈ (selected ds).toList,
      f.name = ResidentArray.externalName d ∧ ResidentArray.expectedSignature? d = some f.signature) ∧
    (∀ f ∈ (selected ds).toList, validateFunctionWithIndex dst.checkIndex dst f = .ok () ∧
      (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧ f.body.all noGlobalAccessBool = true ∧
      callsAllFirInstr.callsAllFirList f.body = true) := by
  constructor
  · intro d hd
    obtain ⟨f, hf, he, hs, _⟩ := array_provider d (sub d hd)
    refine ⟨f, ?_, he, hs⟩
    rw [selected, Array.toList_filter, List.mem_filter]
    exact ⟨hf, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp
      ((names_iff ds f.name).mpr (Or.inl ⟨d, hd, he.symm⟩)))⟩
  · intro f hf
    rw [selected, Array.toList_filter, List.mem_filter] at hf
    apply validate_provider f hf.1 dst core
    intro g hg need
    apply sig
    rw [selected, Array.toList_filter, List.mem_filter]
    exact ⟨hg, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (selected_closed ds sub
      (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hf.2)) need))⟩

private theorem arrayRegistry_sub (ds : Array Name) :
    (arrayRegistry ds).toList ⊆ SiteTable.all.toList :=
  SiteTable.selected_sub (s := .arraysTrustedAvailable) (by decide +kernel) ds

def expand (ds : Array Name) (f : Function) : Function :=
  InlineFamily.localRewrite (arrayRegistry ds) f

/-- Only actual calls need disjoint temporary slots. This applies to
the probe, and vacuously to empty skeletons and already-linked helpers. -/
def Fresh (ds : Array Name) (m : Fir.Wasm.Module) : Prop :=
  ∀ f ∈ m.functions.toList, ∀ r ∈ (arrayRegistry ds).toList,
    f.body.any (rcsInstructionCalls r.target) = true → ∀ l ∈ r.locals.toList,
      f.params.any (·.1 == l.1) = false ∧ f.locals.any (·.1 == l.1) = false

def Compatible (ds : Array Name) (m : Fir.Wasm.Module) : Prop :=
  ∀ d ∈ ds.toList, ∃ imp : Fir.Wasm.Import,
    m.imports.filter (·.declaration? == some d) = #[imp] ∧
    ResidentArray.expectedSignature? d = some imp.signature

theorem expand_callers (ds : Array Name) (m : Fir.Wasm.Module)
    (hImp : Compatible ds m) (fresh : Fresh ds m) :
    ResidentCallSite.rewriteModuleFunctions (arrayRegistry ds) m = .ok (m.functions.map (expand ds)) := by
  have valid : ResidentCallSite.validateRewrites (arrayRegistry ds) m = .ok () := by
    apply validate_updates
    · rw [arrayRegistry, Array.toList_filter]
      exact List.Sublist.cons _ List.filter_sublist
    · intro r hr
      obtain ⟨n, hn, ht, hsig⟩ := active_sig ds r hr
      obtain ⟨imp, h, hs⟩ := hImp n hn
      have find : m.imports.find? (·.declaration? == some n) = some imp := by
        have eq : ∀ (ls : List Fir.Wasm.Import) (p : Fir.Wasm.Import → Bool),
            ls.find? p = (ls.filter p).head? := by
          intro ls p; induction ls with
          | nil => rfl
          | cons x xs ih => rw [List.find?_cons, List.filter_cons]; cases he : p x <;> simp only [↓reduceIte, Bool.false_eq_true, ih, List.head?_cons]
        rw [← Array.find?_toList, eq, ← Array.toList_filter, h]; rfl
      rw [ht, Module.callSignature?, find]
      exact hs.symm.trans hsig
  have plain : ∀ r ∈ arrayRegistry ds, r.conditionalResultRefinement? = none := by
    intro r hr
    have h := Array.mem_toList_iff.mpr (Array.mem_filter.mp hr).1
    change r ∈ [setRewrite, setBangRewrite] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  unfold ResidentCallSite.rewriteModuleFunctions
  rw [valid]
  simp only [Bind.bind, Except.bind]
  apply array_mapM_eq_ok_of_forall _ _ _ (by simp)
  intro i hi hi'
  let f := m.functions[i]
  have res := SiteLocals.reserve (arrayRegistry ds) f
    (SiteTable.requested_compatible f _ (arrayRegistry_sub ds))
    (fresh f (Array.getElem_mem_toList hi))
  rw [Array.getElem_map]
  unfold rcsRewriteFn
  dsimp only
  rw [refineFunctionLocals_eq_self_of_no_refinement _ _ plain, res]
  rfl

def imported (m : Fir.Wasm.Module) : Array Name :=
  ResidentArray.availableExternalDeclarations.filter fun d => m.imports.any (·.declaration? == some d)

def installed (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let ds := imported m
  let callers := (m.functions.map (expand ds)).map fun f =>
    { f with body := f.body.map (rarrRewriteInstr ds) }
  let fns := callers ++ selected ds
  { m with
    functions := fns
    imports := m.imports.filter (fun imp => match imp.declaration? with
      | some n => !ds.contains n
      | none => true)
    exports := (selectedNames ds).foldl Fir.Wasm.addUnique m.exports
    runtimeOperations := collectRuntimeOps fns }

/-- Exact execution of the trusted Array installer. Declarations are
selected by the module imports; the step's two update wrappers reserve
and expand caller locals before rewriting the remaining calls. -/
theorem apply_array_step (m : Fir.Wasm.Module)
    (compatible : Compatible (imported m) m)
    (fresh : Fresh (imported m) m)
    (memory : m.memory = some ResidentRuntime.residentMemory)
    (helpers : ∀ n ∈ [ResidentAllocator.allocateName, ResidentAllocator.recycleName,
      ResidentAllocator.oomTrapName, ResidentNumeric.validateNaturalName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
      ResidentReferenceCount.incrementOnceName, ResidentRelease.decrementOnceName],
      m.functions.any (·.name == n) = true)
    (disjoint : ∀ n ∈ (selectedNames (imported m)).toList,
      m.imports.any (·.declaration? == some n) = false ∧
      m.functions.any (·.name == n) = false ∧ m.exports.contains n = false) :
    rlApplyStep false .arraysTrustedAvailable m = .ok (installed m) := by
  let ds := imported m
  have rewritten := expand_callers ds m compatible fresh
  have result : rarrInternalizeSelected m ds rarrTrustedCalls false = .ok (installed m) := by
    have memEq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true :=
      by decide
    unfold rarrInternalizeSelected
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
      helpers ResidentAllocator.allocateName (by simp), helpers ResidentAllocator.recycleName (by simp),
      helpers ResidentAllocator.oomTrapName (by simp), Bool.and_self, memory, memEq]
    rw [forIn_array_unit_ok #[ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName] _ (fun n hn => by
        have h := helpers n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; grind)
        simp only [h, ↓reduceIte]; rfl)]
    dsimp only [Bind.bind, Except.bind]
    rw [forIn_array_unit_ok #[ResidentReferenceCount.incrementOnceName, ResidentRelease.decrementOnceName]
      _ (fun n hn => by
        have h := helpers n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; grind)
        simp only [h, ↓reduceIte]; rfl)]
    dsimp only [Bind.bind, Except.bind]
    erw [forIn_array_unit_ok (selectedNames ds) _ (fun n hn => by
      obtain ⟨hi, hf, he⟩ := disjoint n hn
      simp only [hi, hf, he, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl)]
    dsimp only [Bind.bind, Except.bind]
    rw [forIn_array_unit_ok ds _ (fun n hn => by
      obtain ⟨imp, hf, hs⟩ := compatible n hn
      rw [hf]
      simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
        beq_self_eq_true, ↓reduceIte, hs, signature_beq_refl, getElem!_pos #[imp] 0 (by simp),
        List.getElem_toArray, List.getElem_cons_zero]; rfl)]
    dsimp only [Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    erw [rewritten]
    exact congrArg Except.ok (module_eq_of_imports_mem m rfl memory.symm)
  unfold rlApplyStep rlTransform ResidentArray.internalizeAvailableTrusted
  dsimp only
  erw [result]
  rfl

private theorem fir_unchanged (ds : Array Name) (xs : List Instruction)
    (fir : callsAllFirInstr.callsAllFirList xs = true) :
    rcsRewriteInstrs (arrayRegistry ds) xs = xs ∧
    ∀ r ∈ (arrayRegistry ds).toList, xs.any (rcsInstructionCalls r.target) = false :=
  SiteTable.fir_unchanged _ (arrayRegistry_sub ds) _ fir

theorem fresh_probe (m : Fir.Wasm.Module) (ds : Array Name)
    (skeletons pre : Array Function) (probe : Function)
    (shape : m.functions = skeletons ++ #[probe] ++ pre)
    (empty : ∀ f ∈ skeletons.toList, f.body = [])
    (params : probe.params = #[])
    (free : ∀ r ∈ ResidentArray.trustedCallSiteRewrites.toList, ∀ l ∈ r.locals.toList,
      probe.locals.any (·.1 == l.1) = false)
    (fir : ∀ f ∈ pre.toList, callsAllFirInstr.callsAllFirList f.body = true) :
    Fresh ds m := by
  intro f hf r hr used l hl
  rw [shape, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hf
  rcases hf with (h | h) | h
  · rw [empty f h] at used; cases used
  · simp only [List.mem_singleton] at h; subst f
    exact ⟨by simp [params], free r (Array.mem_toList_iff.mpr
      (Array.mem_filter.mp (Array.mem_toList_iff.mp hr)).1) l hl⟩
  · rw [(fir_unchanged ds _ (fir f h)).2 r hr] at used; cases used

theorem expand_helper (ds : Array Name) (f : Function)
    (fir : callsAllFirInstr.callsAllFirList f.body = true) : expand ds f = f := by
  obtain ⟨body, none⟩ := fir_unchanged ds f.body fir
  have empty : (arrayRegistry ds).toList.flatMap (requestedLocals f) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro r hr; simp [requestedLocals, none r hr]
  simp [expand, InlineFamily.localRewrite, body, empty, SiteLocals.collect]

private theorem imported_compatible (m : Fir.Wasm.Module) (rem : Array Fir.Wasm.Import)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem)
    (valid : ValidExtImps rem)
    (sig : ∀ imp ∈ rem.toList, ∀ n, imp.declaration? = some n →
      n ∈ ResidentArray.availableExternalDeclarations.toList →
      ResidentArray.expectedSignature? n = some imp.signature) :
    Compatible (imported m) m := by
  intro d hd
  rw [imported, Array.toList_filter, List.mem_filter] at hd
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp hd.2
  have hn := beq_iff_eq.mp he
  have hin : m.imports[i] ∈ rem.toList := by
    have hm := Array.getElem_mem_toList hi
    generalize m.imports[i] = imp at hn hm
    rw [imps, Array.toList_append, List.mem_append] at hm
    rcases hm with h | h
    · obtain ⟨k, hk, ha⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
      rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at ha
      rw [← ha] at hn
      simp [runtimeImport, Import.declaration?] at hn
    · exact h
  exact ⟨_, imp_filter_single_of_valid m rem imps valid _ _ hin hn, sig _ hin d hn hd.1⟩

private theorem names_sub (m : Fir.Wasm.Module) (n : Name)
    (h : n ∈ (selectedNames (imported m)).toList) : n ∈ ResidentArray.helperNames.toList := by
  rw [ResidentArray.helperNames, Array.toList_append, List.mem_append]
  rcases (names_iff _ _).mp h with ⟨d, hd, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · right
    rw [ResidentArray.externalHelperNames, Array.toList_map]
    rw [imported, Array.toList_filter, List.mem_filter] at hd
    exact List.mem_map.mpr ⟨d, hd.1, rfl⟩
  all_goals left; simp


/-- The selected declarations are exactly the still-unresolved Array
imports of the original probe. -/
structure Pending (ds decls : Array Name) (ext : Name → Option Name) : Prop where
  before : SiteTable.Before .arraysTrustedAvailable decls ext
  owned : ∀ d ∈ ds.toList, ResidentArray.availableExternalDeclarations.contains d = true
  orig : ∀ d ∈ ds.toList, d ∈ decls.toList ∧ ext d = none
  select : ∀ d ∈ decls.toList, ResidentArray.availableExternalDeclarations.contains d = true →
    d ∈ ds.toList

def resolve (ext : Name → Option Name) (d : Name) : Option Name :=
  if ResidentArray.availableExternalDeclarations.contains d then some (ResidentArray.externalName d)
  else ext d

theorem Pending.noFir {ds decls : Array Name} {ext : Name → Option Name}
    (p : Pending ds decls ext) (d : Name) (hd : d ∈ ds.toList) : isFirSimpleName d = false := by
  have h := List.all_eq_true.mp arr_decls_facts.2 d
    (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (p.owned d hd)))
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.2

private theorem Pending.inline {ds decls : Array Name} {ext : Name → Option Name}
    (p : Pending ds decls ext) :
    InlineFamily.Pending .arraysTrustedAvailable ResidentArray.availableExternalDeclarations.contains
      ds decls ext :=
  ⟨by decide +kernel, p.before, by decide +kernel, p.owned, p.orig, p.select, p.noFir⟩

/-- The actual Plan 2 probe shape gives the fresh caller locals. The
import and reserved-name conditions are those of a family step. -/
theorem apply_array_probe (m : Fir.Wasm.Module) (rem : Array Fir.Wasm.Import)
    (skeletons pre : Array Function) (ops : Array RuntimeOp) (decls : Array Name)
    (rt : RuntimeOp → Option Name) (ext : Name → Option Name)
    (pending : Pending (imported m) decls ext)
    (shape : m.functions = skeletons ++ #[plan2ExtProbe ops decls rt ext] ++ pre)
    (empty : ∀ f ∈ skeletons.toList, f.body = [])
    (fir : ∀ f ∈ pre.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem)
    (valid : ValidExtImps rem)
    (sig : ∀ imp ∈ rem.toList, ∀ n, imp.declaration? = some n →
      n ∈ ResidentArray.availableExternalDeclarations.toList →
      ResidentArray.expectedSignature? n = some imp.signature)
    (memory : m.memory = some ResidentRuntime.residentMemory)
    (alloc : m.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (recycle : m.functions.any (·.name == ResidentAllocator.recycleName) = true)
    (oom : m.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (inc : m.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true)
    (dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
    (num : ∀ n ∈ ResidentNumeric.helperNames.toList, m.functions.any (·.name == n) = true)
    (noImp : ∀ imp ∈ rem.toList, ∀ n, imp.declaration? = some n → n ∉ ResidentArray.helperNames.toList)
    (noFn : ∀ f ∈ m.functions.toList, f.name ∉ ResidentArray.helperNames.toList)
    (noExp : ∀ n ∈ m.exports.toList, n ∉ ResidentArray.helperNames.toList) :
    rlApplyStep false .arraysTrustedAvailable m = .ok (installed m) ∧
    ∀ dst : Fir.Wasm.Module, CoreHelpersInModule dst →
      (∀ f ∈ (selected (imported m)).toList, dst.checkIndex.callSignature? (.declaration f.name) =
        some f.signature) →
      (∀ d ∈ (imported m).toList, ∃ f ∈ (selected (imported m)).toList,
        f.name = ResidentArray.externalName d ∧ ResidentArray.expectedSignature? d = some f.signature) ∧
      (∀ f ∈ (selected (imported m)).toList, validateFunctionWithIndex dst.checkIndex dst f = .ok () ∧
        (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧ f.body.all noGlobalAccessBool = true ∧
        callsAllFirInstr.callsAllFirList f.body = true) := by
  refine ⟨apply_array_step m (imported_compatible m rem imps valid sig)
    (fresh_probe m _ skeletons pre _ shape empty rfl
      (SiteTable.fresh (by decide +kernel) pending.before) fir) memory ?_ ?_,
    validate_selected _ (fun d hd => (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hd)).1))⟩
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact alloc
    · exact recycle
    · exact oom
    · exact num _ (by decide +kernel)
    · exact num _ (by decide +kernel)
    · exact num _ (by decide +kernel)
    · exact inc
    · exact dec
  · intro n hn
    have helper := names_sub m n hn
    refine ⟨?_, ?_, ?_⟩
    · rw [Array.any_eq_false]
      intro i hi he
      have h := beq_iff_eq.mp he
      have hm := Array.getElem_mem_toList hi
      generalize m.imports[i] = imp at hm h
      rw [imps, Array.toList_append, List.mem_append] at hm
      rcases hm with hrt | hr
      · obtain ⟨k, hk, ha⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hrt)
        rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at ha
        rw [← ha] at h; simp [runtimeImport, Import.declaration?] at h
      · exact noImp imp hr n h helper
    · rw [Array.any_eq_false]
      intro i hi he
      exact noFn _ (Array.getElem_mem_toList hi) ((beq_iff_eq.mp he).symm ▸ helper)
    · cases h : m.exports.contains n with
      | false => rfl
      | true => exact absurd helper (noExp n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)))


private theorem Pending.fix {ds decls : Array Name} {ext : Name → Option Name}
    (p : Pending ds decls ext) (d : Name) (h : isFirSimpleName d = true) :
    (if ds.contains d then ResidentArray.externalName d else d) = d := by
  split
  · rename_i he
    rw [p.noFir d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp he))] at h; cases h
  · rfl

def rewrite (ds : Array Name) (f : Function) : Function :=
  { expand ds f with body := (expand ds f).body.map (rarrRewriteInstr ds) }

theorem rewrite_probe (ops : Array RuntimeOp) (rt : RuntimeOp → Option Name)
    {ds decls : Array Name} {ext : Name → Option Name}
    (p : Pending ds decls ext)
    (rtFir : ∀ op nm, rt op = some nm → isFirSimpleName nm = true)
    (extFir : ∀ d nm, ext d = some nm → isFirSimpleName nm = true) :
    rewrite ds (plan2ExtProbe ops decls rt ext) = plan2ExtProbe ops decls rt (resolve ext) := by
  exact p.inline.probe ResidentArray.externalName rtFir extFir

private theorem imported_mem (m : Fir.Wasm.Module) (rem : Array Fir.Wasm.Import)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem) (d : Name) :
    d ∈ (imported m).toList ↔ ResidentArray.availableExternalDeclarations.contains d = true ∧
      ∃ imp ∈ rem.toList, imp.declaration? = some d := by
  rw [imported, Array.toList_filter, List.mem_filter, Array.contains_iff_mem, Array.mem_toList_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp h
    have hn := beq_iff_eq.mp he
    have hm := Array.getElem_mem_toList hi
    generalize m.imports[i] = imp at hn hm
    rw [imps, Array.toList_append, List.mem_append] at hm
    rcases hm with h | h
    · obtain ⟨k, hk, ha⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
      rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at ha
      rw [← ha] at hn
      simp [runtimeImport, Import.declaration?] at hn
    · exact ⟨imp, h, hn⟩
  · rintro ⟨imp, himp, he⟩
    have hm : imp ∈ m.imports := by rw [imps]; exact Array.mem_append.mpr (Or.inr (Array.mem_toList_iff.mp himp))
    obtain ⟨i, hi, ha⟩ := Array.mem_iff_getElem.mp hm
    exact Array.any_eq_true.mpr ⟨i, hi, by rw [ha, he]; simp⟩

private theorem selected_cases {m : Fir.Wasm.Module} {f : Function} (hf : f ∈ (selected (imported m)).toList) :
    f ∈ trustedFns.toList ∧ ResidentArray.helperNames.contains f.name = true ∧
    (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧ f.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList f.body = true := by
  rw [selected, Array.toList_filter, List.mem_filter] at hf
  have n := names_sub m f.name (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hf.2))
  have hc := checked f hf.1
  simp only [checks, Bool.and_eq_true] at hc
  exact ⟨hf.1, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp n),
    fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp hc.1.1.1.1.1 i hi), hc.1.1.1.1.2, hc.1.1.1.2⟩

private theorem selected_mem (ds : Array Name) (f : Function)
    (hf : f ∈ trustedFns.toList) (hn : f.name ∈ (selectedNames ds).toList) : f ∈ (selected ds).toList := by
  rw [selected, Array.toList_filter, List.mem_filter]
  exact ⟨hf, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hn)⟩

private theorem exports_mem (m : Fir.Wasm.Module) (n : Name)
    (hn : n ∈ (selectedNames (imported m)).toList) :
    n ∈ ((selected (imported m)).map (·.name)).toList := by
  have has : n ∈ (trustedFns.map (·.name)).toList := by
    rcases (names_iff _ _).mp hn with ⟨d, hd, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have h := (Array.mem_filter.mp (Array.mem_toList_iff.mp hd)).1
      obtain ⟨f, hf, he, _⟩ := array_provider _ (Array.mem_toList_iff.mpr h)
      rw [Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, he⟩
    all_goals rw [arr_fn_names_eq_plain]; decide +kernel
  rw [Array.toList_map] at has ⊢
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp has
  exact List.mem_map.mpr ⟨g, selected_mem _ g hg hn, rfl⟩

private theorem selected_nodup (ds : Array Name) : ((selected ds).map (·.name)).toList.Nodup := by
  have all : (trustedFns.toList.map Function.name).Nodup := by
    rw [← Array.toList_map, arr_fn_names_eq_plain]
    decide +kernel
  rw [selected, Array.toList_map, Array.toList_filter]
  exact all.sublist (List.filter_sublist.map _)

private theorem installed_functions (m : Fir.Wasm.Module) :
    (installed m).functions = m.functions.map (rewrite (imported m)) ++ selected (imported m) := by
  simp only [installed, Array.map_map, Function.comp_def]
  rfl

private theorem rewrite_stay {decls ds : Array Name} {ext : Name → Option Name} (p : Pending ds decls ext)
    (xs : Array Function) (no : ∀ f ∈ xs.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (cf : ∀ f ∈ xs.toList, callsAllFirInstr.callsAllFirList f.body = true) :
    xs.map (rewrite ds) = xs := by
  apply Array.ext'
  rw [Array.toList_map]
  refine Eq.trans ?_ (List.map_id _)
  apply List.map_congr_left
  intro f hf
  change rewrite ds f = f
  unfold rewrite
  rw [expand_helper _ _ (cf f hf)]
  have fix : f.body.map (rarrRewriteInstr ds) = f.body :=
    mapCalls_id_of_callsAllFir _ _ p.fix _ (cf f hf) (no f hf)
  rw [fix]

private theorem installed_ops (m : Fir.Wasm.Module) :
    (installed m).runtimeOperations = collectRuntimeOps (installed m).functions := by
  simp only [installed]

private theorem same_runtime (skeletons pre added : Array Function)
    (ops : Array RuntimeOp) (decls : Array Name)
    (rt : RuntimeOp → Option Name) (ext : Name → Option Name)
    (empty : ∀ f ∈ skeletons.toList, f.body = [])
    (nr : ∀ f ∈ pre.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (nr' : ∀ f ∈ added.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i) :
    collectRuntimeOps (skeletons ++ #[plan2ExtProbe ops decls rt (resolve ext)] ++ pre ++ added) =
      collectRuntimeOps (skeletons ++ #[plan2ExtProbe ops decls rt ext] ++ pre) := by
  rw [Array.append_assoc, collectRuntimeOps_of_anyProbe _ _ _ empty (by
    intro f hf; rw [Array.toList_append] at hf
    rcases List.mem_append.mp hf with h | h
    · exact nr f h
    · exact nr' f h), collectRuntimeOps_of_anyProbe _ _ _ empty nr]
  exact collectRuntimeOps_plan2ExtProbe_ext_irrel _ _ _ _ _

theorem installed_shape (m : Fir.Wasm.Module)
    (skeletons pre : Array Function) (ops : Array RuntimeOp) (decls : Array Name)
    (rt : RuntimeOp → Option Name) (ext : Name → Option Name)
    (p : Pending (imported m) decls ext)
    (shape : m.functions = skeletons ++ #[plan2ExtProbe ops decls rt ext] ++ pre)
    (empty : ∀ f ∈ skeletons.toList, f.body = [])
    (nr : ∀ f ∈ pre.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (fir : ∀ f ∈ pre.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (rtFir : ∀ op nm, rt op = some nm → isFirSimpleName nm = true)
    (extFir : ∀ d nm, ext d = some nm → isFirSimpleName nm = true)
    (col : collectRuntimeOps m.functions = m.runtimeOperations) :
    (installed m).functions = skeletons ++ #[plan2ExtProbe ops decls rt (resolve ext)] ++
      pre ++ selected (imported m) ∧ (installed m).runtimeOperations = m.runtimeOperations := by
  have hsk := rewrite_stay p skeletons (fun f hf => by rw [empty f hf]; simp)
    (fun f hf => by rw [empty f hf]; rfl)
  have fns : (installed m).functions = skeletons ++ #[plan2ExtProbe ops decls rt (resolve ext)] ++
      pre ++ selected (imported m) := by
    rw [installed_functions, shape, Array.map_append, Array.map_append, hsk, rewrite_stay p pre nr fir]
    rw [Array.map_singleton, rewrite_probe ops rt p rtFir extFir]
  refine ⟨fns, ?_⟩
  rw [installed_ops, fns, same_runtime _ _ _ _ _ _ _ empty nr (fun _ h =>
    (selected_cases (m := m) h).2.2.1)]
  rw [shape] at col
  exact col

def arrayFamily : OutOfLineExternalFamily where
  step := .arraysTrustedAvailable
  ownsDecl := ResidentArray.availableExternalDeclarations.contains
  expectedSig := ResidentArray.expectedSignature?
  helperNameOf := ResidentArray.externalName
  ownsHelper := ResidentArray.helperNames.contains
  declSafe := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp arr_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hF
    exact ⟨hF.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2⟩
  sigAgrees := by
    intro d sig hO hImp
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp arr_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    unfold ResidentLinker.implements at hImp
    have eq := (optSig_eq_of_beq _ _ hF.1.1.1.2).symm.trans (optSig_eq_of_beq _ _ hImp)
    exact eq
  paramsNonEmpty := by
    intro d sig hO hSig
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp arr_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    have hP := hF.1.1.2; rw [hSig] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hP
    intro hEmp; rw [hEmp] at hP; simp at hP
  helperOfOwned := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp arr_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne] at hF
    exact ⟨hF.1.2, hF.2⟩
  helperDisjoint := by
    intro nm hO
    have facts : (arrPlainHelperNames.toList.all fun nm =>
        decide (coreFamilyOfName nm = 0) && (nm != rlRewriteProbeName) &&
        (nm != `fir_ext_panicCore) &&
        (nm != ResidentPanicReport.appendName) && (nm != ResidentPanicReport.appendBoundsName) &&
        (nm != ResidentPanicReport.resetName) &&
        (match nm with
          | .str .anonymous s => (s != "") && isIdFirst s.front && s.toList.all isIdRest &&
              (s.toList.take 4 == ['f', 'i', 'r', '_'])
          | _ => false)) = true := by decide +kernel
    rw [arr_helperNames_eq_plain] at hO
    have h := List.all_eq_true.mp facts nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc] at h
    obtain ⟨z, probe, fb, ap, bounds, reset, valid⟩ := h
    obtain ⟨pref, mem, simple⟩ := simpleName_toString_facts valid
    refine ⟨z, probe, mem, ?_, ap, bounds, reset, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, simple⟩
    · simp [fallback_helperNames_eq, fb]
    · intro n eq
      rw [eq, (Symbol.binaryName_separate n).2] at pref; cases pref
  step_ok := by
    intro m skeletons ops decls rt ext pre rem prior shape empty nr fir imps col mem valid hRem hOrig
      noFn noExp noImp _ _ _ _ _ alloc recy oom inc dec num _ _ _ rtFir extFir _
    have pending : Pending (imported m) decls ext := by
      refine ⟨prior, fun d hd => ((imported_mem m rem imps d).mp hd).1, ?_, ?_⟩
      · intro d hd
        obtain ⟨_, imp, hi, he⟩ := (imported_mem m rem imps d).mp hd
        exact ⟨(hRem imp hi d he).1, (hRem imp hi d he).2.1⟩
      · intro d hd ho
        exact (imported_mem m rem imps d).mpr ⟨ho, (hOrig d hd ho).2⟩
    have provider := apply_array_probe m rem skeletons pre ops decls rt ext pending shape empty fir imps valid
      (fun imp hi d he hd => (hRem imp hi d he).2.2 (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd)))
      mem alloc recy oom inc dec num
      (fun imp hi n he => by simpa using noImp imp hi n he)
      (fun f hf => by simpa using noFn f hf)
      (fun e he => by simpa using noExp e he)
    obtain ⟨fns, runtime⟩ := installed_shape m skeletons pre ops decls rt ext pending
      shape empty nr fir rtFir extFir col
    refine ⟨installed m, selected (imported m), provider.1, fns, runtime, ?_, mem,
      rfl, rfl, rfl, rfl, rfl, foldl_addUnique_nodup _ _, foldl_addUnique_sub _ _,
      ?_, selected_nodup _, ?_, ?_, ?_, ?_, ?_⟩
    · exact imp_filter_drop_owned m rem imps ResidentArray.availableExternalDeclarations.contains
        (imported m) pending.owned (fun imp hi d he h =>
          (imported_mem m rem imps d).mpr ⟨h, imp, hi, he⟩)
    · intro e he
      exact (foldl_addUnique_mem (selectedNames (imported m)) m.exports e he).imp id (exports_mem m e)
    · intro f hf g hg eq
      have h := (selected_cases (m := m) hf).2.1
      rw [eq, noFn g hg] at h; cases h
    · intro f hf
      have h := selected_cases (m := m) hf
      exact ⟨.inl h.2.1, h.2.2⟩
    · intro imp hi d he owned
      obtain ⟨f, hf, hn, hs, _⟩ := array_provider d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp owned))
      have hd := (imported_mem m rem imps d).mpr ⟨owned, imp, hi, he⟩
      exact ⟨f, selected_mem _ _ hf ((names_iff _ _).mpr (.inl ⟨d, hd, hn.symm⟩)),
        hn, Option.some.inj (hs.symm.trans ((hRem imp hi d he).2.2 owned))⟩
    · intro _ f hf
      exact (selected_cases (m := m) hf).1
    · intro dst core sig _ subset f hf
      exact ((provider.2 dst core (fun g hg => sig g (subset g hg))).2 f hf).1

end ArrayCoverage

open ArrayCoverage

/-- All available Array declarations, including both checked inline updates. -/
def arraySuite : ExtFamilySuite where
  familyFor
    | .arraysTrustedAvailable => some arrayFamily
    | _ => none
  stepMatches := by
    intro s f h; cases s <;> simp at h; subst h; rfl
  disjDecls := by
    intro s t f g _ _ hne hf hg; cases s <;> simp at hf; cases t <;> simp at hg
    exact (hne rfl).elim
  disjHelpers := by
    intro s t f g _ _ hne hf hg; cases s <;> simp at hf; cases t <;> simp at hg
    exact (hne rfl).elim
  declsDisjHelpers := by
    intro s t f g _ _ hf hg d hd
    cases s <;> simp at hf; cases t <;> simp at hg; subst hf hg
    change ResidentArray.availableExternalDeclarations.contains d = true at hd
    change ResidentArray.helperNames.contains d = false
    rw [arr_helperNames_eq_plain]
    have disj : (ResidentArray.availableExternalDeclarations.toList.all fun d =>
        !arrPlainHelperNames.contains d) = true := by decide +kernel
    simpa using List.all_eq_true.mp disj d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
  declClean := by
    intro s f _ hf d hd
    cases s <;> simp at hf; subst hf
    change ResidentArray.availableExternalDeclarations.contains d = true at hd
    have clean : (ResidentArray.availableExternalDeclarations.toList.all fun d =>
      (d != `UInt32.decEq) && (d != `panicCore) &&
      (d != ResidentPanicReport.appendName) && (d != ResidentPanicReport.appendBoundsName) &&
      (d != ResidentPanicReport.resetName) && !ResidentNumeric.externalDeclarations.contains d &&
      !ResidentFloat.externalDeclarations.contains d && !ResidentFallback.externalDeclarations.contains d &&
      (plan2AllExtSteps.all fun st => st == .arraysTrustedAvailable || !(plan2ExtStepDecls st).contains d) &&
      (plan2Batch.toList.all fun st =>
        st == .arraysTrustedAvailable || (rlCallSiteRewritesForStep st).toList.all fun r => r.target != .declaration d)) = true := by
      decide +kernel
    have h := List.all_eq_true.mp clean d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc] at h
    obtain ⟨h1,h2,h3,h4,h5,h6,other,h7,h8,h9⟩ := h
    refine ⟨h1,h2,h3,h4,h5,?_,Or.inr ?_,?_,?_,?_⟩
    · simpa using h6
    · simpa using other
    · simpa using h7
    · intro st hs hn
      have hh := List.all_eq_true.mp h8 st hs
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh
      rcases hh with rfl | hh
      · simp at hn
      · simpa using hh
    · intro st hs r hr
      intro he
      have hh := List.all_eq_true.mp h9 st hs
      rw [Bool.or_eq_true, beq_iff_eq] at hh
      rcases hh with eq | non
      · subst st
        change r ∈ [setRewrite, setBangRewrite] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · change CallTarget.declaration `Array.set = .declaration d at he
          cases he
          refine ⟨rfl, ?_, rfl⟩
          rw [InlineProof.fallbackName, ite_eq_right (by decide +kernel)]
          rfl
        · change CallTarget.declaration `Array.set! = .declaration d at he
          cases he
          refine ⟨rfl, ?_, rfl⟩
          rw [InlineProof.fallbackName, ite_eq_right (by decide +kernel)]
          rfl
      · exact False.elim (bne_iff_ne.mp (List.all_eq_true.mp non r hr) he)

theorem link_ok_of_arraySuite_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentArray.availableExternalDeclarations.contains d.name = true)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations = #[] ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) := by
  obtain ⟨raw, lowered, linked, report, hLow, hTail, hLink, hVal, hMem, hRtEmp, hImpNone, hImpEmp, hExp⟩ :=
    link_ok_of_general_ext_accepted arraySuite hAcc hSup hEntriesNd hResExt
      (fun d hd attr hV => by
        rw [arraySuite.ownsDecl_iff]
        exact ⟨.arraysTrustedAvailable, by decide +kernel, arrayFamily, rfl, hExtsInFamily d hd attr hV⟩)
      hCore
  exact ⟨raw, lowered, linked, report, hLow, hTail, hLink, hVal, hMem,
    Array.isEmpty_iff.mp hRtEmp, hImpNone, hImpEmp, hExp⟩

theorem compileBinaryArtifact_ok_of_arraySuite_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentArray.availableExternalDeclarations.contains d.name = true)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      Fir.Compiler.Contract.compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    Fir.Compiler.Contract.compileBinaryArtifact m.program entries =
      .error Fir.Compiler.Contract.binaryTooLargeError :=
  compileBinaryArtifact_ok_of_general_ext_accepted arraySuite hAcc hSup hEntriesNd hResExt
    (fun d hd attr hV => by
      rw [arraySuite.ownsDecl_iff]
      exact ⟨.arraysTrustedAvailable, by decide +kernel, arrayFamily, rfl, hExtsInFamily d hd attr hV⟩)
    hCore

set_option maxHeartbeats 900000 in
/-- A supported, accepted call to `Array.set!` consumes the general linker and
binary coverage proofs, including local reservation and panic reporting. -/
theorem arrayWitness_compiles {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted arrayWitnessModule `main ∧
    (binaryBackend lookupExport).Supported arrayWitnessModule.program #[`main] ∧
    (∃ source linked report,
      Fir.Compiler.Contract.lowerWithTailCalls arrayWitnessModule.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (#[`main].map binaryName))
        (BinaryNames.prepare source) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      binaryName `main ∈ linked.exports) ∧
    ((∃ art : BinaryArtifact,
      compileBinaryArtifact arrayWitnessModule.program #[`main] = .ok art ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      binaryName `main ∈ art.linked.exports) ∨
     compileBinaryArtifact arrayWitnessModule.program #[`main] = .error binaryTooLargeError) := by
  obtain ⟨hAcc, ⟨hSupEntries, hResExt⟩, hExtsInFamily⟩ := arrayWitness_supported lookupExport
  have hEntriesNd : #[`main].toList.Nodup := by simp
  have hCore : ∀ raw, Fir.Wasm.lower arrayWitnessProgram = .ok raw → CoreLinkableModule raw := by
    intro raw hLow
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff] at hLow
    obtain ⟨declared, externals, hDeclOk, _, _, _, hRawMod⟩ := hLow
    have hCN : Fir.Wasm.cachedDeclarationNames arrayWitnessProgram = #[] := by
      unfold Fir.Wasm.cachedDeclarationNames
      have hCMain : Fir.Wasm.collectCachedCallsCode #[] arrWitnessMainCode = #[] := by
        simp [arrWitnessMainCode, Fir.Wasm.collectCachedCallsCode]
      change #[setBangDecl, arrWitnessMainDecl].foldl _ #[] = #[]
      rw [← Array.foldl_toList]
      simp [setBangDecl, arrWitnessMainDecl, hCMain]
    rw [hCN] at hDeclOk
    -- Exact lowered `mainFn`
    have hAbiObj : Fir.Wasm.checkedAbiKind LCNF.ImpureType.object = .ok .object := rfl
    let mainFn : Function := {
      name := `main, params := #[(⟨`a⟩, .object), (⟨`i⟩, .object), (⟨`v⟩, .object)], results := #[.object]
      locals := #[(⟨`res⟩, .object)]
      body := [.i32Const .erased 0, .localGet ⟨`a⟩, .localGet ⟨`i⟩, .localGet ⟨`v⟩,
        .call (.declaration `Array.set!), .localSet ⟨`res⟩,
        .localGet ⟨`res⟩, .ret] }
    have hMainOk : Fir.Wasm.lowerDeclWithClosureCandidates arrayWitnessProgram #[] none arrWitnessMainDecl =
        .ok (some mainFn) := by
      have hP : Fir.Wasm.addDeclarationParams arrayWitnessProgram arrWitnessMainDecl = .ok [(⟨`v⟩, .object), (⟨`i⟩, .object), (⟨`a⟩, .object)] := by
        simp only [Fir.Wasm.addDeclarationParams, arrWitnessMainDecl, ← Array.foldlM_toList,
          List.foldlM_cons, List.foldlM_nil]
        rfl
      have hL : Fir.Wasm.collectLocals [] arrWitnessMainCode =
          .ok [(⟨`res⟩, .object)] := by
        simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions, Fir.Wasm.applyLocalKindInsertions,
          Fir.Wasm.letValueKind, arrWitnessMainCode, hAbiObj,
          Fir.Wasm.insertLocal, Bind.bind, Except.bind, pure, Except.pure]
      have hFind1 : arrayWitnessProgram.findDecl? `Array.set! = some setBangDecl := rfl
      have hEff1 : Fir.Wasm.effectiveDeclarationResultKind? setBangDecl = some .object := rfl
      have hRL : Fir.Wasm.refineNamedCallLocalKinds arrayWitnessProgram
          [(⟨`res⟩, .object)]
          arrWitnessMainCode =
          .ok [(⟨`res⟩, .object)] := by
        simp [Fir.Wasm.refineNamedCallLocalKinds, Fir.Wasm.collectEffectiveLocalKindUpdates,
          Fir.Wasm.applyEffectiveLocalKindUpdates, Fir.Wasm.effectiveLetValueKind, arrWitnessMainCode,
          Fir.Wasm.letValueKind, hAbiObj,
          hFind1, hEff1, AbiKind.leanCompatible,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      let mainCtx : Fir.Wasm.Context := {
        program := arrayWitnessProgram
        localKinds := [(⟨`a⟩, .object), (⟨`i⟩, .object), (⟨`v⟩, .object), (⟨`res⟩, .object)]
        cachedDeclarations := #[]
        closureCandidates? := none }
      have hCode : Fir.Wasm.compileCode mainCtx arrWitnessMainCode = .ok mainFn.body := by
        unfold arrWitnessMainCode
        have hV1 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.object,
              value := .fap `Array.set! #[.erased, .fvar ⟨`a⟩, .fvar ⟨`i⟩, .fvar ⟨`v⟩] } =
            .ok [.i32Const .erased 0, .localGet ⟨`a⟩, .localGet ⟨`i⟩, .localGet ⟨`v⟩,
        .call (.declaration `Array.set!)] := by
          unfold Fir.Wasm.compileLetValue Fir.Wasm.compileDeclarationArguments
          dsimp only [mainCtx]; rw [hFind1]
          simp only [setBangDecl, ← Array.foldlM_toList, Array.toList_zip,
            List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil]
          rfl
        have hRet : Fir.Wasm.compileCode mainCtx (.return ⟨`res⟩) = .ok [.localGet ⟨`res⟩, .ret] :=
          Fir.Wasm.compileCode_return rfl
        have h1 := Fir.Wasm.compileCode_let hV1 hRet
        simpa [mainFn, List.append_assoc] using h1
      unfold Fir.Wasm.lowerDeclWithClosureCandidates
      rw [show arrWitnessMainDecl.value = .code arrWitnessMainCode from rfl]
      simp only [hP, hL, hRL, Bind.bind, Except.bind, pure, Except.pure,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      dsimp only [mainCtx] at hCode
      rw [hCode]; rfl
    have hDeclEq : declared = #[mainFn] := by
      have hDecls : arrayWitnessProgram.decls.toList =
          [setBangDecl, arrWitnessMainDecl] := rfl
      have hCalc : arrayWitnessProgram.decls.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates arrayWitnessProgram #[] none) = .ok #[mainFn] := by
        rw [← Array.toArray_toList (xs := arrayWitnessProgram.decls), List.filterMapM_toArray, hDecls]
        simp only [List.filterMapM_cons, List.filterMapM_nil,
          show Fir.Wasm.lowerDeclWithClosureCandidates arrayWitnessProgram #[] none setBangDecl = .ok none from rfl,
          hMainOk, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      dsimp only [Option.map] at hDeclOk
      exact Except.ok.inj (hDeclOk.symm.trans hCalc)
    subst hDeclEq
    have hAppliedEmpty : Fir.Wasm.applyFunctions arrayWitnessProgram arrayWitnessProgram.decls #[mainFn] = #[] := by
      unfold Fir.Wasm.applyFunctions
      have hCnt : (#[mainFn]).foldl (init := 0) (fun n f => max n (Instruction.applyCountCode f.body)) = 0 := by
        change max 0 (Instruction.applyCountCode mainFn.body) = 0
        have : Instruction.applyCountCode mainFn.body = 0 := by decide +kernel
        simp [this]
      rw [hCnt]; simp [Array.range]
    have hOpsEq : collectRuntimeOps #[mainFn] = #[] := by
      apply Array.ext'
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro op hop
      obtain ⟨f, hf, x, hx, hH⟩ := (collectRuntimeOps_nodup_and_mem #[mainFn]).2 op |>.mp hop
      simp only [List.mem_singleton] at hf; subst hf
      simp only [mainFn, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hH
    rw [hRawMod]
    dsimp only [Option.map, Option.getD]
    rw [Fir.Wasm.loweredModule, hAppliedEmpty, Array.append_empty, hOpsEq]
    dsimp only
    refine ⟨fun op hop => ?_,
      (by change (Fir.Wasm.collectClosureDispatch #[]).size < UInt32.size; decide +kernel),
      (by change (Fir.Wasm.collectClosureDescriptors #[]).size < UInt32.size; decide +kernel),
      fun d hd => by
        change d ∈ Fir.Wasm.collectClosureDescriptors #[] at hd
        simp [Fir.Wasm.collectClosureDescriptors, RuntimeOp.closureDescriptor?] at hd⟩
    simp at hop
  obtain ⟨_, lowered, linked, report, _, hTail, hLink, hVal, hMem, hRtEmpty, _, hImpEmpty, hExp⟩ :=
    link_ok_of_arraySuite_accepted hAcc hSupEntries hEntriesNd hResExt hExtsInFamily hCore
  have hComp := compileBinaryArtifact_ok_of_arraySuite_accepted hAcc hSupEntries hEntriesNd hResExt hExtsInFamily hCore
  refine ⟨hAcc, ?_, ⟨lowered, linked, report, hTail, hLink, hVal, hMem, hImpEmpty, hRtEmpty, hExp `main (by simp)⟩, ?_⟩
  · exact ⟨hSupEntries, hResExt⟩
  · rcases hComp with ⟨art, hC, _, _, _, _, hSz, hE⟩ | hTL
    · exact Or.inl ⟨art, hC, hSz, hE `main (by simp)⟩
    · exact Or.inr hTL

end Fir.Compiler.LinkCoverageGeneral
