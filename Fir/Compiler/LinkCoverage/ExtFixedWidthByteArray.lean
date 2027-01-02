import Fir.Compiler.LinkCoverage.ExternalLink
import Fir.Compiler.LinkCoverage.ExtNames

/-!
# Stage 4 External-Family Coverage: `ResidentFixedWidth` + `ResidentByteArray`

Instantiates `OutOfLineExternalFamily` and `ExtFamilySuite` for the two core
non-string external families needed by `lean-zip:deflateStored` and Theorem B:

1. **`fixedWidthFamily`** (`.fixedWidthAvailable`): all **63** fixed-width integer
   external declarations in `ResidentFixedWidth.externalDeclarations` (`UInt8`,
   `UInt16`, `UInt32`, `UInt64` conversions, arithmetic, bitwise, shifts, comparisons).
2. **`byteArrayFamily`** (`.byteArraysTrustedAvailable`): all **12** packed `ByteArray`
   external declarations in `ResidentByteArray.externalDeclarations` (`emptyWithCapacity`,
   `mk`, `size`, `get`, `uget`, `ugetUInt32LE`, `ugetUInt64LE`, `push`, `pushUInt64LE`,
   `usetUInt32LE`, `usetUInt64LE`, `copySlice`), including on-demand installation of
   `ResidentScalarBox.unboxUInt8Function` for `ByteArray.mk`.
3. **`fixedWidthByteArraySuite`** (**75** resident external declarations total):
   exports `link_ok_of_fixedWidth_byteArray_accepted` and
   `compileBinaryArtifact_ok_of_fixedWidth_byteArray_accepted`, plus the positive
   non-vacuity regression witness `fixedWidthByteArrayWitness_compiles` compiling a real
   `Accepted ∧ Supported` `.extern`-using Impure LCNF program end-to-end through
   `compileBinaryArtifact`.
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

section ExtPrivAliases

open Lean Elab Command in
local elab "open_priv_ext " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_ext Fir.Wasm.Emit.ResidentFixedWidth Fir.Wasm.Emit.ResidentFixedWidth.rewriteInstruction as rfwRewriteInstr
open_priv_ext Fir.Wasm.Emit.ResidentFixedWidth Fir.Wasm.Emit.ResidentFixedWidth.internalizeSelected as rfwInternalizeSelected
open_priv_ext Fir.Wasm.Emit.ResidentFixedWidth Fir.Wasm.Emit.ResidentFixedWidth.functionSignature as rfwFnSig
open_priv_ext Fir.Wasm.Emit.ResidentFixedWidth Fir.Wasm.Emit.ResidentFixedWidth.sourceProviderCompatible as rfwCompat

open_priv_ext Fir.Wasm.Emit.ResidentByteArray Fir.Wasm.Emit.ResidentByteArray.CallValidation as rbaCallVal
open_priv_ext Fir.Wasm.Emit.ResidentByteArray Fir.Wasm.Emit.ResidentByteArray.trustedCalls as rbaTrustedCalls
open_priv_ext Fir.Wasm.Emit.ResidentByteArray Fir.Wasm.Emit.ResidentByteArray.functionsFor as rbaFunctionsFor
open_priv_ext Fir.Wasm.Emit.ResidentByteArray Fir.Wasm.Emit.ResidentByteArray.selectedInternalHelperNames as rbaSelectedInternalNames
open_priv_ext Fir.Wasm.Emit.ResidentByteArray Fir.Wasm.Emit.ResidentByteArray.usesInputValidator as rbaUsesInputValidator
open_priv_ext Fir.Wasm.Emit.ResidentByteArray Fir.Wasm.Emit.ResidentByteArray.rewriteInstruction as rbaRewriteInstr
open_priv_ext Fir.Wasm.Emit.ResidentByteArray Fir.Wasm.Emit.ResidentByteArray.internalizeSelected as rbaInternalizeSelected

end ExtPrivAliases

/-! ## Section 1: Shared External-Family Proof Helpers & Extended Core Reference Module -/

/-- Extended core reference module carrying stubs for all `CoreHelpersInModule`
(`allocate`, `recycle`, `oomTrap`, `incrementOnce`, `decrementOnce`, and all `plan2BigHelpers`). -/
def coreExtRefMod : Fir.Wasm.Module := {
  coreMemRefModule with
  functions := #[
    { name := ResidentAllocator.frontierName, params := #[], results := #[.uint32], locals := #[], body := [] },
    { name := ResidentAllocator.setFrontierName, params := #[(⟨`address⟩, .uint32)], results := #[], locals := #[], body := [] },
    { name := ResidentAllocator.allocateName, params := #[(⟨`bytes⟩, .uint32)], results := #[.uint32], locals := #[], body := [] },
    { name := ResidentAllocator.recycleName, params := #[(⟨`address⟩, .uint32)], results := #[], locals := #[], body := [] },
    { name := ResidentAllocator.oomTrapName, params := #[], results := #[], locals := #[], body := [] },
    { name := ResidentReferenceCount.incrementOnceName, params := rrcIncOnceFn.params, results := rrcIncOnceFn.results, locals := #[], body := [] },
    decOnceStub] ++ plan2BigStubs }

theorem coreExtRefMod_calls (res : Fir.Wasm.Module) (hCore : CoreHelpersInModule res) :
    ∀ g ∈ coreExtRefMod.functions.toList,
      res.checkIndex.callSignature? (.declaration g.name) = some g.signature := by
  intro g hg
  simp only [coreExtRefMod, Array.toList_append, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hIn
  · simpa [Function.signature, ResidentAllocator.frontierFunction] using hCore.frontier
  · simpa [Function.signature, ResidentAllocator.setFrontierFunction] using hCore.setFrontier
  · simpa [Function.signature, ResidentAllocator.allocateFunction] using hCore.alloc
  · simpa [Function.signature, ResidentAllocator.recycleFunction] using hCore.recycle
  · simpa [Function.signature, ResidentAllocator.oomTrapFunction] using hCore.oom
  · simpa [Function.signature] using hCore.incOnce
  · exact hCore.decOnce
  · have hS := List.all_eq_true.mp plan2BigStubs_sigs_match g hIn
    obtain ⟨k, hk, hAt⟩ := Array.any_eq_true.mp hS
    simp only [Bool.and_eq_true, beq_iff_eq] at hAt
    have hMem := Array.getElem_mem_toList hk
    have hSigEq : plan2BigHelpers[k].signature = g.signature := by
      simp [Function.signature, hAt.1.2, hAt.2]
    rw [← hAt.1.1, ← hSigEq]
    exact hCore.bigHelpers plan2BigHelpers[k] hMem

theorem probe_rewrite_ext
    (opsAll : Array RuntimeOp) (extDecls : Array Name)
    (rtLookup : RuntimeOp → Option Name) (extLookup : Name → Option Name)
    (decls : Array Name) (helperOf : Name → Name)
    (owns : Name → Bool)
    (hDeclsSub : ∀ d ∈ decls.toList, owns d = true)
    (hExtOwnedInDecls : ∀ d ∈ extDecls.toList, owns d = true → d ∈ decls.toList ∧ extLookup d = none)
    (hDeclsNoFir : ∀ d ∈ decls.toList, isFirSimpleName d = false)
    (hRtFir : ∀ op nm, rtLookup op = some nm → isFirSimpleName nm = true)
    (hLookFir : ∀ d nm, extLookup d = some nm → isFirSimpleName nm = true)
    (outOfLine : SiteTable.flat owns = true) :
    { plan2ExtProbe opsAll extDecls rtLookup extLookup with
      body := (plan2ExtProbe opsAll extDecls rtLookup extLookup).body.map
        (Instruction.mapCalls (fun n => if decls.contains n then helperOf n else n) (fun _ => none)) } =
    plan2ExtProbe opsAll extDecls rtLookup (fun d => if owns d then some (helperOf d) else extLookup d) := by
  simp only [plan2ExtProbe, List.map_map]; congr 1
  · apply plan2ProbeLocals_congr
    intro d _ hd
    simp [SiteTable.flat_not outOfLine hd]
  apply List.map_congr_left; intro ⟨tgt, idx⟩ hMem
  have hIn := mem_fst_of_mem_zipIdx hMem
  simp only [Function.comp_def, Instruction.mapCalls]
  cases tgt with
  | runtime op =>
      simp only [plan2Block, List.map_cons, List.map_nil]
      cases hR : rtLookup op with
      | none => simp only [Instruction.mapCalls]
      | some nm =>
          have hNotC : decls.contains nm = false := by
            cases hC : decls.contains nm with
            | false => rfl
            | true =>
                have hF := hDeclsNoFir nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                rw [hRtFir op nm hR] at hF; cases hF
          simp only [Instruction.mapCalls, hNotC, Bool.false_eq_true, ↓reduceIte]
  | declaration d =>
      have hdIn : d ∈ extDecls.toList := by
        rw [List.mem_append] at hIn
        rcases hIn with hL | hR
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hL; cases hEq
        · obtain ⟨d', hd', hEq⟩ := List.mem_map.mp hR; cases hEq; exact hd'
      simp only [plan2Block]
      cases hO : owns d with
      | true =>
          obtain ⟨hdInD, hLookN⟩ := hExtOwnedInDecls d hdIn hO
          have hC : decls.contains d = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hdInD)
          simp [hLookN, Instruction.mapCalls, Array.contains_iff_mem.mp hC, resolvedBody,
            SiteTable.flat_lookup outOfLine hO]
      | false =>
          cases hL : extLookup d with
          | none =>
              have hNotC : decls.contains d = false := by
                cases hC : decls.contains d with
                | false => rfl
                | true =>
                    have hT := hDeclsSub d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                    rw [hT] at hO; cases hO
              simp [Instruction.mapCalls, show d ∉ decls by simpa using hNotC]
          | some nm =>
              have hNotC : decls.contains nm = false := by
                cases hC : decls.contains nm with
                | false => rfl
                | true =>
                    have hF := hDeclsNoFir nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                    rw [hLookFir d nm hL] at hF; cases hF
              simp only [Bool.false_eq_true, ↓reduceIte]
              congr 1
              exact resolvedBody_map _ _ _ _ (by
                intro x hx
                have neg : decls.contains x = false := by
                  cases hc : decls.contains x with
                  | false => rfl
                  | true => rw [hDeclsNoFir x (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc))] at hx; cases hx
                simp only [neg, Bool.false_eq_true, ↓reduceIte]) (by simp only [hNotC, Bool.false_eq_true, ↓reduceIte])

private def baDeclCallsStruct (instr : Instruction) (acc : List Name) : List Name :=
  match instr with
  | .call (.declaration name) => name :: acc
  | .block _ body | .loop _ body => baDeclCallsStructList body acc
  | .ifElse t e => baDeclCallsStructList e (baDeclCallsStructList t acc)
  | _ => acc
where
  baDeclCallsStructList : List Instruction → List Name → List Name
    | [], acc => acc
    | i :: rest, acc => baDeclCallsStructList rest (baDeclCallsStruct i acc)

/-! ## Section 2: `ResidentFixedWidth` Family Plugin (63 External Declarations) -/

private theorem fw_all_twoPart :
    ResidentFixedWidth.externalDeclarations.toList.all ExtNames.isTwoPartIdent = true := by
  decide +kernel

private theorem fw_externalName_eq_plain {d : Name}
    (hd : d ∈ ResidentFixedWidth.externalDeclarations.toList) :
    ResidentFixedWidth.externalName d = ExtNames.plainExtName d :=
  ExtNames.externalName_eq_plain (List.all_eq_true.mp fw_all_twoPart d hd)

def fwPlainHelperNames : Array Name :=
  ResidentFixedWidth.externalDeclarations.map ExtNames.plainExtName

theorem fw_helperNames_eq_plain :
    ResidentFixedWidth.helperNames = fwPlainHelperNames := by
  apply Array.ext'
  simp only [ResidentFixedWidth.helperNames, fwPlainHelperNames, Array.toList_map]
  exact List.map_congr_left fun d hd => fw_externalName_eq_plain hd

private theorem fw_fn_names_eq_plain :
    (ResidentFixedWidth.functions.map (·.name)).toList = fwPlainHelperNames.toList := by
  have hRaw : ResidentFixedWidth.functions.toList.map (·.name) =
      ResidentFixedWidth.externalDeclarations.toList.map ResidentFixedWidth.externalName := rfl
  rw [Array.toList_map, hRaw, fwPlainHelperNames, Array.toList_map]
  exact List.map_congr_left fun d hd => fw_externalName_eq_plain hd

private theorem fw_decls_facts :
    ResidentFixedWidth.externalDeclarations.toList.Nodup ∧
    (ResidentFixedWidth.externalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentFixedWidth.expectedSignature? d) &&
      (match ResidentFixedWidth.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            (match ResidentFixedWidth.functions.find? (·.name == ResidentFixedWidth.externalName d) with
              | some h => rfwCompat (rfwFnSig h) sig && (h.signature == sig)
              | none => false)
        | none => false) &&
      ResidentFixedWidth.helperNames.contains (ResidentFixedWidth.externalName d) &&
      (ResidentFixedWidth.externalName d != d)) = true := by
  have hNd : ResidentFixedWidth.externalDeclarations.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hFnNd : fwPlainHelperNames.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hIdxCheck : ((List.range ResidentFixedWidth.externalDeclarations.size).all fun k =>
      let d := ResidentFixedWidth.externalDeclarations[k]!
      let h := ResidentFixedWidth.functions[k]!
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentFixedWidth.expectedSignature? d) &&
      (match ResidentFixedWidth.expectedSignature? d with
        | some sig => !sig.params.isEmpty && rfwCompat (rfwFnSig h) sig && (h.signature == sig)
        | none => false) &&
      (ExtNames.plainExtName d != d)) = true := by
    decide +kernel
  refine ⟨hNd, ?_⟩
  rw [List.all_eq_true]; intro d hd
  obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hd)
  have hkFn : k < ResidentFixedWidth.functions.size := by
    have hSz := congrArg List.length fw_fn_names_eq_plain
    simp only [Array.toList_map, List.length_map, Array.length_toList, fwPlainHelperNames] at hSz
    omega
  have hK := List.all_eq_true.mp hIdxCheck k (List.mem_range.mpr hk)
  simp only [getElem!_pos ResidentFixedWidth.externalDeclarations k hk,
    getElem!_pos ResidentFixedWidth.functions k hkFn, hAt, Bool.and_eq_true] at hK
  have hNameAt : ResidentFixedWidth.functions[k].name = ResidentFixedWidth.externalName d := by
    have hE := congrArg (fun l => l[k]?) fw_fn_names_eq_plain
    simp only [Array.toList_map, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hkFn, Option.map_some, fwPlainHelperNames,
      Array.getElem?_eq_getElem hk, hAt] at hE
    exact (Option.some.inj hE).trans (fw_externalName_eq_plain hd).symm
  have hFind : ResidentFixedWidth.functions.find? (·.name == ResidentFixedWidth.externalName d) =
      some ResidentFixedWidth.functions[k] := by
    rw [← Array.find?_toList, ← hNameAt]
    have hNdF : (ResidentFixedWidth.functions.toList.map (·.name)).Nodup := by
      rw [← Array.toList_map, fw_fn_names_eq_plain]; exact hFnNd
    have h1 := list_find?_of_map_nodup (·.name) ResidentFixedWidth.functions.toList hNdF k (by simpa using hkFn)
    simp only [Array.getElem_toList] at h1
    exact h1
  have hInHelp : ResidentFixedWidth.helperNames.contains (ResidentFixedWidth.externalName d) = true := by
    rw [fw_helperNames_eq_plain, fw_externalName_eq_plain hd]
    exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (by
      rw [fwPlainHelperNames, Array.toList_map]; exact List.mem_map.mpr ⟨d, hd, rfl⟩))
  simp only [Bool.and_eq_true, hK.1.1.1.1.1.1, hK.1.1.1.1.1.2, hK.1.1.1.1.2, hK.1.1.1.2, hK.1.1.2,
    hInHelp, and_true, true_and]
  refine ⟨?_, by rw [fw_externalName_eq_plain hd]; exact hK.2⟩
  have hSig := hK.1.2
  cases hES : ResidentFixedWidth.expectedSignature? d with
  | none => rw [hES] at hSig; cases hSig
  | some sig =>
      rw [hES] at hSig; simp only [Bool.and_eq_true] at hSig
      rw [hFind]
      simp only [Bool.and_eq_true, hSig.1.1, hSig.1.2, hSig.2, and_self]

private theorem fw_helpers_facts :
    (ResidentFixedWidth.functions.map (·.name)).toList.Nodup ∧
    (ResidentFixedWidth.helperNames.toList.all fun nm =>
      decide (coreFamilyOfName nm = 0) &&
      (nm != rlRewriteProbeName) &&
      (nm.toString != "memory") &&
      !ResidentFallback.helperNames.contains nm &&
      (nm != ResidentPanicReport.appendName) &&
      (nm != ResidentPanicReport.appendBoundsName) &&
      (nm != ResidentPanicReport.resetName) &&
      !(ResidentArray.boundsFunctions none).any (·.name == nm) &&
      !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any (·.name == nm) &&
      nm.toString.startsWith "fir_" &&
      isFirSimpleName nm) = true ∧
    (ResidentFixedWidth.functions.toList.all fun f =>
      ResidentFixedWidth.helperNames.contains f.name &&
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
  have hPlainProps : (fwPlainHelperNames.toList.all fun nm =>
      decide (coreFamilyOfName nm = 0) &&
      (nm != rlRewriteProbeName) &&
      (nm != `fir_ext_panicCore) &&
      (nm != ResidentPanicReport.appendName) &&
      (nm != ResidentPanicReport.appendBoundsName) &&
      (nm != ResidentPanicReport.resetName) &&
      (nm != `fir_ext_Array_get!InternalBorrowed) &&
      (nm != `fir_ext_Array_get!Internal) &&
      (nm != `fir_ext_Array_set!) &&
      (match nm with
        | .str .anonymous s => (s != "") && isIdFirst s.front && s.toList.all isIdRest && (s.toList.take 4 == ['f', 'i', 'r', '_'])
        | _ => false)) = true := by
    decide +kernel
  have hFnBody : (ResidentFixedWidth.functions.toList.all fun f =>
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
    decide +kernel
  refine ⟨by rw [fw_fn_names_eq_plain]; exact of_decide_eq_true (by decide +kernel), ?_, ?_⟩
  · rw [fw_helperNames_eq_plain, List.all_eq_true]; intro nm hnm
    have hP := List.all_eq_true.mp hPlainProps nm hnm
    simp only [Bool.and_eq_true] at hP
    obtain ⟨hSW, hNeMem, hFirS⟩ := simpleName_toString_facts hP.2
    have hNotFb : (!ResidentFallback.helperNames.contains nm) = true := by
      rw [fallback_helperNames_eq]
      have hNe := bne_iff_ne.mp hP.1.1.1.1.1.1.1.2
      simp [hNe]
    have hB1 := not_any_boundsFunctions_of_ne none nm
      (bne_iff_ne.mp hP.1.1.1.2) (bne_iff_ne.mp hP.1.1.2) (bne_iff_ne.mp hP.1.2)
    have hB2 := not_any_boundsFunctions_of_ne (some ResidentPanicReport.appendBoundsName) nm
      (bne_iff_ne.mp hP.1.1.1.2) (bne_iff_ne.mp hP.1.1.2) (bne_iff_ne.mp hP.1.2)
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP.1.1.1.1.1.1.1.1.1, bne_iff_ne.mp hP.1.1.1.1.1.1.1.1.2⟩, hNeMem⟩,
      hNotFb⟩, bne_iff_ne.mp hP.1.1.1.1.1.1.2⟩, bne_iff_ne.mp hP.1.1.1.1.1.2⟩,
      bne_iff_ne.mp hP.1.1.1.1.2⟩, hB1⟩, hB2⟩, hSW⟩, hFirS⟩
  · rw [List.all_eq_true]; intro f hf
    have hB := List.all_eq_true.mp hFnBody f hf
    have hInHelp : ResidentFixedWidth.helperNames.contains f.name = true := by
      rw [fw_helperNames_eq_plain]
      exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (by
        rw [← fw_fn_names_eq_plain, Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, rfl⟩))
    simp only [Bool.and_eq_true] at hB ⊢
    exact ⟨⟨⟨⟨⟨hInHelp, hB.1.1.1.1⟩, hB.1.1.1.2⟩, hB.1.1.2⟩, hB.1.2⟩, hB.2⟩

private theorem fw_functions_check_ok :
    (ResidentFixedWidth.functions.toList.all fun f => checkFnOk coreExtRefMod f) = true := by
  decide +kernel

private theorem fw_numeric_deps_in_core :
    ResidentBigNumeric.helperNames.contains ResidentBigNumeric.validateNaturalName = true ∧
    ResidentBigNumeric.helperNames.contains ResidentBigNumeric.naturalLowName = true ∧
    ResidentBigNumeric.helperNames.contains ResidentBigNumeric.naturalHighName = true ∧
    ResidentNumeric.helperNames.contains ResidentNumeric.makeNaturalName = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `OutOfLineExternalFamily` plugin for `ResidentFixedWidth` (all 63 fixed-width
integer externs installed at `.fixedWidthAvailable`). -/
def fixedWidthFamily : OutOfLineExternalFamily where
  step := .fixedWidthAvailable
  ownsDecl := ResidentFixedWidth.externalDeclarations.contains
  expectedSig := ResidentFixedWidth.expectedSignature?
  helperNameOf := ResidentFixedWidth.externalName
  ownsHelper := ResidentFixedWidth.helperNames.contains
  declSafe := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp fw_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hF
    exact ⟨hF.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2⟩
  sigAgrees := by
    intro d sig hO hImp
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp fw_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    unfold ResidentLinker.implements at hImp
    exact (optSig_eq_of_beq _ _ hF.1.1.1.2).symm.trans (optSig_eq_of_beq _ _ hImp)
  paramsNonEmpty := by
    intro d sig hO hSig
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp fw_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    have hP := hF.1.1.2; rw [hSig] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hP
    intro hEmp; rw [hEmp] at hP; simp at hP
  helperOfOwned := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp fw_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne] at hF
    exact ⟨hF.1.2, hF.2⟩
  helperDisjoint := by
    intro nm hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp fw_helpers_facts.2.1 nm hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at hF
    refine ⟨hF.1.1.1.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.1.1.1.2, hF.1.1.1.1.1.1.1.1.2, ?_,
      hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2, hF.1.1.1.1.2, ?_, ?_, ?_, hF.2⟩
    · intro hIn; have hT := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)
      rw [hT] at hF; cases hF.1.1.1.1.1.1.1.2
    · intro b hb hEq; subst hEq
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
      have hT : (ResidentArray.boundsFunctions none).any (·.name == b.name) = true :=
        Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_self_eq_true _⟩
      rw [hT] at hF; cases hF.1.1.1.2
    · intro b hb hEq; subst hEq
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
      have hT : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any (·.name == b.name) = true :=
        Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_self_eq_true _⟩
      rw [hT] at hF; cases hF.1.1.2
    · intro n hEq
      have hSW := hF.1.2
      rw [hEq, (Symbol.binaryName_separate n).2] at hSW; cases hSW
  step_ok := by
    intro pm skeletons opsAll extDecls rtLookup extLookup preHelpers remExtImps _
      hFns hSkelEmpty hPreNR hPreCF hImps hCol hMem hExtValid hRemSpec hExtDecls
      hNoHelpFn hNoHelpExp hNoHelpImp hNoU32 _ hNoUnbox8 _ _
      hHasAlloc hHasRec hHasOom hHasInc hHasDec hHasRnum hHasRbn hUnbox hSkelNoUnbox hRtFir hExtFir hExtNoU32
    let decls := ResidentFixedWidth.externalDeclarations.filter fun d =>
      pm.imports.any (·.declaration? == some d)
    have hDeclsSub : ∀ d ∈ decls.toList, ResidentFixedWidth.externalDeclarations.contains d = true := by
      intro d hd; simp only [decls, Array.toList_filter, List.mem_filter] at hd
      exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd.1)
    have hOwnedInDecls : ∀ d ∈ extDecls.toList, ResidentFixedWidth.externalDeclarations.contains d = true →
        d ∈ decls.toList ∧ extLookup d = none := by
      intro d hd hO
      obtain ⟨hLookN, imp, himp, hD⟩ := hExtDecls d hd hO
      refine ⟨?_, hLookN⟩
      simp only [decls, Array.toList_filter, List.mem_filter]
      refine ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO), ?_⟩
      have hInPm : imp ∈ pm.imports.toList := by
        rw [hImps, Array.toList_append, List.mem_append]; exact Or.inr himp
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInPm)
      exact Array.any_eq_true.mpr ⟨j, hj, by rw [hAt, hD]; exact beq_self_eq_true _⟩
    have hDeclsNoFir : ∀ d ∈ decls.toList, isFirSimpleName d = false := by
      intro d hd
      have hF := List.all_eq_true.mp fw_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (hDeclsSub d hd)))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF
      exact hF.1.1.1.1.2
    by_cases hEmpty : decls.isEmpty = true
    · have hNoOwnedImp : ∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d →
          ResidentFixedWidth.externalDeclarations.contains d = false := by
        intro imp himp d hD
        cases hO : ResidentFixedWidth.externalDeclarations.contains d with
        | false => rfl
        | true =>
            obtain ⟨hInExt, _, _⟩ := hRemSpec imp himp d hD
            have hInD := (hOwnedInDecls d hInExt hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hProbeSame : plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFixedWidth.externalDeclarations.contains d
              then some (ResidentFixedWidth.externalName d) else extLookup d) =
          plan2ExtProbe opsAll extDecls rtLookup extLookup := by
        apply plan2ExtProbe_congr
        intro d hdIn
        cases hO : ResidentFixedWidth.externalDeclarations.contains d with
        | false => simp
        | true =>
            have hInD := (hOwnedInDecls d hdIn hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hFiltSame : remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentFixedWidth.externalDeclarations.contains d | none => true) = remExtImps :=
        Array.filter_eq_self.mpr fun imp himp => by
          cases hD : imp.declaration? with
          | none => rfl
          | some d => dsimp only; rw [hNoOwnedImp imp (Array.mem_toList_iff.mpr himp) d hD]; rfl
      have hStepOk : rlApplyStep false .fixedWidthAvailable pm = .ok pm := by
        unfold rlApplyStep rlTransform ResidentFixedWidth.internalizeAvailable
        simp only [show ResidentFixedWidth.externalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
          hEmpty, ↓reduceIte, pure, Except.pure, Except.mapError]
      exact ⟨pm, #[], hStepOk, by rw [hFns, ← hProbeSame, Array.append_empty], rfl,
        by rw [hImps]; congr 1; exact hFiltSame.symm, hMem, rfl, rfl, rfl, rfl, rfl, id, (fun _ h => h),
        (fun _ h => Or.inl h), (by simp), (fun _ h => by simp at h), (fun _ h => by simp at h),
        (fun imp himp d hD hO => by rw [hNoOwnedImp imp himp d hD] at hO; cases hO),
        (by intro h; cases h), (fun _ _ _ _ _ _ h => by simp at h)⟩
    · let selNames := decls.map ResidentFixedWidth.externalName
      let addedFns := ResidentFixedWidth.functions.filter fun f => selNames.contains f.name
      have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
      have hRewSkel : skeletons.map (fun f => { f with body := f.body.map (rfwRewriteInstr decls) }) = skeletons := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB := hSkelEmpty skeletons[i] (Array.getElem_mem_toList _)
        generalize skeletons[i] = fi at hB ⊢; cases fi; simp only at hB; subst hB; rfl
      have hRewPre : preHelpers.map (fun f => { f with body := f.body.map (rfwRewriteInstr decls) }) = preHelpers := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB : preHelpers[i].body.map (rfwRewriteInstr decls) = preHelpers[i].body := by
          unfold rfwRewriteInstr
          apply mapCalls_id_of_callsAllFir _ _ (fun n hFir => by
            have hNotC : decls.contains n = false := by
              cases hC : decls.contains n with
              | false => rfl
              | true =>
                  have hF := hDeclsNoFir n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                  rw [hF] at hFir; cases hFir
            simp only [hNotC, Bool.false_eq_true, ↓reduceIte])
          · exact hPreCF preHelpers[i] (Array.getElem_mem_toList _)
          · exact hPreNR preHelpers[i] (Array.getElem_mem_toList _)
        generalize preHelpers[i] = fi at hB ⊢; cases fi; simp only at hB; rw [hB]
      have hProbeRew :
          { plan2ExtProbe opsAll extDecls rtLookup extLookup with
            body := (plan2ExtProbe opsAll extDecls rtLookup extLookup).body.map (rfwRewriteInstr decls) } =
          plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFixedWidth.externalDeclarations.contains d
              then some (ResidentFixedWidth.externalName d) else extLookup d) := by
        unfold rfwRewriteInstr
        exact probe_rewrite_ext opsAll extDecls rtLookup extLookup decls
          ResidentFixedWidth.externalName ResidentFixedWidth.externalDeclarations.contains
          hDeclsSub hOwnedInDecls hDeclsNoFir hRtFir hExtFir (by decide +kernel)
      have hRewFns : pm.functions.map (fun f => { f with body := f.body.map (rfwRewriteInstr decls) }) =
          skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFixedWidth.externalDeclarations.contains d
              then some (ResidentFixedWidth.externalName d) else extLookup d)] ++ preHelpers := by
        rw [hFns]; simp only [Array.map_append, hRewSkel, hRewPre, Array.map_singleton, hProbeRew]
      have hAddedSpec : ∀ f ∈ addedFns.toList,
          ResidentFixedWidth.helperNames.contains f.name = true ∧
          (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
          f.body.all noGlobalAccessBool = true ∧
          callsAllFirInstr.callsAllFirList f.body = true ∧
          (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup ∧
          ((collectLabels f.body).map (·.name)).Nodup ∧
          checkFnOk coreExtRefMod f = true := by
        intro f hf
        simp only [addedFns, Array.toList_filter, List.mem_filter] at hf
        have hF := List.all_eq_true.mp fw_helpers_facts.2.2 f hf.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hF
        exact ⟨hF.1.1.1.1.1,
          fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hF.1.1.1.1.2 x hx),
          hF.1.1.1.2, hF.1.1.2, hF.1.2, hF.2,
          List.all_eq_true.mp fw_functions_check_ok f hf.1⟩
      have hColOut : collectRuntimeOps (skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentFixedWidth.externalDeclarations.contains d
              then some (ResidentFixedWidth.externalName d) else extLookup d)] ++ preHelpers ++ addedFns) =
          pm.runtimeOperations := by
        rw [Array.append_assoc (xs := skeletons ++ #[_])]
        dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons (preHelpers ++ addedFns) _ hSkelEmpty (fun f hf => by
          rw [Array.toList_append, List.mem_append] at hf
          exact hf.elim (hPreNR f) (fun h => (hAddedSpec f h).2.1))]
        change collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup _] = _
        rw [collectRuntimeOps_plan2ExtProbe_ext_irrel opsAll extDecls rtLookup _ extLookup]
        rw [← hCol, hFns]; dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons preHelpers _ hSkelEmpty hPreNR]
      have hImpOut : pm.imports.filter (fun imp => match imp.declaration? with | some d => !decls.contains d | none => true) =
          pm.runtimeOperations.mapIdx runtimeImport ++
            remExtImps.filter (fun imp => match imp.declaration? with
              | some d => !ResidentFixedWidth.externalDeclarations.contains d | none => true) :=
        imp_filter_drop_owned pm remExtImps hImps ResidentFixedWidth.externalDeclarations.contains decls hDeclsSub
          (fun imp himp d hD hO => (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1)
      let pm' : Fir.Wasm.Module := {
        pm with
        functions := skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
          (fun d => if ResidentFixedWidth.externalDeclarations.contains d
            then some (ResidentFixedWidth.externalName d) else extLookup d)] ++ preHelpers ++ addedFns
        imports := pm.runtimeOperations.mapIdx runtimeImport ++
          remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentFixedWidth.externalDeclarations.contains d | none => true)
        exports := selNames.foldl Fir.Wasm.addUnique pm.exports
        runtimeOperations := pm.runtimeOperations }
      have hSelOk : rfwInternalizeSelected pm decls false = .ok pm' := by
        unfold rfwInternalizeSelected
        simp only [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, Bind.bind, Except.bind, pure, Except.pure]
        -- 1. Numeric helpers loop & 2. Release check
        rw [forIn_array_unit_ok _ _ (fun nm hnm => by
          have hHas : pm.functions.any (·.name == nm) = true := by
            simp only [Array.toList_append, List.mem_append] at hnm
            rcases hnm with (h1 | h2) | h3
            · split at h1
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl
                · exact hHasRbn _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp fw_numeric_deps_in_core.1))
                · exact hHasRbn _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp fw_numeric_deps_in_core.2.1))
              · simp at h1
            · split at h2
              · simp only [List.mem_singleton] at h2; subst h2
                exact hHasRbn _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp fw_numeric_deps_in_core.2.2.1))
              · simp at h2
            · split at h3
              · simp only [List.mem_singleton] at h3; subst h3
                exact hHasRnum _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp fw_numeric_deps_in_core.2.2.2))
              · simp at h3
          simp only [hHas, ↓reduceIte]; rfl)]
        simp only [ite_self, hHasDec, ↓reduceIte]
        -- 3. Reserved helper names check
        rw [forIn_array_unit_ok selNames _ (fun nm hnm => by
          rw [Array.toList_map] at hnm; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hnm
          have hO := hDeclsSub d hd
          have hF := List.all_eq_true.mp fw_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
          simp only [Bool.and_eq_true] at hF
          have hHelpO := hF.1.2
          have hNoI : pm.imports.any (·.declaration? == some (ResidentFixedWidth.externalName d)) = false := by
            rw [Array.any_eq_false]; intro i hi hEq
            have hD := beq_iff_eq.mp hEq
            have hMemI := Array.getElem_mem_toList hi
            generalize pm.imports[i] = imp at hD hMemI
            rw [hImps, Array.toList_append, List.mem_append] at hMemI
            rcases hMemI with hRt | hExt
            · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
              rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt
              rw [← hAt] at hD; simp [runtimeImport, Import.declaration?] at hD
            · have hF0 := hNoHelpImp _ hExt _ hD; rw [hHelpO] at hF0; cases hF0
          have hNoF : pm.functions.any (·.name == ResidentFixedWidth.externalName d) = false := by
            rw [Array.any_eq_false]; intro i hi hEq
            have hF0 := hNoHelpFn _ (Array.getElem_mem_toList hi)
            rw [beq_iff_eq.mp hEq, hHelpO] at hF0; cases hF0
          have hNoE : pm.exports.contains (ResidentFixedWidth.externalName d) = false := by
            cases hC : pm.exports.contains (ResidentFixedWidth.externalName d) with
            | false => rfl
            | true =>
                have hF0 := hNoHelpExp _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                rw [hHelpO] at hF0; cases hF0
          simp only [hNoI, hNoF, hNoE, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl)]
        dsimp only [Bind.bind, Except.bind]
        -- 4. Per-declaration signature compatibility check
        rw [forIn_array_unit_ok decls _ (fun d hd => by
          have hDMem := hd
          simp only [decls, Array.toList_filter, List.mem_filter] at hDMem
          obtain ⟨i, hi, hAtI⟩ := Array.any_eq_true.mp hDMem.2
          have hDi := beq_iff_eq.mp hAtI
          have hInRem : pm.imports[i] ∈ remExtImps.toList := by
            have hMemI := Array.getElem_mem_toList hi
            generalize pm.imports[i] = imp at hDi hMemI
            rw [hImps, Array.toList_append, List.mem_append] at hMemI
            rcases hMemI with hRt | hExt
            · obtain ⟨k, hk, hAtK⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
              rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAtK
              rw [← hAtK] at hDi; simp [runtimeImport, Import.declaration?] at hDi
            · exact hExt
          have hFilt1 := imp_filter_single_of_valid pm remExtImps hImps hExtValid d pm.imports[i] hInRem hDi
          have hO := hDeclsSub d hd
          have hSig := (hRemSpec pm.imports[i] hInRem d hDi).2.2 hO
          have hF := List.all_eq_true.mp fw_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
          simp only [Bool.and_eq_true] at hF
          have hP := hF.1.1.2; rw [hSig] at hP
          simp only [Bool.and_eq_true] at hP
          cases hFind : ResidentFixedWidth.functions.find? (·.name == ResidentFixedWidth.externalName d) with
          | none => rw [hFind] at hP; cases hP.2
          | some h =>
              rw [hFind] at hP; simp only [Bool.and_eq_true] at hP
              rw [hFilt1]
              simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
                beq_self_eq_true, ↓reduceIte, hSig, hP.2.1, getElem!_pos #[pm.imports[i]] 0 (by simp),
                List.getElem_toArray, List.getElem_cons_zero]; rfl)]
        dsimp only [Bind.bind, Except.bind, pure, Except.pure]
        rw [hRewFns, hColOut]
        exact congrArg Except.ok (module_eq_of_imports_mem pm hImpOut hMem.symm)
      have hStepOk : rlApplyStep false .fixedWidthAvailable pm = .ok pm' := by
        unfold rlApplyStep rlTransform ResidentFixedWidth.internalizeAvailable
        simp only [show ResidentFixedWidth.externalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
          Bool.eq_false_iff.mpr hEmpty, Bool.false_eq_true, ↓reduceIte, hSelOk, Except.mapError]
      refine ⟨pm', addedFns, hStepOk, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl,
        fun hNd => foldl_addUnique_nodup selNames pm.exports hNd,
        foldl_addUnique_sub selNames pm.exports, ?_, ?_, ?_, ?_, ?_, (by intro h; cases h), ?_⟩
      · intro e he
        rcases foldl_addUnique_mem selNames pm.exports e he with hOld | hSel
        · exact Or.inl hOld
        · right
          rw [Array.toList_map] at hSel; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hSel
          have hO := hDeclsSub d hd
          have hF := List.all_eq_true.mp fw_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
          simp only [Bool.and_eq_true] at hF
          have hP := hF.1.1.2
          cases hES : ResidentFixedWidth.expectedSignature? d with
          | none => rw [hES] at hP; cases hP
          | some sig =>
              rw [hES] at hP; simp only [Bool.and_eq_true] at hP
              cases hFind : ResidentFixedWidth.functions.find? (·.name == ResidentFixedWidth.externalName d) with
              | none => rw [hFind] at hP; cases hP.2
              | some h =>
                  rw [← Array.find?_toList] at hFind
                  have hHMem := List.mem_of_find?_eq_some hFind
                  have hHPr := list_find?_eq_some_prop hFind
                  have hHNm : h.name = ResidentFixedWidth.externalName d := beq_iff_eq.mp hHPr
                  rw [Array.toList_map]; refine List.mem_map.mpr ⟨h, ?_, hHNm⟩
                  simp only [addedFns, Array.toList_filter, List.mem_filter]
                  exact ⟨hHMem, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp
                    (by rw [hHNm, Array.toList_map]; exact List.mem_map.mpr ⟨d, hd, rfl⟩))⟩
      · have hNdAll : (ResidentFixedWidth.functions.toList.map (·.name)).Nodup := by
          simpa [Array.toList_map] using fw_helpers_facts.1
        rw [Array.toList_map, Array.toList_filter]
        have hSub : (ResidentFixedWidth.functions.toList.filter (fun f => selNames.contains f.name)).map (·.name) =
            (ResidentFixedWidth.functions.toList.map (·.name)).filter (fun nm => selNames.contains nm) := by
          rw [List.filter_map]; rfl
        rw [hSub]; exact hNdAll.filter _
      · intro f hf g hg hEq
        have hO := (hAddedSpec f hf).1
        have hF0 := hNoHelpFn g hg; rw [← hEq, hO] at hF0; cases hF0
      · intro f hf
        have hS := hAddedSpec f hf
        exact ⟨Or.inl hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1⟩
      · intro imp himp d hD hO
        have hdIn := (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1
        have hSig := (hRemSpec imp himp d hD).2.2 hO
        have hF := List.all_eq_true.mp fw_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
        simp only [Bool.and_eq_true] at hF
        have hP := hF.1.1.2; rw [hSig] at hP; simp only [Bool.and_eq_true] at hP
        cases hFind : ResidentFixedWidth.functions.find? (·.name == ResidentFixedWidth.externalName d) with
        | none => rw [hFind] at hP; cases hP.2
        | some h =>
            rw [hFind] at hP; simp only [Bool.and_eq_true] at hP
            rw [← Array.find?_toList] at hFind
            have hHMem := List.mem_of_find?_eq_some hFind
            have hHPr := list_find?_eq_some_prop hFind
            have hHNm : h.name = ResidentFixedWidth.externalName d := beq_iff_eq.mp hHPr
            refine ⟨h, ?_, hHNm, sig_eq_of_beq _ _ hP.2.2⟩
            simp only [addedFns, Array.toList_filter, List.mem_filter]
            exact ⟨hHMem, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp
              (by rw [hHNm, Array.toList_map]; exact List.mem_map.mpr ⟨d, hdIn, rfl⟩))⟩
      · intro mFinal hCore _ _ _ f hf
        have hS := hAddedSpec f hf
        exact validateFunction_of_checkFnOk coreExtRefMod mFinal f hS.2.2.2.2.1 hS.2.2.2.2.2.1
          (fun _ => by simp [hCore.mem])
          (fun idx k hG => by simp [coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
          (refMod_calls_of_fns coreExtRefMod mFinal rfl (coreExtRefMod_calls mFinal hCore))
          hS.2.2.2.2.2.2

/-! ## Section 3: `ResidentByteArray` Family Plugin (12 External Declarations + On-Demand `unboxUInt8`) -/

/-- Install a missing scalar unbox helper without disturbing the runtime
or external lookup probes. Used by ByteArray.mk and String.ofList. -/
theorem installUnbox
    (kind : AbiKind) (nm : Name) (helper : Function)
    (hName : rsbRuntimeName? (.unbox kind) = some nm)
    (hFn : rsbRuntimeFn (.unbox kind) = .ok helper)
    (hNR : helper.body.all noRuntimeOpBool = true)
    (pm : Fir.Wasm.Module)
    (skeletons : Array Function) (opsAll : Array RuntimeOp) (extDecls : Array Name)
    (rtLookup : RuntimeOp → Option Name) (extLookup : Name → Option Name)
    (preHelpers : Array Function) (remExtImps : Array Fir.Wasm.Import)
    (hFns : pm.functions = skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup extLookup] ++ preHelpers)
    (hSkelEmpty : ∀ f ∈ skeletons.toList, f.body = [])
    (hPreNR : ∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hPreCF : ∀ f ∈ preHelpers.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (hImps : pm.imports = pm.runtimeOperations.mapIdx runtimeImport ++ remExtImps)
    (hCol : collectRuntimeOps pm.functions = pm.runtimeOperations)
    (hMem : pm.memory = some ResidentRuntime.residentMemory)
    (hExtValid : ValidExtImps remExtImps)
    (hNoU32 : ∀ imp ∈ remExtImps.toList, imp.declaration? ≠ some `UInt32.decEq ∧
      imp.declaration? ≠ some nm)
    (hNoUnbox : ∀ op ∈ pm.runtimeOperations.toList, op ≠ .unbox kind)
    (hNoFn : pm.functions.any (·.name == nm) = false)
    (hRtFir : ∀ op nm, rtLookup op = some nm → isFirSimpleName nm = true)
    (hExtFir : ∀ d nm, extLookup d = some nm → isFirSimpleName nm = true)
    (hExtNoU32 : ∀ d ∈ extDecls.toList, extLookup d = none → d ≠ `UInt32.decEq) :
    ResidentScalarBox.internalizeOperations pm #[.unbox kind] false =
      .ok { pm with
        functions := pm.functions.push helper
        exports := Fir.Wasm.addUnique pm.exports nm } := by
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  have hNoImpU32 : pm.imports.any (·.declaration? == some `UInt32.decEq) = false := by
    rw [Array.any_eq_false]; intro i hi hEq
    have hD := beq_iff_eq.mp hEq
    have hM := Array.getElem_mem_toList hi
    generalize pm.imports[i] = imp at hD hM
    rw [hImps, Array.toList_append, List.mem_append] at hM
    rcases hM with hRt | hExt
    · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
      rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt; rw [← hAt] at hD; simp [runtimeImport, Import.declaration?] at hD
    · exact (hNoU32 _ hExt).1 hD
  have hNoImp : pm.imports.any (·.declaration? == some nm) = false := by
    rw [Array.any_eq_false]; intro i hi hEq
    have hD := beq_iff_eq.mp hEq
    have hM := Array.getElem_mem_toList hi
    generalize pm.imports[i] = imp at hD hM
    rw [hImps, Array.toList_append, List.mem_append] at hM
    rcases hM with hRt | hExt
    · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
      rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt; rw [← hAt] at hD; simp [runtimeImport, Import.declaration?] at hD
    · exact (hNoU32 _ hExt).2 hD
  let binding : rsbBinding := rsbBindingMk (.unbox kind) nm helper
  have hRewId : pm.functions.map (fun f => { f with body := f.body.map (rsbRewriteInstr #[binding]) }) = pm.functions := by
    rw [hFns]; simp only [Array.map_append, Array.map_singleton]
    congr 1
    · congr 1
      · apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB := hSkelEmpty skeletons[i] (Array.getElem_mem_toList _)
        generalize skeletons[i] = fi at hB ⊢; cases fi; simp only at hB; subst hB; rfl
      · congr 1; simp only [plan2ExtProbe, List.map_map]; congr 1; congr 1
        apply List.map_congr_left; intro ⟨tgt, idx⟩ hMemP
        have hIn := mem_fst_of_mem_zipIdx hMemP
        simp only [Function.comp_def, rsbRewriteInstr, Instruction.mapCalls]
        cases tgt with
        | runtime op =>
            simp only [plan2Block, List.map_cons, List.map_nil]
            cases hR : rtLookup op with
            | some nm =>
                have hNe : nm ≠ `UInt32.decEq := fun hEq => by
                  have hT := hRtFir op nm hR; rw [hEq] at hT; cases hT
                simp [Instruction.mapCalls, ResidentScalarBox.externalDeclarations, hNe]
            | none =>
                have hOpIn : op ∈ pm.runtimeOperations.toList := by
                  rw [← hCol, hFns]; dsimp only [plan2ExtProbe]
                  rw [collectRuntimeOps_of_anyProbe skeletons preHelpers _ hSkelEmpty hPreNR]
                  rw [(collectRuntimeOps_nodup_and_mem #[_]).2]
                  refine ⟨plan2ExtProbe opsAll extDecls rtLookup extLookup, by simp [plan2ExtProbe],
                    .block (rlRewriteProbeLabel idx) [.call (.runtime op)], ?_,
                    by simp [HasRuntimeOpInstr]⟩
                  simp only [plan2ExtProbe]
                  exact List.mem_map.mpr ⟨(.runtime op, idx), hMemP, by simp [plan2Block, hR]⟩
                have hNe : op ≠ .unbox kind := hNoUnbox op hOpIn
                simp [Instruction.mapCalls, binding, beq_false_of_ne (Ne.symm hNe)]
        | declaration d =>
            simp only [plan2Block]
            cases hL : extLookup d with
            | some nm =>
                have hNe : nm ≠ `UInt32.decEq := fun hEq => by
                  have hT := hExtFir d nm hL; rw [hEq] at hT; cases hT
                congr 1
                exact resolvedBody_map _ _ _ _ (by
                  intro x hx
                  have hn : x ≠ `UInt32.decEq := fun h => by subst x; cases hx
                  simp [ResidentScalarBox.externalDeclarations, hn])
                  (by simp [ResidentScalarBox.externalDeclarations, hNe])
            | none =>
                have hdIn : d ∈ extDecls.toList := by
                  rw [List.mem_append] at hIn
                  rcases hIn with hL' | hR'
                  · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hL'; cases hEq
                  · obtain ⟨d', hd', hEq⟩ := List.mem_map.mp hR'; cases hEq; exact hd'
                have hNe := hExtNoU32 d hdIn hL
                simp [Instruction.mapCalls, ResidentScalarBox.externalDeclarations, hNe]
    · apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : preHelpers[i].body.map (rsbRewriteInstr #[binding]) = preHelpers[i].body := by
        unfold rsbRewriteInstr
        apply mapCalls_id_of_callsAllFir _ _ (fun n hFir => by
          have hNe : n ≠ `UInt32.decEq := fun hEq => by rw [hEq] at hFir; cases hFir
          simp [ResidentScalarBox.externalDeclarations, hNe])
        · exact hPreCF preHelpers[i] (Array.getElem_mem_toList _)
        · exact hPreNR preHelpers[i] (Array.getElem_mem_toList _)
      generalize preHelpers[i] = fi at hB ⊢; cases fi; simp only at hB; rw [hB]
  have hFindNone : pm.functions.find? (·.name == nm) = none := by
    rw [← Array.find?_toList, List.find?_eq_none]
    intro f hf hEq
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have hT : pm.functions.any (·.name == nm) = true :=
      Array.any_eq_true.mpr ⟨i, hi, hAt ▸ hEq⟩
    rw [hT] at hNoFn; cases hNoFn
  have hColPush : collectRuntimeOps (pm.functions.push helper) = pm.runtimeOperations := by
    rw [Array.push_eq_append, hFns, Array.append_assoc (xs := skeletons ++ #[_])]
    dsimp only [plan2ExtProbe]
    rw [collectRuntimeOps_of_anyProbe skeletons (preHelpers ++ #[helper]) _ hSkelEmpty (fun f hf => by
      rw [Array.toList_append, List.mem_append, List.mem_singleton] at hf
      rcases hf with hP | rfl
      · exact hPreNR f hP
      · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hNR x hx))]
    rw [← hCol, hFns]; dsimp only [plan2ExtProbe]
    rw [collectRuntimeOps_of_anyProbe skeletons preHelpers _ hSkelEmpty hPreNR]
  have hExtKeep : pm.imports.filter (fun imp => imp.operation?.isNone && !(false && (imp.declaration? == some `UInt32.decEq))) = remExtImps := by
    apply Array.ext'
    have hF : (pm.imports.filter (fun imp => imp.operation?.isNone && !(false && (imp.declaration? == some `UInt32.decEq)))).toList =
        pm.imports.toList.filter (fun imp => imp.operation?.isNone) := by
      rw [Array.toList_filter]; congr 1; funext imp; simp
    rw [hF, hImps, Array.toList_append, List.filter_append]
    have h1 : (pm.runtimeOperations.mapIdx runtimeImport).toList.filter (fun imp => imp.operation?.isNone) = [] := by
      rw [List.filter_eq_nil_iff]; intro imp himp
      obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
      rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt
      simp [← hAt, runtimeImport, Import.operation?, Option.isNone]
    have h2 : remExtImps.toList.filter (fun imp => imp.operation?.isNone) = remExtImps.toList := by
      rw [List.filter_eq_self]; intro imp himp; simp [Option.isNone, hExtValid.allOpNone imp himp]
    rw [h1, h2, List.nil_append]
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, hNoImpU32,
    Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    hName, hFn, hNoImp,
    Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  rw [show pm.functions.map (fun f => { f with body := f.body.map (rsbRewriteInstr #[binding]) }) = pm.functions from hRewId]
  have hInst1 : (#[binding]).foldlM rsbInstallBinding pm.functions = .ok (pm.functions.push helper) := by
    rw [← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, rsbInstallBinding, binding,
      hFindNone, Bind.bind, Except.bind, pure, Except.pure]
  rw [hInst1]
  simp only [hColPush, hExtKeep, ← hImps, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil]

private theorem ba_all_twoPart :
    ResidentByteArray.externalDeclarations.toList.all ExtNames.isTwoPartIdent = true := by
  decide +kernel

private theorem ba_externalName_eq_plain {d : Name}
    (hd : d ∈ ResidentByteArray.externalDeclarations.toList) :
    ResidentByteArray.externalName d = ExtNames.plainExtName d :=
  ExtNames.externalName_eq_plain (List.all_eq_true.mp ba_all_twoPart d hd)

private def baFnDeclOrder : Array Name := #[
  `ByteArray.get, `ByteArray.uget, `ByteArray.ugetUInt32LE, `ByteArray.ugetUInt64LE,
  `ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.push, `ByteArray.pushUInt64LE,
  `ByteArray.copySlice, `ByteArray.size, `ByteArray.mk, `ByteArray.emptyWithCapacity]

def baPlainHelperNames : Array Name :=
  ResidentByteArray.internalHelperNames ++ ResidentByteArray.externalDeclarations.map ExtNames.plainExtName

private def baPlainFnNames : Array Name :=
  ResidentByteArray.internalHelperNames ++ baFnDeclOrder.map ExtNames.plainExtName

theorem ba_helperNames_eq_plain :
    ResidentByteArray.helperNames = baPlainHelperNames := by
  apply Array.ext'
  simp only [ResidentByteArray.helperNames, ResidentByteArray.externalHelperNames,
    baPlainHelperNames, Array.toList_append, Array.toList_map]
  congr 1
  exact List.map_congr_left fun d hd => ba_externalName_eq_plain hd

private theorem ba_fn_names_eq_plain :
    ((rbaFunctionsFor rbaTrustedCalls).map (·.name)).toList = baPlainFnNames.toList := by
  have hRaw : (rbaFunctionsFor rbaTrustedCalls).toList.map (·.name) =
      ResidentByteArray.internalHelperNames.toList ++
        baFnDeclOrder.toList.map ResidentByteArray.externalName := rfl
  have hOrdSub : baFnDeclOrder.toList.all (fun d => ResidentByteArray.externalDeclarations.contains d) = true := by
    decide +kernel
  rw [Array.toList_map, hRaw, baPlainFnNames, Array.toList_append, Array.toList_map]
  congr 1
  exact List.map_congr_left fun d hd =>
    ba_externalName_eq_plain (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (List.all_eq_true.mp hOrdSub d hd)))

private theorem ba_decls_facts :
    ResidentByteArray.externalDeclarations.toList.Nodup ∧
    (ResidentByteArray.externalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentByteArray.expectedSignature? d) &&
      (match ResidentByteArray.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match (rbaFunctionsFor rbaTrustedCalls).find? (·.name == ResidentByteArray.externalName d) with
              | some h => h.signature == sig
              | none => false)
        | none => false) &&
      ResidentByteArray.helperNames.contains (ResidentByteArray.externalName d) &&
      (ResidentByteArray.externalName d != d)) = true := by
  have hNd : ResidentByteArray.externalDeclarations.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hFnNd : baPlainFnNames.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hDeclCheck : (ResidentByteArray.externalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentByteArray.expectedSignature? d) &&
      (match ResidentByteArray.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match baPlainFnNames.findIdx? (· == ExtNames.plainExtName d) with
              | some k => (rbaFunctionsFor rbaTrustedCalls)[k]!.signature == sig
              | none => false)
        | none => false) &&
      baPlainHelperNames.contains (ExtNames.plainExtName d) &&
      (ExtNames.plainExtName d != d)) = true := by
    decide +kernel
  refine ⟨hNd, ?_⟩
  rw [List.all_eq_true]; intro d hd
  have hD := List.all_eq_true.mp hDeclCheck d hd
  simp only [Bool.and_eq_true] at hD
  have hExtEq := ba_externalName_eq_plain hd
  rw [ba_helperNames_eq_plain, hExtEq]
  simp only [Bool.and_eq_true, hD.1.1.1.1.1.1.1, hD.1.1.1.1.1.1.2, hD.1.1.1.1.1.2, hD.1.1.1.1.2,
    hD.1.1.1.2, hD.1.2, hD.2, and_true, true_and]
  have hSig := hD.1.1.2
  cases hES : ResidentByteArray.expectedSignature? d with
  | none => rw [hES] at hSig; cases hSig
  | some sig =>
      rw [hES] at hSig; simp only [Bool.and_eq_true] at hSig
      cases hIdx : baPlainFnNames.findIdx? (· == ExtNames.plainExtName d) with
      | none => rw [hIdx] at hSig; cases hSig.2
      | some k =>
          rw [hIdx] at hSig
          have hkPlain : k < baPlainFnNames.size := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact this.1
          have hAtPlain : baPlainFnNames[k] = ExtNames.plainExtName d := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact beq_iff_eq.mp this.2.1
          have hkFn : k < (rbaFunctionsFor rbaTrustedCalls).size := by
            have hSz := congrArg List.length ba_fn_names_eq_plain
            simp only [Array.toList_map, List.length_map, Array.length_toList] at hSz; omega
          have hNmAt : (rbaFunctionsFor rbaTrustedCalls)[k].name = ExtNames.plainExtName d := by
            have hE := congrArg (fun l => l[k]?) ba_fn_names_eq_plain
            simp only [Array.toList_map, List.getElem?_map, Array.getElem?_toList,
              Array.getElem?_eq_getElem hkFn, Option.map_some,
              Array.getElem?_eq_getElem hkPlain, hAtPlain] at hE
            exact Option.some.inj hE
          have hFind : (rbaFunctionsFor rbaTrustedCalls).find? (·.name == ExtNames.plainExtName d) =
              some (rbaFunctionsFor rbaTrustedCalls)[k] := by
            rw [← Array.find?_toList, ← hNmAt]
            have hNdF : ((rbaFunctionsFor rbaTrustedCalls).toList.map (·.name)).Nodup := by
              rw [← Array.toList_map, ba_fn_names_eq_plain]; exact hFnNd
            have h1 := list_find?_of_map_nodup (·.name) (rbaFunctionsFor rbaTrustedCalls).toList hNdF k (by simpa using hkFn)
            simp only [Array.getElem_toList] at h1
            exact h1
          rw [hFind]
          have hSigEq := hSig.2
          dsimp only at hSigEq
          rw [getElem!_pos (rbaFunctionsFor rbaTrustedCalls) k hkFn] at hSigEq
          simp only [Bool.and_eq_true, hSig.1.1, hSig.1.2, hSigEq, and_self]

private theorem ba_helpers_facts :
    ((rbaFunctionsFor rbaTrustedCalls).map (·.name)).toList.Nodup ∧
    (ResidentByteArray.helperNames.toList.all fun nm =>
      decide (coreFamilyOfName nm = 0) &&
      (nm != rlRewriteProbeName) &&
      (nm.toString != "memory") &&
      !ResidentFallback.helperNames.contains nm &&
      (nm != ResidentPanicReport.appendName) &&
      (nm != ResidentPanicReport.appendBoundsName) &&
      (nm != ResidentPanicReport.resetName) &&
      !(ResidentArray.boundsFunctions none).any (·.name == nm) &&
      !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any (·.name == nm) &&
      nm.toString.startsWith "fir_" &&
      isFirSimpleName nm &&
      (nm != ResidentScalarBox.unboxUInt8Name)) = true ∧
    ((rbaFunctionsFor rbaTrustedCalls).toList.all fun f =>
      ResidentByteArray.helperNames.contains f.name &&
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
  have hPlainProps : (baPlainHelperNames.toList.all fun nm =>
      decide (coreFamilyOfName nm = 0) &&
      (nm != rlRewriteProbeName) &&
      (nm != `fir_ext_panicCore) &&
      (nm != ResidentPanicReport.appendName) &&
      (nm != ResidentPanicReport.appendBoundsName) &&
      (nm != ResidentPanicReport.resetName) &&
      (nm != `fir_ext_Array_get!InternalBorrowed) &&
      (nm != `fir_ext_Array_get!Internal) &&
      (nm != `fir_ext_Array_set!) &&
      (nm != ResidentScalarBox.unboxUInt8Name) &&
      (match nm with
        | .str .anonymous s => (s != "") && isIdFirst s.front && s.toList.all isIdRest && (s.toList.take 4 == ['f', 'i', 'r', '_'])
        | _ => false)) = true := by
    decide +kernel
  have hFnBody : ((rbaFunctionsFor rbaTrustedCalls).toList.all fun f =>
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
    decide +kernel
  have hFnInPlain : baPlainFnNames.toList.all (fun nm => baPlainHelperNames.contains nm) = true := by
    decide +kernel
  refine ⟨by rw [ba_fn_names_eq_plain]; exact of_decide_eq_true (by decide +kernel), ?_, ?_⟩
  · rw [ba_helperNames_eq_plain, List.all_eq_true]; intro nm hnm
    have hP := List.all_eq_true.mp hPlainProps nm hnm
    simp only [Bool.and_eq_true] at hP
    obtain ⟨hSW, hNeMem, hFirS⟩ := simpleName_toString_facts hP.2
    have hNotFb : (!ResidentFallback.helperNames.contains nm) = true := by
      rw [fallback_helperNames_eq]
      have hNe := bne_iff_ne.mp hP.1.1.1.1.1.1.1.1.2
      simp [hNe]
    have hB1 := not_any_boundsFunctions_of_ne none nm
      (bne_iff_ne.mp hP.1.1.1.1.2) (bne_iff_ne.mp hP.1.1.1.2) (bne_iff_ne.mp hP.1.1.2)
    have hB2 := not_any_boundsFunctions_of_ne (some ResidentPanicReport.appendBoundsName) nm
      (bne_iff_ne.mp hP.1.1.1.1.2) (bne_iff_ne.mp hP.1.1.1.2) (bne_iff_ne.mp hP.1.1.2)
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP.1.1.1.1.1.1.1.1.1.1, bne_iff_ne.mp hP.1.1.1.1.1.1.1.1.1.2⟩, hNeMem⟩,
      hNotFb⟩, bne_iff_ne.mp hP.1.1.1.1.1.1.1.2⟩, bne_iff_ne.mp hP.1.1.1.1.1.1.2⟩,
      bne_iff_ne.mp hP.1.1.1.1.1.2⟩, hB1⟩, hB2⟩, hSW⟩, hFirS⟩, bne_iff_ne.mp hP.1.2⟩
  · rw [List.all_eq_true]; intro f hf
    have hB := List.all_eq_true.mp hFnBody f hf
    have hInHelp : ResidentByteArray.helperNames.contains f.name = true := by
      rw [ba_helperNames_eq_plain]
      exact List.all_eq_true.mp hFnInPlain f.name (by
        rw [← ba_fn_names_eq_plain, Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
    simp only [Bool.and_eq_true] at hB ⊢
    exact ⟨⟨⟨⟨⟨hInHelp, hB.1.1.1.1⟩, hB.1.1.1.2⟩, hB.1.1.2⟩, hB.1.2⟩, hB.2⟩

private theorem ba_numeric_deps_in_core :
    ResidentNumeric.helperNames.contains ResidentNumeric.makeNaturalName = true ∧
    ResidentNumeric.helperNames.contains ResidentNumeric.validateNaturalName = true ∧
    ResidentNumeric.helperNames.contains ResidentNumeric.naturalLowName = true ∧
    ResidentNumeric.helperNames.contains ResidentNumeric.naturalHighName = true ∧
    ResidentByteArray.internalHelperNames.toList.all (fun nm => ResidentByteArray.helperNames.contains nm) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [ba_helperNames_eq_plain]; decide +kernel

private theorem unboxUInt8_facts :
    ResidentScalarBox.unboxUInt8Function.body.all noRuntimeOpBool = true ∧
    ResidentScalarBox.unboxUInt8Function.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList ResidentScalarBox.unboxUInt8Function.body = true ∧
    ((ResidentScalarBox.unboxUInt8Function.params ++ ResidentScalarBox.unboxUInt8Function.locals).map (·.fst.name)).toList.Nodup ∧
    ((collectLabels ResidentScalarBox.unboxUInt8Function.body).map (·.name)).Nodup ∧
    checkFnOk coreExtRefMod ResidentScalarBox.unboxUInt8Function = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    of_decide_eq_true (by decide +kernel), of_decide_eq_true (by decide +kernel), by decide +kernel⟩

/-- Internal ByteArray helper stubs + `unboxUInt8Function` stub used to validate each
trusted ByteArray helper function against its exact minimal dependency slice. -/
private def baExtraStubs : Array Function :=
  (#[ResidentByteArray.expectedAllocationFunction, ResidentByteArray.allocateFunction,
    ResidentByteArray.retypeObjectFunction, ResidentByteArray.decodeNatural32Function,
    ResidentByteArray.copyBytesFunction, (rbaFunctionsFor rbaTrustedCalls)[6]!,
    ResidentScalarBox.unboxUInt8Function]).map fun f =>
    { name := f.name, params := f.params, results := f.results, locals := #[], body := [] }

/-- Minimal reference module for validating a trusted ByteArray helper `f`:
`coreExtRefMod` plus ONLY the internal ByteArray helpers (or `unboxUInt8`) that `f`
actually calls (checked structurally via `baDeclCallsStruct`). -/
private def baDepsRefMod (f : Function) : Fir.Wasm.Module :=
  let calls := baDeclCallsStruct.baDeclCallsStructList f.body []
  { coreExtRefMod with
    functions := coreExtRefMod.functions ++ baExtraStubs.filter (fun g => calls.contains g.name) }

private theorem ba_trusted_fns_check_ok :
    ((rbaFunctionsFor rbaTrustedCalls).toList.all fun f =>
      f.name == ResidentByteArray.validateName || checkFnOk (baDepsRefMod f) f) = true := by
  have hCheck : ((List.range (rbaFunctionsFor rbaTrustedCalls).size).all fun k =>
      k == 0 || checkFnOk (baDepsRefMod (rbaFunctionsFor rbaTrustedCalls)[k]!) (rbaFunctionsFor rbaTrustedCalls)[k]!) = true := by
    decide +kernel
  rw [List.all_eq_true]; intro f hf
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
  have hK := List.all_eq_true.mp hCheck k (List.mem_range.mpr hk)
  rw [getElem!_pos (rbaFunctionsFor rbaTrustedCalls) k hk, Bool.or_eq_true] at hK
  rw [Bool.or_eq_true]
  rcases hK with h0 | hOk
  · left; have hk0 : k = 0 := beq_iff_eq.mp h0; subst hk0; rfl
  · exact Or.inr hOk

/-- Exact dependency-closure check for `rbaSelectedInternalNames declarations rbaTrustedCalls`:
for every trusted ByteArray function `f` (excluding `validateName`) and every extra stub `g`
in `baExtraStubs` that `f` calls, classifies which flag guarantees `g` is installed in `mFinal`. -/
private def baExtraDepTag (gName : Name) : Nat :=
  if gName == ResidentByteArray.expectedAllocationName then 1      -- needsAllocation
  else if gName == ResidentByteArray.allocateName then 1           -- needsAllocation
  else if gName == ResidentByteArray.retypeObjectName then 1       -- needsAllocation
  else if gName == ResidentByteArray.decodeNatural32Name then 2    -- needsNaturalDecode
  else if gName == ResidentByteArray.copyBytesName then 3          -- copySlice || needsMutation
  else if gName == ResidentByteArray.releaseConsumedName then 3    -- copySlice || needsMutation
  else if gName == ResidentScalarBox.unboxUInt8Name then 4         -- ByteArray.mk
  else 0

private def baFnTriggerMask (fName : Name) : Nat :=
  -- 1: needsAllocation, 2: needsNaturalDecode, 3: copySlice||needsMutation (implies 1), 4: ByteArray.mk (implies 1), 5: copySlice (implies 1,2,3)
  if fName == ExtNames.plainExtName `ByteArray.copySlice then 5
  else if fName == ExtNames.plainExtName `ByteArray.mk then 4
  else if #[ExtNames.plainExtName `ByteArray.usetUInt32LE,
      ExtNames.plainExtName `ByteArray.usetUInt64LE,
      ExtNames.plainExtName `ByteArray.pushUInt64LE,
      ExtNames.plainExtName `ByteArray.push,
      ResidentByteArray.copyBytesName,
      ResidentByteArray.releaseConsumedName].contains fName then 3
  else if fName == ExtNames.plainExtName `ByteArray.get ||
      fName == ResidentByteArray.decodeNatural32Name then 2
  else if #[ExtNames.plainExtName `ByteArray.emptyWithCapacity,
      ResidentByteArray.expectedAllocationName,
      ResidentByteArray.allocateName,
      ResidentByteArray.retypeObjectName].contains fName then 1
  else 0

private def baMaskCoversTag (mask tag : Nat) : Bool :=
  match tag with
  | 1 => mask == 1 || mask == 3 || mask == 4 || mask == 5
  | 2 => mask == 2 || mask == 5
  | 3 => mask == 3 || mask == 5
  | 4 => mask == 4
  | _ => false

private theorem ba_deps_covered_by_mask :
    ((rbaFunctionsFor rbaTrustedCalls).toList.all fun f =>
      f.name == ResidentByteArray.validateName ||
      (baExtraStubs.toList.all fun g =>
        !(baDeclCallsStruct.baDeclCallsStructList f.body []).contains g.name ||
          baMaskCoversTag (baFnTriggerMask f.name) (baExtraDepTag g.name))) = true ∧
    (baExtraStubs.toList.all fun g =>
      (g.name == ResidentScalarBox.unboxUInt8Name &&
        g.params == ResidentScalarBox.unboxUInt8Function.params &&
        g.results == ResidentScalarBox.unboxUInt8Function.results) ||
      ((rbaFunctionsFor rbaTrustedCalls).any fun h =>
        h.name == g.name && h.params == g.params && h.results == g.results)) = true := by
  have h1 : ((List.range (rbaFunctionsFor rbaTrustedCalls).size).all fun k =>
      k == 0 ||
      (baExtraStubs.toList.all fun g =>
        !(baDeclCallsStruct.baDeclCallsStructList (rbaFunctionsFor rbaTrustedCalls)[k]!.body []).contains g.name ||
          baMaskCoversTag (baFnTriggerMask baPlainFnNames[k]!) (baExtraDepTag g.name))) = true := by
    decide +kernel
  have h2 : (baExtraStubs.toList.all fun g =>
      (g.name == ResidentScalarBox.unboxUInt8Name &&
        g.params == ResidentScalarBox.unboxUInt8Function.params &&
        g.results == ResidentScalarBox.unboxUInt8Function.results) ||
      ((List.range 7).any fun k =>
        (rbaFunctionsFor rbaTrustedCalls)[k]!.name == g.name &&
        (rbaFunctionsFor rbaTrustedCalls)[k]!.params == g.params &&
        (rbaFunctionsFor rbaTrustedCalls)[k]!.results == g.results)) = true := by
    decide +kernel
  constructor
  · rw [List.all_eq_true]; intro f hf
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have hkP : k < baPlainFnNames.size := by
      have hSz := congrArg List.length ba_fn_names_eq_plain
      simp only [Array.toList_map, List.length_map, Array.length_toList] at hSz; omega
    have hNmAt : (rbaFunctionsFor rbaTrustedCalls)[k].name = baPlainFnNames[k] := by
      have hE := congrArg (fun l => l[k]?) ba_fn_names_eq_plain
      simp only [Array.toList_map, List.getElem?_map, Array.getElem?_toList,
        Array.getElem?_eq_getElem hk, Option.map_some, Array.getElem?_eq_getElem hkP] at hE
      exact Option.some.inj hE
    have hK := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
    rw [getElem!_pos (rbaFunctionsFor rbaTrustedCalls) k hk, getElem!_pos baPlainFnNames k hkP,
      Bool.or_eq_true] at hK
    rw [Bool.or_eq_true]
    rcases hK with h0 | hCov
    · left; have hk0 : k = 0 := beq_iff_eq.mp h0; subst hk0; rfl
    · right; rw [hNmAt]; exact hCov
  · rw [List.all_eq_true]; intro g hg
    have hG := List.all_eq_true.mp h2 g hg
    rw [Bool.or_eq_true] at hG ⊢
    rcases hG with hU | hAny
    · exact Or.inl hU
    · right
      obtain ⟨k, hkR, hAt⟩ := List.any_eq_true.mp hAny
      have hk7 : k < 7 := List.mem_range.mp hkR
      have hkFn : k < (rbaFunctionsFor rbaTrustedCalls).size := by
        have hSz : (rbaFunctionsFor rbaTrustedCalls).size = 19 := rfl; omega
      rw [getElem!_pos (rbaFunctionsFor rbaTrustedCalls) k hkFn] at hAt
      exact Array.any_eq_true.mpr ⟨k, hkFn, hAt⟩

private theorem ba_selected_internal_eq (decls : Array Name) :
    rbaSelectedInternalNames decls rbaTrustedCalls =
      let b1 := decls.contains `ByteArray.mk || decls.contains `ByteArray.emptyWithCapacity ||
        decls.contains `ByteArray.copySlice ||
        decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d
      let b2 := decls.contains `ByteArray.copySlice || decls.contains `ByteArray.get
      let b3 := decls.contains `ByteArray.copySlice ||
        decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d
      let n1 := if b1 then #[ResidentByteArray.expectedAllocationName] else #[]
      let n2 := if b1 then n1.push ResidentByteArray.allocateName else n1
      let n3 := if b1 then n2.push ResidentByteArray.retypeObjectName else n2
      let n4 := if b2 then n3.push ResidentByteArray.decodeNatural32Name else n3
      if b3 then (n4.push ResidentByteArray.copyBytesName).push ResidentByteArray.releaseConsumedName else n4 := by
  unfold rbaSelectedInternalNames rbaTrustedCalls rbaUsesInputValidator
  simp only [Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Array.push_empty]

private theorem ba_selected_internal_subset_helperNames (decls : Array Name) :
    ∀ nm ∈ (rbaSelectedInternalNames decls rbaTrustedCalls).toList,
      nm ∈ ResidentByteArray.internalHelperNames.toList ∧
      nm ≠ ResidentByteArray.validateName ∧
      (rbaFunctionsFor rbaTrustedCalls).any (·.name == nm) = true := by
  have hCheck : ∀ (b1 b2 b3 : Bool),
      let n1 := if b1 then #[ResidentByteArray.expectedAllocationName] else #[]
      let n2 := if b1 then n1.push ResidentByteArray.allocateName else n1
      let n3 := if b1 then n2.push ResidentByteArray.retypeObjectName else n2
      let n4 := if b2 then n3.push ResidentByteArray.decodeNatural32Name else n3
      let n5 := if b3 then (n4.push ResidentByteArray.copyBytesName).push ResidentByteArray.releaseConsumedName else n4
      (n5.toList.all fun nm =>
        ResidentByteArray.internalHelperNames.contains nm &&
        (nm != ResidentByteArray.validateName) &&
        ((List.range 7).any fun k => (rbaFunctionsFor rbaTrustedCalls)[k]!.name == nm)) = true := by
    intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> decide +kernel
  intro nm hnm
  rw [ba_selected_internal_eq] at hnm
  have hAll := hCheck
    (decls.contains `ByteArray.mk || decls.contains `ByteArray.emptyWithCapacity ||
      decls.contains `ByteArray.copySlice ||
      decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d)
    (decls.contains `ByteArray.copySlice || decls.contains `ByteArray.get)
    (decls.contains `ByteArray.copySlice ||
      decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d)
  have hElem := List.all_eq_true.mp hAll nm hnm
  simp only [Bool.and_eq_true, bne_iff_ne] at hElem
  obtain ⟨k, hkR, hAt⟩ := List.any_eq_true.mp hElem.2
  have hk7 : k < 7 := List.mem_range.mp hkR
  have hkFn : k < (rbaFunctionsFor rbaTrustedCalls).size := by
    have hSz : (rbaFunctionsFor rbaTrustedCalls).size = 19 := rfl; omega
  rw [getElem!_pos (rbaFunctionsFor rbaTrustedCalls) k hkFn] at hAt
  exact ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hElem.1.1), hElem.1.2,
    Array.any_eq_true.mpr ⟨k, hkFn, hAt⟩⟩

private theorem ba_selected_internal_mem_flags (decls : Array Name) :
    let needsMut := decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d
    let needsAlloc := decls.contains `ByteArray.mk || decls.contains `ByteArray.emptyWithCapacity || decls.contains `ByteArray.copySlice || needsMut
    let needsNatDec := decls.contains `ByteArray.copySlice || decls.contains `ByteArray.get
    let needsCopy := decls.contains `ByteArray.copySlice || needsMut
    let sel := rbaSelectedInternalNames decls rbaTrustedCalls
    (needsAlloc = true → ResidentByteArray.expectedAllocationName ∈ sel.toList ∧
      ResidentByteArray.allocateName ∈ sel.toList ∧ ResidentByteArray.retypeObjectName ∈ sel.toList) ∧
    (needsNatDec = true → ResidentByteArray.decodeNatural32Name ∈ sel.toList) ∧
    (needsCopy = true → ResidentByteArray.copyBytesName ∈ sel.toList ∧ ResidentByteArray.releaseConsumedName ∈ sel.toList) ∧
    (ResidentByteArray.expectedAllocationName ∈ sel.toList → needsAlloc = true) ∧
    (ResidentByteArray.allocateName ∈ sel.toList → needsAlloc = true) ∧
    (ResidentByteArray.retypeObjectName ∈ sel.toList → needsAlloc = true) ∧
    (ResidentByteArray.decodeNatural32Name ∈ sel.toList → needsNatDec = true) ∧
    (ResidentByteArray.copyBytesName ∈ sel.toList → needsCopy = true) ∧
    (ResidentByteArray.releaseConsumedName ∈ sel.toList → needsCopy = true) := by
  have hBool : ∀ (b1 b2 b3 : Bool),
      let n1 := if b1 then #[ResidentByteArray.expectedAllocationName] else #[]
      let n2 := if b1 then n1.push ResidentByteArray.allocateName else n1
      let n3 := if b1 then n2.push ResidentByteArray.retypeObjectName else n2
      let n4 := if b2 then n3.push ResidentByteArray.decodeNatural32Name else n3
      let n5 := if b3 then (n4.push ResidentByteArray.copyBytesName).push ResidentByteArray.releaseConsumedName else n4
      (b1 = true ↔ ResidentByteArray.expectedAllocationName ∈ n5.toList) ∧
      (b1 = true ↔ ResidentByteArray.allocateName ∈ n5.toList) ∧
      (b1 = true ↔ ResidentByteArray.retypeObjectName ∈ n5.toList) ∧
      (b2 = true ↔ ResidentByteArray.decodeNatural32Name ∈ n5.toList) ∧
      (b3 = true ↔ ResidentByteArray.copyBytesName ∈ n5.toList) ∧
      (b3 = true ↔ ResidentByteArray.releaseConsumedName ∈ n5.toList) := by
    intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> decide +kernel
  dsimp only
  rw [ba_selected_internal_eq]
  have h := hBool
    (decls.contains `ByteArray.mk || decls.contains `ByteArray.emptyWithCapacity ||
      decls.contains `ByteArray.copySlice ||
      decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d)
    (decls.contains `ByteArray.copySlice || decls.contains `ByteArray.get)
    (decls.contains `ByteArray.copySlice ||
      decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d)
  exact ⟨fun hb => ⟨h.1.mp hb, h.2.1.mp hb, h.2.2.1.mp hb⟩,
    h.2.2.2.1.mp, fun hb => ⟨h.2.2.2.2.1.mp hb, h.2.2.2.2.2.mp hb⟩,
    h.1.mpr, h.2.1.mpr, h.2.2.1.mpr, h.2.2.2.1.mpr, h.2.2.2.2.1.mpr, h.2.2.2.2.2.mpr⟩

set_option maxHeartbeats 800000 in
/-- `OutOfLineExternalFamily` plugin for `ResidentByteArray` (all 12 trusted packed
`ByteArray` externs installed at `.byteArraysTrustedAvailable`, plus on-demand
`ResidentScalarBox.unboxUInt8Function` for `ByteArray.mk`). -/
def byteArrayFamily : OutOfLineExternalFamily where
  step := .byteArraysTrustedAvailable
  ownsDecl := ResidentByteArray.externalDeclarations.contains
  expectedSig := ResidentByteArray.expectedSignature?
  helperNameOf := ResidentByteArray.externalName
  ownsHelper := ResidentByteArray.helperNames.contains
  declSafe := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp ba_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hF
    exact ⟨hF.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2⟩
  sigAgrees := by
    intro d sig hO hImp
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp ba_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    unfold ResidentLinker.implements at hImp
    exact (optSig_eq_of_beq _ _ hF.1.1.1.2).symm.trans (optSig_eq_of_beq _ _ hImp)
  paramsNonEmpty := by
    intro d sig hO hSig
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp ba_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    have hP := hF.1.1.2; rw [hSig] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hP
    intro hEmp; rw [hEmp] at hP; simp at hP
  helperOfOwned := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp ba_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne] at hF
    exact ⟨hF.1.2, hF.2⟩
  helperDisjoint := by
    intro nm hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp ba_helpers_facts.2.1 nm hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at hF
    refine ⟨hF.1.1.1.1.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.1.1.1.1.2, hF.1.1.1.1.1.1.1.1.1.2, ?_,
      hF.1.1.1.1.1.1.1.2, hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2, ?_, ?_, ?_, hF.1.2⟩
    · intro hIn; have hT := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)
      rw [hT] at hF; cases hF.1.1.1.1.1.1.1.1.2
    · intro b hb hEq; subst hEq
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
      have hT : (ResidentArray.boundsFunctions none).any (·.name == b.name) = true :=
        Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_self_eq_true _⟩
      rw [hT] at hF; cases hF.1.1.1.1.2
    · intro b hb hEq; subst hEq
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
      have hT : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any (·.name == b.name) = true :=
        Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_self_eq_true _⟩
      rw [hT] at hF; cases hF.1.1.1.2
    · intro n hEq
      have hSW := hF.1.1.2
      rw [hEq, (Symbol.binaryName_separate n).2] at hSW; cases hSW
  step_ok := by
    intro pm skeletons opsAll extDecls rtLookup extLookup preHelpers remExtImps _
      hFns hSkelEmpty hPreNR hPreCF hImps hCol hMem hExtValid hRemSpec hExtDecls
      hNoHelpFn hNoHelpExp hNoHelpImp hNoU32 _ hNoUnbox8 _ _
      hHasAlloc hHasRec hHasOom hHasInc hHasDec hHasRnum hHasRbn hUnbox hSkelNoUnbox hRtFir hExtFir hExtNoU32
    let decls := ResidentByteArray.externalDeclarations.filter fun d =>
      pm.imports.any (·.declaration? == some d)
    have hDeclsSub : ∀ d ∈ decls.toList, ResidentByteArray.externalDeclarations.contains d = true := by
      intro d hd; simp only [decls, Array.toList_filter, List.mem_filter] at hd
      exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd.1)
    have hOwnedInDecls : ∀ d ∈ extDecls.toList, ResidentByteArray.externalDeclarations.contains d = true →
        d ∈ decls.toList ∧ extLookup d = none := by
      intro d hd hO
      obtain ⟨hLookN, imp, himp, hD⟩ := hExtDecls d hd hO
      refine ⟨?_, hLookN⟩
      simp only [decls, Array.toList_filter, List.mem_filter]
      refine ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO), ?_⟩
      have hInPm : imp ∈ pm.imports.toList := by
        rw [hImps, Array.toList_append, List.mem_append]; exact Or.inr himp
      obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInPm)
      exact Array.any_eq_true.mpr ⟨j, hj, by rw [hAt, hD]; exact beq_self_eq_true _⟩
    have hDeclsNoFir : ∀ d ∈ decls.toList, isFirSimpleName d = false := by
      intro d hd
      have hF := List.all_eq_true.mp ba_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (hDeclsSub d hd)))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF
      exact hF.1.1.1.1.2
    by_cases hEmpty : decls.isEmpty = true
    · have hNoOwnedImp : ∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d →
          ResidentByteArray.externalDeclarations.contains d = false := by
        intro imp himp d hD
        cases hO : ResidentByteArray.externalDeclarations.contains d with
        | false => rfl
        | true =>
            obtain ⟨hInExt, _, _⟩ := hRemSpec imp himp d hD
            have hInD := (hOwnedInDecls d hInExt hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hProbeSame : plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentByteArray.externalDeclarations.contains d
              then some (ResidentByteArray.externalName d) else extLookup d) =
          plan2ExtProbe opsAll extDecls rtLookup extLookup := by
        apply plan2ExtProbe_congr
        intro d hdIn
        cases hO : ResidentByteArray.externalDeclarations.contains d with
        | false => simp
        | true =>
            have hInD := (hOwnedInDecls d hdIn hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hFiltSame : remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentByteArray.externalDeclarations.contains d | none => true) = remExtImps :=
        Array.filter_eq_self.mpr fun imp himp => by
          cases hD : imp.declaration? with
          | none => rfl
          | some d => dsimp only; rw [hNoOwnedImp imp (Array.mem_toList_iff.mpr himp) d hD]; rfl
      have hStepOk : rlApplyStep false .byteArraysTrustedAvailable pm = .ok pm := by
        unfold rlApplyStep rlTransform ResidentByteArray.internalizeAvailableTrusted
        simp only [show ResidentByteArray.externalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
          hEmpty, ↓reduceIte, pure, Except.pure, Except.mapError]
      exact ⟨pm, #[], hStepOk, by rw [hFns, ← hProbeSame, Array.append_empty], rfl,
        by rw [hImps]; congr 1; exact hFiltSame.symm, hMem, rfl, rfl, rfl, rfl, rfl, id, (fun _ h => h),
        (fun _ h => Or.inl h), (by simp), (fun _ h => by simp at h), (fun _ h => by simp at h),
        (fun imp himp d hD hO => by rw [hNoOwnedImp imp himp d hD] at hO; cases hO),
        (by intro h; cases h), (fun _ _ _ _ _ _ h => by simp at h)⟩
    · -- Non-empty case: handle optional on-demand `ResidentScalarBox.unboxUInt8Function`, then `rbaInternalizeSelected`!
      let needInstallU8 : Bool := decls.contains `ByteArray.mk && !pm.functions.any (·.name == ResidentScalarBox.unboxUInt8Name)
      let preU8 : Array Function := if needInstallU8 then #[ResidentScalarBox.unboxUInt8Function] else #[]
      let pmMid : Fir.Wasm.Module := if needInstallU8 then
        { pm with
          functions := pm.functions.push ResidentScalarBox.unboxUInt8Function
          exports := Fir.Wasm.addUnique pm.exports ResidentScalarBox.unboxUInt8Name }
        else pm
      have hPreStepOk : (if !decls.contains `ByteArray.mk || pm.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) then
          pure pm
        else (ResidentScalarBox.internalizeOperations pm #[.unbox .uint8] false).mapError
          ResidentByteArray.LinkError.scalarHelperLink) = .ok pmMid := by
        cases hMk : decls.contains `ByteArray.mk <;> cases hHasU8 : pm.functions.any (·.name == ResidentScalarBox.unboxUInt8Name)
        · simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.not_false, Bool.true_or, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        · simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.not_false, Bool.true_or, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        · have hRsbOk := installUnbox .uint8 ResidentScalarBox.unboxUInt8Name ResidentScalarBox.unboxUInt8Function
            rfl rfl unboxUInt8_facts.1 pm skeletons opsAll extDecls rtLookup extLookup
            preHelpers remExtImps hFns hSkelEmpty hPreNR hPreCF hImps hCol hMem hExtValid
            hNoU32 hNoUnbox8 hHasU8 hRtFir hExtFir hExtNoU32
          simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.not_true, Bool.not_false, Bool.or_self,
            Bool.and_self, Bool.false_eq_true, ↓reduceIte, hRsbOk, Except.mapError]
        · simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.not_true, Bool.false_or, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
      have hMidFns : pmMid.functions = skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup extLookup] ++ (preHelpers ++ preU8) := by
        cases hN : needInstallU8 with
        | false => simp only [pmMid, preU8, hN, Bool.false_eq_true, ↓reduceIte, hFns, Array.append_empty]
        | true =>
            simp only [pmMid, preU8, hN, ↓reduceIte]
            rw [Array.push_eq_append, hFns, Array.append_assoc]
      have hMidImps : pmMid.imports = pm.imports := by dsimp only [pmMid]; cases needInstallU8 <;> rfl
      have hMidRt : pmMid.runtimeOperations = pm.runtimeOperations := by dsimp only [pmMid]; cases needInstallU8 <;> rfl
      have hMidMem : pmMid.memory = some ResidentRuntime.residentMemory := by dsimp only [pmMid]; cases needInstallU8 <;> exact hMem
      have hMidHasFn : ∀ nm, pm.functions.any (·.name == nm) = true → pmMid.functions.any (·.name == nm) = true := by
        intro nm hA; cases hN : needInstallU8 with
        | false => simpa [pmMid, hN] using hA
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            simp only [pmMid, hN, ↓reduceIte]
            exact Array.any_eq_true.mpr ⟨i, by simp; omega, by rw [Array.getElem_push_lt hi]; exact hEq⟩
      have hMidHasU8 : decls.contains `ByteArray.mk = true → pmMid.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) = true := by
        intro hMk
        cases hHas : pm.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) with
        | true => exact hMidHasFn _ hHas
        | false =>
            have hN : needInstallU8 = true := by simp only [needInstallU8, hMk, hHas, Bool.not_false, Bool.and_self]
            simp only [pmMid, hN, ↓reduceIte]
            exact Array.any_eq_true.mpr ⟨pm.functions.size, by simp, by simp [ResidentScalarBox.unboxUInt8Function]⟩
      let selIntNames := rbaSelectedInternalNames decls rbaTrustedCalls
      let selExtNames := decls.map ResidentByteArray.externalName
      let selNames := selIntNames ++ selExtNames
      let selFns := (rbaFunctionsFor rbaTrustedCalls).filter fun f => selNames.contains f.name
      let addedFns := preU8 ++ selFns
      have hSelNamesOwned : ∀ nm ∈ selNames.toList,
          ResidentByteArray.helperNames.contains nm = true ∧ nm ≠ ResidentByteArray.validateName ∧
          (rbaFunctionsFor rbaTrustedCalls).any (·.name == nm) = true := by
        intro nm hnm; simp only [selNames, Array.toList_append, List.mem_append] at hnm
        rcases hnm with hInt | hExt
        · obtain ⟨hInI, hNeV, hAny⟩ := ba_selected_internal_subset_helperNames decls nm hInt
          exact ⟨List.all_eq_true.mp ba_numeric_deps_in_core.2.2.2.2 nm hInI, hNeV, hAny⟩
        · rw [Array.toList_map] at hExt; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hExt
          have hO := hDeclsSub d hd
          have hF := List.all_eq_true.mp ba_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
          simp only [Bool.and_eq_true] at hF
          have hHelpO := hF.1.2
          have hP := hF.1.1.2
          have hAny : (rbaFunctionsFor rbaTrustedCalls).any (·.name == ResidentByteArray.externalName d) = true := by
            cases hES : ResidentByteArray.expectedSignature? d with
            | none => rw [hES] at hP; cases hP
            | some sig =>
                rw [hES] at hP; simp only [Bool.and_eq_true] at hP
                cases hFind : (rbaFunctionsFor rbaTrustedCalls).find? (·.name == ResidentByteArray.externalName d) with
                | none => rw [hFind] at hP; cases hP.2
                | some h =>
                    rw [← Array.find?_toList] at hFind
                    have hHPr := list_find?_eq_some_prop hFind
                    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFind))
                    exact Array.any_eq_true.mpr ⟨j, hj, hAt ▸ hHPr⟩
          have hNeV : ResidentByteArray.externalName d ≠ ResidentByteArray.validateName := by
            have hdInAll := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
            rw [ba_externalName_eq_plain hdInAll]
            have hAllV : (ResidentByteArray.externalDeclarations.toList.all fun x =>
                ExtNames.plainExtName x != ResidentByteArray.validateName) = true := by decide +kernel
            exact bne_iff_ne.mp (List.all_eq_true.mp hAllV d hdInAll)
          exact ⟨hHelpO, hNeV, hAny⟩
      have hPreU8NR : ∀ f ∈ (preHelpers ++ preU8).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
        intro f hf; rw [Array.toList_append, List.mem_append] at hf
        rcases hf with hP | hU
        · exact hPreNR f hP
        · cases hN : needInstallU8 with
          | false => simp [preU8, hN] at hU
          | true =>
              simp only [preU8, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp unboxUInt8_facts.1 x hx)
      have hPreU8CF : ∀ f ∈ (preHelpers ++ preU8).toList, callsAllFirInstr.callsAllFirList f.body = true := by
        intro f hf; rw [Array.toList_append, List.mem_append] at hf
        rcases hf with hP | hU
        · exact hPreCF f hP
        · cases hN : needInstallU8 with
          | false => simp [preU8, hN] at hU
          | true =>
              simp only [preU8, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact unboxUInt8_facts.2.2.1
      have hRewSkel : skeletons.map (fun f => { f with body := f.body.map (rbaRewriteInstr decls) }) = skeletons := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB := hSkelEmpty skeletons[i] (Array.getElem_mem_toList _)
        generalize skeletons[i] = fi at hB ⊢; cases fi; simp only at hB; subst hB; rfl
      have hRewPreMid : (preHelpers ++ preU8).map (fun f => { f with body := f.body.map (rbaRewriteInstr decls) }) =
          preHelpers ++ preU8 := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB : (preHelpers ++ preU8)[i].body.map (rbaRewriteInstr decls) = (preHelpers ++ preU8)[i].body := by
          unfold rbaRewriteInstr
          apply mapCalls_id_of_callsAllFir _ _ (fun n hFir => by
            have hNotC : decls.contains n = false := by
              cases hC : decls.contains n with
              | false => rfl
              | true =>
                  have hF := hDeclsNoFir n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                  rw [hF] at hFir; cases hFir
            simp only [hNotC, Bool.false_eq_true, ↓reduceIte])
          · exact hPreU8CF _ (Array.getElem_mem_toList _)
          · exact hPreU8NR _ (Array.getElem_mem_toList _)
        generalize (preHelpers ++ preU8)[i] = fi at hB ⊢; cases fi; simp only at hB; rw [hB]
      have hProbeRew :
          { plan2ExtProbe opsAll extDecls rtLookup extLookup with
            body := (plan2ExtProbe opsAll extDecls rtLookup extLookup).body.map (rbaRewriteInstr decls) } =
          plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentByteArray.externalDeclarations.contains d
              then some (ResidentByteArray.externalName d) else extLookup d) := by
        unfold rbaRewriteInstr
        exact probe_rewrite_ext opsAll extDecls rtLookup extLookup decls
          ResidentByteArray.externalName ResidentByteArray.externalDeclarations.contains
          hDeclsSub hOwnedInDecls hDeclsNoFir hRtFir hExtFir (by decide +kernel)
      have hRewFns : pmMid.functions.map (fun f => { f with body := f.body.map (rbaRewriteInstr decls) }) =
          skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentByteArray.externalDeclarations.contains d
              then some (ResidentByteArray.externalName d) else extLookup d)] ++ preHelpers ++ preU8 := by
        rw [hMidFns]; simp only [Array.map_append, hRewSkel, hRewPreMid, Array.map_singleton, hProbeRew, Array.append_assoc]
      have hSelFnsSpec : ∀ f ∈ selFns.toList,
          ResidentByteArray.helperNames.contains f.name = true ∧
          f.name ≠ ResidentByteArray.validateName ∧
          (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
          f.body.all noGlobalAccessBool = true ∧
          callsAllFirInstr.callsAllFirList f.body = true ∧
          (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup ∧
          ((collectLabels f.body).map (·.name)).Nodup ∧
          checkFnOk (baDepsRefMod f) f = true := by
        intro f hf
        simp only [selFns, Array.toList_filter, List.mem_filter] at hf
        have hF := List.all_eq_true.mp ba_helpers_facts.2.2 f hf.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hF
        have hNeV := (hSelNamesOwned f.name (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hf.2))).2.1
        have hCk := List.all_eq_true.mp ba_trusted_fns_check_ok f hf.1
        rw [Bool.or_eq_true] at hCk
        have hCk' : checkFnOk (baDepsRefMod f) f = true := hCk.resolve_left (by simp [beq_false_of_ne hNeV])
        exact ⟨hF.1.1.1.1.1, hNeV,
          fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hF.1.1.1.1.2 x hx),
          hF.1.1.1.2, hF.1.1.2, hF.1.2, hF.2, hCk'⟩
      have hColOut : collectRuntimeOps (skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentByteArray.externalDeclarations.contains d
              then some (ResidentByteArray.externalName d) else extLookup d)] ++ preHelpers ++ addedFns) =
          pm.runtimeOperations := by
        rw [Array.append_assoc (xs := skeletons ++ #[_])]
        dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons (preHelpers ++ addedFns) _ hSkelEmpty (fun f hf => by
          rw [Array.toList_append, List.mem_append] at hf
          rcases hf with hP | hA
          · exact hPreNR f hP
          · simp only [addedFns, Array.toList_append, List.mem_append] at hA
            rcases hA with hU | hS
            · exact hPreU8NR f (by rw [Array.toList_append, List.mem_append]; exact Or.inr hU)
            · exact (hSelFnsSpec f hS).2.2.1)]
        change collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup _] = _
        rw [collectRuntimeOps_plan2ExtProbe_ext_irrel opsAll extDecls rtLookup _ extLookup]
        rw [← hCol, hFns]; dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons preHelpers _ hSkelEmpty hPreNR]
      have hImpOut : pmMid.imports.filter (fun imp => match imp.declaration? with | some d => !decls.contains d | none => true) =
          pm.runtimeOperations.mapIdx runtimeImport ++
            remExtImps.filter (fun imp => match imp.declaration? with
              | some d => !ResidentByteArray.externalDeclarations.contains d | none => true) := by
        rw [hMidImps]
        exact imp_filter_drop_owned pm remExtImps hImps ResidentByteArray.externalDeclarations.contains decls hDeclsSub
          (fun imp himp d hD hO => (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1)
      let pm' : Fir.Wasm.Module := {
        pmMid with
        functions := skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
          (fun d => if ResidentByteArray.externalDeclarations.contains d
            then some (ResidentByteArray.externalName d) else extLookup d)] ++ preHelpers ++ addedFns
        imports := pm.runtimeOperations.mapIdx runtimeImport ++
          remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentByteArray.externalDeclarations.contains d | none => true)
        exports := selNames.foldl Fir.Wasm.addUnique pmMid.exports
        runtimeOperations := pm.runtimeOperations }
      have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
      have hSelOk : rbaInternalizeSelected pmMid decls rbaTrustedCalls false = .ok pm' := by
        unfold rbaInternalizeSelected
        have hMkNat : pmMid.functions.any (·.name == ResidentNumeric.makeNaturalName) = true :=
          hMidHasFn _ (hHasRnum _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ba_numeric_deps_in_core.1)))
        simp only [Bool.false_eq_true, ↓reduceIte, hMidMem, hMemBeq,
          hMidHasFn _ hHasAlloc, hMidHasFn _ hHasRec, hMidHasFn _ hHasOom, Bool.and_self,
          hMkNat, Bool.or_true, Bind.bind, Except.bind, pure, Except.pure]
        -- Numeric helpers check
        rw [forIn_array_unit_ok #[ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName] _ (fun nm hnm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl
          · simp only [hMidHasFn _ (hHasRnum _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ba_numeric_deps_in_core.2.1))), ↓reduceIte]; rfl
          · simp only [hMidHasFn _ (hHasRnum _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ba_numeric_deps_in_core.2.2.1))), ↓reduceIte]; rfl
          · simp only [hMidHasFn _ (hHasRnum _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ba_numeric_deps_in_core.2.2.2.1))), ↓reduceIte]; rfl)]
        simp only [ite_self]
        -- Scalar unboxUInt8 check & Ownership decrementOnce check
        have hIteGuard : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {α : Type} (a b : α),
            (P → Q) → (if P then (if Q then a else b) else a) = a := by
          intro P Q _ _ _ a b h; by_cases hp : P <;> simp [hp, h]
        rw [hIteGuard _ _ hMidHasU8]
        simp only [hMidHasFn _ hHasDec, ↓reduceIte, ite_self]
        -- Reserved names check
        rw [forIn_array_unit_ok selNames _ (fun nm hnm => by
          have hHelpO := (hSelNamesOwned nm hnm).1
          have hNeU8 : nm ≠ ResidentScalarBox.unboxUInt8Name := by
            have hF := List.all_eq_true.mp ba_helpers_facts.2.1 nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hHelpO))
            simp only [Bool.and_eq_true, bne_iff_ne] at hF; exact hF.2
          have hNoI : pmMid.imports.any (·.declaration? == some nm) = false := by
            rw [hMidImps, Array.any_eq_false]; intro i hi hEq
            have hD := beq_iff_eq.mp hEq
            have hMemI := Array.getElem_mem_toList hi
            generalize pm.imports[i] = imp at hD hMemI
            rw [hImps, Array.toList_append, List.mem_append] at hMemI
            rcases hMemI with hRt | hExt
            · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
              rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt; rw [← hAt] at hD; simp [runtimeImport, Import.declaration?] at hD
            · have hF0 := hNoHelpImp _ hExt _ hD; rw [hHelpO] at hF0; cases hF0
          have hNoF : pmMid.functions.any (·.name == nm) = false := by
            rw [Array.any_eq_false]; intro i hi hEq
            have hEqNm := beq_iff_eq.mp hEq
            have hMemF := Array.getElem_mem_toList hi
            generalize pmMid.functions[i] = fnI at hEqNm hMemF
            cases hN : needInstallU8 with
            | false =>
                simp only [pmMid, hN] at hMemF
                have hF0 := hNoHelpFn _ hMemF; rw [hEqNm, hHelpO] at hF0; cases hF0
            | true =>
                simp only [pmMid, hN, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hMemF
                rcases hMemF with hOld | hEqF
                · have hF0 := hNoHelpFn _ hOld; rw [hEqNm, hHelpO] at hF0; cases hF0
                · rw [hEqF] at hEqNm; exact hNeU8 hEqNm.symm
          have hNoE : pmMid.exports.contains nm = false := by
            cases hC : pmMid.exports.contains nm with
            | false => rfl
            | true =>
                have hMemE := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)
                cases hN : needInstallU8 with
                | false =>
                    simp only [pmMid, hN] at hMemE
                    have hF0 := hNoHelpExp _ hMemE; rw [hHelpO] at hF0; cases hF0
                | true =>
                    simp only [pmMid, hN, ↓reduceIte] at hMemE
                    unfold Fir.Wasm.addUnique at hMemE
                    split at hMemE
                    · have hF0 := hNoHelpExp _ hMemE; rw [hHelpO] at hF0; cases hF0
                    · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hMemE
                      rcases hMemE with hOld | hEqE
                      · have hF0 := hNoHelpExp _ hOld; rw [hHelpO] at hF0; cases hF0
                      · exact absurd hEqE hNeU8
          simp only [hNoI, hNoF, hNoE, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl)]
        dsimp only [Bind.bind, Except.bind]
        -- Per-declaration signature compatibility check
        rw [forIn_array_unit_ok decls _ (fun d hd => by
          have hDMem := hd
          simp only [decls, Array.toList_filter, List.mem_filter] at hDMem
          obtain ⟨i, hi, hAtI⟩ := Array.any_eq_true.mp hDMem.2
          have hDi := beq_iff_eq.mp hAtI
          have hInRem : pm.imports[i] ∈ remExtImps.toList := by
            have hMemI := Array.getElem_mem_toList hi
            generalize pm.imports[i] = imp at hDi hMemI
            rw [hImps, Array.toList_append, List.mem_append] at hMemI
            rcases hMemI with hRt | hExt
            · obtain ⟨k, hk, hAtK⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
              rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAtK
              rw [← hAtK] at hDi; simp [runtimeImport, Import.declaration?] at hDi
            · exact hExt
          have hFilt1 : pmMid.imports.filter (·.declaration? == some d) = #[pm.imports[i]] := by
            rw [hMidImps]; exact imp_filter_single_of_valid pm remExtImps hImps hExtValid d pm.imports[i] hInRem hDi
          have hO := hDeclsSub d hd
          have hSig := (hRemSpec pm.imports[i] hInRem d hDi).2.2 hO
          have hF := List.all_eq_true.mp ba_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
          simp only [Bool.and_eq_true] at hF
          have hP := hF.1.1.2; rw [hSig] at hP; simp only [Bool.and_eq_true] at hP
          rw [hFilt1]
          simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
            beq_self_eq_true, ↓reduceIte, hSig, getElem!_pos #[pm.imports[i]] 0 (by simp),
            List.getElem_toArray, List.getElem_cons_zero, hP.1.2, Bool.and_self]; rfl)]
        dsimp only [Bind.bind, Except.bind, pure, Except.pure]
        rw [hRewFns, Array.append_assoc (xs := skeletons ++ #[_] ++ preHelpers), hColOut]
        exact congrArg Except.ok (module_eq_of_imports_mem pmMid hImpOut hMidMem.symm)
      have hStepOk : rlApplyStep false .byteArraysTrustedAvailable pm = .ok pm' := by
        unfold rlApplyStep rlTransform ResidentByteArray.internalizeAvailableTrusted
        simp only [show ResidentByteArray.externalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
          Bool.eq_false_iff.mpr hEmpty, Bool.false_eq_true, ↓reduceIte]
        cases hMk : decls.contains `ByteArray.mk <;> cases hHasU8 : pm.functions.any (·.name == ResidentScalarBox.unboxUInt8Name)
        · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
          have hEqM : pm = pmMid := by
            simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hEqM, hSelOk]; rfl
        · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
          have hEqM : pm = pmMid := by
            simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hEqM, hSelOk]; rfl
        · have hRsbOk := installUnbox .uint8 ResidentScalarBox.unboxUInt8Name ResidentScalarBox.unboxUInt8Function
            rfl rfl unboxUInt8_facts.1 pm skeletons opsAll extDecls rtLookup extLookup
            preHelpers remExtImps hFns hSkelEmpty hPreNR hPreCF hImps hCol hMem hExtValid
            hNoU32 hNoUnbox8 hHasU8 hRtFir hExtFir hExtNoU32
          simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hRsbOk, Except.mapError, Bind.bind, Except.bind]
          have hEqM : { pm with
              functions := pm.functions.push ResidentScalarBox.unboxUInt8Function
              exports := Fir.Wasm.addUnique pm.exports ResidentScalarBox.unboxUInt8Name } = pmMid := by
            simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [hEqM, hSelOk]
        · simp only [Bool.not_true, Bool.false_or, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
          have hEqM : pm = pmMid := by
            simp only [pmMid, needInstallU8, hMk, hHasU8, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hEqM, hSelOk]; rfl
      have hMidExpNd : pm.exports.toList.Nodup → pmMid.exports.toList.Nodup := by
        intro hNd; cases hN : needInstallU8 with
        | false => simpa [pmMid, hN] using hNd
        | true =>
            simp only [pmMid, hN, ↓reduceIte]
            have h1 := foldl_addUnique_nodup #[ResidentScalarBox.unboxUInt8Name] pm.exports hNd
            simpa [Array.foldl_toList] using h1
      have hMidExpSub : ∀ e ∈ pm.exports.toList, e ∈ pmMid.exports.toList := by
        intro e he; cases hN : needInstallU8 with
        | false => simpa [pmMid, hN] using he
        | true =>
            simp only [pmMid, hN, ↓reduceIte]
            have h1 := foldl_addUnique_sub #[ResidentScalarBox.unboxUInt8Name] pm.exports e he
            simpa [Array.foldl_toList] using h1
      have hMidExpMem : ∀ e ∈ pmMid.exports.toList, e ∈ pm.exports.toList ∨ e ∈ (preU8.map (·.name)).toList := by
        intro e he; cases hN : needInstallU8 with
        | false => simp only [pmMid, hN] at he; exact Or.inl he
        | true =>
            simp only [pmMid, hN, ↓reduceIte] at he
            have h1 := foldl_addUnique_mem #[ResidentScalarBox.unboxUInt8Name] pm.exports e (by simpa [Array.foldl_toList] using he)
            rcases h1 with hOld | hEq
            · exact Or.inl hOld
            · simp only [List.mem_singleton] at hEq; subst hEq
              right; simp [preU8, hN, ResidentScalarBox.unboxUInt8Function]
      have hMidG : pmMid.globals = pm.globals := by dsimp only [pmMid]; cases needInstallU8 <;> rfl
      have hMidIn : pmMid.initializers = pm.initializers := by dsimp only [pmMid]; cases needInstallU8 <;> rfl
      have hMidCD : pmMid.closureDispatch = pm.closureDispatch := by dsimp only [pmMid]; cases needInstallU8 <;> rfl
      have hMidCDe : pmMid.closureDescriptors = pm.closureDescriptors := by dsimp only [pmMid]; cases needInstallU8 <;> rfl
      have hMidDS : pmMid.dataSegments = pm.dataSegments := by dsimp only [pmMid]; cases needInstallU8 <;> rfl
      refine ⟨pm', addedFns, hStepOk, rfl, rfl, rfl, hMidMem, hMidG, hMidIn, hMidCD, hMidCDe, hMidDS,
        fun hNd => foldl_addUnique_nodup selNames pmMid.exports (hMidExpNd hNd),
        fun e he => foldl_addUnique_sub selNames pmMid.exports e (hMidExpSub e he), ?_, ?_, ?_, ?_, ?_, (by intro h; cases h), ?_⟩
      · intro e he
        rcases foldl_addUnique_mem selNames pmMid.exports e he with hMid | hSel
        · rcases hMidExpMem e hMid with hOld | hU
          · exact Or.inl hOld
          · exact Or.inr (by simp only [addedFns, Array.map_append, Array.toList_append, List.mem_append]; exact Or.inl hU)
        · right
          simp only [addedFns, Array.map_append, Array.toList_append, List.mem_append]; right
          obtain ⟨j, hj, hAt⟩ := Array.any_eq_true.mp (hSelNamesOwned e hSel).2.2
          rw [Array.toList_map]; refine List.mem_map.mpr ⟨(rbaFunctionsFor rbaTrustedCalls)[j], ?_, beq_iff_eq.mp hAt⟩
          simp only [selFns, Array.toList_filter, List.mem_filter]
          exact ⟨Array.getElem_mem_toList hj, by rw [beq_iff_eq.mp hAt]; exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hSel)⟩
      · have hSelNd : (selFns.map (·.name)).toList.Nodup := by
          have hNdAll : ((rbaFunctionsFor rbaTrustedCalls).toList.map (·.name)).Nodup := by
            simpa [Array.toList_map] using ba_helpers_facts.1
          rw [Array.toList_map, Array.toList_filter]
          have hSub : ((rbaFunctionsFor rbaTrustedCalls).toList.filter (fun f => selNames.contains f.name)).map (·.name) =
              ((rbaFunctionsFor rbaTrustedCalls).toList.map (·.name)).filter (fun nm => selNames.contains nm) := by
            rw [List.filter_map]; rfl
          rw [hSub]; exact hNdAll.filter _
        simp only [addedFns, Array.map_append, Array.toList_append, List.nodup_append]
        cases hN : needInstallU8 with
        | false =>
            simp only [preU8, hN, Bool.false_eq_true, ↓reduceIte, Array.map_empty, List.toList_toArray,
              List.nodup_nil, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
            exact hSelNd
        | true =>
            simp only [preU8, hN, ↓reduceIte, Array.map_singleton, List.toList_toArray, List.nodup_cons,
              List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, true_and,
              forall_eq, ResidentScalarBox.unboxUInt8Function]
            refine ⟨hSelNd, fun y hy hEq => ?_⟩
            subst hEq
            rw [Array.toList_map] at hy; obtain ⟨f, hf, hNm⟩ := List.mem_map.mp hy
            have hO := (hSelFnsSpec f hf).1
            have hF := List.all_eq_true.mp ba_helpers_facts.2.1 f.name (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
            simp only [Bool.and_eq_true, bne_iff_ne] at hF
            exact hF.2 hNm
      · intro f hf g hg hEq
        simp only [addedFns, Array.toList_append, List.mem_append] at hf
        rcases hf with hU | hS
        · cases hN : needInstallU8 with
          | false => simp [preU8, hN] at hU
          | true =>
              simp only [preU8, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              simp only [needInstallU8, Bool.and_eq_true, Bool.not_eq_true'] at hN
              obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
              have hT : pm.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) = true :=
                Array.any_eq_true.mpr ⟨i, hi, by rw [hAt, ← hEq]; rfl⟩
              rw [hT] at hN; cases hN.2
        · have hO := (hSelFnsSpec f hS).1
          have hF0 := hNoHelpFn g hg; rw [← hEq, hO] at hF0; cases hF0
      · intro f hf
        simp only [addedFns, Array.toList_append, List.mem_append] at hf
        rcases hf with hU | hS
        · cases hN : needInstallU8 with
          | false => simp [preU8, hN] at hU
          | true =>
              simp only [preU8, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact ⟨Or.inr (Or.inl rfl), fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp unboxUInt8_facts.1 x hx),
                unboxUInt8_facts.2.1, unboxUInt8_facts.2.2.1⟩
        · have hSp := hSelFnsSpec f hS
          exact ⟨Or.inl hSp.1, hSp.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.1⟩
      · intro imp himp d hD hO
        have hdIn := (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1
        have hSig := (hRemSpec imp himp d hD).2.2 hO
        have hF := List.all_eq_true.mp ba_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
        simp only [Bool.and_eq_true] at hF
        have hP := hF.1.1.2; rw [hSig] at hP; simp only [Bool.and_eq_true] at hP
        cases hFind : (rbaFunctionsFor rbaTrustedCalls).find? (·.name == ResidentByteArray.externalName d) with
        | none => rw [hFind] at hP; cases hP.2
        | some h =>
            rw [hFind] at hP; simp only at hP
            rw [← Array.find?_toList] at hFind
            have hHMem := List.mem_of_find?_eq_some hFind
            have hHPr := list_find?_eq_some_prop hFind
            have hHNm : h.name = ResidentByteArray.externalName d := beq_iff_eq.mp hHPr
            refine ⟨h, ?_, hHNm, sig_eq_of_beq _ _ hP.2⟩
            simp only [addedFns, Array.toList_append, List.mem_append]; right
            simp only [selFns, Array.toList_filter, List.mem_filter]
            refine ⟨hHMem, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp ?_)⟩
            simp only [selNames, Array.toList_append, List.mem_append]; right
            rw [hHNm, Array.toList_map]; exact List.mem_map.mpr ⟨d, hdIn, rfl⟩
      · intro mFinal hCore hFinalSig hPreIn hAddIn f hf
        simp only [addedFns, Array.toList_append, List.mem_append] at hf
        rcases hf with hU | hS
        · cases hN : needInstallU8 with
          | false => simp [preU8, hN] at hU
          | true =>
              simp only [preU8, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact validateFunction_of_checkFnOk coreExtRefMod mFinal _
                unboxUInt8_facts.2.2.2.1 unboxUInt8_facts.2.2.2.2.1
                (fun _ => by simp [hCore.mem])
                (fun idx k hG => by simp [coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
                (refMod_calls_of_fns coreExtRefMod mFinal rfl (coreExtRefMod_calls mFinal hCore))
                unboxUInt8_facts.2.2.2.2.2
        · have hSp := hSelFnsSpec f hS
          have hFlags := ba_selected_internal_mem_flags decls
          have hInSel : f.name ∈ selNames.toList := by
            simp only [selFns, Array.toList_filter, List.mem_filter] at hS
            exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hS.2)
          -- Show every stub in `baDepsRefMod f` is in `mFinal` with its exact signature!
          have hExtNameInj : ∀ d1 d2, ResidentByteArray.externalDeclarations.contains d1 = true →
              ResidentByteArray.externalDeclarations.contains d2 = true →
              ResidentByteArray.externalName d1 = ResidentByteArray.externalName d2 → d1 = d2 := by
            have hAll : (ResidentByteArray.externalDeclarations.toList.all fun d1 =>
                ResidentByteArray.externalDeclarations.toList.all fun d2 =>
                  !(ExtNames.plainExtName d1 == ExtNames.plainExtName d2) || (d1 == d2)) = true := by
              decide +kernel
            intro d1 d2 h1 h2 hEq
            have hM1 := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1)
            have hM2 := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h2)
            rw [ba_externalName_eq_plain hM1, ba_externalName_eq_plain hM2] at hEq
            have hB := List.all_eq_true.mp (List.all_eq_true.mp hAll d1 hM1) d2 hM2
            rw [hEq, beq_self_eq_true] at hB; exact beq_iff_eq.mp (by simpa using hB)
          have hExtDisjInt : ∀ d, ResidentByteArray.externalDeclarations.contains d = true →
              ResidentByteArray.internalHelperNames.contains (ResidentByteArray.externalName d) = false := by
            have hDisj : (ResidentByteArray.externalDeclarations.toList.all fun x =>
                !ResidentByteArray.internalHelperNames.contains (ExtNames.plainExtName x)) = true := by
              decide +kernel
            intro d hO
            have hM := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
            rw [ba_externalName_eq_plain hM]
            have hB := List.all_eq_true.mp hDisj d hM
            cases hC : ResidentByteArray.internalHelperNames.contains (ExtNames.plainExtName d) <;> simp_all
          have hDeclOfExtSel : ∀ d, ResidentByteArray.externalDeclarations.contains d = true →
              ExtNames.plainExtName d ∈ selNames.toList → d ∈ decls.toList := by
            intro d hO hMemS
            have hM := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
            rw [← ba_externalName_eq_plain hM] at hMemS
            simp only [selNames, Array.toList_append, List.mem_append] at hMemS
            rcases hMemS with hInt | hExt
            · exfalso
              have hInI := (ba_selected_internal_subset_helperNames decls _ hInt).1
              have hF := hExtDisjInt d hO
              rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hInI)] at hF; cases hF
            · rw [Array.toList_map] at hExt; obtain ⟨d', hd', hEq⟩ := List.mem_map.mp hExt
              exact (hExtNameInj d' d (hDeclsSub d' hd') hO hEq) ▸ hd'
          have hIntOfSel : ∀ nm, nm ∈ ResidentByteArray.internalHelperNames.toList → nm ∈ selNames.toList →
              nm ∈ selIntNames.toList := by
            intro nm hInI hMemS
            simp only [selNames, Array.toList_append, List.mem_append] at hMemS
            refine hMemS.resolve_right fun hX => ?_
            rw [Array.toList_map] at hX; obtain ⟨d, hd, hEqD⟩ := List.mem_map.mp hX
            have hF := hExtDisjInt d (hDeclsSub d hd)
            rw [hEqD, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hInI)] at hF; cases hF
          have hMutOfDecl : ∀ d, d ∈ decls.toList →
              #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d = true →
              (decls.any fun x => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains x) = true := by
            intro d hd hC
            obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hd)
            exact Array.any_eq_true.mpr ⟨j, hj, hAt ▸ hC⟩
          have hU8InFinal : decls.contains `ByteArray.mk = true →
              ResidentScalarBox.unboxUInt8Function ∈ mFinal.functions.toList := by
            intro hMk
            cases hHas : pm.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) with
            | false =>
                have hN : needInstallU8 = true := by simp only [needInstallU8, hMk, hHas, Bool.not_false, Bool.and_self]
                exact hAddIn _ (by
                  simp only [addedFns, preU8, hN, ↓reduceIte, Array.toList_append, List.mem_append,
                    List.mem_singleton]; exact Or.inl trivial)
            | true =>
                obtain ⟨j, hj, hAt⟩ := Array.any_eq_true.mp hHas
                have hMemPm := Array.getElem_mem_toList hj
                generalize pm.functions[j] = fnJ at hAt hMemPm
                rw [hFns] at hMemPm
                simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hMemPm
                have hNm := beq_iff_eq.mp hAt
                rcases hMemPm with (hSk | hPr) | hPre
                · exact absurd hNm (hSkelNoUnbox _ (Or.inl rfl) _ hSk)
                · exfalso; rw [hPr] at hNm; exact (by decide +kernel : rlRewriteProbeName ≠ ResidentScalarBox.unboxUInt8Name) hNm
                · exact hPreIn _ ((hUnbox _ (Or.inl rfl) _ hPre hNm) ▸ hPre)
          have hStubInFinal : ∀ g ∈ (baExtraStubs.filter (fun g => (baDeclCallsStruct.baDeclCallsStructList f.body []).contains g.name)).toList,
              mFinal.checkIndex.callSignature? (.declaration g.name) = some g.signature := by
            intro g hg
            rw [Array.toList_filter, List.mem_filter] at hg
            have hInF := List.all_eq_true.mp ba_deps_covered_by_mask.1 f (by simp only [selFns, Array.toList_filter, List.mem_filter] at hS; exact hS.1)
            rw [Bool.or_eq_true] at hInF
            have hInG := List.all_eq_true.mp (hInF.resolve_left (by simp [beq_false_of_ne hSp.2.1])) g hg.1
            rw [Bool.or_eq_true] at hInG
            have hCov := hInG.resolve_left (by rw [hg.2]; decide)
            have hSigMatch := List.all_eq_true.mp ba_deps_covered_by_mask.2 g hg.1
            rw [Bool.or_eq_true] at hSigMatch
            -- Show `baExtraDepTag g.name` is active in `decls` from `hCov` + `hInSel`!
            have hFindInt : ∀ nm, nm ∈ selIntNames.toList →
                ∃ h ∈ selFns.toList, h.name = nm ∧
                  (∀ x ∈ baExtraStubs.toList, x.name = nm → x.signature = h.signature) := by
              intro nm hnm
              obtain ⟨j, hj, hAt⟩ := Array.any_eq_true.mp (ba_selected_internal_subset_helperNames decls nm hnm).2.2
              have hNmEq := beq_iff_eq.mp hAt
              refine ⟨(rbaFunctionsFor rbaTrustedCalls)[j], ?_, hNmEq, fun x hx hXNm => ?_⟩
              · simp only [selFns, Array.toList_filter, List.mem_filter]
                exact ⟨Array.getElem_mem_toList hj, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp
                  (by simp only [selNames, Array.toList_append, List.mem_append]; exact Or.inl (hNmEq ▸ hnm)))⟩
              · have hSM := List.all_eq_true.mp ba_deps_covered_by_mask.2 x hx
                rw [Bool.or_eq_true] at hSM
                rcases hSM with hU8 | hAnyH
                · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hU8
                  have hInI := (ba_selected_internal_subset_helperNames decls nm hnm).1
                  have hO := List.all_eq_true.mp ba_numeric_deps_in_core.2.2.2.2 nm hInI
                  have hF := List.all_eq_true.mp ba_helpers_facts.2.1 nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
                  simp only [Bool.and_eq_true, bne_iff_ne] at hF
                  exact hF.2 (hXNm.symm.trans hU8.1.1)
                · obtain ⟨k, hk, hAtK⟩ := Array.any_eq_true.mp hAnyH
                  simp only [Bool.and_eq_true, beq_iff_eq] at hAtK
                  have hJK : j = k := by
                    by_cases hEqJK : j = k
                    · exact hEqJK
                    · exfalso
                      have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp ba_helpers_facts.1)
                      rcases Nat.lt_or_gt_of_ne hEqJK with hLt | hGt
                      · have hN := hPw j k (by simpa using hj) (by simpa using hk) hLt
                        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hN
                        exact hN (hNmEq.trans (hXNm.symm.trans hAtK.1.1.symm))
                      · have hN := hPw k j (by simpa using hk) (by simpa using hj) hGt
                        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hN
                        exact hN (hAtK.1.1.trans (hXNm.trans hNmEq.symm))
                  subst hJK; simp [Function.signature, hAtK.1.2, hAtK.2]
            have hTriggerFlags :
                (baFnTriggerMask f.name = 5 → decls.contains `ByteArray.copySlice = true) ∧
                (baFnTriggerMask f.name = 4 → decls.contains `ByteArray.mk = true) ∧
                (baFnTriggerMask f.name = 3 → (decls.contains `ByteArray.copySlice ||
                  decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d) = true) ∧
                (baFnTriggerMask f.name = 2 → (decls.contains `ByteArray.copySlice || decls.contains `ByteArray.get) = true) ∧
                (baFnTriggerMask f.name = 1 → (decls.contains `ByteArray.mk || decls.contains `ByteArray.emptyWithCapacity ||
                  decls.contains `ByteArray.copySlice ||
                  decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d) = true) := by
              unfold baFnTriggerMask
              split
              · rename_i hEq; have hCS := hDeclOfExtSel `ByteArray.copySlice (by decide +kernel) (beq_iff_eq.mp hEq ▸ hInSel)
                have hC := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hCS)
                exact ⟨fun _ => hC, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
              · split
                · rename_i _ hEq; have hMk := hDeclOfExtSel `ByteArray.mk (by decide +kernel) (beq_iff_eq.mp hEq ▸ hInSel)
                  have hC := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hMk)
                  exact ⟨fun h => by omega, fun _ => hC, fun h => by omega, fun h => by omega, fun h => by omega⟩
                · split
                  · rename_i _ _ hIn3
                    refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_, fun h => by omega, fun h => by omega⟩
                    have hM3 := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hIn3)
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM3
                    rcases hM3 with hE | hE | hE | hE | hE | hE
                    · have hD := hDeclOfExtSel `ByteArray.usetUInt32LE (by decide +kernel) (hE ▸ hInSel)
                      simp only [hMutOfDecl _ hD (by decide +kernel), Bool.or_true]
                    · have hD := hDeclOfExtSel `ByteArray.usetUInt64LE (by decide +kernel) (hE ▸ hInSel)
                      simp only [hMutOfDecl _ hD (by decide +kernel), Bool.or_true]
                    · have hD := hDeclOfExtSel `ByteArray.pushUInt64LE (by decide +kernel) (hE ▸ hInSel)
                      simp only [hMutOfDecl _ hD (by decide +kernel), Bool.or_true]
                    · have hD := hDeclOfExtSel `ByteArray.push (by decide +kernel) (hE ▸ hInSel)
                      simp only [hMutOfDecl _ hD (by decide +kernel), Bool.or_true]
                    · exact hFlags.2.2.2.2.2.2.2.1 (hIntOfSel _ (by decide +kernel) (hE ▸ hInSel))
                    · exact hFlags.2.2.2.2.2.2.2.2 (hIntOfSel _ (by decide +kernel) (hE ▸ hInSel))
                  · split
                    · rename_i _ _ _ hIn2
                      refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ?_, fun h => by omega⟩
                      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hIn2
                      rcases hIn2 with hE | hE
                      · have hD := hDeclOfExtSel `ByteArray.get (by decide +kernel) (hE ▸ hInSel)
                        simp only [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hD), Bool.or_true]
                      · exact hFlags.2.2.2.2.2.2.1 (hIntOfSel _ (by decide +kernel) (hE ▸ hInSel))
                    · split
                      · rename_i _ _ _ _ hIn1
                        refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ?_⟩
                        have hM1 := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hIn1)
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM1
                        rcases hM1 with hE | hE | hE | hE
                        · have hD := hDeclOfExtSel `ByteArray.emptyWithCapacity (by decide +kernel) (hE ▸ hInSel)
                          simp only [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hD), Bool.or_true, Bool.true_or]
                        · exact hFlags.2.2.2.1 (hIntOfSel _ (by decide +kernel) (hE ▸ hInSel))
                        · exact hFlags.2.2.2.2.1 (hIntOfSel _ (by decide +kernel) (hE ▸ hInSel))
                        · exact hFlags.2.2.2.2.2.1 (hIntOfSel _ (by decide +kernel) (hE ▸ hInSel))
                      · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
            -- Dispatch on `g.name` via `baExtraDepTag g.name`!
            have hAllocOfMask : (baFnTriggerMask f.name == 1 || baFnTriggerMask f.name == 3 ||
                baFnTriggerMask f.name == 4 || baFnTriggerMask f.name == 5) = true →
                (decls.contains `ByteArray.mk || decls.contains `ByteArray.emptyWithCapacity ||
                  decls.contains `ByteArray.copySlice ||
                  decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d) = true := by
              intro hM; simp only [Bool.or_eq_true, beq_iff_eq] at hM
              rcases hM with ((h1 | h3) | h4) | h5
              · exact hTriggerFlags.2.2.2.2 h1
              · have hC := hTriggerFlags.2.2.1 h3; rw [Bool.or_eq_true] at hC
                rcases hC with hA | hB
                · simp only [hA, Bool.or_true, Bool.true_or]
                · simp only [hB, Bool.or_true]
              · simp only [hTriggerFlags.2.1 h4, Bool.true_or]
              · simp only [hTriggerFlags.1 h5, Bool.or_true, Bool.true_or]
            have hIntFound : ∀ nm, nm ∈ selIntNames.toList → g.name = nm →
                mFinal.checkIndex.callSignature? (.declaration g.name) = some g.signature := by
              intro nm hnm hGNm
              obtain ⟨h, hHIn, hHNm, hSigEq⟩ := hFindInt nm hnm
              have hInF : h ∈ mFinal.functions.toList := hAddIn h (by simp only [addedFns, Array.toList_append, List.mem_append]; exact Or.inr hHIn)
              rw [hSigEq g hg.1 hGNm, hGNm, ← hHNm]; exact hFinalSig h hInF
            unfold baExtraDepTag at hCov
            split at hCov
            · rename_i hEq; exact hIntFound _ (hFlags.1 (hAllocOfMask (by simpa [baMaskCoversTag] using hCov))).1 (beq_iff_eq.mp hEq)
            · split at hCov
              · rename_i _ hEq; exact hIntFound _ (hFlags.1 (hAllocOfMask (by simpa [baMaskCoversTag] using hCov))).2.1 (beq_iff_eq.mp hEq)
              · split at hCov
                · rename_i _ _ hEq; exact hIntFound _ (hFlags.1 (hAllocOfMask (by simpa [baMaskCoversTag] using hCov))).2.2 (beq_iff_eq.mp hEq)
                · split at hCov
                  · rename_i _ _ _ hEq
                    have hM : baFnTriggerMask f.name = 2 ∨ baFnTriggerMask f.name = 5 := by
                      simpa [baMaskCoversTag, Bool.or_eq_true, beq_iff_eq] using hCov
                    have hND : (decls.contains `ByteArray.copySlice || decls.contains `ByteArray.get) = true := by
                      rcases hM with h2 | h5
                      · exact hTriggerFlags.2.2.2.1 h2
                      · simp only [hTriggerFlags.1 h5, Bool.true_or]
                    exact hIntFound _ (hFlags.2.1 hND) (beq_iff_eq.mp hEq)
                  · split at hCov
                    · rename_i _ _ _ _ hEq
                      have hM : baFnTriggerMask f.name = 3 ∨ baFnTriggerMask f.name = 5 := by
                        simpa [baMaskCoversTag, Bool.or_eq_true, beq_iff_eq] using hCov
                      have hCP : (decls.contains `ByteArray.copySlice ||
                          decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d) = true := by
                        rcases hM with h3 | h5
                        · exact hTriggerFlags.2.2.1 h3
                        · simp only [hTriggerFlags.1 h5, Bool.true_or]
                      exact hIntFound _ (hFlags.2.2.1 hCP).1 (beq_iff_eq.mp hEq)
                    · split at hCov
                      · rename_i _ _ _ _ _ hEq
                        have hM : baFnTriggerMask f.name = 3 ∨ baFnTriggerMask f.name = 5 := by
                          simpa [baMaskCoversTag, Bool.or_eq_true, beq_iff_eq] using hCov
                        have hCP : (decls.contains `ByteArray.copySlice ||
                            decls.any fun d => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.push].contains d) = true := by
                          rcases hM with h3 | h5
                          · exact hTriggerFlags.2.2.1 h3
                          · simp only [hTriggerFlags.1 h5, Bool.true_or]
                        exact hIntFound _ (hFlags.2.2.1 hCP).2 (beq_iff_eq.mp hEq)
                      · split at hCov
                        · rename_i _ _ _ _ _ _ hEq
                          have hMk : decls.contains `ByteArray.mk = true :=
                            hTriggerFlags.2.1 (by simpa [baMaskCoversTag, beq_iff_eq] using hCov)
                          have hInF := hU8InFinal hMk
                          have hSigU8 : g.signature = ResidentScalarBox.unboxUInt8Function.signature := by
                            rcases hSigMatch with hU | hAny
                            · simp only [Bool.and_eq_true, beq_iff_eq] at hU
                              simp [Function.signature, hU.1.2, hU.2]
                            · exfalso; obtain ⟨k, hk, hAtK⟩ := Array.any_eq_true.mp hAny
                              simp only [Bool.and_eq_true, beq_iff_eq] at hAtK
                              have hO := List.all_eq_true.mp ba_helpers_facts.2.2 _ (Array.getElem_mem_toList hk)
                              simp only [Bool.and_eq_true] at hO
                              have hF := List.all_eq_true.mp ba_helpers_facts.2.1 _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO.1.1.1.1.1))
                              simp only [Bool.and_eq_true, bne_iff_ne] at hF
                              exact hF.2 (hAtK.1.1.trans (beq_iff_eq.mp hEq))
                          rw [beq_iff_eq.mp hEq, hSigU8]
                          exact hFinalSig ResidentScalarBox.unboxUInt8Function hInF
                        · simp [baMaskCoversTag] at hCov
          exact validateFunction_of_checkFnOk (baDepsRefMod f) mFinal f hSp.2.2.2.2.2.1 hSp.2.2.2.2.2.2.1
            (fun _ => by simp [hCore.mem])
            (fun idx k hG => by simp [baDepsRefMod, coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
            (refMod_calls_of_fns (baDepsRefMod f) mFinal rfl (fun g hg => by
              simp only [baDepsRefMod, Array.toList_append, List.mem_append] at hg
              rcases hg with hC | hE
              · exact coreExtRefMod_calls mFinal hCore g hC
              · exact hStubInFinal g hE))
            hSp.2.2.2.2.2.2.2

/-! ## Section 4: `fixedWidthByteArraySuite` (75 Resident Externals) & Flagship Theorems -/

private theorem fw_ba_suite_disjoint_facts :
    (ResidentFixedWidth.externalDeclarations.toList.all fun d =>
      !ResidentByteArray.externalDeclarations.contains d &&
      !ResidentFixedWidth.helperNames.contains d &&
      !ResidentByteArray.helperNames.contains d &&
      (d != `UInt32.decEq) && (d != `panicCore) &&
      (d != ResidentPanicReport.appendName) &&
      (d != ResidentPanicReport.appendBoundsName) &&
      (d != ResidentPanicReport.resetName) &&
      !ResidentNumeric.externalDeclarations.contains d &&
      !ResidentFloat.externalDeclarations.contains d &&
      !ResidentFallback.externalDeclarations.contains d &&
      (plan2AllExtSteps.all fun s' =>
        s' == .fixedWidthAvailable || s' == .byteArraysTrustedAvailable || !(plan2ExtStepDecls s').contains d) &&
      (plan2Batch.toList.all fun st =>
        (rlCallSiteRewritesForStep st).toList.all fun r => r.target != .declaration d)) = true ∧
    (ResidentByteArray.externalDeclarations.toList.all fun d =>
      !ResidentFixedWidth.externalDeclarations.contains d &&
      !ResidentFixedWidth.helperNames.contains d &&
      !ResidentByteArray.helperNames.contains d &&
      (d != `UInt32.decEq) && (d != `panicCore) &&
      (d != ResidentPanicReport.appendName) &&
      (d != ResidentPanicReport.appendBoundsName) &&
      (d != ResidentPanicReport.resetName) &&
      !ResidentNumeric.externalDeclarations.contains d &&
      !ResidentFloat.externalDeclarations.contains d &&
      !ResidentFallback.externalDeclarations.contains d &&
      (plan2AllExtSteps.all fun s' =>
        s' == .fixedWidthAvailable || s' == .byteArraysTrustedAvailable || !(plan2ExtStepDecls s').contains d) &&
      (plan2Batch.toList.all fun st =>
        (rlCallSiteRewritesForStep st).toList.all fun r => r.target != .declaration d)) = true ∧
    (ResidentFixedWidth.helperNames.toList.all fun nm => !ResidentByteArray.helperNames.contains nm) = true ∧
    (ResidentByteArray.helperNames.toList.all fun nm => !ResidentFixedWidth.helperNames.contains nm) = true := by
  rw [fw_helperNames_eq_plain, ba_helperNames_eq_plain]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Composed `ExtFamilySuite` registering `fixedWidthFamily` (63 decls) at
`.fixedWidthAvailable` and `byteArrayFamily` (12 decls) at `.byteArraysTrustedAvailable`
— **75 resident external declarations** covering the full `lean-zip:deflateStored` frontier. -/
def fixedWidthByteArraySuite : ExtFamilySuite where
  familyFor
    | .fixedWidthAvailable => some fixedWidthFamily
    | .byteArraysTrustedAvailable => some byteArrayFamily
    | _ => none
  stepMatches := by
    intro s fam hF
    cases s <;> simp at hF <;> subst hF <;> rfl
  disjDecls := by
    intro s1 s2 fam1 fam2 _ _ hNe hF1 hF2 d hO1
    cases s1 <;> simp at hF1 <;> cases s2 <;> simp at hF2
    · exact absurd rfl hNe
    · subst hF1 hF2
      have hF := List.all_eq_true.mp fw_ba_suite_disjoint_facts.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF
      exact hF.1.1.1.1.1.1.1.1.1.1.1.1
    · subst hF1 hF2
      have hF := List.all_eq_true.mp fw_ba_suite_disjoint_facts.2.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF
      exact hF.1.1.1.1.1.1.1.1.1.1.1.1
    · exact absurd rfl hNe
  disjHelpers := by
    intro s1 s2 fam1 fam2 _ _ hNe hF1 hF2 nm hO1
    apply Or.inl
    cases s1 <;> simp at hF1 <;> cases s2 <;> simp at hF2
    · exact absurd rfl hNe
    · subst hF1 hF2
      have hB := List.all_eq_true.mp fw_ba_suite_disjoint_facts.2.2.1 nm
        (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      cases hC : ResidentByteArray.helperNames.contains nm with
      | false => exact hC
      | true => rw [hC] at hB; cases hB
    · subst hF1 hF2
      have hB := List.all_eq_true.mp fw_ba_suite_disjoint_facts.2.2.2 nm
        (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      cases hC : ResidentFixedWidth.helperNames.contains nm with
      | false => exact hC
      | true => rw [hC] at hB; cases hB
    · exact absurd rfl hNe
  declsDisjHelpers := by
    intro s1 s2 fam1 fam2 _ _ hF1 hF2 d hO1
    cases s1 <;> simp at hF1 <;> cases s2 <;> simp at hF2
    · subst hF1 hF2
      have hF := List.all_eq_true.mp fw_ba_suite_disjoint_facts.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF; exact hF.1.1.1.1.1.1.1.1.1.1.1.2
    · subst hF1 hF2
      have hF := List.all_eq_true.mp fw_ba_suite_disjoint_facts.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF; exact hF.1.1.1.1.1.1.1.1.1.1.2
    · subst hF1 hF2
      have hF := List.all_eq_true.mp fw_ba_suite_disjoint_facts.2.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF; exact hF.1.1.1.1.1.1.1.1.1.1.1.2
    · subst hF1 hF2
      have hF := List.all_eq_true.mp fw_ba_suite_disjoint_facts.2.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO1))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF; exact hF.1.1.1.1.1.1.1.1.1.1.2
  declClean := by
    intro s fam _ hF d hO
    have hCleanOf : ∀ (hAll : (d != `UInt32.decEq) = true ∧ (d != `panicCore) = true ∧
        (d != ResidentPanicReport.appendName) = true ∧ (d != ResidentPanicReport.appendBoundsName) = true ∧
        (d != ResidentPanicReport.resetName) = true ∧
        ResidentNumeric.externalDeclarations.contains d = false ∧
        ResidentFloat.externalDeclarations.contains d = false ∧
        ResidentFallback.externalDeclarations.contains d = false ∧
        (plan2AllExtSteps.all fun s' => s' == .fixedWidthAvailable || s' == .byteArraysTrustedAvailable || !(plan2ExtStepDecls s').contains d) = true ∧
        (plan2Batch.toList.all fun st => (rlCallSiteRewritesForStep st).toList.all fun r => r.target != .declaration d) = true),
        d ≠ `UInt32.decEq ∧ d ≠ `panicCore ∧ d ≠ ResidentPanicReport.appendName ∧
        d ≠ ResidentPanicReport.appendBoundsName ∧ d ≠ ResidentPanicReport.resetName ∧
        d ∉ ResidentNumeric.externalDeclarations.toList ∧
        (s = .floatAvailable ∨ d ∉ ResidentFloat.externalDeclarations.toList) ∧
        d ∉ ResidentFallback.externalDeclarations.toList ∧
        (∀ s' ∈ plan2AllExtSteps, (match s' with | .fixedWidthAvailable => some fixedWidthFamily | .byteArraysTrustedAvailable => some byteArrayFamily | _ => none) = none → d ∉ (plan2ExtStepDecls s').toList) ∧
        (∀ st ∈ plan2Batch.toList, ∀ r ∈ (rlCallSiteRewritesForStep st).toList, InlineCompatible fam d st r) := by
      intro hA
      refine ⟨bne_iff_ne.mp hA.1, bne_iff_ne.mp hA.2.1, bne_iff_ne.mp hA.2.2.1,
        bne_iff_ne.mp hA.2.2.2.1, bne_iff_ne.mp hA.2.2.2.2.1,
        (fun h => by rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)] at hA; cases hA.2.2.2.2.2.1),
        Or.inr (fun h => by rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)] at hA; cases hA.2.2.2.2.2.2.1),
        (fun h => by rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)] at hA; cases hA.2.2.2.2.2.2.2.1),
        (fun s' hs' hNone hIn => ?_),
        (fun st hst r hr he => False.elim (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hA.2.2.2.2.2.2.2.2.2 st hst) r hr) he))⟩
      have hS' := List.all_eq_true.mp hA.2.2.2.2.2.2.2.2.1 s' hs'
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hS'
      rcases hS' with (rfl | rfl) | hNotC
      · simp at hNone
      · simp at hNone
      · rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)] at hNotC; cases hNotC
    cases s <;> simp at hF <;> subst hF
    · have hB := List.all_eq_true.mp fw_ba_suite_disjoint_facts.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB
      exact hCleanOf ⟨hB.1.1.1.1.1.1.1.1.1.2, hB.1.1.1.1.1.1.1.1.2, hB.1.1.1.1.1.1.1.2,
        hB.1.1.1.1.1.1.2, hB.1.1.1.1.1.2, hB.1.1.1.1.2, hB.1.1.1.2, hB.1.1.2, hB.1.2, hB.2⟩
    · have hB := List.all_eq_true.mp fw_ba_suite_disjoint_facts.2.1 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB
      exact hCleanOf ⟨hB.1.1.1.1.1.1.1.1.1.2, hB.1.1.1.1.1.1.1.1.2, hB.1.1.1.1.1.1.1.2,
        hB.1.1.1.1.1.1.2, hB.1.1.1.1.1.2, hB.1.1.1.1.2, hB.1.1.1.2, hB.1.1.2, hB.1.2, hB.2⟩

/-- **Stage 4 Linking Coverage for `ResidentFixedWidth` + `ResidentByteArray` (75 externals):**
Every `Accepted ∧ SupportedEntries` module whose `.extern` declarations belong to
`ResidentFixedWidth.externalDeclarations ∪ ResidentByteArray.externalDeclarations`
and whose lowered runtime ops satisfy `CoreLinkableModule` links cleanly through
`ResidentPanicReport.link`. -/
theorem link_ok_of_fixedWidth_byteArray_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentFixedWidth.externalDeclarations.contains d.name = true ∨
      ResidentByteArray.externalDeclarations.contains d.name = true)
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
    link_ok_of_general_ext_accepted fixedWidthByteArraySuite hAcc hSup hEntriesNd hResExt
      (fun d hd attr hV => by
        rw [fixedWidthByteArraySuite.ownsDecl_iff]
        rcases hExtsInFamily d hd attr hV with hFW | hBA
        · exact ⟨.fixedWidthAvailable, by decide +kernel, fixedWidthFamily, rfl, hFW⟩
        · exact ⟨.byteArraysTrustedAvailable, by decide +kernel, byteArrayFamily, rfl, hBA⟩)
      hCore
  exact ⟨raw, lowered, linked, report, hLow, hTail, hLink, hVal, hMem,
    Array.isEmpty_iff.mp hRtEmp, hImpNone, hImpEmp, hExp⟩

/-- **Stage 4 `compileBinaryArtifact` Coverage for `ResidentFixedWidth` + `ResidentByteArray` (75 externals):**
Every `Accepted ∧ SupportedEntries` module whose `.extern` declarations belong to
`ResidentFixedWidth.externalDeclarations ∪ ResidentByteArray.externalDeclarations`
and whose lowered runtime ops satisfy `CoreLinkableModule` compiles through
`compileBinaryArtifact` to a validated closed binary artifact exporting every `binaryName e`
(or hits the allowed `binaryTooLargeError`). -/
theorem compileBinaryArtifact_ok_of_fixedWidth_byteArray_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentFixedWidth.externalDeclarations.contains d.name = true ∨
      ResidentByteArray.externalDeclarations.contains d.name = true)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      Fir.Compiler.Contract.compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, Fir.Compiler.Contract.compileBinaryArtifact m.program entries =
      .error (Fir.Compiler.Contract.binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_general_ext_accepted fixedWidthByteArraySuite hAcc hSup hEntriesNd hResExt
    (fun d hd attr hV => by
      rw [fixedWidthByteArraySuite.ownsDecl_iff]
      rcases hExtsInFamily d hd attr hV with hFW | hBA
      · exact ⟨.fixedWidthAvailable, by decide +kernel, fixedWidthFamily, rfl, hFW⟩
      · exact ⟨.byteArraysTrustedAvailable, by decide +kernel, byteArrayFamily, rfl, hBA⟩)
    hCore

/-! ## Section 5: Positive Non-Vacuity Regression Witness (Real `.extern` Program) -/

private def extWitnessEmptyDecl : LCNF.Decl .impure := {
  name := `ByteArray.emptyWithCapacity
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`cap⟩, binderName := `cap, type := LCNF.ImpureType.tobject, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def extWitnessSizeDecl : LCNF.Decl .impure := {
  name := `ByteArray.size
  levelParams := []
  type := LCNF.ImpureType.tagged
  params := #[{ fvarId := ⟨`ba⟩, binderName := `ba, type := LCNF.ImpureType.object, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def extWitnessOfNatDecl : LCNF.Decl .impure := {
  name := `UInt32.ofNat
  levelParams := []
  type := LCNF.ImpureType.uint32
  params := #[{ fvarId := ⟨`n⟩, binderName := `n, type := LCNF.ImpureType.tobject, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def extWitnessAddDecl : LCNF.Decl .impure := {
  name := `UInt32.add
  levelParams := []
  type := LCNF.ImpureType.uint32
  params := #[
    { fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.uint32, borrow := false },
    { fvarId := ⟨`y⟩, binderName := `y, type := LCNF.ImpureType.uint32, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def extWitnessMainCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`cap⟩, binderName := `cap, type := LCNF.ImpureType.tobject,
         value := .lit (.nat 4) }
  (.let { fvarId := ⟨`ba⟩, binderName := `ba, type := LCNF.ImpureType.object,
          value := .fap `ByteArray.emptyWithCapacity #[.fvar ⟨`cap⟩] }
  (.let { fvarId := ⟨`sz⟩, binderName := `sz, type := LCNF.ImpureType.tagged,
          value := .fap `ByteArray.size #[.fvar ⟨`ba⟩] }
  (.let { fvarId := ⟨`n⟩, binderName := `n, type := LCNF.ImpureType.uint32,
          value := .fap `UInt32.ofNat #[.fvar ⟨`sz⟩] }
  (.let { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.uint32,
          value := .fap `UInt32.add #[.fvar ⟨`n⟩, .fvar ⟨`x⟩] }
    (.return ⟨`res⟩)))))

private def extWitnessMainDecl : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.uint32
  params := #[{ fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.uint32, borrow := false }]
  value := .code extWitnessMainCode
  inlineAttr? := none }

private def fixedWidthByteArrayWitnessProgram : ImpureProgram :=
  { decls := #[extWitnessEmptyDecl, extWitnessSizeDecl, extWitnessOfNatDecl, extWitnessAddDecl, extWitnessMainDecl] }

private def fixedWidthByteArrayWitnessModule : Spec.Module :=
  Spec.Module.ofProgram fixedWidthByteArrayWitnessProgram (metadata := fun _ => {})

private theorem extWitness_bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem extWitness_bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

/-- **Positive Non-Vacuity Regression Witness (`fixedWidthByteArrayWitness_compiles`):**
Exercises BOTH `ResidentByteArray` (`ByteArray.emptyWithCapacity`, `ByteArray.size`) AND
`ResidentFixedWidth` (`UInt32.ofNat`, `UInt32.add`) in a real `Accepted ∧ Supported`
Impure LCNF program, proving it compiles end-to-end through `ResidentPanicReport.link`
and `compileBinaryArtifact`! -/
theorem fixedWidthByteArrayWitness_compiles {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted fixedWidthByteArrayWitnessModule `main ∧
    (binaryBackend lookupExport).Supported fixedWidthByteArrayWitnessModule.program #[`main] ∧
    (∃ source linked report,
      Fir.Compiler.Contract.lowerWithTailCalls fixedWidthByteArrayWitnessModule.program = .ok source ∧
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
      compileBinaryArtifact fixedWidthByteArrayWitnessModule.program #[`main] = .ok art ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      binaryName `main ∈ art.linked.exports) ∨
     ∃ n, compileBinaryArtifact fixedWidthByteArrayWitnessModule.program #[`main] = .error (binaryTooLargeError n)) := by
  have hHygAll : ∀ d ∈ fixedWidthByteArrayWitnessProgram.decls, ImpureHygiene.declHygienic d = true := by
    intro d hd
    simp only [fixedWidthByteArrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      simp [ImpureHygiene.declHygienic, extWitnessEmptyDecl, extWitnessSizeDecl, extWitnessOfNatDecl,
        extWitnessAddDecl, extWitnessMainDecl, extWitnessMainCode, ImpureHygiene.paramIds,
        ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, extWitness_bindersUnique_go_cons,
        extWitness_bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
        ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
        LCNF.ImpureType.object, LCNF.ImpureType.tobject, LCNF.ImpureType.tagged, LCNF.ImpureType.uint32]
  have hUnref : Unrefined.unrefined fixedWidthByteArrayWitnessModule `main = true := by
    apply Unrefined.unrefined_of_program
    intro d hd p hp
    simp only [fixedWidthByteArrayWitnessModule, Spec.Module.ofProgram, fixedWidthByteArrayWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · simp only [extWitnessEmptyDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
    · simp only [extWitnessSizeDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
    · simp only [extWitnessOfNatDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
    · simp only [extWitnessAddDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    · simp only [extWitnessMainDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
  have hMod : Spec.checkModule .bits32 fixedWidthByteArrayWitnessModule = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC fixedWidthByteArrayWitnessProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; exact hHygAll
      · rw [Array.all_eq_true']; intro d hd
        simp only [fixedWidthByteArrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    simp only [Spec.checkModule, fixedWidthByteArrayWitnessModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [fixedWidthByteArrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hAcc : Accepted fixedWidthByteArrayWitnessModule `main := by
    refine ⟨?_, hUnref⟩
    unfold Spec.checkTier1Wide
    cases h1 : Spec.checkTier1Closures .bits32 fixedWidthByteArrayWitnessModule `main with
    | ok _ => rfl
    | error _ =>
        simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCert : (Spec.RC.certifyClosures true .bits32 fixedWidthByteArrayWitnessModule `main).isOk = true := by
          decide +kernel
        cases hC1 : Spec.RC.certifyClosures true .bits32 fixedWidthByteArrayWitnessModule `main with
        | ok _ => rfl
        | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
  have hWasmSup : Fir.Wasm.WasmSupported fixedWidthByteArrayWitnessProgram := by
    unfold Fir.Wasm.WasmSupported Fir.Wasm.supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    have hH := hHygAll d hd
    simp only [fixedWidthByteArrayWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
  have hSupEntries : SupportedEntries fixedWidthByteArrayWitnessModule.program #[`main] := by
    refine ⟨hWasmSup, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he; subst he
    exact ⟨extWitnessMainDecl, by simp [fixedWidthByteArrayWitnessModule, Spec.Module.ofProgram, fixedWidthByteArrayWitnessProgram], rfl, _, rfl⟩
  have hResExt : ∀ d ∈ fixedWidthByteArrayWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr → Fir.Compiler.Contract.residentExtern d = true := by
    intro d hd attr hV
    simp only [fixedWidthByteArrayWitnessModule, Spec.Module.ofProgram, fixedWidthByteArrayWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · cases hV
  have hExtsInFamily : ∀ d ∈ fixedWidthByteArrayWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr →
      ResidentFixedWidth.externalDeclarations.contains d.name = true ∨
      ResidentByteArray.externalDeclarations.contains d.name = true := by
    intro d hd attr hV
    simp only [fixedWidthByteArrayWitnessModule, Spec.Module.ofProgram, fixedWidthByteArrayWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by decide +kernel)
    · exact Or.inr (by decide +kernel)
    · exact Or.inl (by decide +kernel)
    · exact Or.inl (by decide +kernel)
    · cases hV
  have hEntriesNd : (#[`main] : Array Name).toList.Nodup := by decide +kernel
  have hCore : ∀ raw, Fir.Wasm.lower fixedWidthByteArrayWitnessProgram = .ok raw → CoreLinkableModule raw := by
    intro raw hLow
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff] at hLow
    obtain ⟨declared, externals, hDeclOk, _, _, _, hRawMod⟩ := hLow
    have hCN : Fir.Wasm.cachedDeclarationNames fixedWidthByteArrayWitnessProgram = #[] := by
      decide +kernel
    rw [hCN] at hDeclOk
    -- Exact lowered `mainFn`
    have hAbiObj : Fir.Wasm.checkedAbiKind LCNF.ImpureType.object = .ok .object := rfl
    have hAbiTObj : Fir.Wasm.checkedAbiKind LCNF.ImpureType.tobject = .ok .tobject := rfl
    have hAbiTag : Fir.Wasm.checkedAbiKind LCNF.ImpureType.tagged = .ok .tagged := rfl
    have hAbiU32 : Fir.Wasm.checkedAbiKind LCNF.ImpureType.uint32 = .ok .uint32 := rfl
    let mainFn : Function := {
      name := `main, params := #[(⟨`x⟩, .uint32)], results := #[.uint32]
      locals := #[(⟨`cap⟩, .tobject), (⟨`ba⟩, .object), (⟨`sz⟩, .tagged), (⟨`n⟩, .uint32), (⟨`res⟩, .uint32)]
      body := [
        .call (.runtime (.literal (.nat 4) .tobject)), .localSet ⟨`cap⟩,
        .localGet ⟨`cap⟩, .call (.declaration `ByteArray.emptyWithCapacity), .localSet ⟨`ba⟩,
        .localGet ⟨`ba⟩, .call (.declaration `ByteArray.size), .localSet ⟨`sz⟩,
        .localGet ⟨`sz⟩, .call (.declaration `UInt32.ofNat), .localSet ⟨`n⟩,
        .localGet ⟨`n⟩, .localGet ⟨`x⟩, .call (.declaration `UInt32.add), .localSet ⟨`res⟩,
        .localGet ⟨`res⟩, .ret] }
    have hMainOk : Fir.Wasm.lowerDeclWithClosureCandidates fixedWidthByteArrayWitnessProgram #[] none extWitnessMainDecl =
        .ok (some mainFn) := by
      have hP : Fir.Wasm.addDeclarationParams fixedWidthByteArrayWitnessProgram extWitnessMainDecl = .ok [(⟨`x⟩, .uint32)] := by
        simp [Fir.Wasm.addDeclarationParams, extWitnessMainDecl, Fir.Wasm.insertLocal,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      have hL : Fir.Wasm.collectLocals [] extWitnessMainCode =
          .ok [(⟨`res⟩, .uint32), (⟨`n⟩, .uint32), (⟨`sz⟩, .tagged), (⟨`ba⟩, .object), (⟨`cap⟩, .tobject)] := by
        simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions, Fir.Wasm.applyLocalKindInsertions,
          Fir.Wasm.letValueKind, extWitnessMainCode, hAbiObj, hAbiTObj, hAbiTag, hAbiU32,
          Fir.Wasm.insertLocal, Bind.bind, Except.bind, pure, Except.pure]
      have hFind1 : fixedWidthByteArrayWitnessProgram.findDecl? `ByteArray.emptyWithCapacity = some extWitnessEmptyDecl := rfl
      have hFind2 : fixedWidthByteArrayWitnessProgram.findDecl? `ByteArray.size = some extWitnessSizeDecl := rfl
      have hFind3 : fixedWidthByteArrayWitnessProgram.findDecl? `UInt32.ofNat = some extWitnessOfNatDecl := rfl
      have hFind4 : fixedWidthByteArrayWitnessProgram.findDecl? `UInt32.add = some extWitnessAddDecl := rfl
      have hEff1 : Fir.Wasm.effectiveDeclarationResultKind? extWitnessEmptyDecl = some .object := rfl
      have hEff2 : Fir.Wasm.effectiveDeclarationResultKind? extWitnessSizeDecl = some .tagged := rfl
      have hEff3 : Fir.Wasm.effectiveDeclarationResultKind? extWitnessOfNatDecl = some .uint32 := rfl
      have hEff4 : Fir.Wasm.effectiveDeclarationResultKind? extWitnessAddDecl = some .uint32 := rfl
      have hRL : Fir.Wasm.refineNamedCallLocalKinds fixedWidthByteArrayWitnessProgram
          [(⟨`res⟩, .uint32), (⟨`n⟩, .uint32), (⟨`sz⟩, .tagged), (⟨`ba⟩, .object), (⟨`cap⟩, .tobject)]
          extWitnessMainCode =
          .ok [(⟨`res⟩, .uint32), (⟨`n⟩, .uint32), (⟨`sz⟩, .tagged), (⟨`ba⟩, .object), (⟨`cap⟩, .tobject)] := by
        simp [Fir.Wasm.refineNamedCallLocalKinds, Fir.Wasm.collectEffectiveLocalKindUpdates,
          Fir.Wasm.applyEffectiveLocalKindUpdates, Fir.Wasm.effectiveLetValueKind, extWitnessMainCode,
          Fir.Wasm.letValueKind, hAbiObj, hAbiTObj, hAbiTag, hAbiU32,
          hFind1, hFind2, hFind3, hFind4, hEff1, hEff2, hEff3, hEff4, AbiKind.leanCompatible,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      let mainCtx : Fir.Wasm.Context := {
        program := fixedWidthByteArrayWitnessProgram
        localKinds := [(⟨`x⟩, .uint32), (⟨`cap⟩, .tobject), (⟨`ba⟩, .object), (⟨`sz⟩, .tagged), (⟨`n⟩, .uint32), (⟨`res⟩, .uint32)]
        cachedDeclarations := #[]
        closureCandidates? := none }
      have hCode : Fir.Wasm.compileCode mainCtx extWitnessMainCode = .ok mainFn.body := by
        unfold extWitnessMainCode
        have hV1 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`cap⟩, binderName := `cap, type := LCNF.ImpureType.tobject, value := .lit (.nat 4) } =
            .ok [.call (.runtime (.literal (.nat 4) .tobject))] := rfl
        have hV2 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`ba⟩, binderName := `ba, type := LCNF.ImpureType.object,
              value := .fap `ByteArray.emptyWithCapacity #[.fvar ⟨`cap⟩] } =
            .ok [.localGet ⟨`cap⟩, .call (.declaration `ByteArray.emptyWithCapacity)] := by
          unfold Fir.Wasm.compileLetValue Fir.Wasm.compileDeclarationArguments
          dsimp only [mainCtx]; rw [hFind1]
          simp only [extWitnessEmptyDecl, ← Array.foldlM_toList, Array.toList_zip,
            List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil]
          rfl
        have hV3 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`sz⟩, binderName := `sz, type := LCNF.ImpureType.tagged,
              value := .fap `ByteArray.size #[.fvar ⟨`ba⟩] } =
            .ok [.localGet ⟨`ba⟩, .call (.declaration `ByteArray.size)] := by
          unfold Fir.Wasm.compileLetValue Fir.Wasm.compileDeclarationArguments
          dsimp only [mainCtx]; rw [hFind2]
          simp only [extWitnessSizeDecl, ← Array.foldlM_toList, Array.toList_zip,
            List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil]
          rfl
        have hV4 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`n⟩, binderName := `n, type := LCNF.ImpureType.uint32,
              value := .fap `UInt32.ofNat #[.fvar ⟨`sz⟩] } =
            .ok [.localGet ⟨`sz⟩, .call (.declaration `UInt32.ofNat)] := by
          unfold Fir.Wasm.compileLetValue Fir.Wasm.compileDeclarationArguments
          dsimp only [mainCtx]; rw [hFind3]
          simp only [extWitnessOfNatDecl, ← Array.foldlM_toList, Array.toList_zip,
            List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil]
          rfl
        have hV5 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.uint32,
              value := .fap `UInt32.add #[.fvar ⟨`n⟩, .fvar ⟨`x⟩] } =
            .ok [.localGet ⟨`n⟩, .localGet ⟨`x⟩, .call (.declaration `UInt32.add)] := by
          unfold Fir.Wasm.compileLetValue Fir.Wasm.compileDeclarationArguments
          dsimp only [mainCtx]; rw [hFind4]
          simp only [extWitnessAddDecl, ← Array.foldlM_toList, Array.toList_zip,
            List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil]
          rfl
        have hRet : Fir.Wasm.compileCode mainCtx (.return ⟨`res⟩) = .ok [.localGet ⟨`res⟩, .ret] :=
          Fir.Wasm.compileCode_return rfl
        have h1 := Fir.Wasm.compileCode_let hV1
          (Fir.Wasm.compileCode_let hV2
            (Fir.Wasm.compileCode_let hV3
              (Fir.Wasm.compileCode_let hV4
                (Fir.Wasm.compileCode_let hV5 hRet))))
        simpa [mainFn, List.append_assoc] using h1
      unfold Fir.Wasm.lowerDeclWithClosureCandidates
      rw [show extWitnessMainDecl.value = .code extWitnessMainCode from rfl]
      simp only [hP, hL, hRL, Bind.bind, Except.bind, pure, Except.pure,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      dsimp only [mainCtx] at hCode
      rw [hCode]; rfl
    have hDeclEq : declared = #[mainFn] := by
      have hDecls : fixedWidthByteArrayWitnessProgram.decls.toList =
          [extWitnessEmptyDecl, extWitnessSizeDecl, extWitnessOfNatDecl, extWitnessAddDecl, extWitnessMainDecl] := rfl
      have hCalc : fixedWidthByteArrayWitnessProgram.decls.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates fixedWidthByteArrayWitnessProgram #[] none) = .ok #[mainFn] := by
        rw [← Array.toArray_toList (xs := fixedWidthByteArrayWitnessProgram.decls), List.filterMapM_toArray, hDecls]
        simp only [List.filterMapM_cons, List.filterMapM_nil,
          show Fir.Wasm.lowerDeclWithClosureCandidates fixedWidthByteArrayWitnessProgram #[] none extWitnessEmptyDecl = .ok none from rfl,
          show Fir.Wasm.lowerDeclWithClosureCandidates fixedWidthByteArrayWitnessProgram #[] none extWitnessSizeDecl = .ok none from rfl,
          show Fir.Wasm.lowerDeclWithClosureCandidates fixedWidthByteArrayWitnessProgram #[] none extWitnessOfNatDecl = .ok none from rfl,
          show Fir.Wasm.lowerDeclWithClosureCandidates fixedWidthByteArrayWitnessProgram #[] none extWitnessAddDecl = .ok none from rfl,
          hMainOk, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      dsimp only [Option.map] at hDeclOk
      exact Except.ok.inj (hDeclOk.symm.trans hCalc)
    subst hDeclEq
    have hAppliedEmpty : Fir.Wasm.applyFunctions fixedWidthByteArrayWitnessProgram fixedWidthByteArrayWitnessProgram.decls #[mainFn] = #[] := by
      unfold Fir.Wasm.applyFunctions
      have hCnt : (#[mainFn]).foldl (init := 0) (fun n f => max n (Instruction.applyCountCode f.body)) = 0 := by
        change max 0 (Instruction.applyCountCode mainFn.body) = 0
        have : Instruction.applyCountCode mainFn.body = 0 := by decide +kernel
        simp [this]
      rw [hCnt]; simp [Array.range]
    have hOpsEq : collectRuntimeOps #[mainFn] = #[.literal (.nat 4) .tobject] := by
      apply Array.ext'
      have hNd := (collectRuntimeOps_nodup_and_mem #[mainFn]).1
      have hLitIn : RuntimeOp.literal (.nat 4) .tobject ∈ (collectRuntimeOps #[mainFn]).toList :=
        (collectRuntimeOps_nodup_and_mem #[mainFn]).2 _ |>.mpr
          ⟨mainFn, by simp, .call (.runtime (.literal (.nat 4) .tobject)), by simp [mainFn], by simp [HasRuntimeOpInstr]⟩
      have hOpOnly : ∀ op ∈ (collectRuntimeOps #[mainFn]).toList, op = .literal (.nat 4) .tobject := by
        intro op hop
        obtain ⟨f, hf, x, hx, hH⟩ := (collectRuntimeOps_nodup_and_mem #[mainFn]).2 op |>.mp hop
        simp only [List.mem_singleton] at hf; subst hf
        simp only [mainFn, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [HasRuntimeOpInstr] at hH
        exact hH
      cases hL : (collectRuntimeOps #[mainFn]).toList with
      | nil => rw [hL] at hLitIn; cases hLitIn
      | cons x xs =>
          have hx := hOpOnly x (by rw [hL]; exact List.mem_cons_self)
          subst hx
          cases xs with
          | nil => rfl
          | cons y ys =>
              have hy := hOpOnly y (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              subst hy
              rw [hL, List.nodup_cons] at hNd
              exact absurd List.mem_cons_self hNd.1
    rw [hRawMod]
    dsimp only [Option.map, Option.getD]
    rw [Fir.Wasm.loweredModule, hAppliedEmpty, Array.append_empty, hOpsEq, hCN, Fir.Wasm.addDeclaredCacheOps_empty]
    dsimp only
    refine ⟨fun op hop => ?_,
      (by change (Fir.Wasm.collectClosureDispatch #[.literal (.nat 4) .tobject]).size < UInt32.size; decide +kernel),
      (by change (Fir.Wasm.collectClosureDescriptors #[.literal (.nat 4) .tobject]).size < UInt32.size; decide +kernel),
      fun d hd => by
        change d ∈ Fir.Wasm.collectClosureDescriptors #[.literal (.nat 4) .tobject] at hd
        simp [Fir.Wasm.collectClosureDescriptors, RuntimeOp.closureDescriptor?] at hd⟩
    simp only [List.mem_toArray, List.mem_singleton] at hop; subst hop
    exact ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨_, lowered, linked, report, _, hTail, hLink, hVal, hMem, hRtEmpty, _, hImpEmpty, hExp⟩ :=
    link_ok_of_fixedWidth_byteArray_accepted hAcc (validatedEntries_of_supported hSupEntries) hEntriesNd hResExt hExtsInFamily hCore
  have hComp := compileBinaryArtifact_ok_of_fixedWidth_byteArray_accepted hAcc (validatedEntries_of_supported hSupEntries) hEntriesNd hResExt hExtsInFamily hCore
  refine ⟨hAcc, ?_, ⟨lowered, linked, report, hTail, hLink, hVal, hMem, hImpEmpty, hRtEmpty, hExp `main (by simp)⟩, ?_⟩
  · exact ⟨validatedEntries_of_supported hSupEntries, hResExt⟩
  · rcases hComp with ⟨art, hC, _, _, _, _, hSz, hE⟩ | hTL
    · exact Or.inl ⟨art, hC, hSz, hE `main (by simp)⟩
    · exact Or.inr hTL

end Fir.Compiler.LinkCoverageGeneral
