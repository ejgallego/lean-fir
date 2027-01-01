import Fir.Compiler.LinkCoverage.ExtFixedWidthByteArray

/-! # Out-of-line String operations in the resident linker -/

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

namespace StringCoverage

open Lean Elab Command in
local elab "open_priv_str " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_str Fir.Compiler.LinkCoverage.ExtNames Fir.Compiler.LinkCoverageGeneral.ExtNames.escapePart_false_of_all as escapePart_false_of_all
open_priv_str Fir.Compiler.LinkCoverage.ExtNames Fir.Compiler.LinkCoverageGeneral.ExtNames.rawSubstr_toSlice_all as rawSubstr_toSlice_all
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.rewriteInstruction as rsRewriteInstr
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.internalizeSelected as rsInternalizeSelected
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.rewriteFunction as rsRewriteFn
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.implementationHelperNames as implNames
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.checkPrerequisites as checkPrereqs
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.checkUnreserved as checkUnreserved
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.sourceProviderCompatible as compatible
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.functionSignature as fnSig
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.stringDecisionFunction as stringDecision
open_priv_str Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.extractAliasFunction as extractAlias


/- String helpers have up to five name components. Resolve the name once
before checking a helper's body, including calls to other String helpers. -/
def good : Name → Bool
  | .str p s => s != "" && isIdFirst s.front && s.toList.all isIdRest &&
      (p == .anonymous || good p)
  | _ => false

private def dotted : Name → String
  | .str .anonymous s => s
  | .str p s => dotted p ++ "." ++ s
  | _ => ""

def plain (d : Name) : Name :=
  .mkSimple ("fir_ext_" ++ String.ofList ((dotted d).toList.map fun c => if c == '.' then '_' else c))

private theorem render {d : Name} (h : good d = true) (esc : Bool) :
    Name.toStringWithSep "." esc d = dotted d := by
  induction d with
  | anonymous | num => cases h
  | str p s ih =>
    simp only [good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    have e := escapePart_false_of_all h.1.1.1 h.1.1.2
      (rawSubstr_toSlice_all (sub := s.toRawSubstring.drop 1) h.1.2)
    cases p with
    | anonymous => cases esc <;> simp [Name.toStringWithSep, nameMaybeEscape, dotted, e]
    | num => simp [good] at h
    | str p t =>
      have recEq := ih (h.2.resolve_left (by simp))
      cases esc <;> simp only [Name.toStringWithSep, nameMaybeEscape, dotted, e, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Option.getD_some] at recEq ⊢ <;> rw [recEq]

theorem rendered {d : Name} (h : good d = true) :
    Name.mkSimple s!"fir_ext_{d.toString.replace "." "_"}" = plain d := by
  have eq : d.toString = dotted d := by
    unfold Name.toString Name.toStringWithToken
    exact render h _
  rw [eq, Fir.Compiler.LinkCoverageGeneral.ExtNames.string_replace_dot_underscore]
  rfl

private theorem str_externalName_eq_plain {d : Name}
    (hd : d ∈ ResidentString.availableExternalDeclarations.toList) :
    ResidentString.externalName d = plain d :=
  rendered (List.all_eq_true.mp (by decide +kernel :
    ResidentString.availableExternalDeclarations.toList.all good = true) d hd)

private def allStringFns := ResidentString.internalFunctions ++ ResidentString.externalFunctions

private def strFnDeclOrder : Array Name := #[
  `String.Internal.pushn, `String.Internal.append, `String.Internal.length, `String.Internal.posOf,
  `String.Internal.offsetOfPos, `String.utf8ByteSize, `String.Internal.extract, `String.Internal.next,
  `String.append, `String.push, `String.length, `String.Pos.next, `String.decodeChar, `String.ofList,
  `String.compare, `String.decEq, `String.decidableLT, `USize.repr, `String.Pos.Raw.prev,
  `String.Pos.Raw.get, `String.Pos.Raw.extract, `String.Pos.Raw.next, `String.getUTF8Byte,
  `String.extract, `String.Pos.Raw.isValid, `String.Internal.contains, `String.Slice.Pattern.Internal.memcmpStr]

private def internalNames := ResidentString.internalFunctions.map (·.name)

def strPlainHelperNames : Array Name :=
  ResidentString.internalHelperNames ++ ResidentString.availableExternalDeclarations.map plain

private def strPlainFnNames := strFnDeclOrder.map plain

theorem str_helperNames_eq_plain :
    ResidentString.helperNames = strPlainHelperNames := by
  apply Array.ext'
  simp only [ResidentString.helperNames, ResidentString.availableExternalHelperNames,
    strPlainHelperNames, Array.toList_append, Array.toList_map]
  congr 1
  exact List.map_congr_left fun d hd => str_externalName_eq_plain hd

private theorem str_fn_names_eq_plain :
    (ResidentString.externalFunctions.map (·.name)).toList = strPlainFnNames.toList := by
  have hRaw : ResidentString.externalFunctions.toList.map (·.name) =
        strFnDeclOrder.toList.map ResidentString.externalName := rfl
  have hOrdSub : strFnDeclOrder.toList.all (fun d => ResidentString.availableExternalDeclarations.contains d) = true := by
    decide +kernel
  rw [Array.toList_map, hRaw, strPlainFnNames, Array.toList_map]
  exact List.map_congr_left fun d hd =>
    str_externalName_eq_plain (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (List.all_eq_true.mp hOrdSub d hd)))

private theorem str_decls_facts :
    ResidentString.availableExternalDeclarations.toList.Nodup ∧
    (ResidentString.availableExternalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentString.expectedSignature? d) &&
      (match ResidentString.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match ResidentString.externalFunctions.find? (·.name == ResidentString.externalName d) with
              | some h => h.signature == sig
              | none => false)
        | none => false) &&
      ResidentString.helperNames.contains (ResidentString.externalName d) &&
      (ResidentString.externalName d != d)) = true := by
  have hNd : ResidentString.availableExternalDeclarations.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hFnNd : strPlainFnNames.toList.Nodup := of_decide_eq_true (by decide +kernel)
  have hDeclCheck : (ResidentString.availableExternalDeclarations.toList.all fun d =>
      decide (coreFamilyOfName d = 0) &&
      (d != rlRewriteProbeName) &&
      (d != ResidentRuntime.getObjTagNatDeclaration) &&
      !isFirSimpleName d &&
      (ResidentLinker.residentSignature? d == ResidentString.expectedSignature? d) &&
      (match ResidentString.expectedSignature? d with
        | some sig => !sig.params.isEmpty &&
            Fir.Wasm.kindsRefine sig.results sig.results &&
            (match strPlainFnNames.findIdx? (· == plain d) with
              | some k => ResidentString.externalFunctions[k]!.signature == sig
              | none => false)
        | none => false) &&
      strPlainHelperNames.contains (plain d) &&
      (plain d != d)) = true := by
    decide +kernel
  refine ⟨hNd, ?_⟩
  rw [List.all_eq_true]; intro d hd
  have hD := List.all_eq_true.mp hDeclCheck d hd
  simp only [Bool.and_eq_true] at hD
  have hExtEq := str_externalName_eq_plain hd
  rw [str_helperNames_eq_plain, hExtEq]
  simp only [Bool.and_eq_true, hD.1.1.1.1.1.1.1, hD.1.1.1.1.1.1.2, hD.1.1.1.1.1.2, hD.1.1.1.1.2,
    hD.1.1.1.2, hD.1.2, hD.2, and_true, true_and]
  have hSig := hD.1.1.2
  cases hES : ResidentString.expectedSignature? d with
  | none => rw [hES] at hSig; cases hSig
  | some sig =>
      rw [hES] at hSig; simp only [Bool.and_eq_true] at hSig
      cases hIdx : strPlainFnNames.findIdx? (· == plain d) with
      | none => rw [hIdx] at hSig; cases hSig.2
      | some k =>
          rw [hIdx] at hSig
          have hkPlain : k < strPlainFnNames.size := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact this.1
          have hAtPlain : strPlainFnNames[k] = plain d := by
            have := Array.findIdx?_eq_some_iff_getElem.mp hIdx; exact beq_iff_eq.mp this.2.1
          have hkFn : k < ResidentString.externalFunctions.size := by
            have hSz := congrArg List.length str_fn_names_eq_plain
            simp only [Array.toList_map, List.length_map, Array.length_toList] at hSz; omega
          have hNmAt : ResidentString.externalFunctions[k].name = plain d := by
            have hE := congrArg (fun l => l[k]?) str_fn_names_eq_plain
            simp only [Array.toList_map, List.getElem?_map, Array.getElem?_toList,
              Array.getElem?_eq_getElem hkFn, Option.map_some,
              Array.getElem?_eq_getElem hkPlain, hAtPlain] at hE
            exact Option.some.inj hE
          have hFind : ResidentString.externalFunctions.find? (·.name == plain d) =
              some ResidentString.externalFunctions[k] := by
            rw [← Array.find?_toList, ← hNmAt]
            have hNdF : (ResidentString.externalFunctions.toList.map (·.name)).Nodup := by
              rw [← Array.toList_map, str_fn_names_eq_plain]; exact hFnNd
            have h1 := list_find?_of_map_nodup (·.name) ResidentString.externalFunctions.toList hNdF k (by simpa using hkFn)
            simp only [Array.getElem_toList] at h1
            exact h1
          rw [hFind]
          have hSigEq := hSig.2
          dsimp only at hSigEq
          rw [getElem!_pos ResidentString.externalFunctions k hkFn] at hSigEq
          simp only [Bool.and_eq_true, hSig.1.1, hSig.1.2, hSigEq, and_self]

private theorem bigAdd : ResidentBigNumeric.externalName `Nat.add = `fir_big_ext_Nat_add := by
  unfold ResidentBigNumeric.externalName
  rw [ExtNames.name_toString_twoPart (a := "Nat") (b := "add") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ExtNames.string_replace_dot_underscore]
  rfl

private theorem bigSub : ResidentBigNumeric.externalName `Nat.sub = `fir_big_ext_Nat_sub := by
  unfold ResidentBigNumeric.externalName
  rw [ExtNames.name_toString_twoPart (a := "Nat") (b := "sub") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ExtNames.string_replace_dot_underscore]
  rfl

/-- Evaluate the actual String bodies with the compiler's rendered names.
The only changes below are rewrites by proved name equalities. -/
local macro "check_string_inventory" : tactic => `(tactic| (
  simp only [allStringFns,
    ResidentString.externalFunctions,
    bigAdd,
    bigSub,
    extractAlias,
    stringDecision,
    ResidentString.pushnFunction,
    ResidentString.appendFunction,
    ResidentString.lengthFunction,
    ResidentString.posOfFunction,
    ResidentString.offsetOfPosFunction,
    ResidentString.utf8ByteSizeFunction,
    ResidentString.extractFunction,
    ResidentString.nextFunction,
    ResidentString.publicAppendFunction,
    ResidentString.publicPushFunction,
    ResidentString.publicLengthFunction,
    ResidentString.positionNextFunction,
    ResidentString.decodeCharFunction,
    ResidentString.ofListFunction,
    ResidentString.stringCompareFunction,
    ResidentString.stringDecEqFunction,
    ResidentString.stringDecidableLTFunction,
    ResidentString.usizeReprFunction,
    ResidentString.rawPrevFunction,
    ResidentString.rawGetFunction,
    ResidentString.rawExtractFunction,
    ResidentString.rawNextFunction,
    ResidentString.getUTF8ByteFunction,
    ResidentString.publicExtractFunction,
    ResidentString.rawIsValidFunction,
    ResidentString.containsFunction,
    ResidentString.memcmpStrFunction,
    (show ResidentString.externalName `String.Internal.pushn = plain `String.Internal.pushn from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Internal.append = plain `String.Internal.append from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Internal.length = plain `String.Internal.length from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Internal.posOf = plain `String.Internal.posOf from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Internal.offsetOfPos = plain `String.Internal.offsetOfPos from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.utf8ByteSize = plain `String.utf8ByteSize from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Internal.extract = plain `String.Internal.extract from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Internal.next = plain `String.Internal.next from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.append = plain `String.append from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.push = plain `String.push from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.length = plain `String.length from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Pos.next = plain `String.Pos.next from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.decodeChar = plain `String.decodeChar from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.ofList = plain `String.ofList from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.compare = plain `String.compare from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.decEq = plain `String.decEq from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.decidableLT = plain `String.decidableLT from rendered (by decide +kernel)),
    (show ResidentString.externalName `USize.repr = plain `USize.repr from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Pos.Raw.prev = plain `String.Pos.Raw.prev from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Pos.Raw.get = plain `String.Pos.Raw.get from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Pos.Raw.extract = plain `String.Pos.Raw.extract from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Pos.Raw.next = plain `String.Pos.Raw.next from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.getUTF8Byte = plain `String.getUTF8Byte from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.extract = plain `String.extract from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Pos.Raw.isValid = plain `String.Pos.Raw.isValid from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Internal.contains = plain `String.Internal.contains from rendered (by decide +kernel)),
    (show ResidentString.externalName `String.Slice.Pattern.Internal.memcmpStr = plain `String.Slice.Pattern.Internal.memcmpStr from rendered (by decide +kernel))]
  decide +kernel))

private theorem str_helpers_facts :
    (allStringFns.map (·.name)).toList.Nodup ∧
    (ResidentString.helperNames.toList.all fun nm =>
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
      (nm != ResidentScalarBox.unboxUInt32Name)) = true ∧
    (allStringFns.toList.all fun f =>
      ResidentString.helperNames.contains f.name &&
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
  have hPlainProps : (strPlainHelperNames.toList.all fun nm =>
      decide (coreFamilyOfName nm = 0) &&
      (nm != rlRewriteProbeName) &&
      (nm != `fir_ext_panicCore) &&
      (nm != ResidentPanicReport.appendName) &&
      (nm != ResidentPanicReport.appendBoundsName) &&
      (nm != ResidentPanicReport.resetName) &&
      (nm != `fir_ext_Array_get!InternalBorrowed) &&
      (nm != `fir_ext_Array_get!Internal) &&
      (nm != `fir_ext_Array_set!) &&
      (nm != ResidentScalarBox.unboxUInt32Name) &&
      (match nm with
        | .str .anonymous s => (s != "") && isIdFirst s.front && s.toList.all isIdRest && (s.toList.take 4 == ['f', 'i', 'r', '_'])
        | _ => false)) = true := by
    decide +kernel
  have hFnBody : (allStringFns.toList.all fun f =>
      f.body.all noRuntimeOpBool &&
      f.body.all noGlobalAccessBool &&
      callsAllFirInstr.callsAllFirList f.body &&
      decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
      decide ((collectLabels f.body).map (·.name)).Nodup) = true := by
    check_string_inventory
  have hFnInPlain : (internalNames ++ strPlainFnNames).toList.all (fun nm => strPlainHelperNames.contains nm) = true := by
    decide +kernel
  have namesEq : (allStringFns.map (·.name)).toList = (internalNames ++ strPlainFnNames).toList := by
    rw [allStringFns, Array.map_append, Array.toList_append, str_fn_names_eq_plain, Array.toList_append]
    rfl
  refine ⟨by rw [namesEq]; exact of_decide_eq_true (by decide +kernel), ?_, ?_⟩
  · rw [str_helperNames_eq_plain, List.all_eq_true]; intro nm hnm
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
    have hInHelp : ResidentString.helperNames.contains f.name = true := by
      rw [str_helperNames_eq_plain]
      exact List.all_eq_true.mp hFnInPlain f.name (by
        rw [← namesEq, Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
    simp only [Bool.and_eq_true] at hB ⊢
    exact ⟨⟨⟨⟨⟨hInHelp, hB.1.1.1.1⟩, hB.1.1.1.2⟩, hB.1.1.2⟩, hB.1.2⟩, hB.2⟩

private theorem unboxUInt32_facts :
    ResidentScalarBox.unboxUInt32Function.body.all noRuntimeOpBool = true ∧
    ResidentScalarBox.unboxUInt32Function.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList ResidentScalarBox.unboxUInt32Function.body = true ∧
    ((ResidentScalarBox.unboxUInt32Function.params ++ ResidentScalarBox.unboxUInt32Function.locals).map (·.fst.name)).toList.Nodup ∧
    ((collectLabels ResidentScalarBox.unboxUInt32Function.body).map (·.name)).Nodup ∧
    checkFnOk coreExtRefMod ResidentScalarBox.unboxUInt32Function = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    of_decide_eq_true (by decide +kernel), of_decide_eq_true (by decide +kernel), by decide +kernel⟩



private theorem addWhen (xs : Array Name) (n k : Name) (c : Bool) :
    n ∈ (if c then Fir.Wasm.addUnique xs k else xs).toList ↔
      n ∈ xs.toList ∨ c = true ∧ n = k := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, false_and, or_false, true_and, addUnique_mem_iff]

/-- Every wrapper adds at most one external implementation. Those
implementations use only the internal helpers and the numeric core. -/
private def optional (c : Bool) (x : Name) : List Name := if c then [x] else []

private theorem mem_optional (c : Bool) (x n : Name) :
    n ∈ optional c x ↔ c = true ∧ n = x := by cases c <;> simp [optional]

private def needs (n : Name) : List Name :=
  optional (n == plain `String.append) (plain `String.Internal.append) ++
  optional (n == plain `String.push) (plain `String.Internal.pushn) ++
  optional (n == plain `String.length) (plain `String.Internal.length) ++
  optional (n == plain `String.decEq || n == plain `String.decidableLT) (plain `String.compare) ++
  optional (n == plain `String.Pos.next || n == plain `String.Pos.Raw.next) (plain `String.Internal.next) ++
  optional (n == plain `String.Pos.Raw.extract || n == plain `String.extract) (plain `String.Internal.extract) ++
  optional (n == plain `String.Pos.Raw.get) (plain `String.decodeChar)

set_option maxHeartbeats 1000000 in
private theorem completion (ds : Array Name)
    (sub : ∀ d ∈ ds.toList, ResidentString.availableExternalDeclarations.contains d = true)
    (n : Name) :
    n ∈ (implNames ds).toList ↔
      ∃ d ∈ ds.toList, n = plain d ∨ n ∈ needs (plain d) := by
  have eq : ds.toList.map ResidentString.externalName = ds.toList.map plain :=
    List.map_congr_left fun d hd =>
      str_externalName_eq_plain (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (sub d hd)))
  have facts : (ResidentString.availableExternalDeclarations.toList.all fun d =>
      needs (plain d) == (
        optional (d == `String.append) (plain `String.Internal.append) ++
        optional (d == `String.push) (plain `String.Internal.pushn) ++
        optional (d == `String.length) (plain `String.Internal.length) ++
        optional (d == `String.decEq || d == `String.decidableLT) (plain `String.compare) ++
        optional (d == `String.Pos.next || d == `String.Pos.Raw.next) (plain `String.Internal.next) ++
        optional (d == `String.Pos.Raw.extract || d == `String.extract) (plain `String.Internal.extract) ++
        optional (d == `String.Pos.Raw.get) (plain `String.decodeChar))) = true := by decide +kernel
  have table := fun d hd => beq_iff_eq.mp (List.all_eq_true.mp facts d
    (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (sub d hd))))
  have rhs : (∃ d ∈ ds.toList, n = plain d ∨ n ∈ needs (plain d)) ↔
      ∃ d ∈ ds.toList, n = plain d ∨ n ∈ (
        optional (d == `String.append) (plain `String.Internal.append) ++
        optional (d == `String.push) (plain `String.Internal.pushn) ++
        optional (d == `String.length) (plain `String.Internal.length) ++
        optional (d == `String.decEq || d == `String.decidableLT) (plain `String.compare) ++
        optional (d == `String.Pos.next || d == `String.Pos.Raw.next) (plain `String.Internal.next) ++
        optional (d == `String.Pos.Raw.extract || d == `String.extract) (plain `String.Internal.extract) ++
        optional (d == `String.Pos.Raw.get) (plain `String.decodeChar)) := by
    apply exists_congr
    intro d
    exact and_congr_right (fun hd => by rw [table d hd])
  rw [rhs]
  simp only [implNames, addWhen]
  simp only [Array.toList_map, eq, List.mem_map, Bool.or_eq_true,
    Array.contains_iff_mem, ← Array.mem_toList_iff]
  rw [str_externalName_eq_plain (d := `String.Internal.append) (by decide +kernel)]
  rw [str_externalName_eq_plain (d := `String.Internal.pushn) (by decide +kernel)]
  rw [str_externalName_eq_plain (d := `String.Internal.length) (by decide +kernel)]
  rw [str_externalName_eq_plain (d := `String.compare) (by decide +kernel)]
  rw [str_externalName_eq_plain (d := `String.Internal.next) (by decide +kernel)]
  rw [str_externalName_eq_plain (d := `String.Internal.extract) (by decide +kernel)]
  rw [str_externalName_eq_plain (d := `String.decodeChar) (by decide +kernel)]
  have flip : (∃ d ∈ ds.toList, plain d = n) ↔ (∃ d ∈ ds.toList, n = plain d) :=
    exists_congr fun _ => and_congr_right (fun _ => eq_comm)
  simp only [List.mem_append, mem_optional, Bool.or_eq_true, beq_iff_eq, and_or_left,
    exists_or, ← and_assoc, exists_and_right, exists_eq_right, flip, or_assoc]


private def selected (ds : Array Name) : Array Function :=
  ResidentString.internalFunctions ++ ResidentString.externalFunctions.filter
    (fun f => (implNames ds).contains f.name)

/-- A wrapper is checked with the internal String functions and just the
extra calls it needs. Each of these extra functions must be installed. -/
private def extra (nm : Name) : Array Function :=
  (if nm == plain `String.ofList then #[ResidentScalarBox.unboxUInt32Function] else #[]) ++
  ResidentString.externalFunctions.filter (fun f => (needs nm).contains f.name)

private def reference (f : Function) : Fir.Wasm.Module :=
  { coreExtRefMod with functions := coreExtRefMod.functions ++ ResidentString.internalFunctions ++ extra f.name }

private theorem checked : (allStringFns.toList.all fun f => checkFnOk (reference f) f) = true := by
  unfold reference extra
  check_string_inventory

private theorem selected_sub {ds : Array Name} {f : Function} (h : f ∈ (selected ds).toList) :
    f ∈ allStringFns.toList := by
  simp only [selected, Array.toList_append, Array.toList_filter, List.mem_append, List.mem_filter] at h
  rw [allStringFns, Array.toList_append, List.mem_append]
  exact h.imp_right And.left

private theorem selected_nodup (ds : Array Name) :
    ((selected ds).map (·.name)).toList.Nodup := by
  have nd := str_helpers_facts.1
  simp only [allStringFns, Array.toList_map, Array.toList_append] at nd
  simp only [selected, Array.toList_map, Array.toList_append, Array.toList_filter]
  exact nd.sublist ((List.Sublist.append (List.Sublist.refl _) List.filter_sublist).map _)

private theorem installed (ds : Array Name)
    (sub : ∀ d ∈ ds.toList, ResidentString.availableExternalDeclarations.contains d = true)
    (n : Name) (h : n ∈ (ResidentString.internalHelperNames ++ implNames ds).toList) :
    ∃ f ∈ (selected ds).toList, f.name = n := by
  rw [Array.toList_append, List.mem_append] at h
  simp only [selected, Array.toList_append, List.mem_append, Array.toList_filter, List.mem_filter]
  rcases h with hi | he
  · have table : (ResidentString.internalHelperNames.toList.all fun k => internalNames.contains k) = true :=
      by decide +kernel
    have mem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (List.all_eq_true.mp table n hi))
    rw [internalNames, Array.toList_map] at mem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mem
    exact ⟨f, Or.inl hf, rfl⟩
  · obtain ⟨d, hd, hn⟩ := (completion ds sub n).mp he
    have table : (ResidentString.availableExternalDeclarations.toList.all fun d =>
        strPlainFnNames.contains (plain d) && (needs (plain d)).all strPlainFnNames.contains) = true :=
      by decide +kernel
    have fact := (Bool.and_eq_true ..).mp (List.all_eq_true.mp table d
      (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (sub d hd))))
    have mem : n ∈ strPlainFnNames.toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp
      (hn.elim (fun h => h.symm ▸ fact.1) (List.all_eq_true.mp fact.2 n)))
    rw [← str_fn_names_eq_plain, Array.toList_map] at mem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mem
    exact ⟨f, Or.inr ⟨hf, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp he)⟩, rfl⟩

private theorem extra_selected (ds : Array Name)
    (sub : ∀ d ∈ ds.toList, ResidentString.availableExternalDeclarations.contains d = true)
    {f g : Function} (hf : f ∈ (selected ds).toList) (hg : g ∈ (extra f.name).toList) :
    g ∈ (selected ds).toList ∨
      (ds.contains `String.ofList = true ∧ g = ResidentScalarBox.unboxUInt32Function) := by
  simp only [selected, Array.toList_append, Array.toList_filter, List.mem_append, List.mem_filter] at hf
  have trigger : (∃ d ∈ ds.toList, f.name = plain d) ∨
      (f.name ≠ plain `String.ofList ∧ needs f.name = []) := by
    rcases hf with hi | ⟨_, he⟩
    · have h : (ResidentString.internalFunctions.toList.all fun k =>
          k.name != plain `String.ofList && (needs k.name).isEmpty) = true := by decide +kernel
      right
      simpa using List.all_eq_true.mp h f hi
    · obtain ⟨d, hd, hd'⟩ := (completion ds sub f.name).mp
        (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp he))
      rcases hd' with hn | hn
      · exact Or.inl ⟨d, hd, hn⟩
      · have table : (ResidentString.availableExternalDeclarations.toList.all fun d =>
            (needs (plain d)).all fun n => n != plain `String.ofList && (needs n).isEmpty) = true :=
          by decide +kernel
        right
        simpa using List.all_eq_true.mp (List.all_eq_true.mp table d
          (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (sub d hd)))) f.name hn
  simp only [extra, Array.toList_append, List.mem_append, Array.toList_filter, List.mem_filter] at hg
  rcases trigger with ⟨d, hd, hn⟩ | ⟨hne, hn⟩
  · rcases hg with hb | ⟨he, hdep⟩
    · split at hb
      next h =>
        have table : (ResidentString.availableExternalDeclarations.toList.all fun d =>
            plain d != plain `String.ofList || d == `String.ofList) = true := by decide +kernel
        have ht := List.all_eq_true.mp table d
          (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (sub d hd)))
        rw [← hn, beq_iff_eq.mp h] at ht
        have ed : d = `String.ofList := by simpa using ht
        subst d
        exact Or.inr ⟨Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd), List.mem_singleton.mp hb⟩
      next => simp at hb
    · left
      rw [selected, Array.toList_append, List.mem_append, Array.toList_filter, List.mem_filter]
      refine Or.inr ⟨he, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp ?_)⟩
      apply (completion ds sub g.name).mpr
      exact ⟨d, hd, Or.inr (by rw [← hn]; exact List.contains_iff_mem.mp hdep)⟩
  · simp [hne, hn] at hg


set_option maxHeartbeats 1800000 in
def stringFamily : OutOfLineExternalFamily where
  step := .stringOperationsAvailable
  ownsDecl := ResidentString.availableExternalDeclarations.contains
  expectedSig := ResidentString.expectedSignature?
  helperNameOf := ResidentString.externalName
  ownsHelper := ResidentString.helperNames.contains
  declSafe := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp str_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hF
    exact ⟨hF.1.1.1.1.1.1.1, hF.1.1.1.1.1.1.2, hF.1.1.1.1.1.2⟩
  sigAgrees := by
    intro d sig hO hImp
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp str_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    unfold ResidentLinker.implements at hImp
    exact (optSig_eq_of_beq _ _ hF.1.1.1.2).symm.trans (optSig_eq_of_beq _ _ hImp)
  paramsNonEmpty := by
    intro d sig hO hSig
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp str_decls_facts.2 d hMem
    simp only [Bool.and_eq_true] at hF
    have hP := hF.1.1.2; rw [hSig] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hP
    intro hEmp; rw [hEmp] at hP; simp at hP
  helperOfOwned := by
    intro d hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp str_decls_facts.2 d hMem
    simp only [Bool.and_eq_true, bne_iff_ne] at hF
    exact ⟨hF.1.2, hF.2⟩
  helperDisjoint := by
    intro nm hO
    have hMem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)
    have hF := List.all_eq_true.mp str_helpers_facts.2.1 nm hMem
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
      hNoHelpFn hNoHelpExp hNoHelpImp hNoU32 hNoImp32 _ hNoUnbox32 _
      hHasAlloc hHasRec hHasOom hHasInc hHasDec hHasRnum hHasRbn hUnbox hSkelNoUnbox hRtFir hExtFir hExtNoU32
    let decls := ResidentString.availableExternalDeclarations.filter fun d =>
      pm.imports.any (·.declaration? == some d)
    have hDeclsSub : ∀ d ∈ decls.toList, ResidentString.availableExternalDeclarations.contains d = true := by
      intro d hd; simp only [decls, Array.toList_filter, List.mem_filter] at hd
      exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd.1)
    have hOwnedInDecls : ∀ d ∈ extDecls.toList, ResidentString.availableExternalDeclarations.contains d = true →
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
      have hF := List.all_eq_true.mp str_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp (hDeclsSub d hd)))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF
      exact hF.1.1.1.1.2
    by_cases hEmpty : decls.isEmpty = true
    · have hNoOwnedImp : ∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d →
          ResidentString.availableExternalDeclarations.contains d = false := by
        intro imp himp d hD
        cases hO : ResidentString.availableExternalDeclarations.contains d with
        | false => rfl
        | true =>
            obtain ⟨hInExt, _, _⟩ := hRemSpec imp himp d hD
            have hInD := (hOwnedInDecls d hInExt hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hProbeSame : plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentString.availableExternalDeclarations.contains d
              then some (ResidentString.externalName d) else extLookup d) =
          plan2ExtProbe opsAll extDecls rtLookup extLookup := by
        apply plan2ExtProbe_congr
        intro d hdIn
        cases hO : ResidentString.availableExternalDeclarations.contains d with
        | false => simp
        | true =>
            have hInD := (hOwnedInDecls d hdIn hO).1
            rw [Array.isEmpty_iff.mp hEmpty] at hInD; cases hInD
      have hFiltSame : remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentString.availableExternalDeclarations.contains d | none => true) = remExtImps :=
        Array.filter_eq_self.mpr fun imp himp => by
          cases hD : imp.declaration? with
          | none => rfl
          | some d => dsimp only; rw [hNoOwnedImp imp (Array.mem_toList_iff.mpr himp) d hD]; rfl
      have hStepOk : rlApplyStep false .stringOperationsAvailable pm = .ok pm := by
        unfold rlApplyStep rlTransform ResidentString.internalizeAvailable
        simp only [show ResidentString.availableExternalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
          hEmpty, ↓reduceIte, pure, Except.pure, Except.mapError]
      exact ⟨pm, #[], hStepOk, by rw [hFns, ← hProbeSame, Array.append_empty], rfl,
        by rw [hImps]; congr 1; exact hFiltSame.symm, hMem, rfl, rfl, rfl, rfl, rfl, id, (fun _ h => h),
        (fun _ h => Or.inl h), (by simp), (fun _ h => by simp at h), (fun _ h => by simp at h),
        (fun imp himp d hD hO => by rw [hNoOwnedImp imp himp d hD] at hO; cases hO),
        (by intro f hf; simp at hf), (fun _ _ _ _ _ _ h => by simp at h)⟩
    · -- Non-empty case: handle optional on-demand `ResidentScalarBox.unboxUInt32Function`, then `rsInternalizeSelected`!
      let needInstallU32 : Bool := decls.contains `String.ofList && !pm.functions.any (·.name == ResidentScalarBox.unboxUInt32Name)
      let preU32 : Array Function := if needInstallU32 then #[ResidentScalarBox.unboxUInt32Function] else #[]
      let pmMid : Fir.Wasm.Module := if needInstallU32 then
        { pm with
          functions := pm.functions.push ResidentScalarBox.unboxUInt32Function
          exports := Fir.Wasm.addUnique pm.exports ResidentScalarBox.unboxUInt32Name }
        else pm

      have hUnboxStep : needInstallU32 = true →
          ResidentScalarBox.internalizeOperations pm #[.unbox .uint32] false = .ok pmMid := by
        intro hN
        have hMissing := ((Bool.and_eq_true ..).mp hN).2
        simp only [pmMid, hN, ↓reduceIte]
        exact installUnbox .uint32 ResidentScalarBox.unboxUInt32Name ResidentScalarBox.unboxUInt32Function
          rfl rfl unboxUInt32_facts.1 pm skeletons opsAll extDecls rtLookup extLookup
          preHelpers remExtImps hFns hSkelEmpty hPreNR hPreCF hImps hCol hMem hExtValid
          (fun i hi => ⟨(hNoU32 i hi).1, hNoImp32 i hi⟩) hNoUnbox32
          (by simpa using hMissing) hRtFir hExtFir hExtNoU32
      have hMidFns : pmMid.functions = skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup extLookup] ++ (preHelpers ++ preU32) := by
        cases hN : needInstallU32 with
        | false => simp only [pmMid, preU32, hN, Bool.false_eq_true, ↓reduceIte, hFns, Array.append_empty]
        | true =>
            simp only [pmMid, preU32, hN, ↓reduceIte]
            rw [Array.push_eq_append, hFns, Array.append_assoc]
      have hMidImps : pmMid.imports = pm.imports := by dsimp only [pmMid]; cases needInstallU32 <;> rfl
      have hMidRt : pmMid.runtimeOperations = pm.runtimeOperations := by dsimp only [pmMid]; cases needInstallU32 <;> rfl
      have hMidMem : pmMid.memory = some ResidentRuntime.residentMemory := by dsimp only [pmMid]; cases needInstallU32 <;> exact hMem
      have hMidHasFn : ∀ nm, pm.functions.any (·.name == nm) = true → pmMid.functions.any (·.name == nm) = true := by
        intro nm hA; cases hN : needInstallU32 with
        | false => simpa [pmMid, hN] using hA
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            simp only [pmMid, hN, ↓reduceIte]
            exact Array.any_eq_true.mpr ⟨i, by simp; omega, by rw [Array.getElem_push_lt hi]; exact hEq⟩
      have hMidHasU32 : decls.contains `String.ofList = true → pmMid.functions.any (·.name == ResidentScalarBox.unboxUInt32Name) = true := by
        intro hMk
        cases hHas : pm.functions.any (·.name == ResidentScalarBox.unboxUInt32Name) with
        | true => exact hMidHasFn _ hHas
        | false =>
            have hN : needInstallU32 = true := by simp only [needInstallU32, hMk, hHas, Bool.not_false, Bool.and_self]
            simp only [pmMid, hN, ↓reduceIte]
            exact Array.any_eq_true.mpr ⟨pm.functions.size, by simp, by simp [ResidentScalarBox.unboxUInt32Function]⟩

      let selNames := ResidentString.internalHelperNames ++ implNames decls
      let selFns := selected decls
      let addedFns := preU32 ++ selFns
      have hSelNamesOwned : ∀ nm ∈ selNames.toList, ResidentString.helperNames.contains nm = true := by
        intro nm hnm
        obtain ⟨f, hf, rfl⟩ := installed decls hDeclsSub nm hnm
        have h := List.all_eq_true.mp str_helpers_facts.2.2 f (selected_sub hf)
        simp only [Bool.and_eq_true] at h
        exact h.1.1.1.1.1
      have hPreU32NR : ∀ f ∈ (preHelpers ++ preU32).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
        intro f hf; rw [Array.toList_append, List.mem_append] at hf
        rcases hf with hP | hU
        · exact hPreNR f hP
        · cases hN : needInstallU32 with
          | false => simp [preU32, hN] at hU
          | true =>
              simp only [preU32, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp unboxUInt32_facts.1 x hx)
      have hPreU32CF : ∀ f ∈ (preHelpers ++ preU32).toList, callsAllFirInstr.callsAllFirList f.body = true := by
        intro f hf; rw [Array.toList_append, List.mem_append] at hf
        rcases hf with hP | hU
        · exact hPreCF f hP
        · cases hN : needInstallU32 with
          | false => simp [preU32, hN] at hU
          | true =>
              simp only [preU32, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact unboxUInt32_facts.2.2.1
      have hRewSkel : skeletons.map (fun f => { f with body := f.body.map (rsRewriteInstr decls) }) = skeletons := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB := hSkelEmpty skeletons[i] (Array.getElem_mem_toList _)
        generalize skeletons[i] = fi at hB ⊢; cases fi; simp only at hB; subst hB; rfl
      have hRewPreMid : (preHelpers ++ preU32).map (fun f => { f with body := f.body.map (rsRewriteInstr decls) }) =
          preHelpers ++ preU32 := by
        apply Array.ext (by simp); intro i _ _
        simp only [Array.getElem_map]
        have hB : (preHelpers ++ preU32)[i].body.map (rsRewriteInstr decls) = (preHelpers ++ preU32)[i].body := by
          unfold rsRewriteInstr
          apply mapCalls_id_of_callsAllFir _ _ (fun n hFir => by
            have hNotC : decls.contains n = false := by
              cases hC : decls.contains n with
              | false => rfl
              | true =>
                  have hF := hDeclsNoFir n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                  rw [hF] at hFir; cases hFir
            simp only [hNotC, Bool.false_eq_true, ↓reduceIte])
          · exact hPreU32CF _ (Array.getElem_mem_toList _)
          · exact hPreU32NR _ (Array.getElem_mem_toList _)
        generalize (preHelpers ++ preU32)[i] = fi at hB ⊢; cases fi; simp only at hB; rw [hB]
      have hProbeRew :
          { plan2ExtProbe opsAll extDecls rtLookup extLookup with
            body := (plan2ExtProbe opsAll extDecls rtLookup extLookup).body.map (rsRewriteInstr decls) } =
          plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentString.availableExternalDeclarations.contains d
              then some (ResidentString.externalName d) else extLookup d) := by
        unfold rsRewriteInstr
        exact probe_rewrite_ext opsAll extDecls rtLookup extLookup decls
          ResidentString.externalName ResidentString.availableExternalDeclarations.contains
          hDeclsSub hOwnedInDecls hDeclsNoFir hRtFir hExtFir (by decide +kernel)
      have hRewFns : pmMid.functions.map (rsRewriteFn decls) =
          skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentString.availableExternalDeclarations.contains d
              then some (ResidentString.externalName d) else extLookup d)] ++ preHelpers ++ preU32 := by
        change pmMid.functions.map (fun f => { f with body := f.body.map (rsRewriteInstr decls) }) = _
        rw [hMidFns]; simp only [Array.map_append, hRewSkel, hRewPreMid, Array.map_singleton, hProbeRew, Array.append_assoc]
      have hSelFnsSpec : ∀ f ∈ selFns.toList,
          ResidentString.helperNames.contains f.name = true ∧
          (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
          f.body.all noGlobalAccessBool = true ∧
          callsAllFirInstr.callsAllFirList f.body = true ∧
          (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup ∧
          ((collectLabels f.body).map (·.name)).Nodup ∧
          checkFnOk (reference f) f = true := by
        intro f hf
        have hin := selected_sub hf
        have hF := List.all_eq_true.mp str_helpers_facts.2.2 f hin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hF
        exact ⟨hF.1.1.1.1.1,
          fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hF.1.1.1.1.2 x hx),
          hF.1.1.1.2, hF.1.1.2, hF.1.2, hF.2, List.all_eq_true.mp checked f hin⟩
      have hColOut : collectRuntimeOps (skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
            (fun d => if ResidentString.availableExternalDeclarations.contains d
              then some (ResidentString.externalName d) else extLookup d)] ++ preHelpers ++ addedFns) =
          pm.runtimeOperations := by
        rw [Array.append_assoc (xs := skeletons ++ #[_])]
        dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons (preHelpers ++ addedFns) _ hSkelEmpty (fun f hf => by
          rw [Array.toList_append, List.mem_append] at hf
          rcases hf with hP | hA
          · exact hPreNR f hP
          · simp only [addedFns, Array.toList_append, List.mem_append] at hA
            rcases hA with hU | hS
            · exact hPreU32NR f (by rw [Array.toList_append, List.mem_append]; exact Or.inr hU)
            · exact (hSelFnsSpec f hS).2.1)]
        change collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup _] = _
        rw [collectRuntimeOps_plan2ExtProbe_ext_irrel opsAll extDecls rtLookup _ extLookup]
        rw [← hCol, hFns]; dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons preHelpers _ hSkelEmpty hPreNR]
      have hImpOut : pmMid.imports.filter (fun imp => match imp.declaration? with | some d => !decls.contains d | none => true) =
          pm.runtimeOperations.mapIdx runtimeImport ++
            remExtImps.filter (fun imp => match imp.declaration? with
              | some d => !ResidentString.availableExternalDeclarations.contains d | none => true) := by
        rw [hMidImps]
        exact imp_filter_drop_owned pm remExtImps hImps ResidentString.availableExternalDeclarations.contains decls hDeclsSub
          (fun imp himp d hD hO => (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1)
      let pm' : Fir.Wasm.Module := {
        pmMid with
        functions := skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup
          (fun d => if ResidentString.availableExternalDeclarations.contains d
            then some (ResidentString.externalName d) else extLookup d)] ++ preHelpers ++ addedFns
        imports := pm.runtimeOperations.mapIdx runtimeImport ++
          remExtImps.filter (fun imp => match imp.declaration? with
            | some d => !ResidentString.availableExternalDeclarations.contains d | none => true)
        exports := selNames.foldl Fir.Wasm.addUnique pmMid.exports
        runtimeOperations := pm.runtimeOperations }
      have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide

      have prereqs : checkPrereqs pmMid = .ok () := by
        unfold checkPrereqs
        rw [forIn_array_unit_ok ResidentNumeric.helperNames _ (fun n hn => by
          simp only [hMidHasFn _ (hHasRnum n hn), ↓reduceIte])]
        simp only [Bind.bind, Except.bind, hMidHasFn _ hHasDec, ↓reduceIte, pure, Except.pure]
      have free : checkUnreserved pmMid selNames = .ok () := by
        unfold checkUnreserved
        rw [forIn_array_unit_ok selNames _ (fun nm hnm => by
          have hHelpO := hSelNamesOwned nm hnm
          have hNeU32 : nm ≠ ResidentScalarBox.unboxUInt32Name := by
            have hF := List.all_eq_true.mp str_helpers_facts.2.1 nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hHelpO))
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
            cases hN : needInstallU32 with
            | false =>
                simp only [pmMid, hN] at hMemF
                have hF0 := hNoHelpFn _ hMemF; rw [hEqNm, hHelpO] at hF0; cases hF0
            | true =>
                simp only [pmMid, hN, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hMemF
                rcases hMemF with hOld | hEqF
                · have hF0 := hNoHelpFn _ hOld; rw [hEqNm, hHelpO] at hF0; cases hF0
                · rw [hEqF] at hEqNm; exact hNeU32 hEqNm.symm
          have hNoE : pmMid.exports.contains nm = false := by
            cases hC : pmMid.exports.contains nm with
            | false => rfl
            | true =>
                have hMemE := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)
                cases hN : needInstallU32 with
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
                      · exact absurd hEqE hNeU32
          simp only [hNoI, hNoF, hNoE, Bool.false_or, Bool.false_eq_true, ↓reduceIte])]

        rfl
      have hStepOk : rlApplyStep false .stringOperationsAvailable pm = .ok pm' := by
        unfold rlApplyStep rlTransform ResidentString.internalizeAvailable
        suffices link : rsInternalizeSelected pm decls false = .ok pm' by
          simp only [show ResidentString.availableExternalDeclarations.filter
            (fun d => pm.imports.any (·.declaration? == some d)) = decls from rfl,
            Bool.eq_false_iff.mpr hEmpty, Bool.false_eq_true, ↓reduceIte, link, Except.mapError]
        unfold rsInternalizeSelected
        simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hHasOom, Bool.and_self, hMem, hMemBeq,
          hHasInc, Bool.not_true, Bool.and_false, Bind.bind, Except.bind, pure, Except.pure]
        rw [← show needInstallU32 = (decls.contains `String.ofList &&
            !pm.functions.any (·.name == ResidentScalarBox.unboxUInt32Name)) from rfl]
        cases hN : needInstallU32
        case' false =>
          have eq : pm = pmMid := by simp [pmMid, hN]
          simp only [Bool.false_eq_true, ↓reduceIte, eq]
        case' true => simp only [↓reduceIte, hUnboxStep hN, Except.mapError]
        all_goals
          simp only [prereqs, hMidHasFn _ hHasInc, ↓reduceIte]
          have hIteGuard : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {α : Type} (a b : α),
              (P → Q) → (if P then (if Q then a else b) else a) = a := by
            intro P Q _ _ _ a b h; by_cases hp : P <;> simp [hp, h]
          rw [hIteGuard _ _ hMidHasU32]
          simp only [← show selNames = ResidentString.internalHelperNames ++ implNames decls from rfl, free]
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
            have hF := List.all_eq_true.mp str_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
            simp only [Bool.and_eq_true] at hF
            have hP := hF.1.1.2; rw [hSig] at hP; simp only [Bool.and_eq_true] at hP

            cases found : ResidentString.externalFunctions.find? (·.name == ResidentString.externalName d) with
            | none => rw [found] at hP; cases hP.2
            | some f =>
              rw [found] at hP
              have heq : fnSig f = pm.imports[i].signature := sig_eq_of_beq _ _ hP.2
              have compat : compatible (fnSig f) pm.imports[i].signature = true := by
                rw [heq]; simp only [compatible, beq_self_eq_true, Bool.true_and]; exact hP.1.2
              rw [hFilt1]
              simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
                beq_self_eq_true, ↓reduceIte, hSig, getElem!_pos #[pm.imports[i]] 0 (by simp),
                List.getElem_toArray, List.getElem_cons_zero, compat, Bool.and_self]; rfl)]
          dsimp only [Bind.bind, Except.bind, pure, Except.pure]
          dsimp only [addedFns, selFns, selected] at hColOut
          rw [hRewFns, Array.append_assoc (xs := skeletons ++ #[_] ++ preHelpers ++ preU32),
            Array.append_assoc (xs := skeletons ++ #[_] ++ preHelpers), hColOut]
          apply congrArg Except.ok
          apply module_eq_of_imports_mem pmMid hImpOut
          first | rfl | exact hMidMem.symm
      have hMidExpNd : pm.exports.toList.Nodup → pmMid.exports.toList.Nodup := by
        intro hNd; cases hN : needInstallU32 with
        | false => simpa [pmMid, hN] using hNd
        | true =>
            simp only [pmMid, hN, ↓reduceIte]
            have h1 := foldl_addUnique_nodup #[ResidentScalarBox.unboxUInt32Name] pm.exports hNd
            simpa [Array.foldl_toList] using h1
      have hMidExpSub : ∀ e ∈ pm.exports.toList, e ∈ pmMid.exports.toList := by
        intro e he; cases hN : needInstallU32 with
        | false => simpa [pmMid, hN] using he
        | true =>
            simp only [pmMid, hN, ↓reduceIte]
            have h1 := foldl_addUnique_sub #[ResidentScalarBox.unboxUInt32Name] pm.exports e he
            simpa [Array.foldl_toList] using h1
      have hMidExpMem : ∀ e ∈ pmMid.exports.toList, e ∈ pm.exports.toList ∨ e ∈ (preU32.map (·.name)).toList := by
        intro e he; cases hN : needInstallU32 with
        | false => simp only [pmMid, hN] at he; exact Or.inl he
        | true =>
            simp only [pmMid, hN, ↓reduceIte] at he
            have h1 := foldl_addUnique_mem #[ResidentScalarBox.unboxUInt32Name] pm.exports e (by simpa [Array.foldl_toList] using he)
            rcases h1 with hOld | hEq
            · exact Or.inl hOld
            · simp only [List.mem_singleton] at hEq; subst hEq
              right; simp [preU32, hN, ResidentScalarBox.unboxUInt32Function]
      have hMidG : pmMid.globals = pm.globals := by dsimp only [pmMid]; cases needInstallU32 <;> rfl
      have hMidIn : pmMid.initializers = pm.initializers := by dsimp only [pmMid]; cases needInstallU32 <;> rfl
      have hMidCD : pmMid.closureDispatch = pm.closureDispatch := by dsimp only [pmMid]; cases needInstallU32 <;> rfl
      have hMidCDe : pmMid.closureDescriptors = pm.closureDescriptors := by dsimp only [pmMid]; cases needInstallU32 <;> rfl
      have hMidDS : pmMid.dataSegments = pm.dataSegments := by dsimp only [pmMid]; cases needInstallU32 <;> rfl
      refine ⟨pm', addedFns, hStepOk, rfl, rfl, rfl, hMidMem, hMidG, hMidIn, hMidCD, hMidCDe, hMidDS,
        fun hNd => foldl_addUnique_nodup selNames pmMid.exports (hMidExpNd hNd),
        fun e he => foldl_addUnique_sub selNames pmMid.exports e (hMidExpSub e he), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases foldl_addUnique_mem selNames pmMid.exports e he with hMid | hSel
        · rcases hMidExpMem e hMid with hOld | hU
          · exact Or.inl hOld
          · exact Or.inr (by simp only [addedFns, Array.map_append, Array.toList_append, List.mem_append]; exact Or.inl hU)
        · right
          simp only [addedFns, Array.map_append, Array.toList_append, List.mem_append]; right

          rw [Array.toList_map]
          exact List.mem_map.mpr (installed decls hDeclsSub e hSel)
      · have hSelNd : (selFns.map (·.name)).toList.Nodup := selected_nodup decls
        simp only [addedFns, Array.map_append, Array.toList_append, List.nodup_append]
        cases hN : needInstallU32 with
        | false =>
            simp only [preU32, hN, Bool.false_eq_true, ↓reduceIte, Array.map_empty, List.toList_toArray,
              List.nodup_nil, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
            exact hSelNd
        | true =>
            simp only [preU32, hN, ↓reduceIte, Array.map_singleton, List.toList_toArray, List.nodup_cons,
              List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, true_and,
              forall_eq, ResidentScalarBox.unboxUInt32Function]
            refine ⟨hSelNd, fun y hy hEq => ?_⟩
            subst hEq
            rw [Array.toList_map] at hy; obtain ⟨f, hf, hNm⟩ := List.mem_map.mp hy
            have hO := (hSelFnsSpec f hf).1
            have hF := List.all_eq_true.mp str_helpers_facts.2.1 f.name (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
            simp only [Bool.and_eq_true, bne_iff_ne] at hF
            exact hF.2 hNm
      · intro f hf g hg hEq
        simp only [addedFns, Array.toList_append, List.mem_append] at hf
        rcases hf with hU | hS
        · cases hN : needInstallU32 with
          | false => simp [preU32, hN] at hU
          | true =>
              simp only [preU32, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              simp only [needInstallU32, Bool.and_eq_true, Bool.not_eq_true'] at hN
              obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
              have hT : pm.functions.any (·.name == ResidentScalarBox.unboxUInt32Name) = true :=
                Array.any_eq_true.mpr ⟨i, hi, by rw [hAt, ← hEq]; rfl⟩
              rw [hT] at hN; cases hN.2
        · have hO := (hSelFnsSpec f hS).1
          have hF0 := hNoHelpFn g hg; rw [← hEq, hO] at hF0; cases hF0
      · intro f hf
        simp only [addedFns, Array.toList_append, List.mem_append] at hf
        rcases hf with hU | hS
        · cases hN : needInstallU32 with
          | false => simp [preU32, hN] at hU
          | true =>
              simp only [preU32, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact ⟨Or.inr (Or.inr rfl), fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp unboxUInt32_facts.1 x hx),
                unboxUInt32_facts.2.1, unboxUInt32_facts.2.2.1⟩
        · have hSp := hSelFnsSpec f hS
          exact ⟨Or.inl hSp.1, hSp.2.1, hSp.2.2.1, hSp.2.2.2.1⟩
      · intro imp himp d hD hO
        have hdIn := (hOwnedInDecls d (hRemSpec imp himp d hD).1 hO).1
        have hSig := (hRemSpec imp himp d hD).2.2 hO
        have hF := List.all_eq_true.mp str_decls_facts.2 d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
        simp only [Bool.and_eq_true] at hF
        have hP := hF.1.1.2; rw [hSig] at hP; simp only [Bool.and_eq_true] at hP
        cases hFind : ResidentString.externalFunctions.find? (·.name == ResidentString.externalName d) with
        | none => rw [hFind] at hP; cases hP.2
        | some h =>
            rw [hFind] at hP; simp only at hP
            rw [← Array.find?_toList] at hFind
            have hHMem := List.mem_of_find?_eq_some hFind
            have hHPr := list_find?_eq_some_prop hFind
            have hHNm : h.name = ResidentString.externalName d := beq_iff_eq.mp hHPr
            refine ⟨h, ?_, hHNm, sig_eq_of_beq _ _ hP.2⟩
            simp only [addedFns, Array.toList_append, List.mem_append]; right

            simp only [selFns, selected, Array.toList_append, List.mem_append, Array.toList_filter, List.mem_filter]
            refine Or.inr ⟨hHMem, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp ?_)⟩
            rw [hHNm, completion decls hDeclsSub]
            exact ⟨d, hdIn, Or.inl (str_externalName_eq_plain
              (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)))⟩
      · intro f hf hn
        simp only [addedFns, Array.toList_append, List.mem_append] at hf
        rcases hf with hU | hS
        · cases hN : needInstallU32 with
          | false => simp [preU32, hN] at hU
          | true =>
            simp only [preU32, hN, ↓reduceIte, List.mem_singleton] at hU
            subst f
            rw [str_helperNames_eq_plain] at hn
            exact absurd hn (by decide +kernel)
        · refine ⟨selected_sub hS, ?_⟩
          intro _ g hg
          simp only [addedFns, selFns, selected, Array.toList_append, List.mem_append]
          exact .inr (.inl hg)
      · intro mFinal hCore hFinalSig hPreIn hAddIn f hf
        simp only [addedFns, Array.toList_append, List.mem_append] at hf
        rcases hf with hU | hS
        · cases hN : needInstallU32 with
          | false => simp [preU32, hN] at hU
          | true =>
              simp only [preU32, hN, ↓reduceIte, List.mem_singleton] at hU; subst hU
              exact validateFunction_of_checkFnOk coreExtRefMod mFinal _
                unboxUInt32_facts.2.2.2.1 unboxUInt32_facts.2.2.2.2.1
                (fun _ => by simp [hCore.mem])
                (fun idx k hG => by simp [coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
                (refMod_calls_of_fns coreExtRefMod mFinal rfl (coreExtRefMod_calls mFinal hCore))
                unboxUInt32_facts.2.2.2.2.2
        · have hSp := hSelFnsSpec f hS
          have hU32InFinal : decls.contains `String.ofList = true →
              ResidentScalarBox.unboxUInt32Function ∈ mFinal.functions.toList := by
            intro hMk
            cases hHas : pm.functions.any (·.name == ResidentScalarBox.unboxUInt32Name) with
            | false =>
                have hN : needInstallU32 = true := by simp only [needInstallU32, hMk, hHas, Bool.not_false, Bool.and_self]
                exact hAddIn _ (by
                  simp only [addedFns, preU32, hN, ↓reduceIte, Array.toList_append, List.mem_append,
                    List.mem_singleton]; exact Or.inl trivial)
            | true =>
                obtain ⟨j, hj, hAt⟩ := Array.any_eq_true.mp hHas
                have hMemPm := Array.getElem_mem_toList hj
                generalize pm.functions[j] = fnJ at hAt hMemPm
                rw [hFns] at hMemPm
                simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hMemPm
                have hNm := beq_iff_eq.mp hAt
                rcases hMemPm with (hSk | hPr) | hPre
                · exact absurd hNm (hSkelNoUnbox _ (Or.inr rfl) _ hSk)
                · exfalso; rw [hPr] at hNm; exact (by decide +kernel : rlRewriteProbeName ≠ ResidentScalarBox.unboxUInt32Name) hNm
                · exact hPreIn _ ((hUnbox _ (Or.inr rfl) _ hPre hNm) ▸ hPre)

          exact validateFunction_of_checkFnOk (reference f) mFinal f hSp.2.2.2.2.1 hSp.2.2.2.2.2.1
            (fun _ => by simp [hCore.mem])
            (fun idx k hG => by simp [reference, coreExtRefMod, coreMemRefModule,
              Module.globalKinds, Module.cacheGlobalKinds] at hG)
            (refMod_calls_of_fns (reference f) mFinal rfl (fun g hg => by
              simp only [reference, Array.toList_append, List.mem_append] at hg
              rcases hg with (hc | hi) | he
              · exact coreExtRefMod_calls mFinal hCore g hc
              · exact hFinalSig g (hAddIn _ (by
                  simp only [addedFns, selFns, selected, Array.toList_append, List.mem_append]
                  exact Or.inr (Or.inl hi)))
              · rcases extra_selected decls hDeclsSub hS he with hs | ⟨hm, rfl⟩
                · exact hFinalSig g (hAddIn _ (by
                    simp only [addedFns, Array.toList_append, List.mem_append]; exact Or.inr hs))
                · exact hFinalSig _ (hU32InFinal hm)))
            hSp.2.2.2.2.2.2

namespace Support

/-- The state used by `ensureHelpers`. A later call can reuse a previous
installation, but an export by itself can never certify a function. -/
structure Ready (m : Fir.Wasm.Module) (pre : Array Function) : Prop where
  prior : ∀ f ∈ m.functions.toList, ResidentString.helperNames.contains f.name = true →
    EarlierString pre f
  exported : ∀ n ∈ m.exports.toList, ResidentString.helperNames.contains n = true →
    ∃ f ∈ pre.toList, f.name = n
  imports : ∀ n, ResidentString.helperNames.contains n = true →
    m.imports.any (·.declaration? == some n) = false
  subset : ∀ f ∈ pre.toList, f ∈ m.functions.toList
  numeric : ∀ n ∈ ResidentNumeric.helperNames.toList, m.functions.any (·.name == n) = true
  dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true
  collected : collectRuntimeOps m.functions = m.runtimeOperations

/-- Table selected by the dependency closure, including all internals. -/
def required (ds : Array Name) : Array Function := selected ds

def added (m : Fir.Wasm.Module) (ds : Array Name) : Array Function :=
  (if m.functions.any (·.name == ResidentString.validateName) then #[]
    else ResidentString.internalFunctions) ++
  ResidentString.externalFunctions.filter (fun f =>
    (implNames ds).contains f.name && !m.functions.any (·.name == f.name))

def result (m : Fir.Wasm.Module) (ds : Array Name) : Fir.Wasm.Module :=
  { m with
    functions := m.functions ++ added m ds
    exports := ((added m ds).map (·.name)).foldl Fir.Wasm.addUnique m.exports
    runtimeOperations := collectRuntimeOps (m.functions ++ added m ds) }

private theorem in_table {f : Function} (h : f ∈ ResidentString.internalFunctions.toList) :
    f ∈ allStringFns.toList := by
  rw [allStringFns, Array.toList_append]; exact List.mem_append_left _ h

private theorem validator : ResidentString.validateFunction ∈ ResidentString.internalFunctions.toList :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem named {f : Function} (h : f ∈ allStringFns.toList) :
    ResidentString.helperNames.contains f.name = true := by
  have hh := List.all_eq_true.mp str_helpers_facts.2.2 _ h
  simp only [Bool.and_eq_true] at hh
  exact hh.1.1.1.1.1

private theorem existing {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    {f : Function} (hf : f ∈ allStringFns.toList)
    (present : m.functions.any (·.name == f.name) = true) : EarlierString pre f := by
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp present
  have eq := beq_iff_eq.mp he
  have a := state.prior _ (Array.getElem_mem_toList hi) (by rw [eq]; exact named hf)
  have e := fn_eq_of_name_eq_of_nodup str_helpers_facts.1
    (Array.mem_toList_iff.mp a.actual) (Array.mem_toList_iff.mp hf) eq
  exact e ▸ a

private theorem internally_closed {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    {f : Function} (hf : f ∈ ResidentString.internalFunctions.toList) :
    m.functions.any (·.name == f.name) =
      m.functions.any (·.name == ResidentString.validateName) := by
  have all (g : Function) (hg : g ∈ ResidentString.internalFunctions.toList)
      (existsG : m.functions.any (·.name == g.name) = true)
      (k : Function) (hk : k ∈ ResidentString.internalFunctions.toList) :
      m.functions.any (·.name == k.name) = true :=
    Array.any_eq_true'.mpr ⟨k, Array.mem_toList_iff.mp
      (state.subset _ ((existing state (in_table hg) existsG).closed hg k hk)), beq_self_eq_true _⟩
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => all f hf h _ validator, fun h => all _ validator h f hf⟩

private theorem added_iff {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    (ds : Array Name) (f : Function) :
    f ∈ (added m ds).toList ↔ f ∈ (required ds).toList ∧ m.functions.any (·.name == f.name) = false := by
  simp only [added, required, selected, Array.toList_append, Array.toList_filter,
    List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', or_and_right, and_assoc]
  cases h : m.functions.any (·.name == ResidentString.validateName) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact or_congr (and_iff_left_of_imp (fun hf => (internally_closed state hf).trans h)).symm Iff.rfl
  | true =>
    simp only [↓reduceIte, List.not_mem_nil, false_or]
    have hn (hf : f ∈ ResidentString.internalFunctions.toList)
        (absent : m.functions.any (·.name == f.name) = false) : False := by
      rw [internally_closed state hf, h] at absent; cases absent
    exact (or_iff_right (fun hs => hn hs.1 hs.2)).symm

theorem complete {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    {ds : Array Name} {f : Function} (hf : f ∈ (required ds).toList) :
    f ∈ pre.toList ∨ f ∈ (added m ds).toList := by
  cases h : m.functions.any (·.name == f.name) with
  | false => exact .inr ((added_iff state ds f).mpr ⟨hf, h⟩)
  | true => exact .inl (existing state (selected_sub hf) h).member

theorem internal {ds : Array Name} {f : Function} (hf : f ∈ ResidentString.internalFunctions.toList) :
    f ∈ (required ds).toList := by
  rw [required, selected, Array.toList_append]; exact List.mem_append_left _ hf

theorem decEq_required :
    ResidentString.stringDecEqFunction ∈ (required #[`String.decEq]).toList := by
  simp only [required, selected, Array.toList_append, List.mem_append, Array.toList_filter,
    List.mem_filter]
  refine Or.inr ⟨?_, ?_⟩
  · exact Array.mem_toList_iff.mpr (Array.mem_iff_getElem.mpr ⟨15, by decide +kernel, rfl⟩)
  · apply Array.contains_iff_mem.mpr
    apply Array.mem_toList_iff.mp
    rw [completion _ (by intro d hd; simp at hd; subst d; decide +kernel)]
    exact ⟨`String.decEq, by simp, .inl (rendered (by decide +kernel))⟩

theorem batch {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre) (ds : Array Name) :
    StringBatch (added m ds) := by
  intro f hf _
  obtain ⟨hs, absent⟩ := (added_iff state ds f).mp hf
  refine ⟨selected_sub hs, ?_⟩
  intro hi g hg
  rw [internally_closed state hi] at absent
  exact (added_iff state ds g).mpr ⟨internal hg, (internally_closed state hg).trans absent⟩

theorem nodup (m : Fir.Wasm.Module) (ds : Array Name) :
    ((added m ds).map (·.name)).toList.Nodup := by
  have nd := str_helpers_facts.1
  simp only [allStringFns, Array.toList_map, Array.toList_append] at nd
  simp only [added, Array.toList_map, Array.toList_append, Array.toList_filter]
  refine nd.sublist ?_
  apply List.Sublist.map
  apply List.Sublist.append _ List.filter_sublist
  split
  · exact List.nil_sublist _
  · exact List.Sublist.refl _

theorem disjoint {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    {ds : Array Name} {f : Function} (hf : f ∈ (added m ds).toList) :
    ∀ g ∈ m.functions.toList, f.name ≠ g.name := by
  intro g hg he
  have absent := ((added_iff state ds f).mp hf).2
  have present : m.functions.any (·.name == f.name) = true :=
    Array.any_eq_true'.mpr ⟨g, Array.mem_toList_iff.mp hg, beq_iff_eq.mpr he.symm⟩
  rw [present] at absent; cases absent

theorem facts {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    {ds : Array Name} {f : Function} (hf : f ∈ (added m ds).toList) :
    ResidentString.helperNames.contains f.name = true ∧
    (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧ f.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList f.body = true := by
  have h := List.all_eq_true.mp str_helpers_facts.2.2 f
    (selected_sub ((added_iff state ds f).mp hf).1)
  simp only [Bool.and_eq_true, and_assoc] at h
  exact ⟨h.1, fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp h.2.1 i hi),
    h.2.2.1, h.2.2.2.1⟩

/-- The selected support table, including the dependencies of String.decEq,
is sufficient to validate every newly installed function. -/
theorem valid {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    {ds : Array Name} (sub : ∀ d ∈ ds.toList, ResidentString.availableExternalDeclarations.contains d = true)
    (allowed : ds.contains `String.ofList = false)
    (dst : Fir.Wasm.Module) (core : CoreHelpersInModule dst)
    (sig : ∀ f ∈ dst.functions.toList, dst.checkIndex.callSignature? (.declaration f.name) = some f.signature)
    (prior : ∀ f ∈ pre.toList, f ∈ dst.functions.toList)
    (new : ∀ f ∈ (added m ds).toList, f ∈ dst.functions.toList)
    (f : Function) (hf : f ∈ (added m ds).toList) :
    validateFunctionWithIndex dst.checkIndex dst f = .ok () := by
  have requiredIn (g : Function) (hg : g ∈ (required ds).toList) : g ∈ dst.functions.toList :=
    (complete state hg).elim (prior g) (new g)
  have hs := ((added_iff state ds f).mp hf).1
  have table := selected_sub hs
  have h := List.all_eq_true.mp str_helpers_facts.2.2 f table
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact validateFunction_of_checkFnOk (reference f) dst f h.1.2 h.2
    (fun _ => by simp [core.mem])
    (fun idx k hg => by simp [reference, coreExtRefMod, coreMemRefModule,
      Module.globalKinds, Module.cacheGlobalKinds] at hg)
    (refMod_calls_of_fns (reference f) dst rfl (fun g hg => by
      simp only [reference, Array.toList_append, List.mem_append] at hg
      rcases hg with (hc | hi) | he
      · exact coreExtRefMod_calls dst core g hc
      · exact sig _ (requiredIn g (internal hi))
      · rcases extra_selected ds sub hs he with extraIn | ⟨eq, _⟩
        · exact sig _ (requiredIn g extraIn)
        · rw [allowed] at eq; cases eq))
    (List.all_eq_true.mp checked f table)

theorem ensure {m : Fir.Wasm.Module} {pre : Array Function} (state : Ready m pre)
    (ds : Array Name) (allowed : ds.contains `String.ofList = false) :
    ResidentString.ensureHelpers m ds = .ok (result m ds) := by
  have prereqs : checkPrereqs m = .ok () := by
    unfold checkPrereqs
    rw [forIn_array_unit_ok ResidentNumeric.helperNames _ (fun n hn => by
      simp only [state.numeric n hn, ↓reduceIte])]
    simp only [Bind.bind, Except.bind, state.dec, ↓reduceIte, pure, Except.pure]
  have free : checkUnreserved m ((added m ds).map (·.name)) = .ok () := by
    unfold checkUnreserved
    rw [forIn_array_unit_ok _ _ (fun n hn => by
      rw [Array.toList_map] at hn
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hn
      have owned := (facts state hf).1
      have noFn := ((added_iff state ds _).mp hf).2
      have noExp : m.exports.contains f.name = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨g, hg, eq⟩ := state.exported _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp he)) owned
        exact disjoint state hf g (state.subset g hg) eq.symm
      simp only [state.imports _ owned, noFn, noExp, Bool.or_self, Bool.false_eq_true, ↓reduceIte])]
    rfl
  unfold ResidentString.ensureHelpers
  simp only [allowed, Bool.false_eq_true, ↓reduceIte]
  change (do
    if (added m ds).isEmpty then return m
    checkPrereqs m
    checkUnreserved m ((added m ds).map (·.name))
    return result m ds) = (.ok (result m ds) : Except ResidentString.LinkError _)
  cases h : (added m ds).isEmpty with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, prereqs, free, Bind.bind, Except.bind,
      pure, Except.pure]
  | true =>
    have eq : result m ds = m := by
      simp only [result, Array.isEmpty_iff.mp h, Array.append_empty, Array.map_empty,
        Array.foldl_empty, state.collected]
    simp only [↓reduceIte, eq, pure, Except.pure]

end Support

end StringCoverage

open StringCoverage

private theorem tables_disjoint {xs ys : Array Name} {n : Name}
    (h : (xs.toList.all fun x => !ys.contains x) = true)
    (hn : xs.contains n = true) : ys.contains n = false := by
  simpa using List.all_eq_true.mp h n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hn))

set_option maxHeartbeats 1500000 in
/-- The existing FixedWidth and ByteArray plugins together with String. -/
def stringSuite : ExtFamilySuite where
  familyFor
    | .fixedWidthAvailable => some fixedWidthFamily
    | .byteArraysTrustedAvailable => some byteArrayFamily
    | .stringOperationsAvailable => some stringFamily
    | _ => none
  stepMatches := by
    intro s f hf
    cases s <;> simp at hf <;> subst hf <;> rfl
  disjDecls := by
    intro s1 s2 f1 f2 _ _ hne h1 h2 n hn
    cases s1 <;> simp at h1 <;> cases s2 <;> simp at h2 <;> subst h1 h2
    · exact (hne rfl).elim
    · change ResidentFixedWidth.externalDeclarations.contains n = true at hn
      change ResidentString.availableExternalDeclarations.contains n = false
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentFixedWidth.externalDeclarations.contains n = true at hn
      change ResidentByteArray.externalDeclarations.contains n = false
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentString.availableExternalDeclarations.contains n = true at hn
      change ResidentFixedWidth.externalDeclarations.contains n = false
      exact tables_disjoint (by decide +kernel) hn
    · exact (hne rfl).elim
    · change ResidentString.availableExternalDeclarations.contains n = true at hn
      change ResidentByteArray.externalDeclarations.contains n = false
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentByteArray.externalDeclarations.contains n = true at hn
      change ResidentFixedWidth.externalDeclarations.contains n = false
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentByteArray.externalDeclarations.contains n = true at hn
      change ResidentString.availableExternalDeclarations.contains n = false
      exact tables_disjoint (by decide +kernel) hn
    · exact (hne rfl).elim
  disjHelpers := by
    intro s1 s2 f1 f2 _ _ hne h1 h2 n hn
    apply Or.inl
    cases s1 <;> simp at h1 <;> cases s2 <;> simp at h2 <;> subst h1 h2
    · exact (hne rfl).elim
    · change ResidentFixedWidth.helperNames.contains n = true at hn
      change ResidentString.helperNames.contains n = false
      rw [fw_helperNames_eq_plain] at hn
      rw [str_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentFixedWidth.helperNames.contains n = true at hn
      change ResidentByteArray.helperNames.contains n = false
      rw [fw_helperNames_eq_plain] at hn
      rw [ba_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentString.helperNames.contains n = true at hn
      change ResidentFixedWidth.helperNames.contains n = false
      rw [fw_helperNames_eq_plain]
      rw [str_helperNames_eq_plain] at hn
      exact tables_disjoint (by decide +kernel) hn
    · exact (hne rfl).elim
    · change ResidentString.helperNames.contains n = true at hn
      change ResidentByteArray.helperNames.contains n = false
      rw [ba_helperNames_eq_plain]
      rw [str_helperNames_eq_plain] at hn
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentByteArray.helperNames.contains n = true at hn
      change ResidentFixedWidth.helperNames.contains n = false
      rw [fw_helperNames_eq_plain]
      rw [ba_helperNames_eq_plain] at hn
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentByteArray.helperNames.contains n = true at hn
      change ResidentString.helperNames.contains n = false
      rw [ba_helperNames_eq_plain] at hn
      rw [str_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · exact (hne rfl).elim
  declsDisjHelpers := by
    intro s1 s2 f1 f2 _ _ h1 h2 n hn
    cases s1 <;> simp at h1 <;> cases s2 <;> simp at h2 <;> subst h1 h2
    · change ResidentFixedWidth.externalDeclarations.contains n = true at hn
      change ResidentFixedWidth.helperNames.contains n = false
      rw [fw_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentFixedWidth.externalDeclarations.contains n = true at hn
      change ResidentString.helperNames.contains n = false
      rw [str_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentFixedWidth.externalDeclarations.contains n = true at hn
      change ResidentByteArray.helperNames.contains n = false
      rw [ba_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentString.availableExternalDeclarations.contains n = true at hn
      change ResidentFixedWidth.helperNames.contains n = false
      rw [fw_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentString.availableExternalDeclarations.contains n = true at hn
      change ResidentString.helperNames.contains n = false
      rw [str_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentString.availableExternalDeclarations.contains n = true at hn
      change ResidentByteArray.helperNames.contains n = false
      rw [ba_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentByteArray.externalDeclarations.contains n = true at hn
      change ResidentFixedWidth.helperNames.contains n = false
      rw [fw_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentByteArray.externalDeclarations.contains n = true at hn
      change ResidentString.helperNames.contains n = false
      rw [str_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
    · change ResidentByteArray.externalDeclarations.contains n = true at hn
      change ResidentByteArray.helperNames.contains n = false
      rw [ba_helperNames_eq_plain]
      exact tables_disjoint (by decide +kernel) hn
  declClean := by
    intro s fam _ hF d hO
    have hCleanOf : ∀ (hAll : (d != `UInt32.decEq) = true ∧ (d != `panicCore) = true ∧
        (d != ResidentPanicReport.appendName) = true ∧ (d != ResidentPanicReport.appendBoundsName) = true ∧
        (d != ResidentPanicReport.resetName) = true ∧
        ResidentNumeric.externalDeclarations.contains d = false ∧
        ResidentFloat.externalDeclarations.contains d = false ∧
        ResidentFallback.externalDeclarations.contains d = false ∧
        (plan2AllExtSteps.all fun s' => s' == .fixedWidthAvailable || s' == .byteArraysTrustedAvailable || s' == .stringOperationsAvailable || !(plan2ExtStepDecls s').contains d) = true ∧
        (plan2Batch.toList.all fun st => (rlCallSiteRewritesForStep st).toList.all fun r => r.target != .declaration d) = true),
        d ≠ `UInt32.decEq ∧ d ≠ `panicCore ∧ d ≠ ResidentPanicReport.appendName ∧
        d ≠ ResidentPanicReport.appendBoundsName ∧ d ≠ ResidentPanicReport.resetName ∧
        d ∉ ResidentNumeric.externalDeclarations.toList ∧
        (s = .floatAvailable ∨ d ∉ ResidentFloat.externalDeclarations.toList) ∧
        d ∉ ResidentFallback.externalDeclarations.toList ∧
        (∀ s' ∈ plan2AllExtSteps, (match s' with | .fixedWidthAvailable => some fixedWidthFamily | .byteArraysTrustedAvailable => some byteArrayFamily | .stringOperationsAvailable => some stringFamily | _ => none) = none → d ∉ (plan2ExtStepDecls s').toList) ∧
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
      rcases hS' with ((rfl | rfl) | rfl) | hNotC
      · simp at hNone
      · simp at hNone
      · simp at hNone
      · rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)] at hNotC; cases hNotC
    have all : ((ResidentFixedWidth.externalDeclarations ++ ResidentByteArray.externalDeclarations ++
        ResidentString.availableExternalDeclarations).toList.all fun d =>
      (d != `UInt32.decEq) && (d != `panicCore) &&
      (d != ResidentPanicReport.appendName) && (d != ResidentPanicReport.appendBoundsName) &&
      (d != ResidentPanicReport.resetName) && !ResidentNumeric.externalDeclarations.contains d &&
      !ResidentFloat.externalDeclarations.contains d && !ResidentFallback.externalDeclarations.contains d &&
      (plan2AllExtSteps.all fun s' => s' == .fixedWidthAvailable || s' == .byteArraysTrustedAvailable ||
        s' == .stringOperationsAvailable || !(plan2ExtStepDecls s').contains d) &&
      (plan2Batch.toList.all fun st =>
        (rlCallSiteRewritesForStep st).toList.all fun r => r.target != .declaration d)) = true := by
      decide +kernel
    apply hCleanOf
    have mem : d ∈ (ResidentFixedWidth.externalDeclarations ++ ResidentByteArray.externalDeclarations ++
        ResidentString.availableExternalDeclarations).toList := by
      simp only [Array.toList_append, List.mem_append]
      cases s <;> simp at hF <;> subst hF
      · exact Or.inl (Or.inl (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)))
      · exact Or.inr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO))
      · exact Or.inl (Or.inr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hO)))
    simpa only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] using List.all_eq_true.mp all d mem

theorem link_ok_of_stringSuite_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentFixedWidth.externalDeclarations.contains d.name = true ∨
      ResidentByteArray.externalDeclarations.contains d.name = true ∨
      ResidentString.availableExternalDeclarations.contains d.name = true)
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
    link_ok_of_general_ext_accepted stringSuite hAcc hSup hEntriesNd hResExt
      (fun d hd attr hV => by
        rw [stringSuite.ownsDecl_iff]
        rcases hExtsInFamily d hd attr hV with hFW | hBA | hStr
        · exact ⟨.fixedWidthAvailable, by decide +kernel, fixedWidthFamily, rfl, hFW⟩
        · exact ⟨.byteArraysTrustedAvailable, by decide +kernel, byteArrayFamily, rfl, hBA⟩
        · exact ⟨.stringOperationsAvailable, by decide +kernel, stringFamily, rfl, hStr⟩)
      hCore
  exact ⟨raw, lowered, linked, report, hLow, hTail, hLink, hVal, hMem,
    Array.isEmpty_iff.mp hRtEmp, hImpNone, hImpEmp, hExp⟩

theorem compileBinaryArtifact_ok_of_stringSuite_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hExtsInFamily : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      ResidentFixedWidth.externalDeclarations.contains d.name = true ∨
      ResidentByteArray.externalDeclarations.contains d.name = true ∨
      ResidentString.availableExternalDeclarations.contains d.name = true)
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
  compileBinaryArtifact_ok_of_general_ext_accepted stringSuite hAcc hSup hEntriesNd hResExt
    (fun d hd attr hV => by
      rw [stringSuite.ownsDecl_iff]
      rcases hExtsInFamily d hd attr hV with hFW | hBA | hStr
      · exact ⟨.fixedWidthAvailable, by decide +kernel, fixedWidthFamily, rfl, hFW⟩
      · exact ⟨.byteArraysTrustedAvailable, by decide +kernel, byteArrayFamily, rfl, hBA⟩
      · exact ⟨.stringOperationsAvailable, by decide +kernel, stringFamily, rfl, hStr⟩)
    hCore

private def ofListDecl : LCNF.Decl .impure := {
  name := `String.ofList
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`cap⟩, binderName := `cap, type := LCNF.ImpureType.tobject, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def strWitnessMainCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.object,
         value := .fap `String.ofList #[.fvar ⟨`x⟩] }
    (.return ⟨`res⟩)

private def strWitnessMainDecl : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.object, borrow := false }]
  value := .code strWitnessMainCode
  inlineAttr? := none }

private def stringWitnessProgram : ImpureProgram :=
  { decls := #[ofListDecl, strWitnessMainDecl] }

private def stringWitnessModule : Spec.Module :=
  Spec.Module.ofProgram stringWitnessProgram (metadata := fun _ => {})

private theorem strWitness_bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem strWitness_bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

/-- The wrapper calls the one String operation that requires an extra scalar unbox helper. -/
theorem stringWitness_compiles {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted stringWitnessModule `main ∧
    (binaryBackend lookupExport).Supported stringWitnessModule.program #[`main] ∧
    (∃ source linked report,
      Fir.Compiler.Contract.lowerWithTailCalls stringWitnessModule.program = .ok source ∧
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
      compileBinaryArtifact stringWitnessModule.program #[`main] = .ok art ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      binaryName `main ∈ art.linked.exports) ∨
     compileBinaryArtifact stringWitnessModule.program #[`main] = .error binaryTooLargeError) := by
  have hHygAll : ∀ d ∈ stringWitnessProgram.decls, ImpureHygiene.declHygienic d = true := by
    intro d hd
    simp only [stringWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [ImpureHygiene.declHygienic, ofListDecl, strWitnessMainDecl, strWitnessMainCode, ImpureHygiene.paramIds,
        ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, strWitness_bindersUnique_go_cons,
        strWitness_bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
        ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
        LCNF.ImpureType.object, LCNF.ImpureType.tobject]
  have hUnref : Unrefined.unrefined stringWitnessModule `main = true := by
    apply Unrefined.unrefined_of_program
    intro d hd p hp
    simp only [stringWitnessModule, Spec.Module.ofProgram, stringWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [ofListDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
    · simp only [strWitnessMainDecl, List.mem_toArray, List.mem_singleton] at hp; subst hp; rfl
  have hMod : Spec.checkModule .bits32 stringWitnessModule = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC stringWitnessProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; exact hHygAll
      · rw [Array.all_eq_true']; intro d hd
        simp only [stringWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> decide +kernel
    simp only [Spec.checkModule, stringWitnessModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [stringWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel
  have hAcc : Accepted stringWitnessModule `main := by
    refine ⟨?_, hUnref⟩
    unfold Spec.checkTier1Wide
    cases h1 : Spec.checkTier1Closures .bits32 stringWitnessModule `main with
    | ok _ => rfl
    | error _ =>
        simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCert : (Spec.RC.certifyClosures true .bits32 stringWitnessModule `main).isOk = true := by
          decide +kernel
        cases hC1 : Spec.RC.certifyClosures true .bits32 stringWitnessModule `main with
        | ok _ => rfl
        | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
  have hWasmSup : Fir.Wasm.WasmSupported stringWitnessProgram := by
    unfold Fir.Wasm.WasmSupported Fir.Wasm.supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    have hH := hHygAll d hd
    simp only [stringWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hH]; decide +kernel
  have hSupEntries : SupportedEntries stringWitnessModule.program #[`main] := by
    refine ⟨hWasmSup, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he; subst he
    exact ⟨strWitnessMainDecl, by simp [stringWitnessModule, Spec.Module.ofProgram, stringWitnessProgram], rfl, _, rfl⟩
  have hResExt : ∀ d ∈ stringWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr → Fir.Compiler.Contract.residentExtern d = true := by
    intro d hd attr hV
    simp only [stringWitnessModule, Spec.Module.ofProgram, stringWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · decide +kernel
    · cases hV
  have hExtsInFamily : ∀ d ∈ stringWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr →
      ResidentFixedWidth.externalDeclarations.contains d.name = true ∨
      ResidentByteArray.externalDeclarations.contains d.name = true ∨
      ResidentString.availableExternalDeclarations.contains d.name = true := by
    intro d hd attr hV
    simp only [stringWitnessModule, Spec.Module.ofProgram, stringWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (by decide +kernel))
    · cases hV
  have hEntriesNd : (#[`main] : Array Name).toList.Nodup := by decide +kernel
  have hCore : ∀ raw, Fir.Wasm.lower stringWitnessProgram = .ok raw → CoreLinkableModule raw := by
    intro raw hLow
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff] at hLow
    obtain ⟨declared, externals, hDeclOk, _, _, _, hRawMod⟩ := hLow
    have hCN : Fir.Wasm.cachedDeclarationNames stringWitnessProgram = #[] := by
      unfold Fir.Wasm.cachedDeclarationNames
      have hCMain : Fir.Wasm.collectCachedCallsCode #[] strWitnessMainCode = #[] := by
        simp [strWitnessMainCode, Fir.Wasm.collectCachedCallsCode]
      change #[ofListDecl, strWitnessMainDecl].foldl _ #[] = #[]
      rw [← Array.foldl_toList]
      simp [ofListDecl, strWitnessMainDecl, hCMain]
    rw [hCN] at hDeclOk
    -- Exact lowered `mainFn`
    have hAbiObj : Fir.Wasm.checkedAbiKind LCNF.ImpureType.object = .ok .object := rfl
    let mainFn : Function := {
      name := `main, params := #[(⟨`x⟩, .object)], results := #[.object]
      locals := #[(⟨`res⟩, .object)]
      body := [.localGet ⟨`x⟩, .call (.declaration `String.ofList), .localSet ⟨`res⟩,
        .localGet ⟨`res⟩, .ret] }
    have hMainOk : Fir.Wasm.lowerDeclWithClosureCandidates stringWitnessProgram #[] none strWitnessMainDecl =
        .ok (some mainFn) := by
      have hP : Fir.Wasm.addDeclarationParams stringWitnessProgram strWitnessMainDecl = .ok [(⟨`x⟩, .object)] := by
        simp [Fir.Wasm.addDeclarationParams, strWitnessMainDecl, Fir.Wasm.insertLocal,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      have hL : Fir.Wasm.collectLocals [] strWitnessMainCode =
          .ok [(⟨`res⟩, .object)] := by
        simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions, Fir.Wasm.applyLocalKindInsertions,
          Fir.Wasm.letValueKind, strWitnessMainCode, hAbiObj,
          Fir.Wasm.insertLocal, Bind.bind, Except.bind, pure, Except.pure]
      have hFind1 : stringWitnessProgram.findDecl? `String.ofList = some ofListDecl := rfl
      have hEff1 : Fir.Wasm.effectiveDeclarationResultKind? ofListDecl = some .object := rfl
      have hRL : Fir.Wasm.refineNamedCallLocalKinds stringWitnessProgram
          [(⟨`res⟩, .object)]
          strWitnessMainCode =
          .ok [(⟨`res⟩, .object)] := by
        simp [Fir.Wasm.refineNamedCallLocalKinds, Fir.Wasm.collectEffectiveLocalKindUpdates,
          Fir.Wasm.applyEffectiveLocalKindUpdates, Fir.Wasm.effectiveLetValueKind, strWitnessMainCode,
          Fir.Wasm.letValueKind, hAbiObj,
          hFind1, hEff1, AbiKind.leanCompatible,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      let mainCtx : Fir.Wasm.Context := {
        program := stringWitnessProgram
        localKinds := [(⟨`x⟩, .object), (⟨`res⟩, .object)]
        cachedDeclarations := #[]
        closureCandidates? := none }
      have hCode : Fir.Wasm.compileCode mainCtx strWitnessMainCode = .ok mainFn.body := by
        unfold strWitnessMainCode
        have hV1 : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.object,
              value := .fap `String.ofList #[.fvar ⟨`x⟩] } =
            .ok [.localGet ⟨`x⟩, .call (.declaration `String.ofList)] := by
          unfold Fir.Wasm.compileLetValue Fir.Wasm.compileDeclarationArguments
          dsimp only [mainCtx]; rw [hFind1]
          simp only [ofListDecl, ← Array.foldlM_toList, Array.toList_zip,
            List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil]
          rfl
        have hRet : Fir.Wasm.compileCode mainCtx (.return ⟨`res⟩) = .ok [.localGet ⟨`res⟩, .ret] :=
          Fir.Wasm.compileCode_return rfl
        have h1 := Fir.Wasm.compileCode_let hV1 hRet
        simpa [mainFn, List.append_assoc] using h1
      unfold Fir.Wasm.lowerDeclWithClosureCandidates
      rw [show strWitnessMainDecl.value = .code strWitnessMainCode from rfl]
      simp only [hP, hL, hRL, Bind.bind, Except.bind, pure, Except.pure,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      dsimp only [mainCtx] at hCode
      rw [hCode]; rfl
    have hDeclEq : declared = #[mainFn] := by
      have hDecls : stringWitnessProgram.decls.toList =
          [ofListDecl, strWitnessMainDecl] := rfl
      have hCalc : stringWitnessProgram.decls.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates stringWitnessProgram #[] none) = .ok #[mainFn] := by
        rw [← Array.toArray_toList (xs := stringWitnessProgram.decls), List.filterMapM_toArray, hDecls]
        simp only [List.filterMapM_cons, List.filterMapM_nil,
          show Fir.Wasm.lowerDeclWithClosureCandidates stringWitnessProgram #[] none ofListDecl = .ok none from rfl,
          hMainOk, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      dsimp only [Option.map] at hDeclOk
      exact Except.ok.inj (hDeclOk.symm.trans hCalc)
    subst hDeclEq
    have hAppliedEmpty : Fir.Wasm.applyFunctions stringWitnessProgram stringWitnessProgram.decls #[mainFn] = #[] := by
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
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hH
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
    link_ok_of_stringSuite_accepted hAcc hSupEntries hEntriesNd hResExt hExtsInFamily hCore
  have hComp := compileBinaryArtifact_ok_of_stringSuite_accepted hAcc hSupEntries hEntriesNd hResExt hExtsInFamily hCore
  refine ⟨hAcc, ?_, ⟨lowered, linked, report, hTail, hLink, hVal, hMem, hImpEmpty, hRtEmpty, hExp `main (by simp)⟩, ?_⟩
  · exact ⟨hSupEntries, hResExt⟩
  · rcases hComp with ⟨art, hC, _, _, _, _, hSz, hE⟩ | hTL
    · exact Or.inl ⟨art, hC, hSz, hE `main (by simp)⟩
    · exact Or.inr hTL

end Fir.Compiler.LinkCoverageGeneral
