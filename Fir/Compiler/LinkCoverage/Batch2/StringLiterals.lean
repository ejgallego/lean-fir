import Fir.Compiler.LinkCoverage.Batch2.Operations

/-! The linking step for string literals. -/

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

def rlitBOp : rlitBinding → RuntimeOp | rlitBindingMk op _ _ => op
def rlitBNm : rlitBinding → Name | rlitBindingMk _ nm _ => nm
def rlitBFn : rlitBinding → Function | rlitBindingMk _ _ fn => fn

theorem plan2_step_stringLiterals
    (pm4 : Fir.Wasm.Module) (skeletons3 preHelpers : Array Function)
    (opsAll : Array RuntimeOp)
    (hRtNdAll : opsAll.toList.Nodup)
    (hFns : pm4.functions = skeletons3 ++ #[{
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm
          | none => match rfRuntimeName? p.1 with
            | some nm => .declaration nm | none => .runtime p.1)] }] ++ preHelpers)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hPreNR : ∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hRtEq : pm4.runtimeOperations = opsAll.filter ResidentLiteral.isStringLiteral)
    (hAllStr : ∀ op ∈ opsAll.toList,
      (rsbRuntimeName? op).isSome = true ∨ (rfRuntimeName? op).isSome = true ∨
      (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true))
    (hImps : pm4.imports = pm4.runtimeOperations.mapIdx runtimeImport)
    (hMem : pm4.memory = some ResidentRuntime.residentMemory)
    (hFamFns : ∀ f ∈ pm4.functions.toList, coreFamilyOfName f.name ≤ 18)
    (hFamExps : ∀ e ∈ pm4.exports.toList, coreFamilyOfName e ≤ 18)
    (hHasAlloc : pm4.functions.any (·.name == ResidentAllocator.allocateName) = true) :
    let probe5 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup opsAll p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }
    ∃ (pm5 : Fir.Wasm.Module) (strFns : Array Function),
      rlApplyStep false .stringLiterals pm4 = .ok pm5 ∧
      pm5.functions = skeletons3 ++ #[probe5] ++ preHelpers ++ strFns ∧
      pm5.runtimeOperations = #[] ∧
      pm5.imports = #[] ∧
      pm5.memory = some ResidentRuntime.residentMemory ∧
      pm5.globals = pm4.globals ∧
      pm5.initializers = pm4.initializers ∧
      pm5.closureDispatch = pm4.closureDispatch ∧
      pm5.closureDescriptors = pm4.closureDescriptors ∧
      pm5.dataSegments = pm4.dataSegments ∧
      pm5.exports = strFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm4.exports ∧
      (∀ e ∈ pm4.exports.toList, e ∈ pm5.exports.toList) ∧
      (∀ e ∈ pm5.exports.toList, coreFamilyOfName e ≤ 19) ∧
      (strFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ strFns.toList, ∃ (ord : Nat) (op : RuntimeOp),
        op ∈ pm4.runtimeOperations.toList ∧
        ResidentLiteral.isStringLiteral op = true ∧
        ResidentLiteral.literalFunction ord op = .ok f ∧
        f.name = ResidentLiteral.stringName ord ∧
        coreFamilyOfName f.name = 19 ∧
        (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
        NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount f.body) ∧
      (∀ op ∈ pm4.runtimeOperations.toList,
        ∃ f ∈ strFns.toList,
          f.name = ResidentLiteral.stringName (pm4.runtimeOperations.toList.idxOf op) ∧
          f.signature = op.signature) := by
  intro probe5
  let strOps := pm4.runtimeOperations
  have hStrOpsNd : strOps.toList.Nodup := by
    rw [show strOps = opsAll.filter ResidentLiteral.isStringLiteral from hRtEq, Array.toList_filter]
    exact hRtNdAll.filter _
  have hFiltStr : pm4.runtimeOperations.filter ResidentLiteral.isStringLiteral = strOps := by
    rw [Array.filter_eq_self]; intro op hop
    have hM : op ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ (Array.mem_toList_iff.mpr hop)
    rw [Array.toList_filter, List.mem_filter] at hM; exact hM.2
  have hImpNoDecl : ∀ imp ∈ pm4.imports.toList, imp.declaration? = none := by
    intro imp himp; rw [hImps] at himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    rw [← hAt]; simp [runtimeImport, Import.declaration?]
  have hStrFam19 : ∀ (ord : Nat), coreFamilyOfName (ResidentLiteral.stringName ord) = 19 := by
    intro ord
    unfold ResidentLiteral.stringName coreFamilyOfName
    have hP : hasPrefix ("fir_string_literal_" ++ toString ord) "fir_string_literal_" = true :=
      hasPrefix_append_self "fir_string_literal_" (toString ord)
    have hNotOther : ∀ (p : String), p ∈ ["fir_oproj_", "fir_uproj_", "fir_sproj_", "fir_cproj_", "fir_cmatch_",
        "fir_alloc_ctor_", "fir_nat_literal_", "fir_alloc_closure_", "fir_setter_",
        "fir_inc_", "fir_release_", "fir_set_tag_", "fir_cache_set_"] →
        hasPrefix ("fir_string_literal_" ++ toString ord) p = false := by
      intro p hp
      have hDisj : (["fir_oproj_", "fir_uproj_", "fir_sproj_", "fir_cproj_", "fir_cmatch_",
          "fir_alloc_ctor_", "fir_nat_literal_", "fir_alloc_closure_", "fir_setter_",
          "fir_inc_", "fir_release_", "fir_set_tag_", "fir_cache_set_"].all fun q =>
          !(q.toList.take 19 == "fir_string_literal_".toList.take q.toList.length)) = true := by decide +kernel
      have hD := List.all_eq_true.mp hDisj p hp
      cases hH : hasPrefix ("fir_string_literal_" ++ toString ord) p with
      | false => rfl
      | true =>
          unfold hasPrefix at hH
          have hPref := List.isPrefixOf_iff_prefix.mp hH
          obtain ⟨t, ht⟩ := hPref
          rw [String.toList_append] at ht
          have hLenLe : p.toList.length ≤ "fir_string_literal_".toList.length := by
            have hL : (["fir_oproj_", "fir_uproj_", "fir_sproj_", "fir_cproj_", "fir_cmatch_",
              "fir_alloc_ctor_", "fir_nat_literal_", "fir_alloc_closure_", "fir_setter_",
              "fir_inc_", "fir_release_", "fir_set_tag_", "fir_cache_set_"].all fun q =>
              decide (q.toList.length ≤ "fir_string_literal_".toList.length)) = true := by decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hL p hp)
          have hTk := congrArg (List.take p.toList.length) ht
          rw [List.take_left, List.take_append_of_le_length hLenLe] at hTk
          have hLen19 : "fir_string_literal_".toList.length = 19 := rfl
          have hTk19 : p.toList.take 19 = p.toList := List.take_of_length_le (by omega)
          rw [hTk19, hTk] at hD; simp at hD
    have hNeEq : ∀ s : String, s ∈ ["fir_getTag", "fir_isShared", "fir_take_closure_application",
        "fir_inc_once", "fir_release_header", "fir_dec_once", "fir_mark_persistent"] →
        ("fir_string_literal_" ++ toString ord == s) = false := by
      intro s hs
      have hSL : (["fir_getTag", "fir_isShared", "fir_take_closure_application",
          "fir_inc_once", "fir_release_header", "fir_dec_once", "fir_mark_persistent"].all fun q =>
          !hasPrefix q "fir_string_literal_") = true := by decide +kernel
      cases hEq : ("fir_string_literal_" ++ toString ord == s) with
      | false => rfl
      | true =>
          have hEqS := beq_iff_eq.mp hEq
          have hF := List.all_eq_true.mp hSL s hs
          rw [← hEqS, hasPrefix_append_self] at hF; cases hF
    have hNotInList : ∀ (ns : List Name), (ns.all fun n => match n with | .str .anonymous q => !hasPrefix q "fir_string_literal_" | _ => true) = true →
        ns.contains (Name.mkSimple ("fir_string_literal_" ++ toString ord)) = false := by
      intro ns hA
      cases hC : ns.contains (Name.mkSimple ("fir_string_literal_" ++ toString ord)) with
      | false => rfl
      | true =>
          have hF := List.all_eq_true.mp hA _ (List.contains_iff_mem.mp hC)
          simp only [Name.mkSimple, hasPrefix_append_self] at hF; cases hF
    have hNotAlloc : ResidentAllocator.installedFunctionNames.contains (Name.mkSimple ("fir_string_literal_" ++ toString ord)) = false := by
      rw [← Array.contains_toList]
      exact hNotInList ResidentAllocator.installedFunctionNames.toList (by decide +kernel)
    have hS : s!"fir_string_literal_{ord}" = "fir_string_literal_" ++ toString ord := rfl
    rw [hS]
    simp only [Name.mkSimple, hP, hNotAlloc,
      hNeEq "fir_getTag" (by simp), hNeEq "fir_isShared" (by simp),
      hNeEq "fir_take_closure_application" (by simp), hNeEq "fir_inc_once" (by simp),
      hNeEq "fir_release_header" (by simp), hNeEq "fir_dec_once" (by simp),
      hNeEq "fir_mark_persistent" (by simp),
      hNotOther "fir_oproj_" (by simp), hNotOther "fir_uproj_" (by simp), hNotOther "fir_sproj_" (by simp),
      hNotOther "fir_cproj_" (by simp), hNotOther "fir_cmatch_" (by simp), hNotOther "fir_alloc_ctor_" (by simp),
      hNotOther "fir_nat_literal_" (by simp), hNotOther "fir_alloc_closure_" (by simp), hNotOther "fir_setter_" (by simp),
      hNotOther "fir_inc_" (by simp), hNotOther "fir_release_" (by simp), hNotOther "fir_set_tag_" (by simp),
      hNotOther "fir_cache_set_" (by simp),
      hNotInList [ResidentScalarBox.boxUInt8Name, ResidentScalarBox.boxUInt16Name,
        ResidentScalarBox.boxUInt16TaggedName, ResidentScalarBox.boxUInt32Name,
        ResidentScalarBox.boxUInt64Name, ResidentScalarBox.boxUInt64ObjectName,
        ResidentScalarBox.boxUSizeName, ResidentScalarBox.unboxUInt8Name,
        ResidentScalarBox.unboxUInt16Name, ResidentScalarBox.unboxUInt32Name,
        ResidentScalarBox.unboxUInt64Name, ResidentScalarBox.unboxUSizeName] (by decide +kernel),
      hNotInList lcRnumHelperNamesLit (by decide +kernel),
      hNotInList lcRbnHelperNamesLit (by decide +kernel),
      hNotInList [ResidentFloat.float32BoxName, ResidentFloat.float32UnboxName,
        ResidentFloat.boxName, ResidentFloat.unboxName] (by decide +kernel),
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hStrLitOk : ∀ (ord : Nat) (op : RuntimeOp),
      op ∈ strOps.toList →
      ∃ fn, ResidentLiteral.literalFunction ord op = .ok fn ∧
        fn.name = ResidentLiteral.stringName ord ∧
        fn.signature = op.signature ∧
        (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧
        NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount fn.body := by
    intro ord op hop
    have hInAll : op ∈ opsAll.toList ∧ ResidentLiteral.isStringLiteral op = true := by
      simpa [strOps, hRtEq, Array.toList_filter] using hop
    have hLit0 : (ResidentLiteral.literalFunction 0 op).isOk = true := by
      rcases hAllStr op hInAll.1 with hRsb | hRf | hS
      · cases op <;> simp [ResidentLiteral.isStringLiteral, rsbRuntimeName?] at hInAll hRsb
      · cases op <;> simp [ResidentLiteral.isStringLiteral, rfRuntimeName?] at hInAll hRf
      · exact hS.2
    cases op with
    | literal lit res =>
        cases lit with
        | str s =>
            unfold ResidentLiteral.literalFunction rlitStringFn at hLit0 ⊢
            cases hWF : (RuntimeOp.literal (.str s) res).abiWellFormed with
            | false =>
                simp only [hWF, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
                  MonadExceptOf.throw, Except.isOk] at hLit0
                cases hLit0
            | true =>
                simp only [hWF, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hLit0 ⊢
                cases hRes : (res == .object || res == .tobject) with
                | false =>
                    simp only [hRes, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
                      MonadExceptOf.throw, Except.isOk] at hLit0
                    cases hLit0
                | true =>
                    simp only [hRes, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hLit0 ⊢
                    cases hW1 : rlitCheckedByteCount s.toUTF8.data.toList.length with
                    | error _ => simp only [hW1, Except.isOk] at hLit0; cases hLit0
                    | ok byteCount =>
                        simp only [hW1] at hLit0 ⊢
                        cases hW2 : rlitCheckedWord "string allocation bytes"
                            (Concrete.align8 (Concrete.headerBytes + s.toUTF8.data.toList.length)) with
                        | error _ => simp only [hW2, Except.isOk] at hLit0; cases hLit0
                        | ok allocB =>
                            simp only [hW2] at hLit0 ⊢
                            have hNmEq : rlitOpName ord (.literal (.str s) res) = ResidentLiteral.stringName ord := rfl
                            refine ⟨_, rfl, hNmEq, ?_, ?_, ?_⟩
                            · unfold Function.signature RuntimeOp.signature; simp
                            · have hAllNR : ∀ (xs : List Instruction), xs.all noRuntimeOpBool = true → ∀ x ∈ xs, NoRuntimeOpInstr x :=
                                fun xs h x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp h x hx)
                              apply hAllNR
                              have hZero : (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + s.toUTF8.data.toList.length))).all noRuntimeOpBool = true := by
                                unfold rlitZeroAlloc; rw [List.all_eq_true]; intro y hy
                                obtain ⟨k, _, hK⟩ := List.mem_flatMap.mp hy
                                simp only [rlitStore32, List.append_assoc, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hK
                                rcases hK with rfl | rfl | rfl <;> simp [noRuntimeOpBool]
                              have hBytes : (rlitStringByteStores s.toUTF8.data.toList).all noRuntimeOpBool = true := by
                                unfold rlitStringByteStores; rw [List.all_eq_true]; intro y hy
                                obtain ⟨p, _, hP⟩ := List.mem_flatMap.mp hy
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
                                rcases hP with rfl | rfl | rfl <;> simp [noRuntimeOpBool]
                              have hRetag : (rlitRetagAddr res).all noRuntimeOpBool = true := by
                                unfold rlitRetagAddr; simp [noRuntimeOpBool]
                              simp only [List.all_append, hZero, hBytes, hRetag, rlitStringHeaderStores, rlitStore32,
                                List.all_cons, List.all_nil, noRuntimeOpBool, Bool.and_self]
                            · apply noCacheGlobal_of_noGlobalAccess
                              have hZero : (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + s.toUTF8.data.toList.length))).all noGlobalAccessBool = true := by
                                unfold rlitZeroAlloc; rw [List.all_eq_true]; intro y hy
                                obtain ⟨k, _, hK⟩ := List.mem_flatMap.mp hy
                                simp only [rlitStore32, List.append_assoc, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hK
                                rcases hK with rfl | rfl | rfl <;> simp [noGlobalAccessBool]
                              have hBytes : (rlitStringByteStores s.toUTF8.data.toList).all noGlobalAccessBool = true := by
                                unfold rlitStringByteStores; rw [List.all_eq_true]; intro y hy
                                obtain ⟨p, _, hP⟩ := List.mem_flatMap.mp hy
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
                                rcases hP with rfl | rfl | rfl <;> simp [noGlobalAccessBool]
                              have hRetag : (rlitRetagAddr res).all noGlobalAccessBool = true := by
                                unfold rlitRetagAddr; simp [noGlobalAccessBool]
                              simp only [List.all_append, hZero, hBytes, hRetag, rlitStringHeaderStores, rlitStore32,
                                List.all_cons, List.all_nil, noGlobalAccessBool, Bool.and_self]
        | _ => simp [ResidentLiteral.isStringLiteral] at hInAll
    | _ => simp [ResidentLiteral.isStringLiteral] at hInAll
  -- Build bindings via `strOps.toList.zipIdx.toArray.mapM`
  let mkStrBind : RuntimeOp × Nat → Except ResidentLiteral.LinkError rlitBinding := fun (op, ord) => do
    let name := rlitOpName ord op
    if pm4.imports.any (·.declaration? == some name) ||
        pm4.functions.any (·.name == name) || pm4.exports.contains name then
      throw (ResidentLiteral.LinkError.reservedDeclaration name)
    let fn ← ResidentLiteral.literalFunction ord op
    return rlitBindingMk op name fn
  have hMapM : ∀ (xs : List (RuntimeOp × Nat)),
      (∀ p ∈ xs, p.1 ∈ strOps.toList) →
      ∃ (bs : List rlitBinding),
        xs.mapM mkStrBind = .ok bs ∧
        bs.length = xs.length ∧
        ∀ k (hk1 : k < xs.length) (hk2 : k < bs.length),
          rlitBOp bs[k] = xs[k].1 ∧ rlitBNm bs[k] = ResidentLiteral.stringName xs[k].2 ∧
          ResidentLiteral.literalFunction xs[k].2 xs[k].1 = .ok (rlitBFn bs[k]) ∧
          (rlitBFn bs[k]).name = ResidentLiteral.stringName xs[k].2 ∧
          (rlitBFn bs[k]).signature = xs[k].1.signature ∧
          (∀ x ∈ (rlitBFn bs[k]).body, NoRuntimeOpInstr x) ∧
          NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount (rlitBFn bs[k]).body := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, rfl, fun k hk => by cases hk⟩
    | cons hd tl ih =>
        intro hSub
        rcases hd with ⟨op, ord⟩
        have hOpIn := hSub (op, ord) List.mem_cons_self
        have hIsStr : ResidentLiteral.isStringLiteral op = true := by
          have hM : op ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ hOpIn
          rw [Array.toList_filter, List.mem_filter] at hM; exact hM.2
        have hOpNm : rlitOpName ord op = ResidentLiteral.stringName ord := by
          cases op with
          | literal lit res => cases lit <;> simp [ResidentLiteral.isStringLiteral] at hIsStr <;> rfl
          | _ => simp [ResidentLiteral.isStringLiteral] at hIsStr
        have h19 := hStrFam19 ord
        have hNotImp : pm4.imports.any (·.declaration? == some (ResidentLiteral.stringName ord)) = false := by
          cases hA : pm4.imports.any (·.declaration? == some (ResidentLiteral.stringName ord)) with
          | false => rfl
          | true =>
              obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
              rw [hImpNoDecl pm4.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
        have hNotFn : pm4.functions.any (·.name == ResidentLiteral.stringName ord) = false := by
          cases hA : pm4.functions.any (·.name == ResidentLiteral.stringName ord) with
          | false => rfl
          | true =>
              obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
              have h18 := hFamFns pm4.functions[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
              rw [beq_iff_eq.mp hEq, h19] at h18; omega
        have hNotExp : pm4.exports.contains (ResidentLiteral.stringName ord) = false := by
          cases hC : pm4.exports.contains (ResidentLiteral.stringName ord) with
          | false => rfl
          | true =>
              have h18 := hFamExps _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
              rw [h19] at h18; omega
        obtain ⟨fn, hFnOk, hFnNm, hFnSig, hFnNR, hFnNC⟩ := hStrLitOk ord op hOpIn
        obtain ⟨bs, hBsOk, hLen, hAt⟩ := ih fun p hp => hSub p (List.mem_cons_of_mem _ hp)
        have hOneOk : mkStrBind (op, ord) = .ok (rlitBindingMk op (ResidentLiteral.stringName ord) fn) := by
          simp only [mkStrBind, hOpNm, hNotImp, hNotFn, hNotExp, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hFnOk, Bind.bind, Except.bind, pure, Except.pure]
        refine ⟨rlitBindingMk op (ResidentLiteral.stringName ord) fn :: bs, ?_, by simp [hLen], fun k hk1 hk2 => ?_⟩
        · rw [List.mapM_cons, hOneOk, hBsOk]; rfl
        · cases k with
          | zero => exact ⟨rfl, rfl, hFnOk, hFnNm, hFnSig, hFnNR, hFnNC⟩
          | succ k' => exact hAt k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
  obtain ⟨bsList, hBsListOk, hBsLen, hBsAt⟩ := hMapM strOps.toList.zipIdx (fun p hp => mem_fst_of_mem_zipIdx hp)
  have hLenStr : bsList.length = strOps.size := by simpa using hBsLen
  let bindings : Array rlitBinding := bsList.toArray
  let strFns : Array Function := bindings.map rlitBFn
  have hBsOk : strOps.toList.zipIdx.toArray.mapM mkStrBind = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hBsListOk]; rfl
  have hStrNmInj : ∀ a b : Nat, ResidentLiteral.stringName a = ResidentLiteral.stringName b → a = b := by
    intro a b hEq
    unfold ResidentLiteral.stringName Name.mkSimple at hEq
    injection hEq with _ hS
    have hApp : "fir_string_literal_" ++ toString a = "fir_string_literal_" ++ toString b := hS
    have hToStr : toString a = toString b := by
      have := congrArg String.toList hApp
      rw [String.toList_append, String.toList_append] at this
      exact String.ext (List.append_cancel_left this)
    exact nat_toString_inj hToStr
  have hStrFnsNd : (strFns.map (·.name)).toList.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro a b ha hb hlt hEq
    have ha' : a < strOps.size := by simpa [strFns, bindings, hLenStr] using ha
    have hb' : b < strOps.size := by simpa [strFns, bindings, hLenStr] using hb
    have hA := hBsAt a (by simpa using ha') (by omega)
    have hB := hBsAt b (by simpa using hb') (by omega)
    simp only [strFns, bindings, Array.getElem_toList, Array.getElem_map, List.getElem_toArray] at hEq
    rw [hA.2.2.2.1, hB.2.2.2.1] at hEq
    simp only [List.getElem_zipIdx, Nat.zero_add] at hEq
    exact Nat.ne_of_lt hlt (hStrNmInj a b hEq)
  -- HashMap lookup for `names`
  let namesMap : Std.HashMap RuntimeOp Name :=
    bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun m b => m.insert (rlitBOp b) (rlitBNm b)
  have hNamesGet : ∀ op, namesMap.get? op =
      if op ∈ strOps.toList then some (ResidentLiteral.stringName (strOps.toList.idxOf op)) else none := by
    have hFold : ∀ (xs : List rlitBinding) (acc : Std.HashMap RuntimeOp Name),
        (xs.map rlitBOp).Nodup →
        ∀ op, (xs.foldl (fun m b => m.insert (rlitBOp b) (rlitBNm b)) acc).get? op =
          match xs.find? (fun b => rlitBOp b == op) with
          | some b => some (rlitBNm b)
          | none => acc.get? op := by
      intro xs; induction xs with
      | nil => intro acc _ op; rfl
      | cons b tl ih =>
          intro acc hNd op
          rw [List.map_cons, List.nodup_cons] at hNd
          simp only [List.foldl_cons, List.find?_cons]
          rw [ih _ hNd.2 op]
          by_cases hEq : (rlitBOp b == op) = true
          · have hBEq := beq_iff_eq.mp hEq
            have hNone : tl.find? (fun c => rlitBOp c == op) = none := by
              rw [List.find?_eq_none]; intro c hc hC
              exact hNd.1 (hBEq.symm ▸ (beq_iff_eq.mp hC) ▸ List.mem_map_of_mem hc)
            simp [hEq, hNone, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hBEq]
          · have hF := Bool.eq_false_iff.mpr hEq
            simp only [hF]
            cases tl.find? (fun c => rlitBOp c == op) with
            | some _ => rfl
            | none => simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hF]
    have hOpsEq : bindings.toList.map rlitBOp = strOps.toList := by
      apply List.ext_getElem (by simpa [bindings] using hBsLen)
      intro i h1 h2
      have hi : i < strOps.toList.zipIdx.length := by simpa using h2
      have hK := hBsAt i hi (by simpa [bindings] using h1)
      simpa [bindings, List.getElem_zipIdx] using hK.1
    intro op
    unfold namesMap
    rw [← Array.foldl_toList, hFold bindings.toList _ (hOpsEq ▸ hStrOpsNd) op]
    by_cases hIn : op ∈ strOps.toList
    · simp only [hIn, ↓reduceIte]
      have hIdxLt : strOps.toList.idxOf op < strOps.toList.length := List.idxOf_lt_length_of_mem hIn
      have hIdxB : strOps.toList.idxOf op < bsList.length := by rw [hBsLen]; simpa using hIdxLt
      have hFind : bindings.toList.find? (fun b => rlitBOp b == op) = some (bsList[strOps.toList.idxOf op]'hIdxB) := by
        rw [List.find?_eq_some_iff_getElem]
        have hK := hBsAt (strOps.toList.idxOf op) (by simpa using hIdxLt) hIdxB
        refine ⟨by simp [hK.1, List.getElem_zipIdx, List.getElem_idxOf hIdxLt], strOps.toList.idxOf op, by simpa [bindings] using hIdxB, rfl, fun j hj => ?_⟩
        have hJ := hBsAt j (by simp; omega) (by omega)
        simp only [bindings, Array.getElem_toList, List.getElem_toArray, hJ.1, List.getElem_zipIdx]
        have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hStrOpsNd)
        have hNe := hPw j (strOps.toList.idxOf op) (by omega) hIdxLt hj
        have hNe' : strOps[j] ≠ op := fun hEq => hNe (hEq.trans (List.getElem_idxOf hIdxLt).symm)
        simp [beq_false_of_ne hNe']
      rw [hFind]
      have hK := hBsAt (strOps.toList.idxOf op) (by simpa using hIdxLt) hIdxB
      simpa [List.getElem_zipIdx] using congrArg some hK.2.1
    · simp only [hIn, ↓reduceIte]
      have hNone : bindings.toList.find? (fun b => rlitBOp b == op) = none := by
        rw [List.find?_eq_none]; intro b hb hEq
        have hMem : op ∈ bindings.toList.map rlitBOp := List.mem_map.mpr ⟨b, hb, beq_iff_eq.mp hEq⟩
        exact hIn (hOpsEq ▸ hMem)
      rw [hNone]; simp [Std.HashMap.get?_eq_getElem?]
  -- Rewriting `pm4.functions`
  have hMapNoRt : ∀ (f : Function), (∀ x ∈ f.body, NoRuntimeOpInstr x) → rlitRewriteFn namesMap f = f := by
    intro f hNR; unfold rlitRewriteFn
    have hB : f.body.map (rlitRewriteInstr namesMap) = f.body :=
      noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) f.body hNR
    cases f; simp [hB]
  have hRew4 : pm4.functions.map (rlitRewriteFn namesMap) = skeletons3 ++ #[probe5] ++ preHelpers := by
    rw [hFns]; simp only [Array.map_append]
    have hSkId : skeletons3.map (rlitRewriteFn namesMap) = skeletons3 := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      exact hMapNoRt _ fun x hx => by rw [hSkelEmpty _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))] at hx; cases hx
    have hPreId : preHelpers.map (rlitRewriteFn namesMap) = preHelpers := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      exact hMapNoRt _ (hPreNR _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
    have hPr5 : (#[{
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := opsAll.toList.zipIdx.map fun p =>
          .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
            | some nm => .declaration nm
            | none => match rfRuntimeName? p.1 with
              | some nm => .declaration nm | none => .runtime p.1)] }]).map (rlitRewriteFn namesMap) = #[probe5] := by
      apply Array.ext (by simp); intro i h1 h2
      have hi : i = 0 := by simp at h1; omega
      subst hi; simp only [Array.getElem_map, List.getElem_toArray, List.getElem_cons_zero]
      unfold rlitRewriteFn probe5; congr 1; rw [List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_def, rlitRewriteInstr, Instruction.mapCalls, List.map_cons, List.map_nil, plan2Lookup]
      cases hRsb : rsbRuntimeName? p.1 with
      | some _ => simp [Instruction.mapCalls]
      | none =>
          cases hRf : rfRuntimeName? p.1 with
          | some _ => simp [Instruction.mapCalls]
          | none =>
              have hStrEq : strOps = opsAll.filter ResidentLiteral.isStringLiteral := hRtEq
              simp only [Instruction.mapCalls, hNamesGet p.1, hStrEq]
              by_cases hInS : p.1 ∈ opsAll ∧ ResidentLiteral.isStringLiteral p.1 = true
              · simp [hInS, Array.toList_filter]
              · simp [hInS, Array.toList_filter]
    rw [hSkId, hPreId, hPr5]
  -- Installing `bindings` pushes all `strFns`
  have hInstall : bindings.foldlM rlitInstallBinding (skeletons3 ++ #[probe5] ++ preHelpers) =
      .ok (skeletons3 ++ #[probe5] ++ preHelpers ++ strFns) := by
    have hPreFam : ∀ f ∈ (skeletons3 ++ #[probe5] ++ preHelpers).toList, coreFamilyOfName f.name ≤ 18 := by
      intro f hf
      simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
      rcases hf with (hSk | rfl) | hPre
      · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl hSk))
      · show coreFamilyOfName rlRewriteProbeName ≤ 18; decide +kernel
      · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inr hPre)
    have hGo : ∀ (xs : List rlitBinding) (acc : Array Function),
        (∀ b ∈ xs, (rlitBFn b).name = rlitBNm b) →
        (xs.map rlitBNm).Nodup →
        (∀ b ∈ xs, ∀ f ∈ acc.toList, f.name ≠ rlitBNm b) →
        xs.foldlM rlitInstallBinding acc = .ok (acc ++ (xs.map rlitBFn).toArray) := by
      intro xs; induction xs with
      | nil => intro acc _ _ _; simp [pure, Except.pure]
      | cons b tl ih =>
          intro acc hMeta hNd hDisj
          rw [List.map_cons, List.nodup_cons] at hNd
          have hNotAny : acc.any (·.name == rlitBNm b) = false := by
            cases hA : acc.any (·.name == rlitBNm b) with
            | false => rfl
            | true =>
                obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
                exact absurd (beq_iff_eq.mp hEq) (hDisj b List.mem_cons_self acc[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi)))
          have hOne : rlitInstallBinding acc b = .ok (acc.push (rlitBFn b)) := by
            rcases b with ⟨o, n, f⟩
            have hNotAny' : acc.any (·.name == n) = false := hNotAny
            unfold rlitInstallBinding
            change (if acc.any (·.name == n) = true then _ else Except.ok (acc.push f)) = _
            simp only [hNotAny', Bool.false_eq_true, ↓reduceIte]; rfl
          simp only [List.foldlM_cons, hOne, Bind.bind, Except.bind]
          rw [ih (acc.push (rlitBFn b)) (fun x hx => hMeta x (List.mem_cons_of_mem _ hx)) hNd.2 (fun x hx f hf => by
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hDisj x (List.mem_cons_of_mem _ hx) f hf
            · rw [hMeta b List.mem_cons_self]
              intro hEq; exact hNd.1 (hEq ▸ List.mem_map_of_mem hx))]
          congr 1; apply Array.ext'; simp [Array.toList_push]
    rw [← Array.foldlM_toList]
    have hBsNd : (bindings.toList.map rlitBNm).Nodup := by
      have hEq : bindings.toList.map rlitBNm = (strFns.map (·.name)).toList := by
        apply List.ext_getElem (by simp [strFns, bindings])
        intro i h1 h2
        have hi : i < bsList.length := by simpa [bindings] using h1
        have hK := hBsAt i (by simp; omega) hi
        simp only [strFns, bindings, List.getElem_map, Array.getElem_toList, List.getElem_toArray, Array.getElem_map]
        rw [hK.2.1, hK.2.2.2.1]
      rw [hEq]; exact hStrFnsNd
    have hRes := hGo bindings.toList (skeletons3 ++ #[probe5] ++ preHelpers)
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt, hK.2.1, hK.2.2.2.1])
      hBsNd
      (fun b hb f hf hEq => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        have h18 := hPreFam f hf
        rw [hEq, ← hBAt, hK.2.1, hStrFam19] at h18; omega)
    rw [hRes]; congr 1; apply Array.ext'; simp [strFns, Array.toList_map]
  -- `updateRuntimeOps strOps strOps strFns = #[]`
  have hUpdEmpty : Fir.Wasm.updateRuntimeOps strOps strOps strFns = #[] := by
    unfold Fir.Wasm.updateRuntimeOps
    have hRemAll : strOps.filter (fun op => !(strOps.foldl (init := Std.HashSet.emptyWithCapacity strOps.size) fun s o => s.insert o).contains op) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hIn : (strOps.foldl (init := Std.HashSet.emptyWithCapacity strOps.size) fun s o => s.insert o).contains op = true := by
        rw [← Array.foldl_toList]
        have go : ∀ (xs : List RuntimeOp) (acc : Std.HashSet RuntimeOp),
            op ∈ xs ∨ acc.contains op = true → (xs.foldl (fun s o => s.insert o) acc).contains op = true := by
          intro xs; induction xs with
          | nil => intro acc h; rw [List.foldl_nil]; exact h.elim (fun h => nomatch h) id
          | cons a tl ih =>
              intro acc h; rw [List.foldl_cons]; apply ih
              rcases h with h | h
              · rcases List.mem_cons.mp h with rfl | hT
                · exact Or.inr (by simp [Std.HashSet.contains_insert])
                · exact Or.inl hT
              · exact Or.inr (by simp [Std.HashSet.contains_insert, h])
        exact go strOps.toList _ (Or.inl (Array.mem_toList_iff.mpr hop))
      simp [hIn]
    dsimp only; rw [hRemAll]
    exact collectRuntimeOps_empty_of_noRuntimeOp strFns fun f hf => by
      rw [Array.toList_map] at hf
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
      obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
      have hkL : k < bsList.length := by simpa [bindings] using hk
      have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
      rw [← hBAt]; exact (hBsAt k (by simp; omega) hkL).2.2.2.2.2.1
  have hExtEmpty : pm4.imports.filter (·.operation?.isNone) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro imp himp
    rw [hImps] at himp; obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt]; simp [runtimeImport, Import.operation?]
  let exps5 := bindings.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports
  let pm5 : Fir.Wasm.Module := {
    pm4 with
    imports := #[]
    functions := skeletons3 ++ #[probe5] ++ preHelpers ++ strFns
    exports := exps5
    runtimeOperations := #[] }
  have hStep5 : rlApplyStep false .stringLiterals pm4 = .ok pm5 := by
    unfold rlApplyStep rlTransform ResidentLiteral.internalizeStrings rlitInternalizeMatching
    have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hMem, hMemBeq, hFiltStr]
    have hBsOk' : Array.mapM mkStrBind strOps.toList.zipIdx.toArray = .ok bindings := hBsOk
    change Except.mapError _ (do let bindings ← Array.mapM mkStrBind strOps.toList.zipIdx.toArray; _) = .ok pm5
    rw [hBsOk']
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    have hEqOp : (fun m b => m.insert (rlitBOpProj b) (rlitBNmProj b)) =
        (fun (m : Std.HashMap RuntimeOp Name) (b : rlitBinding) => m.insert (rlitBOp b) (rlitBNm b)) := by
      funext m b; cases b; rfl
    have hEqFn : rlitBFnProj = rlitBFn := by funext b; cases b; rfl
    have hEqNm : (fun es b => Fir.Wasm.addUnique es (rlitBNmProj b)) =
        (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) := by
      funext es b; cases b; rfl
    try simp only [hEqOp, hEqFn, hEqNm]
    have hRew4' : pm4.functions.map (rlitRewriteFn namesMap) = skeletons3 ++ #[probe5] ++ preHelpers := hRew4
    rw [hRew4', hInstall]; dsimp only
    have hExpEq : bindings.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports = exps5 := rfl
    have hMapFnsEq : bindings.map rlitBFn = strFns := rfl
    have hUpdEmpty' : Fir.Wasm.updateRuntimeOps pm4.runtimeOperations strOps strFns = #[] := hUpdEmpty
    simp only [hMapFnsEq, hUpdEmpty', hExtEmpty, Array.mapIdx_empty, Array.append_empty,
      hExpEq, Except.mapError, pm5, ← hMem]
  refine ⟨pm5, strFns, hStep5, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl, ?_,
    fun e he => array_foldl_addUnique_mem_of_mem bindings rlitBNm pm4.exports e he,
    ?_, hStrFnsNd, ?_, ?_⟩
  · have hEq : bindings.toList.map rlitBNm = strFns.toList.map Function.name := by
      apply List.ext_getElem (by simp [strFns, bindings])
      intro i h1 h2
      have hi : i < bsList.length := by simpa [bindings] using h1
      have hK := hBsAt i (by simp; omega) hi
      simp only [strFns, bindings, List.getElem_map, Array.getElem_toList, List.getElem_toArray, Array.getElem_map]
      rw [hK.2.1, hK.2.2.2.1]
    have hFoldMap : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name),
        xs.foldl (fun es x => Fir.Wasm.addUnique es (g x)) acc = (xs.map g).foldl Fir.Wasm.addUnique acc := by
      intro α xs g; induction xs with | nil => intro _; rfl | cons a tl ih => intro acc; exact ih _
    change bindings.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports =
      strFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm4.exports
    rw [← Array.foldl_toList, ← Array.foldl_toList, hFoldMap bindings.toList rlitBNm, hFoldMap strFns.toList Function.name, hEq]
  · intro e he
    have hGo : ∀ (xs : List rlitBinding) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 19) →
        (∀ b ∈ xs, coreFamilyOfName (rlitBNm b) ≤ 19) →
        ∀ x ∈ (xs.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) acc).toList, coreFamilyOfName x ≤ 19 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons b tl ih =>
          intro acc hA hB x hx
          apply ih _ _ (fun y hy => hB y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy; dsimp only at hy; unfold Fir.Wasm.addUnique at hy; split at hy
          · exact hA y hy
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | hy
            · exact hA y hy
            · subst hy; exact hB b List.mem_cons_self
    rw [show pm5.exports = bindings.toList.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports from by
      simp [pm5, exps5, ← Array.foldl_toList]] at he
    exact hGo bindings.toList pm4.exports (fun x hx => Nat.le_succ_of_le (hFamExps x hx))
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt, hK.2.1, hStrFam19]; exact Nat.le_refl _) e he
  · intro f hf
    rw [Array.toList_map] at hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
    have hkL : k < bsList.length := by simpa [bindings] using hk
    have hK := hBsAt k (by simp; omega) hkL
    have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
    have hkLt : k < strOps.size := by omega
    have hInS : strOps[k] ∈ strOps.toList := Array.getElem_mem_toList hkLt
    have hIsS : ResidentLiteral.isStringLiteral strOps[k] = true := by
      have hM : strOps[k] ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ hInS
      rw [Array.toList_filter, List.mem_filter] at hM; exact hM.2
    refine ⟨k, strOps[k], hInS, hIsS, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.getElem_zipIdx, ← hBAt] using hK.2.2.1
    · simpa [List.getElem_zipIdx, ← hBAt] using hK.2.2.2.1
    · rw [show (rlitBFn b).name = ResidentLiteral.stringName k from by simpa [List.getElem_zipIdx, ← hBAt] using hK.2.2.2.1]
      exact hStrFam19 k
    · rw [← hBAt]; exact hK.2.2.2.2.2.1
    · rw [← hBAt]; exact hK.2.2.2.2.2.2
  · intro op hop
    have hIdxLt : strOps.toList.idxOf op < strOps.toList.length := List.idxOf_lt_length_of_mem hop
    have hIdxB : strOps.toList.idxOf op < bsList.length := by rw [hBsLen]; simpa using hIdxLt
    have hK := hBsAt (strOps.toList.idxOf op) (by simpa using hIdxLt) hIdxB
    refine ⟨rlitBFn (bsList[strOps.toList.idxOf op]'hIdxB), by
      rw [Array.toList_map]; exact List.mem_map.mpr ⟨bsList[strOps.toList.idxOf op]'hIdxB,
        Array.mem_toList_iff.mpr (by simpa [bindings] using List.getElem_mem hIdxB), rfl⟩,
      by simpa [List.getElem_zipIdx] using hK.2.2.2.1,
      by simpa [List.getElem_zipIdx, List.getElem_idxOf hIdxLt] using hK.2.2.2.2.1⟩

end Fir.Compiler.LinkCoverageGeneral
