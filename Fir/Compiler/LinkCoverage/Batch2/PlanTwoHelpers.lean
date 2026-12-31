import Lean.Elab.Command
import Fir.Compiler.LinkCoverage.Batch1

/-! The helper functions that the second plan installs. -/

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

/-! ### Phase C: `plan2Batch` (Scalar Boxes, Numeric, BigNumeric, Float Box/Unbox, String Literals) -/

section Plan2Aliases

open Lean Elab Command in
local elab "open_priv2 " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv2 Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rnumExt_eval as lcRnumExtEval
open_priv2 Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rbnExt_eval as lcRbnExtEval
open_priv2 Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rcsRefine_empty_body as lcRcsRefineEmptyBody
open_priv2 Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.natAddCallSiteRewriteFor as rbnNatAddCSFor
open_priv2 Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.natSubCallSiteRewriteFor as rbnNatSubCSFor
open_priv2 Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.natDecisionCallSiteRewriteFor as rbnNatDecCSFor
open_priv2 Fir.Wasm.Emit.ResidentNumeric Fir.Wasm.Emit.ResidentNumeric.retypeRawResult as rnumRetypeRawResult
open_priv2 Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.Binding.name as rsbBNameProj
open_priv2 Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding.operation as rlitBOpProj
open_priv2 Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding.name as rlitBNmProj
open_priv2 Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding.function as rlitBFnProj

end Plan2Aliases

def plan2Batch : Array ResidentLinker.Step := #[
  .scalarBoxesAvailable,
  .numericAvailable,
  .bigNumeric,
  .natArithmeticAvailable,
  .fixedWidthAvailable,
  .floatAvailable,
  .arraysTrustedAvailable,
  .byteArraysTrustedAvailable,
  .natModAvailable,
  .natShiftAvailable,
  .platformAvailable,
  .usizeAvailable,
  .stringOperationsAvailable,
  .hashAvailable,
  .nameAvailable,
  .stringLiterals,
  .fallbacksAvailable]

def rnumAllFns : Array Function :=
  ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions

def rnumIntNegSuccLit : Function := {
  ResidentNumeric.intNegSuccFunction with
  name := `fir_ext_Int_negSucc
  body := [
    .localGet ⟨`value⟩,
    .i32Const .tobject 3,
    .call (.declaration `fir_ext_Nat_add),
    .localSet ⟨`naturalValue⟩,
    .localGet ⟨`naturalValue⟩,
    .call (.declaration `fir_ext_Int_ofNat),
    .localSet ⟨`integerValue⟩,
    .i32Const .tobject 1,
    .localGet ⟨`integerValue⟩,
    .i32Const .uint32 1,
    .call (.declaration ResidentNumeric.integerCombineName),
    .localSet ⟨`raw⟩] ++
    ResidentRelease.checkedDecrementLocal ⟨`integerValue⟩ ++
    ResidentRelease.checkedDecrementLocal ⟨`value⟩ ++ [
    .localGet ⟨`raw⟩] ++
    rnumRetypeRawResult .tobject }

def rnumExtFnsLit : Array Function := #[
  { ResidentNumeric.intOfNatFunction with name := `fir_ext_Int_ofNat },
  rnumIntNegSuccLit,
  { ResidentNumeric.intNegFunction with name := `fir_ext_Int_neg },
  { ResidentNumeric.intDecEqFunction with name := `fir_ext_Int_decEq },
  { ResidentNumeric.intDecLtFunction with name := `fir_ext_Int_decLt },
  { ResidentNumeric.intDecLeFunction with name := `fir_ext_Int_decLe },
  { ResidentNumeric.intNatAbsFunction with name := `fir_ext_Int_natAbs },
  { ResidentNumeric.intSubFunction with name := `fir_ext_Int_sub },
  { ResidentNumeric.natAddFunction with name := `fir_ext_Nat_add },
  { ResidentNumeric.natDecEqFunction with name := `fir_ext_Nat_decEq },
  { ResidentNumeric.natSubFunction with name := `fir_ext_Nat_sub },
  { ResidentNumeric.intAddFunction with name := `fir_ext_Int_add },
  { ResidentNumeric.natDecLtFunction with name := `fir_ext_Nat_decLt },
  { ResidentNumeric.natDecLeFunction with name := `fir_ext_Nat_decLe }]

def rnumAllFnsLit : Array Function :=
  ResidentNumeric.internalFunctions ++ rnumExtFnsLit

theorem rnumAllFns_eq_lit : rnumAllFns = rnumAllFnsLit := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := lcRnumExtEval
  have hNS : ResidentNumeric.intNegSuccFunction = rnumIntNegSuccLit := by
    unfold rnumIntNegSuccLit
    cases hF : ResidentNumeric.intNegSuccFunction with
    | mk nm ps rs ls bd =>
        have hNm : nm = `fir_ext_Int_negSucc := by
          have := congrArg Function.name hF.symm
          simpa [ResidentNumeric.intNegSuccFunction, r11] using this
        have hBd : bd = [
            .localGet ⟨`value⟩, .i32Const .tobject 3,
            .call (.declaration `fir_ext_Nat_add), .localSet ⟨`naturalValue⟩,
            .localGet ⟨`naturalValue⟩, .call (.declaration `fir_ext_Int_ofNat),
            .localSet ⟨`integerValue⟩, .i32Const .tobject 1, .localGet ⟨`integerValue⟩,
            .i32Const .uint32 1, .call (.declaration ResidentNumeric.integerCombineName),
            .localSet ⟨`raw⟩] ++
            ResidentRelease.checkedDecrementLocal ⟨`integerValue⟩ ++
            ResidentRelease.checkedDecrementLocal ⟨`value⟩ ++ [
            .localGet ⟨`raw⟩] ++ rnumRetypeRawResult .tobject := by
          have := congrArg Function.body hF.symm
          simp only [ResidentNumeric.intNegSuccFunction, r1, r5] at this
          exact this
        simp only [hNm, hBd]
  simp only [rnumAllFns, rnumAllFnsLit, ResidentNumeric.externalFunctions, rnumExtFnsLit, hNS]
  congr 1
  simp only [ResidentNumeric.intOfNatFunction, ResidentNumeric.intNegFunction,
    ResidentNumeric.intDecEqFunction, ResidentNumeric.intDecLtFunction,
    ResidentNumeric.intDecLeFunction, ResidentNumeric.intNatAbsFunction,
    ResidentNumeric.intSubFunction, ResidentNumeric.natAddFunction,
    ResidentNumeric.natDecEqFunction, ResidentNumeric.natSubFunction,
    ResidentNumeric.intAddFunction, ResidentNumeric.natDecLtFunction,
    ResidentNumeric.natDecLeFunction,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]

def rbnExtFnsLit : Array Function := #[
  { ResidentBigNumeric.intOfNatFunction with name := `fir_big_ext_Int_ofNat },
  { ResidentBigNumeric.intNegSuccFunction with name := `fir_big_ext_Int_negSucc },
  { ResidentBigNumeric.intNegFunction with name := `fir_big_ext_Int_neg },
  { ResidentBigNumeric.intDecEqFunction with name := `fir_big_ext_Int_decEq },
  { ResidentBigNumeric.intDecLtFunction with name := `fir_big_ext_Int_decLt },
  { ResidentBigNumeric.intDecLeFunction with name := `fir_big_ext_Int_decLe },
  { ResidentBigNumeric.intNatAbsFunction with name := `fir_big_ext_Int_natAbs },
  { ResidentBigNumeric.intSubFunction with name := `fir_big_ext_Int_sub },
  { ResidentBigNumeric.natAddFunction with name := `fir_big_ext_Nat_add },
  { ResidentBigNumeric.natDecEqFunction with name := `fir_big_ext_Nat_decEq },
  { ResidentBigNumeric.natSubFunction with name := `fir_big_ext_Nat_sub },
  { ResidentBigNumeric.intAddFunction with name := `fir_big_ext_Int_add },
  { ResidentBigNumeric.natDecLtFunction with name := `fir_big_ext_Nat_decLt },
  { ResidentBigNumeric.natDecLeFunction with name := `fir_big_ext_Nat_decLe }]

theorem rbnExtFns_eq_lit : ResidentBigNumeric.externalFunctions = rbnExtFnsLit := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := lcRbnExtEval
  simp only [ResidentBigNumeric.externalFunctions, rbnExtFnsLit,
    ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNegSuccFunction,
    ResidentBigNumeric.intNegFunction, ResidentBigNumeric.intDecEqFunction,
    ResidentBigNumeric.intDecLtFunction, ResidentBigNumeric.intDecLeFunction,
    ResidentBigNumeric.intNatAbsFunction, ResidentBigNumeric.intSubFunction,
    ResidentBigNumeric.natAddFunction, ResidentBigNumeric.natDecEqFunction,
    ResidentBigNumeric.natSubFunction, ResidentBigNumeric.intAddFunction,
    ResidentBigNumeric.natDecLtFunction, ResidentBigNumeric.natDecLeFunction,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]

def rbnIntRewLit : Array ResidentCallSite.Rewrite := #[
  rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add,
  rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub,
  rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq,
  rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU,
  rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU]

theorem rbnIntRew_eq_lit : rbnIntRew = rbnIntRewLit := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := lcRnumExtEval
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := lcRbnExtEval
  simp only [rbnIntRew, rbnIntRewLit, r5, r6, r7, r9, r10, b5, b6, b7, b9, b10]

def rbnReplPairsLit : List (Name × Name) := [
  (`fir_ext_Int_ofNat, `fir_big_ext_Int_ofNat),
  (`fir_ext_Int_decLt, `fir_big_ext_Int_decLt),
  (`fir_ext_Int_natAbs, `fir_big_ext_Int_natAbs),
  (`fir_ext_Int_sub, `fir_big_ext_Int_sub),
  (`fir_ext_Nat_add, `fir_big_ext_Nat_add),
  (`fir_ext_Nat_decEq, `fir_big_ext_Nat_decEq),
  (`fir_ext_Nat_sub, `fir_big_ext_Nat_sub),
  (`fir_ext_Int_add, `fir_big_ext_Int_add),
  (`fir_ext_Nat_decLt, `fir_big_ext_Nat_decLt),
  (`fir_ext_Nat_decLe, `fir_big_ext_Nat_decLe),
  (`fir_ext_Int_negSucc, `fir_big_ext_Int_negSucc),
  (`fir_ext_Int_neg, `fir_big_ext_Int_neg),
  (`fir_ext_Int_decEq, `fir_big_ext_Int_decEq),
  (`fir_ext_Int_decLe, `fir_big_ext_Int_decLe)]

def rbnReplLookup (n : Name) : Name :=
  match rbnReplPairsLit.find? (·.1 == n) with
  | some (_, v) => v
  | none => n

theorem rbnReplLookup_eq_getD (n : Name) :
    (rbnReplacementNames.get? n).getD n = rbnReplLookup n := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := lcRnumExtEval
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := lcRbnExtEval
  have hMap : rbnReplacementNames = rbnReplPairsLit.foldl
      (init := Std.HashMap.emptyWithCapacity ResidentNumeric.externalDeclarations.size)
      fun m p => m.insert p.1 p.2 := by
    unfold rbnReplacementNames rbnReplPairsLit
    rw [← Array.foldl_toList]
    have hED : ResidentNumeric.externalDeclarations.toList = [
        `Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq,
        `Nat.sub, `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg,
        `Int.decEq, `Int.decLe] := rfl
    rw [hED]
    simp only [List.foldl_cons, List.foldl_nil,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
  have hFold : ∀ (xs : List (Name × Name)) (acc : Std.HashMap Name Name),
      (xs.map (·.1)).Nodup →
      ((xs.foldl (fun m p => m.insert p.1 p.2) acc).get? n) =
        match xs.find? (·.1 == n) with
        | some (_, v) => some v
        | none => acc.get? n := by
    intro xs; induction xs with
    | nil => intro acc _; rfl
    | cons p tl ih =>
        intro acc hNd
        rw [List.map_cons, List.nodup_cons] at hNd
        simp only [List.foldl_cons, List.find?_cons]
        rw [ih _ hNd.2]
        by_cases hEq : (p.1 == n) = true
        · have hPEq : p.1 = n := beq_iff_eq.mp hEq
          have hNone : tl.find? (·.1 == n) = none := by
            rw [List.find?_eq_none]
            intro q hq hQ
            exact hNd.1 (hPEq.symm ▸ (beq_iff_eq.mp hQ) ▸ List.mem_map_of_mem hq)
          simp only [hEq, hNone, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
            ↓reduceIte]
        · have hF : (p.1 == n) = false := Bool.eq_false_iff.mpr hEq
          simp only [hF]
          cases tl.find? (·.1 == n) with
          | some q => rfl
          | none =>
              simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hF,
                Bool.false_eq_true, ↓reduceIte]
  rw [hMap, hFold rbnReplPairsLit _ (of_decide_eq_true (by decide +kernel))]
  unfold rbnReplLookup
  cases rbnReplPairsLit.find? (·.1 == n) with
  | some p => rfl
  | none => simp [Std.HashMap.get?_eq_getElem?]

def plan2NumRew : Array Function :=
  match rnumAllFnsLit.mapM (rcsRewriteFn rbnIntRewLit) with
  | .ok fns => fns
  | .error _ => #[]

theorem plan2NumRew_ok :
    rnumAllFns.mapM (rcsRewriteFn rbnIntRew) = .ok plan2NumRew := by
  rw [rnumAllFns_eq_lit, rbnIntRew_eq_lit]
  have h : (rnumAllFnsLit.mapM (rcsRewriteFn rbnIntRewLit)).isOk = true := by decide +kernel
  unfold plan2NumRew
  cases hM : rnumAllFnsLit.mapM (rcsRewriteFn rbnIntRewLit) with
  | ok fns => rfl
  | error _ => rw [hM] at h; cases h

def rbnRewriteInstrLit : Instruction → Instruction :=
  Instruction.mapCalls rbnReplLookup (fun _ => none)

theorem rbnRewriteInstr_eq_lit (i : Instruction) :
    rbnRewriteInstr rbnReplacementNames i = rbnRewriteInstrLit i := by
  unfold rbnRewriteInstr rbnRewriteInstrLit
  have hFun : (fun n => (rbnReplacementNames.get? n).getD n) = rbnReplLookup :=
    funext rbnReplLookup_eq_getD
  rw [hFun]

def rbnRewriteFnLit (f : Function) : Function :=
  { f with body := f.body.map rbnRewriteInstrLit }

theorem rbnRewriteFn_eq_lit (f : Function) : rbnRewriteFn f = rbnRewriteFnLit f := by
  unfold rbnRewriteFn rbnRewriteFnLit
  congr 1; exact List.map_congr_left fun x _ => rbnRewriteInstr_eq_lit x

def plan2BigHelpers : Array Function :=
  plan2NumRew.map rbnRewriteFnLit ++
    ResidentBigNumeric.internalFunctions ++ rbnExtFnsLit

theorem plan2BigHelpers_eq_actual :
    plan2NumRew.map rbnRewriteFn ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions =
      plan2BigHelpers := by
  unfold plan2BigHelpers
  rw [rbnExtFns_eq_lit]
  congr 2; apply Array.ext (by simp); intro i _ _; simp [rbnRewriteFn_eq_lit]

def decOnceStub : Function := {
  name := ResidentRelease.decrementOnceName
  params := #[(⟨`object⟩, .tobject), (⟨`check⟩, .uint32)]
  results := #[]
  locals := #[]
  body := [.ret] }

def plan2BigStubs : Array Function :=
  (rnumAllFnsLit ++ ResidentBigNumeric.internalFunctions ++ rbnExtFnsLit).map fun f =>
    { name := f.name, params := f.params, results := f.results, locals := #[], body := [] }

def plan2RefMod : Fir.Wasm.Module := {
  coreMemRefModule with
  functions := #[
    { name := ResidentAllocator.allocateName, params := #[(⟨`bytes⟩, .uint32)], results := #[.uint32], locals := #[], body := [] },
    { name := ResidentAllocator.oomTrapName, params := #[], results := #[], locals := #[], body := [] },
    decOnceStub] ++ plan2BigStubs }

theorem plan2BigStubs_sigs_match :
    (plan2BigStubs.toList.all fun s =>
      plan2BigHelpers.any fun g => g.name == s.name && g.params == s.params && g.results == s.results) = true := by
  decide +kernel

theorem plan2BigHelpers_check_num :
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => checkNoneOk plan2RefMod f) = true := by
  decide +kernel

theorem plan2BigHelpers_check_bigInt :
    (ResidentBigNumeric.internalFunctions.toList.all fun f => checkNoneOk plan2RefMod f) = true := by
  decide +kernel

theorem plan2BigHelpers_check_bigExt :
    (rbnExtFnsLit.toList.all fun f => checkNoneOk plan2RefMod f) = true := by
  decide +kernel

theorem plan2BigHelpers_aux_num :
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => f.body.all noGlobalAccessBool) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem plan2BigHelpers_aux_bigInt :
    (ResidentBigNumeric.internalFunctions.toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => f.body.all noGlobalAccessBool) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem plan2BigHelpers_aux_bigExt :
    (rbnExtFnsLit.toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    (rbnExtFnsLit.toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    (rbnExtFnsLit.toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    (rbnExtFnsLit.toList.all fun f => f.body.all noGlobalAccessBool) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem plan2BigHelpers_names_facts :
    (plan2BigHelpers.map (·.name)).toList.Nodup ∧
    (plan2BigHelpers.toList.all fun f => decide (16 ≤ coreFamilyOfName f.name ∧ coreFamilyOfName f.name ≤ 17)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => rnumAllFnsLit.any (·.name == nm)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => !(rnumAllFnsLit.any (·.name == nm))) = true := by
  have hNumRewNames : plan2NumRew.toList.map Function.name = rnumAllFnsLit.toList.map Function.name := by
    decide +kernel
  have hRnumSub : (lcRnumHelperNamesLit.all fun nm => (rnumAllFnsLit.toList.map Function.name).contains nm) = true := by
    decide +kernel
  have hDisj : (lcRbnHelperNamesLit.all fun nm => !((rnumAllFnsLit.toList.map Function.name).contains nm)) = true := by
    decide +kernel
  have hBigNamesEq : (plan2BigHelpers.map (·.name)).toList =
      rnumAllFnsLit.toList.map Function.name ++
      ResidentBigNumeric.internalFunctions.toList.map Function.name ++
      rbnExtFnsLit.toList.map Function.name := by
    simp only [plan2BigHelpers, Array.toList_map, Array.toList_append, List.map_append, List.map_map]
    have hEq1 : List.map (Function.name ∘ rbnRewriteFnLit) plan2NumRew.toList = plan2NumRew.toList.map Function.name := by
      apply List.map_congr_left; intro f _; rfl
    rw [hEq1, hNumRewNames]
  have hRbnSub : (lcRbnHelperNamesLit.all fun nm =>
      (ResidentBigNumeric.internalFunctions.toList.map Function.name ++ rbnExtFnsLit.toList.map Function.name).contains nm) = true := by
    decide +kernel
  have hNd : (plan2BigHelpers.map (·.name)).toList.Nodup := by
    rw [hBigNamesEq]; exact of_decide_eq_true (by decide +kernel)
  have hFamL : ((rnumAllFnsLit.toList.map Function.name ++
      ResidentBigNumeric.internalFunctions.toList.map Function.name ++
      rbnExtFnsLit.toList.map Function.name).all fun nm =>
        decide (16 ≤ coreFamilyOfName nm ∧ coreFamilyOfName nm ≤ 17)) = true := by
    decide +kernel
  have hFam : (plan2BigHelpers.toList.all fun f => decide (16 ≤ coreFamilyOfName f.name ∧ coreFamilyOfName f.name ≤ 17)) = true := by
    rw [List.all_eq_true]; intro f hf
    have hMem : f.name ∈ (plan2BigHelpers.map (·.name)).toList := by
      rw [Array.toList_map]; exact List.mem_map_of_mem hf
    rw [hBigNamesEq] at hMem
    exact List.all_eq_true.mp hFamL f.name hMem
  have hAnyOfContains : ∀ (arr : Array Function) (nm : Name),
      (arr.toList.map Function.name).contains nm = true → arr.any (·.name == nm) = true := by
    intro arr nm hC
    obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hC)
    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    exact Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_iff_eq.mpr hEq⟩
  refine ⟨hNd, hFam, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]; intro nm hnm
    exact hAnyOfContains rnumAllFnsLit nm (List.all_eq_true.mp hRnumSub nm hnm)
  · rw [List.all_eq_true]; intro nm hnm
    apply hAnyOfContains plan2BigHelpers nm
    rw [← Array.toList_map, hBigNamesEq, List.contains_iff_mem]
    exact List.mem_append_left _ (List.mem_append_left _ (List.contains_iff_mem.mp (List.all_eq_true.mp hRnumSub nm hnm)))
  · rw [List.all_eq_true]; intro nm hnm
    apply hAnyOfContains plan2BigHelpers nm
    rw [← Array.toList_map, hBigNamesEq, List.append_assoc, List.contains_iff_mem]
    exact List.mem_append_right _ (List.contains_iff_mem.mp (List.all_eq_true.mp hRbnSub nm hnm))
  · rw [List.all_eq_true]; intro nm hnm
    have hD := List.all_eq_true.mp hDisj nm hnm
    rw [Bool.not_eq_true'] at hD ⊢
    cases hA : rnumAllFnsLit.any (·.name == nm) with
    | false => rfl
    | true =>
        obtain ⟨j, hj, hEq⟩ := Array.any_eq_true.mp hA
        have hC : (rnumAllFnsLit.toList.map Function.name).contains nm = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨rnumAllFnsLit[j], Array.mem_toList_iff.mpr (Array.getElem_mem hj), beq_iff_eq.mp hEq⟩)
        rw [hC] at hD; cases hD

theorem plan2BigHelpers_facts :
    (plan2BigHelpers.toList.all fun f => checkNoneOk plan2RefMod f) = true ∧
    (plan2BigHelpers.toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    (plan2BigHelpers.toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    (plan2BigHelpers.toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    (plan2BigHelpers.toList.all fun f => f.body.all noGlobalAccessBool) = true ∧
    (plan2BigHelpers.map (·.name)).toList.Nodup ∧
    (plan2BigHelpers.toList.all fun f => decide (16 ≤ coreFamilyOfName f.name ∧ coreFamilyOfName f.name ≤ 17)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => rnumAllFnsLit.any (·.name == nm)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => !(rnumAllFnsLit.any (·.name == nm))) = true := by
  have h1 := plan2BigHelpers_aux_num
  have h2 := plan2BigHelpers_aux_bigInt
  have h3 := plan2BigHelpers_aux_bigExt
  have hN := plan2BigHelpers_names_facts
  refine ⟨?_, ?_, ?_, ?_, ?_, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2.1, hN.2.2.2.2.2⟩
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append,
      plan2BigHelpers_check_num, plan2BigHelpers_check_bigInt, plan2BigHelpers_check_bigExt, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.1, h2.1, h3.1, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.2.1, h2.2.1, h3.2.1, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.2.2.1, h2.2.2.1, h3.2.2.1, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.2.2.2, h2.2.2.2, h3.2.2.2, Bool.and_self]

theorem validateFunction_plan2BigHelper (res : Fir.Wasm.Module)
    (f : Function) (hf : f ∈ plan2BigHelpers.toList)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hOom : res.checkIndex.callSignature? (.declaration ResidentAllocator.oomTrapName) =
      some (ResidentAllocator.oomTrapFunction 0).signature)
    (hDec : res.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some decOnceStub.signature)
    (hHelpers : ∀ g ∈ plan2BigHelpers.toList,
      res.checkIndex.callSignature? (.declaration g.name) = some g.signature) :
    validateFunctionWithIndex res.checkIndex res f = .ok () := by
  have hFacts := plan2BigHelpers_facts
  have hC := List.all_eq_true.mp hFacts.1 f hf
  have hLD := of_decide_eq_true (List.all_eq_true.mp hFacts.2.1 f hf)
  have hLab := of_decide_eq_true (List.all_eq_true.mp hFacts.2.2.1 f hf)
  have hCalls : ∀ t s, plan2RefMod.callSignature? t = some s → res.checkIndex.callSignature? t = some s := by
    apply refMod_calls_of_fns plan2RefMod res rfl
    intro g hg
    simp only [plan2RefMod, Array.toList_append, List.toList_toArray, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl | rfl) | hIn
    · simpa [Function.signature, ResidentAllocator.allocateFunction] using hAlloc
    · simpa [Function.signature, ResidentAllocator.oomTrapFunction] using hOom
    · exact hDec
    · have hS := List.all_eq_true.mp plan2BigStubs_sigs_match g hIn
      obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hS
      simp only [Bool.and_eq_true, beq_iff_eq] at hEq
      have hG := hHelpers plan2BigHelpers[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
      rw [hEq.1.1] at hG
      have hSig : plan2BigHelpers[i].signature = g.signature := by
        unfold Function.signature; rw [hEq.1.2, hEq.2]
      rw [hSig] at hG; exact hG
  exact validateFunction_of_normRemap_none id plan2RefMod res f f
    hLD hLab rfl rfl rfl (fun _ => hMem)
    (fun idx k hG => by simp [Module.globalKinds, plan2RefMod, coreMemRefModule, Module.cacheGlobalKinds] at hG)
    hCalls hC

end Fir.Compiler.LinkCoverageGeneral
