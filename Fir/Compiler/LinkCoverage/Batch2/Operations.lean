import Fir.Compiler.LinkCoverage.Batch2.BigNumericRewrite

/-! Which runtime operations remain for the second plan. -/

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

theorem rsbRuntimeName?_facts (op : RuntimeOp) (nm : Name)
    (hNm : rsbRuntimeName? op = some nm) :
    coreFamilyOfName nm = 15 ∧
    ∃ fn, rsbRuntimeFn op = .ok fn ∧ fn.name = nm ∧ fn.signature = op.signature := by
  cases op with
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rsbRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        exact ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel)⟩
  | unbox sk =>
      cases sk <;>
        (unfold rsbRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        exact ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel)⟩
  | _ => unfold rsbRuntimeName? at hNm; cases hNm

def rsbOpList : List RuntimeOp := [
  .box .uint8 .tagged, .box .uint16 .tobject, .box .uint16 .tagged,
  .box .uint32 .tobject, .box .uint64 .tobject, .box .uint64 .object,
  .box .usize .tobject, .unbox .uint8, .unbox .uint16, .unbox .uint32,
  .unbox .uint64, .unbox .usize]

theorem rsbRuntimeName?_inj (o1 o2 : RuntimeOp) (nm : Name)
    (h1 : rsbRuntimeName? o1 = some nm) (h2 : rsbRuntimeName? o2 = some nm) : o1 = o2 := by
  have hMem : ∀ op, (rsbRuntimeName? op).isSome = true → op ∈ rsbOpList := by
    intro op hop
    cases op with
    | box sk rk =>
        cases sk <;> cases rk <;> (unfold rsbRuntimeName? at hop; try cases hop) <;> simp [rsbOpList]
    | unbox sk =>
        cases sk <;> (unfold rsbRuntimeName? at hop; try cases hop) <;> simp [rsbOpList]
    | _ => unfold rsbRuntimeName? at hop; cases hop
  have hAll : (rsbOpList.all fun a => rsbOpList.all fun b =>
      !(rsbRuntimeName? a == rsbRuntimeName? b) || (a == b)) = true := by decide +kernel
  have hM1 := hMem o1 (by rw [h1]; rfl)
  have hM2 := hMem o2 (by rw [h2]; rfl)
  have hOk := List.all_eq_true.mp (List.all_eq_true.mp hAll o1 hM1) o2 hM2
  rw [h1, h2, beq_self_eq_true] at hOk
  exact beq_iff_eq.mp (by simpa using hOk)

theorem rfRuntimeName?_facts (c : Nat) (op : RuntimeOp) (nm : Name)
    (hNotSproj : ∀ w o k, op ≠ .scalarProj w o k)
    (hNm : rfRuntimeName? op = some nm) :
    coreFamilyOfName nm = 18 ∧
    ∃ fn, rfRuntimeFn op = .ok fn ∧ fn.name = nm ∧ fn.signature = op.signature ∧
      (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c fn.body := by
  have hCheck : ∀ (f : Function),
      f.body.all noRuntimeOpBool = true → f.body.all noGlobalAccessBool = true →
      (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c f.body :=
    fun f h1 h2 => ⟨fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp h1 x hx),
      noCacheGlobal_of_noGlobalAccess c _ h2⟩
  cases op with
  | scalarProj w o k => exact absurd rfl (hNotSproj w o k)
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rfRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        refine (fun h => ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel), h.1, h.2⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel))
  | unbox sk =>
      cases sk <;>
        (unfold rfRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        refine (fun h => ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel), h.1, h.2⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel))
  | _ => unfold rfRuntimeName? at hNm; cases hNm

def rfOpList : List RuntimeOp := [
  .box .float32 .object, .box .float .object, .unbox .float32, .unbox .float]

theorem rfRuntimeName?_inj (o1 o2 : RuntimeOp) (nm : Name)
    (hNS1 : ∀ w o k, o1 ≠ .scalarProj w o k) (hNS2 : ∀ w o k, o2 ≠ .scalarProj w o k)
    (h1 : rfRuntimeName? o1 = some nm) (h2 : rfRuntimeName? o2 = some nm) : o1 = o2 := by
  have hMem : ∀ op, (∀ w o k, op ≠ .scalarProj w o k) → (rfRuntimeName? op).isSome = true → op ∈ rfOpList := by
    intro op hNS hop
    cases op with
    | scalarProj w o k => exact absurd rfl (hNS w o k)
    | box sk rk =>
        cases sk <;> cases rk <;> (unfold rfRuntimeName? at hop; try cases hop) <;> simp [rfOpList]
    | unbox sk =>
        cases sk <;> (unfold rfRuntimeName? at hop; try cases hop) <;> simp [rfOpList]
    | _ => unfold rfRuntimeName? at hop; cases hop
  have hAll : (rfOpList.all fun a => rfOpList.all fun b =>
      !(rfRuntimeName? a == rfRuntimeName? b) || (a == b)) = true := by decide +kernel
  have hM1 := hMem o1 hNS1 (by rw [h1]; rfl)
  have hM2 := hMem o2 hNS2 (by rw [h2]; rfl)
  have hOk := List.all_eq_true.mp (List.all_eq_true.mp hAll o1 hM1) o2 hM2
  rw [h1, h2, beq_self_eq_true] at hOk
  exact beq_iff_eq.mp (by simpa using hOk)

theorem coreOp_post_cacheSets_classify (op : RuntimeOp)
    (hCore : CoreLinkableRuntimeOp op)
    (hKeep : plan1Keep 13 op = true)
    (hNotCS : ResidentCache.isCacheSet op = false) :
    (rsbRuntimeName? op).isSome = true ∨
    ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
    (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true) := by
  cases op with
  | getTag | isShared | allocCtor _ _ _ | partialApply _ _ _ _ _ | objectSet _ _ | usizeSet _
  | scalarSet _ _ _ | inc _ _ | dec _ _ _ | delete | setTag _ =>
      unfold plan1Keep at hKeep
      simp [ResidentConstructor.isConstructor, ResidentClosureAllocation.isPartialApplication,
        ResidentMutation.isSetter, ResidentReferenceCount.isIncrement,
        ResidentRelease.isRelease, ResidentMutation.isTagSetter] at hKeep
  | closureMatches _ _ _ =>
      unfold plan1Keep at hKeep
      simp [ResidentRuntime.isClosureMatch] at hKeep
  | usizeProj _ =>
      unfold plan1Keep at hKeep
      simp [ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?,
        RuntimeOp.constructorAccess] at hKeep
  | objectProj _ _ | scalarProj _ _ _ =>
      unfold CoreLinkableRuntimeOp at hCore
      unfold plan1Keep at hKeep
      simp [ResidentRuntime.supportsReadProjection, hCore.1] at hKeep
  | closureProj f a fx idx res =>
      unfold CoreLinkableRuntimeOp at hCore
      unfold plan1Keep at hKeep
      have hSup : ResidentRuntime.supportsClosureProjection (.closureProj f a fx idx res) = true := by
        unfold ResidentRuntime.supportsClosureProjection ResidentRuntime.closureProjectionName?
        have hC := hCore.1
        unfold ResidentRuntime.closureProjectionName? at hC
        exact hC
      simp [hSup] at hKeep
  | cacheSet _ _ =>
      unfold ResidentCache.isCacheSet at hNotCS; simp at hNotCS
  | literal lit res =>
      cases lit with
      | nat val =>
          unfold CoreLinkableRuntimeOp at hCore
          unfold plan1Keep at hKeep
          simp [hCore.1] at hKeep
      | str val =>
          exact Or.inr (Or.inr hCore)
      | _ => unfold CoreLinkableRuntimeOp at hCore; cases hCore
  | box sk rk =>
      unfold CoreLinkableRuntimeOp at hCore
      cases sk <;> cases rk <;> simp at hCore
      all_goals
        first
        | exact Or.inl (by unfold rsbRuntimeName?; rfl)
        | exact Or.inr (Or.inl ⟨by unfold rfRuntimeName?; rfl, fun _ _ _ h => by cases h⟩)
  | unbox sk =>
      unfold CoreLinkableRuntimeOp at hCore
      cases sk <;> simp at hCore
      all_goals
        first
        | exact Or.inl (by unfold rsbRuntimeName?; rfl)
        | exact Or.inr (Or.inl ⟨by unfold rfRuntimeName?; rfl, fun _ _ _ h => by cases h⟩)
  | _ => unfold CoreLinkableRuntimeOp at hCore; cases hCore

theorem validateRewrites_rbnIntRew_ok (mod : Fir.Wasm.Module)
    (hNoExt : mod.imports.filter (·.operation?.isNone) = #[])
    (hFns : ∀ g ∈ rnumAllFnsLit.toList, mod.functions.find? (·.name == g.name) = some g) :
    ResidentCallSite.validateRewrites rbnIntRew mod = .ok () := by
  have hCall : ∀ nm sig,
      (nm = `fir_ext_Nat_add ∧ sig = { params := #[.tobject, .tobject], results := #[.tobject] }) ∨
      (nm = `fir_ext_Nat_sub ∧ sig = { params := #[.tobject, .tobject], results := #[.tobject] }) ∨
      (nm = `fir_ext_Nat_decEq ∧ sig = { params := #[.tobject, .tobject], results := #[.uint8] }) ∨
      (nm = `fir_ext_Nat_decLt ∧ sig = { params := #[.tobject, .tobject], results := #[.uint8] }) ∨
      (nm = `fir_ext_Nat_decLe ∧ sig = { params := #[.tobject, .tobject], results := #[.uint8] }) →
      mod.callSignature? (.declaration nm) = some sig := by
    intro nm sig hCase
    have hNoImp : mod.imports.find? (·.declaration? == some nm) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro imp himp hEq
      have hSome : imp.declaration? = some nm := beq_iff_eq.mp hEq
      have hOpNone : imp.operation?.isNone = true := by
        cases hK : imp.key with
        | runtime _ => simp [Import.declaration?, hK] at hSome
        | external _ => simp [Import.operation?, hK]
      have hInF : imp ∈ (mod.imports.filter (·.operation?.isNone)).toList := by
        rw [Array.toList_filter, List.mem_filter]; exact ⟨himp, hOpNone⟩
      rw [hNoExt] at hInF; cases hInF
    have hHas : ∀ (g : Function), g ∈ rnumAllFnsLit.toList → g.name = nm → g.signature = sig →
        mod.callSignature? (.declaration nm) = some sig := by
      intro g hg hNm hSig
      unfold Module.callSignature?; dsimp only
      rw [hNoImp, ← hNm, hFns g hg]; simp [hSig]
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hHas { ResidentNumeric.natAddFunction with name := `fir_ext_Nat_add }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natSubFunction with name := `fir_ext_Nat_sub }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natDecEqFunction with name := `fir_ext_Nat_decEq }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natDecLtFunction with name := `fir_ext_Nat_decLt }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natDecLeFunction with name := `fir_ext_Nat_decLe }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
  rw [rbnIntRew_eq_lit]
  unfold ResidentCallSite.validateRewrites
  dsimp only
  rw [← Array.forIn_toList]
  have hZ : rbnIntRewLit.zipIdx.toList = [
      (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add, 0),
      (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub, 1),
      (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq, 2),
      (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU, 3),
      (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU, 4)] := rfl
  rw [hZ]
  have hC0 : mod.callSignature? (.declaration `fir_ext_Nat_add) = some { params := #[.tobject, .tobject], results := #[.tobject] } :=
    hCall _ _ (Or.inl ⟨rfl, rfl⟩)
  have hC1 : mod.callSignature? (.declaration `fir_ext_Nat_sub) = some { params := #[.tobject, .tobject], results := #[.tobject] } :=
    hCall _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hC2 : mod.callSignature? (.declaration `fir_ext_Nat_decEq) = some { params := #[.tobject, .tobject], results := #[.uint8] } :=
    hCall _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hC3 : mod.callSignature? (.declaration `fir_ext_Nat_decLt) = some { params := #[.tobject, .tobject], results := #[.uint8] } :=
    hCall _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hC4 : mod.callSignature? (.declaration `fir_ext_Nat_decLe) = some { params := #[.tobject, .tobject], results := #[.uint8] } :=
    hCall _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  let m0 : Std.HashMap CallTarget Nat := Std.HashMap.emptyWithCapacity 5
  let m1 := m0.insert (.declaration `fir_ext_Nat_add) 0
  let m2 := m1.insert (.declaration `fir_ext_Nat_sub) 1
  let m3 := m2.insert (.declaration `fir_ext_Nat_decEq) 2
  let m4 := m3.insert (.declaration `fir_ext_Nat_decLt) 3
  have hInsNe : ∀ (m : Std.HashMap CallTarget Nat) (k1 k2 : CallTarget) (v : Nat),
      (k1 == k2) = false → m.get? k2 = none → (m.insert k1 v).get? k2 = none := by
    intro m k1 k2 v hF hN
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    simpa [hF, ← Std.HashMap.get?_eq_getElem?] using hN
  have hG0 : m0.get? (.declaration `fir_ext_Nat_add) = none := by simp [m0, Std.HashMap.get?_eq_getElem?]
  have hG1 : m1.get? (.declaration `fir_ext_Nat_sub) = none :=
    hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?])
  have hG2 : m2.get? (.declaration `fir_ext_Nat_decEq) = none :=
    hInsNe m1 _ _ 1 (by decide) (hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?]))
  have hG3 : m3.get? (.declaration `fir_ext_Nat_decLt) = none :=
    hInsNe m2 _ _ 2 (by decide) (hInsNe m1 _ _ 1 (by decide) (hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?])))
  have hG4 : m4.get? (.declaration `fir_ext_Nat_decLe) = none :=
    hInsNe m3 _ _ 3 (by decide) (hInsNe m2 _ _ 2 (by decide) (hInsNe m1 _ _ 1 (by decide) (hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?]))))
  have hNoRef2 : (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq).conditionalResultRefinement? = none := rfl
  have hNoRef3 : (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU).conditionalResultRefinement? = none := rfl
  have hNoRef4 : (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU).conditionalResultRefinement? = none := rfl
  have hT0 : (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add).target = .declaration `fir_ext_Nat_add := rfl
  have hT1 : (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub).target = .declaration `fir_ext_Nat_sub := rfl
  have hT2 : (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq).target = .declaration `fir_ext_Nat_decEq := rfl
  have hT3 : (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU).target = .declaration `fir_ext_Nat_decLt := rfl
  have hT4 : (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU).target = .declaration `fir_ext_Nat_decLe := rfl
  have hS0 : ({ params := #[.tobject, .tobject], results := #[.tobject] } == (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add).signature) = true := by decide +kernel
  have hS1 : ({ params := #[.tobject, .tobject], results := #[.tobject] } == (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub).signature) = true := by decide +kernel
  have hS2 : ({ params := #[.tobject, .tobject], results := #[.uint8] } == (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq).signature) = true := by decide +kernel
  have hS3 : ({ params := #[.tobject, .tobject], results := #[.uint8] } == (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU).signature) = true := by decide +kernel
  have hS4 : ({ params := #[.tobject, .tobject], results := #[.uint8] } == (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU).signature) = true := by decide +kernel
  have hNoRef0 : (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add).conditionalResultRefinement? = none := rfl
  have hSz1 : (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub).conditionalResultRefinement? =
      some { argumentKinds := #[some .tagged, none], argumentFacts := #[], kind := .tagged, resultFact? := none } := rfl
  have hCond1 : (#[some AbiKind.tagged, none].size == #[AbiKind.tobject, AbiKind.tobject].size) = true ∧
      ((#[] : Array (Option ResidentCallSite.ValueFact)).isEmpty || (#[] : Array (Option ResidentCallSite.ValueFact)).size == #[AbiKind.tobject, AbiKind.tobject].size) = true ∧
      (#[AbiKind.tobject].size == 1 && AbiKind.tagged.refines AbiKind.tobject) = true := by decide
  have hGet0 : (#[AbiKind.tobject])[0]? = some AbiKind.tobject := rfl
  change (do let _ ← ForIn.forIn (m := Except ResidentCallSite.Error) _ m0 _; pure ()) = .ok ()
  rw [List.forIn_cons]; dsimp only; rw [hT0, hG0, hC0, hNoRef0]; dsimp only
  simp only [hS0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [List.forIn_cons]; dsimp only; rw [hT1]
  have hG1' : (m0.insert (.declaration `fir_ext_Nat_add) 0).get? (.declaration `fir_ext_Nat_sub) = none := hG1
  rw [hG1', hC1]; dsimp only
  simp only [hS1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hSz1]; dsimp only
  simp only [hCond1.1, hCond1.2.1, hCond1.2.2, hGet0, ↓reduceIte]
  have hZipEq : (#[some AbiKind.tagged, none].zip #[AbiKind.tobject, AbiKind.tobject]).toList =
      [(some AbiKind.tagged, AbiKind.tobject), (none, AbiKind.tobject)] := by decide +kernel
  have hRef1 : AbiKind.tagged.refines AbiKind.tobject = true := by decide
  rw [← Array.forIn_toList, hZipEq]
  simp only [List.forIn_cons, List.forIn_nil, hRef1, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hT2]
  have hG2' : ((m0.insert (.declaration `fir_ext_Nat_add) 0).insert (.declaration `fir_ext_Nat_sub) 1).get? (.declaration `fir_ext_Nat_decEq) = none := hG2
  rw [hG2', hC2, hNoRef2]; dsimp only
  simp only [hS2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hT3]
  have hG3' : (((m0.insert (.declaration `fir_ext_Nat_add) 0).insert (.declaration `fir_ext_Nat_sub) 1).insert (.declaration `fir_ext_Nat_decEq) 2).get? (.declaration `fir_ext_Nat_decLt) = none := hG3
  rw [hG3', hC3, hNoRef3]; dsimp only
  simp only [hS3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hT4]
  have hG4' : ((((m0.insert (.declaration `fir_ext_Nat_add) 0).insert (.declaration `fir_ext_Nat_sub) 1).insert (.declaration `fir_ext_Nat_decEq) 2).insert (.declaration `fir_ext_Nat_decLt) 3).get? (.declaration `fir_ext_Nat_decLe) = none := hG4
  rw [hG4', hC4, hNoRef4]; dsimp only
  simp only [hS4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, List.forIn_nil]

def plan2Lookup (ops : Array RuntimeOp) (op : RuntimeOp) : Option Name :=
  match rsbRuntimeName? op with
  | some nm => some nm
  | none =>
    match rfRuntimeName? op with
    | some nm => some nm
    | none =>
      let strOps := ops.filter ResidentLiteral.isStringLiteral
      if op ∈ strOps.toList then
        some (ResidentLiteral.stringName (strOps.toList.idxOf op))
      else none

theorem collectRuntimeOps_of_probe_and_noRt (skeletons helpers : Array Function)
    (probeBody : List Instruction) (probeName : Name)
    (hSkelEmpty : ∀ f ∈ skeletons.toList, f.body = [])
    (hHelpNR : ∀ f ∈ helpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) :
    collectRuntimeOps (skeletons ++ #[{ name := probeName, params := #[], results := #[], locals := #[], body := probeBody }] ++ helpers) =
      collectRuntimeOps #[{ name := probeName, params := #[], results := #[], locals := #[], body := probeBody }] := by
  have hNoOp : ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp) (xs : List Instruction),
      (∀ x ∈ xs, NoRuntimeOpInstr x) →
      xs.foldl collectRuntimeOpsFrom.collectInstruction st = st := by
    intro st xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing st xs with
    | _ sz ih =>
        subst hSz; intro hNR; cases xs with
        | nil => rfl
        | cons hd tl =>
            rw [List.foldl_cons]
            have hHd : collectRuntimeOpsFrom.collectInstruction st hd = st := by
              have hN := hNR hd List.mem_cons_self
              cases hd with
              | call t =>
                  cases t with
                  | runtime _ => unfold NoRuntimeOpInstr at hN; cases hN
                  | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
              | block _ b | loop _ b =>
                  unfold collectRuntimeOpsFrom.collectInstruction; unfold NoRuntimeOpInstr at hN
                  exact ih (sizeOf b) (by simp +arith) st b rfl hN
              | ifElse t e =>
                  unfold collectRuntimeOpsFrom.collectInstruction; unfold NoRuntimeOpInstr at hN
                  rw [ih (sizeOf t) (by simp +arith) st t rfl hN.1,
                      ih (sizeOf e) (by simp +arith) st e rfl hN.2]
              | _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
            rw [hHd]
            exact ih (sizeOf tl) (by simp +arith) st tl rfl fun x hx => hNR x (List.mem_cons_of_mem _ hx)
  have hFoldEmpty : ∀ (fns : Array Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
      fns.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) st = st := by
    intro fns st hNR
    rw [← Array.foldl_toList]
    have go : ∀ (ls : List Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
        (∀ f ∈ ls, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
        ls.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) s = s := by
      intro ls; induction ls with
      | nil => intro s _; rfl
      | cons hd tl ih =>
          intro s hL; rw [List.foldl_cons, hNoOp s hd.body (hL hd List.mem_cons_self)]
          exact ih s fun f hf => hL f (List.mem_cons_of_mem _ hf)
    exact go fns.toList st hNR
  have hStateIndep : ∀ (fns : Array Function) (a : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
      (∀ k, s1.contains k = s2.contains k) →
      (fns.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s1)).1 =
      (fns.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s2)).1 := by
    have hInstr : ∀ (xs : List Instruction) (a : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
        (∀ k, s1.contains k = s2.contains k) →
        let r1 := xs.foldl collectRuntimeOpsFrom.collectInstruction (a, s1)
        let r2 := xs.foldl collectRuntimeOpsFrom.collectInstruction (a, s2)
        r1.1 = r2.1 ∧ ∀ k, r1.2.contains k = r2.2.contains k := by
      intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; intro a s1 s2 hS; cases xs with
          | nil => exact ⟨rfl, hS⟩
          | cons hd tl =>
              simp only [List.foldl_cons]
              have hStep :
                  (collectRuntimeOpsFrom.collectInstruction (a, s1) hd).1 =
                  (collectRuntimeOpsFrom.collectInstruction (a, s2) hd).1 ∧
                  ∀ k, (collectRuntimeOpsFrom.collectInstruction (a, s1) hd).2.contains k =
                       (collectRuntimeOpsFrom.collectInstruction (a, s2) hd).2.contains k := by
                cases hd with
                | call t =>
                    cases t with
                    | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, hS⟩
                    | runtime op =>
                        unfold collectRuntimeOpsFrom.collectInstruction
                        rw [hS op]; split
                        · exact ⟨rfl, hS⟩
                        · refine ⟨rfl, fun k => ?_⟩
                          simp only [Std.HashSet.contains_insert, hS k]
                | block _ b | loop _ b =>
                    unfold collectRuntimeOpsFrom.collectInstruction
                    exact ih (sizeOf b) (by simp +arith) b rfl a s1 s2 hS
                | ifElse t e =>
                    unfold collectRuntimeOpsFrom.collectInstruction
                    have hT := ih (sizeOf t) (by simp +arith) t rfl a s1 s2 hS
                    generalize List.foldl collectRuntimeOpsFrom.collectInstruction (a, s1) t = q1 at hT ⊢
                    generalize List.foldl collectRuntimeOpsFrom.collectInstruction (a, s2) t = q2 at hT ⊢
                    rcases q1 with ⟨a1, t1⟩; rcases q2 with ⟨a2, t2⟩
                    dsimp only at hT; cases hT.1
                    exact ih (sizeOf e) (by simp +arith) e rfl a1 t1 t2 hT.2
                | _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, hS⟩
              have h1 := hStep.1
              have h2 := hStep.2
              generalize hR1 : collectRuntimeOpsFrom.collectInstruction (a, s1) hd = p1 at h1 h2 ⊢
              generalize hR2 : collectRuntimeOpsFrom.collectInstruction (a, s2) hd = p2 at h1 h2 ⊢
              rcases p1 with ⟨a1, t1⟩; rcases p2 with ⟨a2, t2⟩
              dsimp only at h1 h2; cases h1
              exact ih (sizeOf tl) (by simp +arith) tl rfl a1 t1 t2 h2
    intro fns a s1 s2 hS
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have go : ∀ (ls : List Function) (a : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
        (∀ k, s1.contains k = s2.contains k) →
        (ls.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s1)).1 =
        (ls.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s2)).1 := by
      intro ls; induction ls with
      | nil => intro a _ _ _; rfl
      | cons hd tl ih =>
          intro a s1 s2 hS
          simp only [List.foldl_cons]
          have hH := hInstr hd.body a s1 s2 hS
          generalize hd.body.foldl collectRuntimeOpsFrom.collectInstruction (a, s1) = p1 at hH ⊢
          generalize hd.body.foldl collectRuntimeOpsFrom.collectInstruction (a, s2) = p2 at hH ⊢
          rcases p1 with ⟨a1, t1⟩; rcases p2 with ⟨a2, t2⟩
          dsimp only at hH; cases hH.1
          exact ih a1 t1 t2 hH.2
    exact go fns.toList a s1 s2 hS
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [Array.foldl_append, Array.foldl_append]
  rw [hFoldEmpty skeletons _ (fun f hf x hx => by rw [hSkelEmpty f hf] at hx; cases hx)]
  rw [hFoldEmpty helpers _ hHelpNR]
  exact hStateIndep _ #[] _ _ (fun k => by simp [Std.HashSet.contains_emptyWithCapacity])

theorem collectRuntimeOps_probe_blocks (probeName : Name)
    (items : List (CallTarget × Nat))
    (hNd : (items.filterMap fun p => match p.1 with | .runtime op => some op | .declaration _ => none).Nodup) :
    collectRuntimeOps #[{
      name := probeName, params := #[], results := #[], locals := #[],
      body := items.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) }] =
    (items.filterMap fun p => match p.1 with | .runtime op => some op | .declaration _ => none).toArray := by
  have hGo : ∀ (xs : List (CallTarget × Nat)) (acc : Array RuntimeOp) (seen : Std.HashSet RuntimeOp),
      (∀ op, seen.contains op = true ↔ op ∈ acc.toList) →
      (∀ op ∈ acc.toList, op ∉ xs.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none) →
      (xs.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none).Nodup →
      ((xs.map fun (t, i) => Instruction.block (rlRewriteProbeLabel i) [.call t]).foldl
        collectRuntimeOpsFrom.collectInstruction (acc, seen)).1 =
        acc ++ (xs.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none).toArray := by
    intro xs; induction xs with
    | nil => intro acc _ _ _ _; simp
    | cons hd tl ih =>
        intro acc seen hSeen hDisj hN
        rcases hd with ⟨t, idx⟩
        cases t with
        | declaration d =>
            simp only [List.map_cons, List.foldl_cons, collectRuntimeOpsFrom.collectInstruction, List.foldl_nil,
              List.filterMap] at hDisj hN ⊢
            exact ih acc seen hSeen hDisj hN
        | runtime op =>
            simp only [List.map_cons, List.foldl_cons, collectRuntimeOpsFrom.collectInstruction, List.foldl_nil,
              List.filterMap] at hDisj hN ⊢
            rw [List.nodup_cons] at hN
            have hNotIn : seen.contains op = false := by
              cases hC : seen.contains op with
              | false => rfl
              | true => exact absurd List.mem_cons_self (hDisj op ((hSeen op).mp hC))
            simp only [hNotIn, Bool.false_eq_true, ↓reduceIte]
            rw [ih (acc.push op) (seen.insert op)
              (fun k => by
                rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen k,
                  Array.toList_push, List.mem_append, List.mem_singleton]
                exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩)
              (fun x hx => by
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact fun hIn => hDisj x hx (List.mem_cons_of_mem _ hIn)
                · exact hN.1) hN.2]
            apply Array.ext'
            simp [Array.toList_push, List.append_assoc]
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  simp only [List.toList_toArray, List.foldl_cons, List.foldl_nil]
  rw [hGo items #[] _ (fun k => by simp [Std.HashSet.contains_emptyWithCapacity]) (fun _ h => by cases h) hNd,
    Array.empty_append]

theorem plan2_step_noops_mid (pm3 pm4 : Fir.Wasm.Module)
    (hMem3 : pm3.memory = some ResidentRuntime.residentMemory)
    (hNoExt3 : ∀ imp ∈ pm3.imports.toList, imp.declaration? = none)
    (hMem4 : pm4.memory = some ResidentRuntime.residentMemory)
    (hNoExt4 : ∀ imp ∈ pm4.imports.toList, imp.declaration? = none)
    (hOps4 : collectRuntimeOps pm4.functions = pm4.runtimeOperations)
    (hHasAlloc : pm4.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasRec : pm4.functions.any (·.name == ResidentAllocator.recycleName) = true)
    (hHasOom : pm4.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (hHasInc : pm4.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true)
    (hHasDec : pm4.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
    (hHasVN : pm4.functions.any (·.name == ResidentNumeric.validateNaturalName) = true)
    (hHasNL : pm4.functions.any (·.name == ResidentNumeric.naturalLowName) = true)
    (hHasNH : pm4.functions.any (·.name == ResidentNumeric.naturalHighName) = true) :
    rlApplyStep false .natArithmeticAvailable pm3 = .ok pm3 ∧
    rlApplyStep false .fixedWidthAvailable pm3 = .ok pm3 ∧
    rlApplyStep false .arraysTrustedAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .byteArraysTrustedAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .natModAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .natShiftAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .platformAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .usizeAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .stringOperationsAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .hashAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .nameAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .fallbacksAvailable pm4 = .ok pm4 := by
  have hAnyFalse3 : ∀ nm, pm3.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : pm3.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        have hN := hNoExt3 pm3.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
        rw [hN] at hEq; cases hEq
  have hAnyFalse4 : ∀ nm, pm4.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : pm4.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        have hN := hNoExt4 pm4.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
        rw [hN] at hEq; cases hEq
  have hFiltDecl3 : ∀ (xs : Array Name), xs.filter (fun d => pm3.imports.any (·.declaration? == some d)) = #[] := fun xs => by
    rw [Array.filter_eq_empty_iff]; intro d _; simp [hAnyFalse3 d]
  have hFiltDecl4 : ∀ (xs : Array Name), xs.filter (fun d => pm4.imports.any (·.declaration? == some d)) = #[] := fun xs => by
    rw [Array.filter_eq_empty_iff]; intro d _; simp [hAnyFalse4 d]
  have hForInOk : ∀ {α ε : Type} (xs : Array α) (f : α → Except ε (ForInStep PUnit)),
      (∀ x ∈ xs.toList, f x = pure (ForInStep.yield PUnit.unit)) →
      ForIn.forIn (m := Except ε) xs PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
    intro α ε xs f hf
    rw [← Array.forIn_toList]
    have go : ∀ (ls : List α), (∀ x ∈ ls, f x = pure (ForInStep.yield PUnit.unit)) →
        ForIn.forIn (m := Except ε) ls PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hL; rw [List.forIn_cons, hL hd List.mem_cons_self]
          exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    exact go xs.toList hf
  have hForInEmpty : ∀ {α β ε : Type} (init : β) (f : α → β → Except ε (ForInStep β)),
      ForIn.forIn (m := Except ε) (#[] : Array α) init f = .ok init := fun init f => by
    rw [← Array.forIn_toList]; rfl
  have hRcsEmpty : ∀ (m : Fir.Wasm.Module), ResidentCallSite.rewriteModuleFunctions #[] m = .ok m.functions := by
    intro m; unfold ResidentCallSite.rewriteModuleFunctions ResidentCallSite.validateRewrites
    dsimp only
    rw [show (#[] : Array ResidentCallSite.Rewrite).zipIdx = #[] from rfl, hForInEmpty]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    have hMap : m.functions.mapM (rcsRewriteFn #[]) = .ok m.functions := by
      rw [Array.mapM_eq_mapM_toList]
      have go : ∀ (ls : List Function), ls.mapM (rcsRewriteFn #[]) = .ok ls := by
        intro ls; induction ls with
        | nil => rfl
        | cons hd tl ih =>
            have hId : rcsRewriteFn #[] hd = .ok hd := by
              unfold rcsRewriteFn
              dsimp only
              rw [lcRefineEmpty, rcsReserveLocals_id_of_no_call #[] hd (fun _ h => by cases h)]
              have hRI : ∀ (xs : List Instruction), rcsRewriteInstrs #[] xs = xs := by
                intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
                | _ sz ihX =>
                    subst hSz; cases xs with
                    | nil => unfold rcsRewriteInstrs; rfl
                    | cons a b =>
                        have hSp : rcsRewriteInstrs #[] (a :: b) = rcsRewriteInstr #[] a ++ rcsRewriteInstrs #[] b := by
                          unfold rcsRewriteInstrs; rw [List.flatMap_cons]
                        rw [hSp, ihX (sizeOf b) (by simp +arith) b rfl]
                        have hA : rcsRewriteInstr #[] a = [a] := by
                          cases a with
                          | call _ => unfold rcsRewriteInstr; simp
                          | block _ bs | loop _ bs => unfold rcsRewriteInstr; rw [ihX (sizeOf bs) (by simp +arith) bs rfl]
                          | ifElse t e => unfold rcsRewriteInstr; rw [ihX (sizeOf t) (by simp +arith) t rfl, ihX (sizeOf e) (by simp +arith) e rfl]
                          | _ => unfold rcsRewriteInstr; rfl
                        rw [hA]; rfl
              simp [hRI, Bind.bind, Except.bind, pure, Except.pure]
            simp [hId, ih, Bind.bind, Except.bind, pure, Except.pure]
      rw [go]; rfl
    exact hMap
  have hMapCallsId : ∀ (f : Name → Name) (xs : List Instruction),
      xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then f n else n) (fun _ => none)) = xs := by
    intro f xs
    have hF : ∀ (g : Name → Name), (∀ n, g n = n) → ∀ (l : List Instruction),
        l.map (Instruction.mapCalls g (fun _ => none)) = l := by
      intro g hg l; induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
      | _ sz ih =>
          subst hSz; cases l with
          | nil => rfl
          | cons hd tl =>
              rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
              cases hd with
              | call t => cases t <;> simp [Instruction.mapCalls, hg]
              | block _ b | loop _ b =>
                  simp only [Instruction.mapCalls]; congr 1
                  exact ih (sizeOf b) (by simp +arith) b rfl
              | ifElse t e =>
                  simp only [Instruction.mapCalls]; congr 1
                  · exact ih (sizeOf t) (by simp +arith) t rfl
                  · exact ih (sizeOf e) (by simp +arith) e rfl
              | _ => simp [Instruction.mapCalls]
    exact hF _ (fun _ => by simp) xs
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rlApplyStep rlTransform ResidentNatArithmetic.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem3, hMemBeq, hFiltDecl3, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentFixedWidth.internalizeAvailable
    simp [hFiltDecl3, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentArray.internalizeAvailableTrusted rarrInternalizeSelected
    have hMapId : (pm4.functions.map fun f => { f with body := f.body.map (rarrRewriteInstr #[]) }) = pm4.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm4.functions[i].body.map (rarrRewriteInstr #[]) = pm4.functions[i].body := by
        unfold rarrRewriteInstr; exact hMapCallsId _ _
      rw [hB]
    have hFiltEmpty : ∀ (p : ResidentCallSite.Rewrite → Bool), (∀ r, p r = false) → ResidentArray.trustedCallSiteRewrites.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun r _ => by simp [hp r]
    have hSelEmpty : ∀ (arr : Array Function) (p : Function → Bool), (∀ f, p f = false) → arr.filter p = #[] :=
      fun arr p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    have hImpKeep : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm4.imports.filter p = pm4.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    simp only [hFiltDecl4, Bool.false_eq_true, ↓reduceIte, hHasAlloc, hHasRec, hHasOom,
      Bool.and_self, hMem4, hMemBeq, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hForInOk #[ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName] _
      (fun nm hnm => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl <;> simp [hHasVN, hHasNL, hHasNH, pure, Except.pure])]
    dsimp only
    rw [hForInOk #[ResidentReferenceCount.incrementOnceName, ResidentRelease.decrementOnceName] _
      (fun nm hnm => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> simp [hHasInc, hHasDec, pure, Except.pure])]
    simp only [Array.contains_empty, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.map_empty,
      hForInEmpty, pure, Except.pure]
    rw [hFiltEmpty _ (fun r => by cases r.target <;> rfl)]
    dsimp only [rarrTrustedCalls]
    rw [hRcsEmpty]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hMapId,
      Array.foldl_empty, hOps4, Except.mapError]
    rw [hSelEmpty _ _ (fun _ => rfl), Array.append_empty, hImpKeep _ (fun imp => by cases imp.declaration? <;> rfl), hOps4]
    rw [← hMem4]
  · unfold rlApplyStep rlTransform ResidentByteArray.internalizeAvailableTrusted
    simp [hFiltDecl4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentNatMod.internalizeAvailable
    simp [hAnyFalse4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentNatShift.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hAnyFalse4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentPlatform.internalizeAvailable
    simp [hAnyFalse4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentUSize.internalizeAvailable
    have hMapId : (pm4.functions.map fun f => { f with body := f.body.map (rusizeRewriteInstr #[]) }) = pm4.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm4.functions[i].body.map (rusizeRewriteInstr #[]) = pm4.functions[i].body := by
        unfold rusizeRewriteInstr; exact hMapCallsId _ _
      rw [hB]
    have hFiltEmpty : ∀ (p : ResidentCallSite.Rewrite → Bool), (∀ r, p r = false) → ResidentUSize.callSiteRewrites.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun r _ => by simp [hp r]
    have hSelEmpty : ∀ (p : Function → Bool), (∀ f, p f = false) → ResidentUSize.functions.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    have hImpKeep : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm4.imports.filter p = pm4.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    simp only [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hFiltDecl4, Array.any_empty,
      Array.contains_empty, hForInEmpty, Array.map_empty,
      Bind.bind, Except.bind, pure, Except.pure]
    rw [hFiltEmpty _ (fun r => by cases r.target <;> rfl), hRcsEmpty]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hMapId,
      Array.foldl_empty, hOps4, Except.mapError]
    rw [hSelEmpty _ (fun _ => rfl), Array.append_empty, hImpKeep _ (fun imp => by cases imp.declaration? <;> rfl), hOps4]
    rw [← hMem4]
  · unfold rlApplyStep rlTransform ResidentString.internalizeAvailable
    simp [hFiltDecl4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentHash.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hFiltDecl4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentName.internalizeAvailable
    have hF : pm4.imports.filter (·.declaration? == some ResidentName.declaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp; simp [hNoExt4 imp (Array.mem_toList_iff.mpr himp)]
    simp [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hF, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentFallback.internalizeAvailable
    simp [hFiltDecl4, pure, Except.pure, Except.mapError]

end Fir.Compiler.LinkCoverageGeneral
