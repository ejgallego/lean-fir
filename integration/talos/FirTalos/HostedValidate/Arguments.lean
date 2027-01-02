module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedValidate.StackLaws
public import FirTalos.HostedValidate.CandidateChain
public import FirTalos.HostedValidate.ApplySignature
import all FirTalos.HostedValidate.StackLaws
import all FirTalos.HostedEntry
import all FirTalos.HostedValidate.Stack

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open private StrictFlow.push_flat from FirTalos.HostedValidate.Stack
open private checkInstructions_append_inv checkInstruction_runtime_callSignature?
  array_mapM_ok_iff array_mapM_some_iff lower_decl_callSignature?
  checkedJoinParamKind_phys letValueKind_phys effectiveDeclarationResultKind?_of_nonvoid
  checkInstruction_global_kind leanCompatible_abiKind from FirTalos.HostedValidate.StackLaws

theorem compileCode_return_inv {ctx : Fir.Wasm.Context} {x : FVarId}
    {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.return x) = .ok code) :
    ∃ k, findLocalKind? ctx.localKinds x = some k ∧ code = [.localGet x, .ret] := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc
  simp only at hc
  cases hG : getLocal ctx x with
  | error _ => simp [liftCompileResult, hG, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
  | ok p =>
      rcases p with ⟨inst, k⟩
      simp only [liftCompileResult, hG, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        pure, ExceptT.pure] at hc
      have hEq : [inst, .ret] = code := Except.ok.inj (Option.some.inj hc)
      unfold getLocal at hG
      cases hF : findLocalKind? ctx.localKinds x with
      | none => simp [hF] at hG
      | some k' =>
          simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hG
          exact ⟨k', rfl, by rw [← hEq, hG.1]⟩

theorem compileCode_unreach_inv {ctx : Fir.Wasm.Context} {t : Expr}
    {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.unreach t) = .ok code) :
    code = [.unreachable] := by
  have hU := compileCode_unreach ctx t
  exact Except.ok.inj (h.symm.trans hU)

theorem compileCode_oset_inv' {ctx : Fir.Wasm.Context} {x : FVarId} {i : Nat}
    {y : Spec.Arg} {k : Spec.Code} {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.oset x i y k) = .ok code) :
    ∃ kx ky fc rc, findLocalKind? ctx.localKinds x = some kx ∧
      compileArg ctx y = .ok (fc, ky) ∧ compileCode ctx k = .ok rc ∧
      code = .localGet x :: fc ++ [.call (.runtime (.objectSet i ky))] ++ rc := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc; simp only at hc
  cases hG : getLocal ctx x with
  | error _ => simp [liftCompileResult, hG, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
  | ok px =>
      cases hA : compileArg ctx y with
      | error _ => simp [liftCompileResult, hG, hA, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
      | ok py =>
          rcases py with ⟨fc, ky⟩
          cases hR : compileCodeCore ctx k with
          | none => simp [liftCompileResult, hG, hA, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
          | some r =>
              cases r with
              | error _ => simp [liftCompileResult, hG, hA, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
              | ok rc =>
                  simp only [liftCompileResult, hG, hA, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                    pure, ExceptT.pure] at hc
                  have hEq := Except.ok.inj (Option.some.inj hc)
                  unfold getLocal at hG
                  cases hF : findLocalKind? ctx.localKinds x with
                  | none => simp [hF] at hG
                  | some kx =>
                      simp only [hF, Except.ok.injEq] at hG; subst hG
                      exact ⟨kx, ky, fc, rc, rfl, rfl, finishCompileResult_eq_ok_iff.mpr hR, hEq.symm⟩

theorem compileCode_uset_inv' {ctx : Fir.Wasm.Context} {x : FVarId} {i : Nat}
    {y : FVarId} {k : Spec.Code} {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.uset x i y k) = .ok code) :
    ∃ kx ky rc, findLocalKind? ctx.localKinds x = some kx ∧
      findLocalKind? ctx.localKinds y = some ky ∧ compileCode ctx k = .ok rc ∧
      code = [.localGet x, .localGet y, .call (.runtime (.usizeSet i))] ++ rc := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc; simp only at hc
  cases hGx : getLocal ctx x with
  | error _ => simp [liftCompileResult, hGx, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
  | ok px =>
      cases hGy : getLocal ctx y with
      | error _ => simp [liftCompileResult, hGx, hGy, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
      | ok py =>
          cases hR : compileCodeCore ctx k with
          | none => simp [liftCompileResult, hGx, hGy, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
          | some r =>
              cases r with
              | error _ => simp [liftCompileResult, hGx, hGy, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
              | ok rc =>
                  simp only [liftCompileResult, hGx, hGy, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                    pure, ExceptT.pure] at hc
                  have hEq := Except.ok.inj (Option.some.inj hc)
                  unfold getLocal at hGx hGy
                  cases hFx : findLocalKind? ctx.localKinds x with
                  | none => simp [hFx] at hGx
                  | some kx =>
                      cases hFy : findLocalKind? ctx.localKinds y with
                      | none => simp [hFy] at hGy
                      | some ky =>
                          simp only [hFx, Except.ok.injEq] at hGx; subst hGx
                          simp only [hFy, Except.ok.injEq] at hGy; subst hGy
                          exact ⟨kx, ky, rc, rfl, rfl, finishCompileResult_eq_ok_iff.mpr hR, hEq.symm⟩

theorem compileCode_sset_inv' {ctx : Fir.Wasm.Context} {x : FVarId} {w o : Nat}
    {y : FVarId} {e : Expr} {k : Spec.Code} {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.sset x w o y e k) = .ok code) :
    ∃ kx ky rc, findLocalKind? ctx.localKinds x = some kx ∧
      findLocalKind? ctx.localKinds y = some ky ∧ compileCode ctx k = .ok rc ∧
      code = [.localGet x, .localGet y, .call (.runtime (.scalarSet w o ky))] ++ rc := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc; simp only at hc
  cases hGx : getLocal ctx x with
  | error _ => simp [liftCompileResult, hGx, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
  | ok px =>
      cases hGy : getLocal ctx y with
      | error _ => simp [liftCompileResult, hGx, hGy, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
      | ok py =>
          cases hR : compileCodeCore ctx k with
          | none => simp [liftCompileResult, hGx, hGy, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
          | some r =>
              cases r with
              | error _ => simp [liftCompileResult, hGx, hGy, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
              | ok rc =>
                  simp only [liftCompileResult, hGx, hGy, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                    pure, ExceptT.pure] at hc
                  have hEq := Except.ok.inj (Option.some.inj hc)
                  unfold getLocal at hGx hGy
                  cases hFx : findLocalKind? ctx.localKinds x with
                  | none => simp [hFx] at hGx
                  | some kx =>
                      cases hFy : findLocalKind? ctx.localKinds y with
                      | none => simp [hFy] at hGy
                      | some ky =>
                          simp only [hFx, Except.ok.injEq] at hGx; subst hGx
                          simp only [hFy, Except.ok.injEq] at hGy; subst hGy
                          exact ⟨kx, ky, rc, rfl, rfl, finishCompileResult_eq_ok_iff.mpr hR, hEq.symm⟩

theorem compileCode_setTag_inv' {ctx : Fir.Wasm.Context} {x : FVarId} {tag : Nat}
    {k : Spec.Code} {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.setTag x tag k) = .ok code) :
    ∃ kx rc, findLocalKind? ctx.localKinds x = some kx ∧
      compileCode ctx k = .ok rc ∧
      code = [.localGet x, .call (.runtime (.setTag tag))] ++ rc := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc; simp only at hc
  cases hGx : getLocal ctx x with
  | error _ => simp [liftCompileResult, hGx, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
  | ok px =>
      cases hR : compileCodeCore ctx k with
      | none => simp [liftCompileResult, hGx, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
      | some r =>
          cases r with
          | error _ => simp [liftCompileResult, hGx, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
          | ok rc =>
              simp only [liftCompileResult, hGx, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                pure, ExceptT.pure] at hc
              have hEq := Except.ok.inj (Option.some.inj hc)
              unfold getLocal at hGx
              cases hFx : findLocalKind? ctx.localKinds x with
              | none => simp [hFx] at hGx
              | some kx =>
                  simp only [hFx, Except.ok.injEq] at hGx; subst hGx
                  exact ⟨kx, rc, rfl, finishCompileResult_eq_ok_iff.mpr hR, hEq.symm⟩

theorem compileCode_del_inv' {ctx : Fir.Wasm.Context} {x : FVarId}
    {k : Spec.Code} {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.del x k) = .ok code) :
    ∃ kx rc, findLocalKind? ctx.localKinds x = some kx ∧
      compileCode ctx k = .ok rc ∧
      code = [.localGet x, .call (.runtime .delete)] ++ rc := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc; simp only at hc
  cases hGx : getLocal ctx x with
  | error _ => simp [liftCompileResult, hGx, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
  | ok px =>
      cases hR : compileCodeCore ctx k with
      | none => simp [liftCompileResult, hGx, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
      | some r =>
          cases r with
          | error _ => simp [liftCompileResult, hGx, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
          | ok rc =>
              simp only [liftCompileResult, hGx, hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                pure, ExceptT.pure] at hc
              have hEq := Except.ok.inj (Option.some.inj hc)
              unfold getLocal at hGx
              cases hFx : findLocalKind? ctx.localKinds x with
              | none => simp [hFx] at hGx
              | some kx =>
                  simp only [hFx, Except.ok.injEq] at hGx; subst hGx
                  exact ⟨kx, rc, rfl, finishCompileResult_eq_ok_iff.mpr hR, hEq.symm⟩

theorem compileCode_inc_inv' {ctx : Fir.Wasm.Context} {x : FVarId} {n : Nat}
    {chk pers : Bool} {k : Spec.Code} {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.inc x n chk pers k) = .ok code) :
    (pers = true ∧ compileCode ctx k = .ok code) ∨
    (pers = false ∧ ∃ kx rc, findLocalKind? ctx.localKinds x = some kx ∧
      compileCode ctx k = .ok rc ∧
      code = [.localGet x, .call (.runtime (.inc n chk))] ++ rc) := by
  cases pers with
  | true =>
      rw [compileCode_inc_persistent_eq] at h
      exact .inl ⟨rfl, h⟩
  | false =>
      have hc := finishCompileResult_eq_ok_iff.mp h
      rw [compileCodeCore.eq_def] at hc; simp only at hc
      cases hR : compileCodeCore ctx k with
      | none => simp [hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
      | some r =>
          cases r with
          | error _ => simp [hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
          | ok rc =>
              simp only [hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                Bool.false_eq_true, ↓reduceIte] at hc
              cases hGx : getLocal ctx x with
              | error _ => simp [liftCompileResult, hGx] at hc; cases hc
              | ok px =>
                  simp only [liftCompileResult, hGx, pure, ExceptT.pure] at hc
                  have hEq := Except.ok.inj (Option.some.inj hc)
                  unfold getLocal at hGx
                  cases hFx : findLocalKind? ctx.localKinds x with
                  | none => simp [hFx] at hGx
                  | some kx =>
                      simp only [hFx, Except.ok.injEq] at hGx; subst hGx
                      exact .inr ⟨rfl, kx, rc, rfl, finishCompileResult_eq_ok_iff.mpr hR, hEq.symm⟩

theorem compileCode_dec_inv' {ctx : Fir.Wasm.Context} {x : FVarId} {n : Nat}
    {chk pers : Bool} {cnt : Option Nat} {k : Spec.Code} {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.dec x n chk pers cnt k) = .ok code) :
    (pers = true ∧ compileCode ctx k = .ok code) ∨
    (pers = false ∧ ∃ kx rc, findLocalKind? ctx.localKinds x = some kx ∧
      compileCode ctx k = .ok rc ∧
      code = [.localGet x, .call (.runtime (.dec n chk cnt))] ++ rc) := by
  cases pers with
  | true =>
      rw [compileCode_dec_persistent_eq] at h
      exact .inl ⟨rfl, h⟩
  | false =>
      have hc := finishCompileResult_eq_ok_iff.mp h
      rw [compileCodeCore.eq_def] at hc; simp only at hc
      cases hR : compileCodeCore ctx k with
      | none => simp [hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
      | some r =>
          cases r with
          | error _ => simp [hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
          | ok rc =>
              simp only [hR, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                Bool.false_eq_true, ↓reduceIte] at hc
              cases hGx : getLocal ctx x with
              | error _ => simp [liftCompileResult, hGx] at hc; cases hc
              | ok px =>
                  simp only [liftCompileResult, hGx, pure, ExceptT.pure] at hc
                  have hEq := Except.ok.inj (Option.some.inj hc)
                  unfold getLocal at hGx
                  cases hFx : findLocalKind? ctx.localKinds x with
                  | none => simp [hFx] at hGx
                  | some kx =>
                      simp only [hFx, Except.ok.injEq] at hGx; subst hGx
                      exact .inr ⟨rfl, kx, rc, rfl, finishCompileResult_eq_ok_iff.mpr hR, hEq.symm⟩

theorem compileCaseFallback_of_core {ctx : Fir.Wasm.Context}
    {alts : List (LCNF.Alt .impure)} {fb : List Fir.Wasm.Instruction}
    (h : compileCaseFallbackWithM (compileCodeCore ctx) alts = some (.ok fb)) :
    (fb = [.unreachable]) ∨
    (∃ c, LCNF.Alt.default c ∈ alts ∧ compileCode ctx c = .ok fb) := by
  unfold compileCaseFallbackWithM at h
  cases hF : alts.find? isDefaultAlt with
  | none =>
      rw [hF] at h
      have hEq : [.unreachable] = fb := Except.ok.inj (Option.some.inj h)
      exact .inl hEq.symm
  | some alt =>
      rw [hF] at h
      have hMem := List.mem_of_find?_eq_some hF
      cases alt with
      | alt _ _ _ imp => nomatch imp
      | ctorAlt _ _ =>
          have hEq : [.unreachable] = fb := Except.ok.inj (Option.some.inj h)
          exact .inl hEq.symm
      | default c =>
          exact .inr ⟨c, hMem, finishCompileResult_eq_ok_iff.mpr h⟩

theorem compileCode_cases_inv' {ctx : Fir.Wasm.Context} {cs : LCNF.Cases .impure}
    {code : List Fir.Wasm.Instruction}
    (h : compileCode ctx (.cases cs) = .ok code) :
    ∃ fb, compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList = some (.ok fb) ∧
      compileCaseChainWithM (compileCodeCore ctx)
        (caseDiscriminatorMode ctx cs.discr) cs.discr cs.alts.toList fb = some (.ok code) := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc; simp only at hc
  cases hFB : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
  | none => simp [hFB, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
  | some r =>
      cases r with
      | error _ => simp [hFB, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc; cases hc
      | ok fb =>
          simp only [hFB, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hc
          exact ⟨fb, rfl, hc⟩

theorem strictFlow_compileArg {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ctx : Fir.Wasm.Context} {ls : LabelContext}
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    {a : LCNF.Arg .impure} {code : List Fir.Wasm.Instruction} {k : AbiKind}
    (hComp : compileArg ctx a = .ok (code, k)) :
    ∀ pre, StrictFlow raw fn ls pre code (pre ++ [abiKind k]) := by
  intro pre
  cases a with
  | type _ imp => nomatch imp
  | erased =>
      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hComp
      obtain ⟨rfl, rfl⟩ := hComp
      exact StrictFlow.push_flat rfl
  | fvar x =>
      simp only [compileArg] at hComp
      cases hF : findLocalKind? ctx.localKinds x with
      | none => simp [hF] at hComp
      | some kx =>
          simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hComp
          obtain ⟨rfl, rfl⟩ := hComp
          rw [hLoc] at hF
          exact StrictFlow.push_flat (by simp [physSig?, hF])

theorem strictFlow_compileArgs {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ctx : Fir.Wasm.Context} {ls : LabelContext}
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    {args : Array (LCNF.Arg .impure)} {code : List Fir.Wasm.Instruction} {ks : Array AbiKind}
    (hComp : compileArgs ctx args = .ok (code, ks)) :
    ∀ pre, StrictFlow raw fn ls pre code (pre ++ ks.toList.map abiKind) := by
  have hGo : ∀ (as : List (LCNF.Arg .impure)) (accC : List Fir.Wasm.Instruction)
      (accK : Array AbiKind) (outC : List Fir.Wasm.Instruction) (outK : Array AbiKind),
      as.foldlM (fun (instrs, kinds) arg => do
        let (a, k) ← compileArg ctx arg
        return (instrs ++ a, kinds.push k)) (accC, accK) = .ok (outC, outK) →
      ∀ pre, StrictFlow raw fn ls pre accC (pre ++ accK.toList.map abiKind) →
      StrictFlow raw fn ls pre outC (pre ++ outK.toList.map abiKind) := by
    intro as
    induction as with
    | nil =>
        intro accC accK outC outK hF pre hAcc
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hF
        obtain ⟨rfl, rfl⟩ := hF; exact hAcc
    | cons a rest ih =>
        intro accC accK outC outK hF pre hAcc
        rw [List.foldlM_cons] at hF
        obtain ⟨mid, hMid, hF'⟩ := bind_success hF
        obtain ⟨⟨ac, ak⟩, hArg, hMidEq⟩ := bind_success hMid
        simp only [pure, Except.pure, Except.ok.injEq] at hMidEq; subst mid
        apply ih (accC ++ ac) (accK.push ak) outC outK hF' pre
        have hStep := strictFlow_compileArg (raw := raw) (fn := fn) (ls := ls) hLoc hArg
          (pre ++ accK.toList.map abiKind)
        simpa [Array.toList_push, List.map_append, List.append_assoc] using hAcc.append hStep
  intro pre
  have hL : args.toList.foldlM (fun (instrs, kinds) arg => do
      let (a, k) ← compileArg ctx arg
      return (instrs ++ a, kinds.push k)) ([], #[]) = .ok (code, ks) := by
    simpa [compileArgs, Array.foldlM_toList] using hComp
  exact hGo args.toList [] #[] code ks hL pre (by simpa using StrictFlow.nil)

theorem strictFlow_compileDeclarationArgument {raw : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {ctx : Fir.Wasm.Context} {ls : LabelContext}
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    {p : LCNF.Param .impure} {a : LCNF.Arg .impure}
    {code : List Fir.Wasm.Instruction} {k : AbiKind}
    (hComp : compileDeclarationArgument ctx p a = .ok (code, k)) :
    ∀ pre, StrictFlow raw fn ls pre code (pre ++ [abiKind k]) := by
  unfold compileDeclarationArgument at hComp
  obtain ⟨⟨ac, ak⟩, hArg, hNext⟩ := bind_success hComp
  obtain ⟨k?, hK?, hRet⟩ := bind_success hNext
  cases k? with
  | none =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRet
      obtain ⟨rfl, rfl⟩ := hRet
      intro pre
      exact StrictFlow.push_flat rfl
  | some _ =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRet
      obtain ⟨rfl, rfl⟩ := hRet
      exact strictFlow_compileArg hLoc hArg

theorem strictFlow_compileDeclarationArguments {raw : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {ctx : Fir.Wasm.Context} {ls : LabelContext}
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {ks : Array AbiKind}
    {expected : Array AbiKind}
    (hComp : compileDeclarationArguments ctx target args = .ok (code, ks))
    (hExp : checkedDeclarationParameterKinds ctx.program target = .ok expected) :
    ∀ pre, StrictFlow raw fn ls pre code (pre ++ expected.toList.map abiKind) := by
  unfold compileDeclarationArguments at hComp
  by_cases hSz : (args.size != target.params.size) = true
  · simp [hSz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hComp
  · simp only [hSz, Bool.false_eq_true, ↓reduceIte] at hComp
    have hSzEq : args.size = target.params.size := by
      cases hE : (args.size == target.params.size) <;> simp_all
    have hExpL : target.params.toList.mapM (checkedDeclarationParamKind ctx.program target) =
        .ok expected.toList := array_mapM_ok_iff.mp hExp
    have hCompL : (target.params.toList.zip args.toList).foldlM
        (fun (instrs, kinds) pair => do
          let exp ← checkedDeclarationParamKind ctx.program target pair.1
          let (arg, act) ← compileDeclarationArgument ctx pair.1 pair.2
          unless act.leanCompatible exp do
            throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
          return (instrs ++ arg, kinds.push act)) ([], #[]) = .ok (code, ks) := by
      rw [← Array.foldlM_toList, Array.toList_zip] at hComp
      exact hComp
    have hGo : ∀ (ps : List (LCNF.Param .impure)) (as : List (LCNF.Arg .impure))
        (es : List AbiKind) (accC : List Fir.Wasm.Instruction) (accK : Array AbiKind)
        (outC : List Fir.Wasm.Instruction) (outK : Array AbiKind),
        as.length = ps.length →
        ps.mapM (checkedDeclarationParamKind ctx.program target) = .ok es →
        (ps.zip as).foldlM (fun (instrs, kinds) pair => do
          let exp ← checkedDeclarationParamKind ctx.program target pair.1
          let (arg, act) ← compileDeclarationArgument ctx pair.1 pair.2
          unless act.leanCompatible exp do
            throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
          return (instrs ++ arg, kinds.push act)) (accC, accK) = .ok (outC, outK) →
        ∀ pre accE, StrictFlow raw fn ls pre accC (pre ++ accE) →
        StrictFlow raw fn ls pre outC (pre ++ accE ++ es.map abiKind) := by
      intro ps
      induction ps with
      | nil =>
          intro as es accC accK outC outK hLen hM hF pre accE hAcc
          cases as with
          | cons _ _ => simp at hLen
          | nil =>
              simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hM; subst es
              simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at hF
              obtain ⟨rfl, rfl⟩ := hF
              simpa using hAcc
      | cons p prest ih =>
          intro as es accC accK outC outK hLen hM hF pre accE hAcc
          cases as with
          | nil => simp at hLen
          | cons a arest =>
              rw [List.mapM_cons] at hM
              obtain ⟨e, hE, hM1⟩ := bind_success hM
              obtain ⟨es', hEs', hMEq⟩ := bind_success hM1
              simp only [pure, Except.pure, Except.ok.injEq] at hMEq; subst es
              rw [List.zip_cons_cons, List.foldlM_cons] at hF
              obtain ⟨mid, hMid, hF'⟩ := bind_success hF
              obtain ⟨e', hE', hMid1⟩ := bind_success hMid
              have heEq : e' = e := Except.ok.inj (hE'.symm.trans hE); subst e'
              obtain ⟨⟨ac, ak⟩, hArg, hMid2⟩ := bind_success hMid1
              by_cases hLC : ak.leanCompatible e = true
              · simp only [hLC, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hMid2
                subst mid
                have hStep := strictFlow_compileDeclarationArgument (raw := raw) (fn := fn)
                  (ls := ls) hLoc hArg (pre ++ accE)
                rw [leanCompatible_abiKind hLC] at hStep
                have hAcc' : StrictFlow raw fn ls pre (accC ++ ac) (pre ++ (accE ++ [abiKind e])) := by
                  simpa [List.append_assoc] using hAcc.append hStep
                have hDone := ih arest es' (accC ++ ac) (accK.push ak) outC outK
                  (by simpa using hLen) hEs' hF' pre (accE ++ [abiKind e]) hAcc'
                simpa [List.append_assoc] using hDone
              · simp [hLC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hMid2
    intro pre
    have hDone := hGo target.params.toList args.toList expected.toList [] #[] code ks
      (by simpa using hSzEq) hExpL hCompL pre [] (by simpa using StrictFlow.nil)
    simpa using hDone

theorem strictFlow_compilePartialArguments {raw : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {ctx : Fir.Wasm.Context} {ls : LabelContext}
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {ks : Array AbiKind}
    (hComp : compilePartialArguments ctx target args = .ok (code, ks)) :
    ∀ pre, StrictFlow raw fn ls pre code (pre ++ ks.toList.map abiKind) := by
  unfold compilePartialArguments at hComp
  by_cases hGt : args.size > target.params.size
  · simp [hGt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hComp
  · simp only [hGt, ↓reduceIte] at hComp
    obtain ⟨expKs, hExpKs, hFold⟩ := bind_success hComp
    have hFoldL : (((target.params.extract 0 args.size).zip args).zip
        (expKs.extract 0 args.size)).toList.foldlM
        (fun (instrs, kinds) pair => do
          let (arg, k) ← compilePartialArgument ctx pair.1.1 pair.2 pair.1.2
          return (instrs ++ arg, kinds.push k)) ([], #[]) = .ok (code, ks) := by
      rw [← Array.foldlM_toList] at hFold
      exact hFold
    have hGo : ∀ (rows : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
        (accC : List Fir.Wasm.Instruction) (accK : Array AbiKind)
        (outC : List Fir.Wasm.Instruction) (outK : Array AbiKind),
        rows.foldlM (fun (instrs, kinds) pair => do
          let (arg, k) ← compilePartialArgument ctx pair.1.1 pair.2 pair.1.2
          return (instrs ++ arg, kinds.push k)) (accC, accK) = .ok (outC, outK) →
        ∀ pre, StrictFlow raw fn ls pre accC (pre ++ accK.toList.map abiKind) →
        StrictFlow raw fn ls pre outC (pre ++ outK.toList.map abiKind) := by
      intro rows
      induction rows with
      | nil =>
          intro accC accK outC outK hF pre hAcc
          simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hF
          obtain ⟨rfl, rfl⟩ := hF; exact hAcc
      | cons row rest ih =>
          intro accC accK outC outK hF pre hAcc
          rw [List.foldlM_cons] at hF
          obtain ⟨mid, hMid, hF'⟩ := bind_success hF
          obtain ⟨⟨ac, ak⟩, hPA, hMidEq⟩ := bind_success hMid
          simp only [pure, Except.pure, Except.ok.injEq] at hMidEq; subst mid
          unfold compilePartialArgument at hPA
          obtain ⟨⟨ac', ak'⟩, hDA, hPA2⟩ := bind_success hPA
          by_cases hLC : ak'.leanCompatible row.2 = true
          · simp only [hLC, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPA2
            rcases hPA2 with ⟨hAc, hAk⟩
            have hStep := strictFlow_compileDeclarationArgument (raw := raw) (fn := fn)
              (ls := ls) hLoc hDA (pre ++ accK.toList.map abiKind)
            rw [hAc, hAk] at hStep
            exact ih (accC ++ ac) (accK.push ak) outC outK hF' pre
              (by simpa [Array.toList_push, List.map_append, List.append_assoc] using hAcc.append hStep)
          · simp [hLC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPA2
    intro pre
    exact hGo _ [] #[] code ks hFoldL pre (by simpa using StrictFlow.nil)

private theorem closureProjectionKind_abiKind (k : AbiKind) :
    abiKind (closureProjectionKind k) = abiKind k := by
  cases k <;> rfl

private theorem strictFlow_compileFixedClosureFields
    {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {ls : LabelContext}
    {ts : List LabelTarget} {stk? : Option OperandStack} {flow : Flow}
    {closureId : FVarId} {target : LCNF.Decl .impure} {arity fixed : Nat}
    {kinds : Array AbiKind}
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (hClo : ∃ kc, findLocalKind? (fn.params.toList ++ fn.locals.toList) closureId = some kc ∧
      abiKind kc = .i32)
    (hFixed : fixed ≤ kinds.size)
    (hChk : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts }
      stk? (compileFixedClosureFields closureId target arity fixed kinds) = .ok flow) :
    ∀ pre, StrictFlow raw fn ls pre
      (compileFixedClosureFields closureId target arity fixed kinds)
      (pre ++ (kinds.extract 0 fixed).toList.map abiKind) := by
  have hGo : ∀ (n : Nat), n ≤ kinds.size →
      ∀ (stk? : Option OperandStack) (flow : Flow),
      checkInstructions { validationContext raw.checkIndex raw fn with labels := ts }
        stk? ((List.range n).flatMap (compileFixedClosureField closureId target arity fixed kinds)) = .ok flow →
      ∀ pre, StrictFlow raw fn ls pre
        ((List.range n).flatMap (compileFixedClosureField closureId target arity fixed kinds))
        (pre ++ (kinds.extract 0 n).toList.map abiKind) := by
    intro n
    induction n with
    | zero =>
        intro _ _ _ _ pre
        simp only [List.range_zero, List.flatMap_nil, Array.toList_extract,
          List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_zero,
          List.map_nil, List.append_nil]
        exact .nil
    | succ m ih =>
        intro hm stk?' flow' hChk' pre
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hChk' ⊢
        obtain ⟨f1, f2, hC1, hC2⟩ := checkInstructions_append_inv hChk'
        have hPrev := ih (by omega) stk?' f1 hC1 pre
        have hExt : (kinds.extract 0 (m + 1)).toList = (kinds.extract 0 m).toList ++ [kinds[m]] := by
          simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
          rw [List.take_succ_eq_append_getElem (by simpa using hm)]
          simp
        rw [hExt, List.map_append, List.map_singleton, ← List.append_assoc]
        apply hPrev.append
        unfold compileFixedClosureField at hC2 ⊢
        rw [Array.getElem?_eq_getElem hm] at hC2 ⊢
        cases hKm : kinds[m] with
        | erased =>
            exact StrictFlow.push_flat rfl
        | _ =>
            rw [hKm] at hC2
            rw [checkInstructions_cons] at hC2
            obtain ⟨_, _, hC2b⟩ := bind_success hC2
            obtain ⟨_, hC2c, _⟩ := bind_success hC2b
            rw [checkInstructions_cons] at hC2c
            obtain ⟨_, hProjChk, _⟩ := bind_success hC2c
            have hProjSig := checkInstruction_runtime_callSignature? hVal hProjChk
            obtain ⟨kc, hKC, hKCi32⟩ := hClo
            have hGet : StrictFlow raw fn ls (pre ++ (kinds.extract 0 m).toList.map abiKind)
                [.localGet closureId] (pre ++ (kinds.extract 0 m).toList.map abiKind ++ [.i32]) := by
              rw [← hKCi32]; exact StrictFlow.push_flat (by simp [physSig?, hKC])
            refine hGet.append (StrictFlow.singleton_flat (pre := pre ++ (kinds.extract 0 m).toList.map abiKind) ?_)
            simp only [physSig?, hProjSig, Option.map_some, RuntimeOp.signature,
              List.map_cons, List.map_nil, Option.some.injEq, Prod.mk.injEq]
            exact ⟨rfl, by simp [closureProjectionKind_abiKind]⟩
  exact hGo fixed hFixed stk? flow hChk

theorem strictFlow_compileClosureCandidate
    {mod : Spec.Module} {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ctx : Fir.Wasm.Context} {ls : LabelContext} {ts : List LabelTarget}
    {declId closureId : FVarId} {resultKind kDecl : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    (hWF : mod.WF .bits32)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (hProg : ctx.program = mod.program)
    (hDeclLoc : findLocalKind? (fn.params.toList ++ fn.locals.toList) declId = some kDecl)
    (hDeclPhys : abiKind kDecl = abiKind resultKind)
    (hClo : ∃ kc, findLocalKind? (fn.params.toList ++ fn.locals.toList) closureId = some kc ∧
      abiKind kc = .i32)
    (hArgFlow : ∀ (ls : LabelContext) pre,
      StrictFlow raw fn ls pre argumentCode (pre ++ argumentKinds.toList.map abiKind))
    {target : LCNF.Decl .impure}
    (hTMem : target ∈ ctx.program.decls.toList)
    {cand : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction}
    (hAtMem : cand ∈ compileClosureCandidatesForTarget ctx.program declId closureId resultKind
      argumentCode argumentKinds target)
    {s1' s2' : Option OperandStack} {fl1 fl2 : Flow}
    (hC1 : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts }
      s1' cand.1 = .ok fl1)
    (hC2 : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts }
      s2' cand.2 = .ok fl2) :
    StrictFlow raw fn ls [] cand.1 [.i32] ∧
      StrictFlow raw fn (none :: ls) [] cand.2 [] := by
    unfold compileClosureCandidatesForTarget at hAtMem
    cases hPK : declarationParameterKinds? ctx.program target with
    | none => simp [hPK] at hAtMem
    | some paramKinds =>
        simp only [hPK] at hAtMem
        split at hAtMem
        · simp at hAtMem
        · obtain ⟨fixed, _, hAt⟩ := List.mem_filterMap.mp hAtMem
          unfold compileClosureCandidateAt at hAt
          by_cases hBounds : (decide (fixed ≥ paramKinds.size) || decide (fixed + argumentKinds.size > paramKinds.size)) = true
          · simp only [hBounds, ↓reduceIte] at hAt; cases hAt
          · simp only [hBounds, Bool.false_eq_true, ↓reduceIte] at hAt
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hBounds
            have hFlt : fixed < paramKinds.size := by omega
            have hSumLe : fixed + argumentKinds.size ≤ paramKinds.size := by omega
            by_cases hCompatT : kindsLeanCompatible argumentKinds
                (paramKinds.extract fixed (fixed + argumentKinds.size)) = true
            · simp only [hCompatT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAt
              have hArgPhysEq : argumentKinds.toList.map abiKind =
                  (paramKinds.extract fixed (fixed + argumentKinds.size)).toList.map abiKind := by
                simp only [kindsLeanCompatible, Bool.and_eq_true, beq_iff_eq] at hCompatT
                obtain ⟨hLen, hAll⟩ := hCompatT
                apply List.ext_getElem
                · simpa only [List.length_map, Array.length_toList] using hLen
                · intro i hi1 hi2
                  simp only [List.getElem_map, Array.getElem_toList]
                  have hi : i < (argumentKinds.zip (paramKinds.extract fixed (fixed + argumentKinds.size))).size := by
                    simp only [Array.size_zip, List.length_map, Array.length_toList] at hi1 ⊢; omega
                  have hPair := Array.all_eq_true.mp hAll i hi
                  simp only [Array.getElem_zip] at hPair
                  exact leanCompatible_abiKind hPair
              have hMatcherFlow : StrictFlow raw fn ls []
                  [.localGet closureId,
                    .call (.runtime (.closureMatches target.name paramKinds.size fixed))] [.i32] := by
                obtain ⟨kc, hKC, hKCi32⟩ := hClo
                have hMChk : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts }
                    s1' [.localGet closureId,
                      .call (.runtime (.closureMatches target.name paramKinds.size fixed))] = .ok fl1 := by
                  by_cases hUnder : fixed + argumentKinds.size < paramKinds.size
                  · simp only [hUnder, ↓reduceIte] at hAt
                    by_cases hObj : resultKind.isObjectLike = true
                    · simp only [hObj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAt
                      subst cand; exact hC1
                    · simp only [hObj, Bool.not_false, ↓reduceIte] at hAt; cases hAt
                  · simp only [hUnder, ↓reduceIte] at hAt
                    cases hEff : effectiveDeclarationResultKind? target with
                    | none => rw [hEff] at hAt; cases hAt
                    | some tr =>
                        rw [hEff] at hAt
                        simp only [bind, Option.bind] at hAt
                        by_cases hRC : tr.leanCompatible resultKind = true
                        · simp only [hRC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAt
                          subst cand; exact hC1
                        · simp only [hRC, Bool.not_false, ↓reduceIte] at hAt; cases hAt
                rw [checkInstructions_cons] at hMChk
                obtain ⟨_, _, hM2⟩ := bind_success hMChk
                obtain ⟨_, hM3, _⟩ := bind_success hM2
                rw [checkInstructions_cons] at hM3
                obtain ⟨_, hMC, _⟩ := bind_success hM3
                have hMSig := checkInstruction_runtime_callSignature? hVal hMC
                have hGet : StrictFlow raw fn ls [] [.localGet closureId] [.i32] := by
                  rw [← hKCi32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hKC])
                exact hGet.append (StrictFlow.singleton_flat (pre := []) (by
                  simp [physSig?, hMSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]))
              have hArgSub : ∀ pre, StrictFlow raw fn (none :: ls) pre argumentCode
                  (pre ++ argumentKinds.toList.map abiKind) :=
                hArgFlow (none :: ls)
              by_cases hUnder : fixed + argumentKinds.size < paramKinds.size
              · simp only [hUnder, ↓reduceIte] at hAt
                by_cases hObj : resultKind.isObjectLike = true
                · simp only [hObj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAt
                  subst cand
                  refine ⟨hMatcherFlow, ?_⟩
                  obtain ⟨fFlds, fRest1, hCFlds, hCRest1⟩ := checkInstructions_append_inv hC2
                  obtain ⟨fFixed, _, hCFixed, _⟩ := checkInstructions_append_inv hCFlds
                  have hFixedFlow := strictFlow_compileFixedClosureFields (ls := none :: ls)
                    hVal hClo (by omega) hCFixed []
                  have hArgFlow' := hArgSub ((paramKinds.extract 0 fixed).toList.map abiKind)
                  rw [hArgPhysEq] at hArgFlow'
                  have hFieldsFlow : StrictFlow raw fn (none :: ls) []
                      (compileFixedClosureFields closureId target paramKinds.size fixed paramKinds ++ argumentCode)
                      ((paramKinds.extract 0 (fixed + argumentKinds.size)).toList.map abiKind) := by
                    have h := hFixedFlow.append hArgFlow'
                    have hEqList :
                        (paramKinds.extract 0 fixed).toList.map abiKind ++
                          (paramKinds.extract fixed (fixed + argumentKinds.size)).toList.map abiKind =
                        (paramKinds.extract 0 (fixed + argumentKinds.size)).toList.map abiKind := by
                      simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
                        Nat.sub_zero, Nat.add_sub_cancel_left, List.map_take, List.map_drop]
                      rw [← List.take_add]
                    rw [hEqList] at h
                    exact h
                  rw [checkInstructions_cons] at hCRest1
                  obtain ⟨_, hPaChk, _⟩ := bind_success hCRest1
                  have hPaSig := checkInstruction_runtime_callSignature? hVal hPaChk
                  refine hFieldsFlow.append
                    (StrictFlow.flat (pre := []) (outs := [abiKind resultKind]) ?_ ?_)
                  · simp [physSig?, hPaSig, RuntimeOp.signature]
                  · exact StrictFlow.singleton_flat (pre := []) (by
                      simp [physSig?, hDeclLoc, hDeclPhys])
                · simp only [hObj, Bool.not_false, ↓reduceIte] at hAt; cases hAt
              · simp only [hUnder, ↓reduceIte] at hAt
                have hEqArity : fixed + argumentKinds.size = paramKinds.size := by omega
                cases hEff : effectiveDeclarationResultKind? target with
                | none => rw [hEff] at hAt; cases hAt
                | some tr =>
                    rw [hEff] at hAt
                    simp only [bind, Option.bind] at hAt
                    by_cases hRC : tr.leanCompatible resultKind = true
                    · simp only [hRC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAt
                      subst cand
                      refine ⟨hMatcherFlow, ?_⟩
                      obtain ⟨fFlds, _, hCFlds, _⟩ := checkInstructions_append_inv hC2
                      obtain ⟨fFixed, _, hCFixed, _⟩ := checkInstructions_append_inv hCFlds
                      have hFixedFlow := strictFlow_compileFixedClosureFields (ls := none :: ls)
                        hVal hClo (by omega) hCFixed []
                      have hArgFlow' := hArgSub ((paramKinds.extract 0 fixed).toList.map abiKind)
                      rw [hArgPhysEq] at hArgFlow'
                      have hFieldsFlow : StrictFlow raw fn (none :: ls) []
                          (compileFixedClosureFields closureId target paramKinds.size fixed paramKinds ++ argumentCode)
                          (paramKinds.toList.map abiKind) := by
                        have h := hFixedFlow.append hArgFlow'
                        have hEqList :
                            (paramKinds.extract 0 fixed).toList.map abiKind ++
                              (paramKinds.extract fixed (fixed + argumentKinds.size)).toList.map abiKind =
                            paramKinds.toList.map abiKind := by
                          simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
                            Nat.sub_zero, Nat.add_sub_cancel_left, List.map_take, List.map_drop]
                          rw [← List.take_add, hEqArity]
                          exact List.take_of_length_le (by simp)
                        rw [hEqList] at h
                        exact h
                      -- Match raw.callSignature? (.declaration target.name)
                      have hTMemMod : target ∈ mod.program.decls := by
                        rw [hProg] at hTMem; exact Array.mem_toList_iff.mp hTMem
                      obtain ⟨pk', sig, hPK', hCS, hSigP, hSigR, _⟩ :=
                        lower_decl_callSignature? hWF hLower hVal hTMemMod
                      have hPKeq : paramKinds = pk' := by
                        rw [hProg] at hPK
                        have hEq : ∀ (ps : List (LCNF.Param .impure)) (ks1 ks2 : List AbiKind),
                            ps.mapM (declarationParamKind? mod.program target) = some ks1 →
                            ps.mapM (checkedDeclarationParamKind mod.program target) = .ok ks2 →
                            ks1 = ks2 := by
                          intro ps
                          induction ps with
                          | nil =>
                              intro ks1 ks2 h1 h2
                              simp only [List.mapM_nil, pure, Option.some.injEq] at h1
                              simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h2
                              rw [← h1, ← h2]
                          | cons p rest ih =>
                              intro ks1 ks2 h1 h2
                              rw [List.mapM_cons] at h1 h2
                              cases hA : declarationParamKind? mod.program target p with
                              | none => simp [hA, bind, Option.bind] at h1
                              | some k1 =>
                                  rw [hA] at h1; simp only [bind, Option.bind] at h1
                                  cases hR1 : rest.mapM (declarationParamKind? mod.program target) with
                                  | none => simp [hR1] at h1
                                  | some r1 =>
                                      rw [hR1] at h1; simp only [pure, Option.some.injEq] at h1
                                      obtain ⟨k2, hK2, h2a⟩ := bind_success h2
                                      obtain ⟨r2, hR2, h2b⟩ := bind_success h2a
                                      simp only [pure, Except.pure, Except.ok.injEq] at h2b
                                      have hk12 : k1 = k2 := by
                                        unfold declarationParamKind? at hA
                                        unfold checkedDeclarationParamKind checkedAbiKind? at hK2
                                        cases hAbi : Fir.Wasm.abiKind? p.type with
                                        | error _ => simp [hAbi] at hA
                                        | ok opt =>
                                            rw [hAbi] at hA hK2
                                            cases opt with
                                            | none =>
                                                simp only [Option.some.injEq] at hA
                                                simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hK2
                                                exact hA.symm.trans hK2
                                            | some k0 =>
                                                simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hK2
                                                cases hEr : erasedOnlyParameter mod.program target p with
                                                | false =>
                                                    simp only [hEr, Bool.false_eq_true, ↓reduceIte,
                                                      Option.some.injEq] at hA hK2
                                                    exact hA.symm.trans hK2
                                                | true =>
                                                    simp only [hEr, ↓reduceIte, Option.some.injEq] at hA hK2
                                                    exact hA.symm.trans hK2
                                      rw [← h1, ← h2b, hk12, ih r1 r2 hR1 hR2]
                        have h1L : target.params.toList.mapM (declarationParamKind? mod.program target) =
                            some paramKinds.toList := array_mapM_some_iff.mp hPK
                        have h2L : target.params.toList.mapM (checkedDeclarationParamKind mod.program target) =
                            .ok pk'.toList := array_mapM_ok_iff.mp hPK'
                        exact Array.ext' (hEq _ _ _ h1L h2L)
                      have hSigRes := hSigR tr hEff
                      refine hFieldsFlow.append
                        (StrictFlow.flat (pre := [])
                          (outs := [abiKind resultKind]) ?_ ?_)
                      · simp [physSig?, hCS, hSigP, hSigRes, hPKeq, leanCompatible_abiKind hRC]
                      · exact StrictFlow.singleton_flat (pre := []) (by
                          simp [physSig?, hDeclLoc, hDeclPhys])
                    · have hRCFalse := Bool.eq_false_of_not_eq_true hRC
                      simp only [hRCFalse, Bool.not_false, ↓reduceIte] at hAt
                      cases hAt
            · have hCompatF := Bool.eq_false_of_not_eq_true hCompatT
              simp only [hCompatF, Bool.not_false, ↓reduceIte] at hAt
              cases hAt

theorem strictFlow_compileClosureDispatch
    {mod : Spec.Module} {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ctx : Fir.Wasm.Context} {ls : LabelContext}
    {ts : List LabelTarget} {stk? : Option OperandStack} {flow : Flow}
    {declId closureId : FVarId} {resultKind kDecl : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    (hWF : mod.WF .bits32)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (hProg : ctx.program = mod.program)
    (_hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    (hNoCands : ctx.closureCandidates? = none)
    (hDeclLoc : findLocalKind? (fn.params.toList ++ fn.locals.toList) declId = some kDecl)
    (hDeclPhys : abiKind kDecl = abiKind resultKind)
    (hClo : ∃ kc, findLocalKind? (fn.params.toList ++ fn.locals.toList) closureId = some kc ∧
      abiKind kc = .i32)
    (hArgFlow : ∀ (ls' : LabelContext) pre,
      StrictFlow raw fn ls' pre argumentCode (pre ++ argumentKinds.toList.map abiKind))
    (hChk : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts }
      stk? (compileClosureDispatch ctx declId closureId resultKind argumentCode argumentKinds) = .ok flow)
    (hApps : ApplyRows mod.program raw
      (compileClosureDispatch ctx declId closureId resultKind argumentCode argumentKinds))
    (hFallbackArgs : ∀ (ls' : LabelContext) pre,
      StrictFlow raw fn ls' pre
        ((argumentCode.zip argumentKinds.toList).map fun (i, k) =>
          if k == .erased then .i32Const .tobject 0 else i)
        (pre ++ argumentKinds.toList.map abiKind)) :
    StrictFlow raw fn ls []
      (compileClosureDispatch ctx declId closureId resultKind argumentCode argumentKinds)
      [abiKind resultKind] := by
  unfold compileClosureDispatch at hApps hChk ⊢
  have fallback := hApps.left.final
  have hFallbackFlow : ∀ (ls' : LabelContext),
      StrictFlow raw fn ls' []
        (compileClosureFallback ctx declId closureId resultKind argumentCode argumentKinds) [] := by
    intro ls'
    unfold compileClosureFallback at fallback ⊢
    split at fallback <;> rename_i hNeed
    · simp only [hNeed, ↓reduceIte]
      simp only [needsApply, Bool.and_eq_true] at hNeed
      have pos : 0 < argumentKinds.size := by
        have ne := hNeed.1.1.1.1
        simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using ne
      have kinds := Array.all_eq_true_iff_forall_mem.mp hNeed.1.1.1.2
      have result : abiKind kDecl = .i32 := by
        rw [hDeclPhys]
        have obj := hNeed.1.1.2
        cases resultKind <;> first | rfl | contradiction
      have types : argumentKinds.toList.map abiKind =
          List.replicate argumentKinds.size Wasm.ValueType.i32 := by
        rw [← Array.length_toList (xs := argumentKinds)]
        apply List.ext_getElem
        · simp
        · intro i h₁ h₂
          rw [List.getElem_map, List.getElem_replicate]
          have obj := kinds _ (Array.mem_toList_iff.mp
            (List.getElem_mem (l := argumentKinds.toList) (n := i) (by simpa using h₁)))
          have hi : i < argumentKinds.toList.length := by simpa using h₁
          generalize argumentKinds.toList[i] = k at obj ⊢
          cases k <;> first | rfl | contradiction
      have target := fallback _ pos (by
        rw [declarationCallsCode_append]
        exact List.mem_append_right _ (by
          simp [Fir.Wasm.Instruction.declarationCallsCode, Fir.Wasm.Instruction.declarationCalls]))
      obtain ⟨kc, loc, phys⟩ := hClo
      have get : StrictFlow raw fn ls' [] [.localGet closureId] [.i32] :=
        StrictFlow.push_flat (pre := []) (by simp [physSig?, loc, phys])
      have args := hFallbackArgs ls' [.i32]
      rw [types] at args
      refine (get.append args).append ?_
      rw [show [Wasm.ValueType.i32] ++ List.replicate argumentKinds.size .i32 =
        List.replicate (argumentKinds.size + 1) .i32 from List.replicate_succ.symm]
      refine .flat (pre := []) (apply_call_phys hLower hVal target) ?_
      exact StrictFlow.singleton_flat (pre := []) (ins := [.i32]) (outs := [])
        (by simp [physSig?, hDeclLoc, result])
    · simp only [hNeed]
      exact .unreachable .nil
  simp only [Fir.Wasm.Context.closureTargets, hNoCands] at hChk ⊢
  obtain ⟨fChain, _, hChkChain, _⟩ := checkInstructions_append_inv hChk
  have hCandOk : ∀ cand ∈ (ctx.program.decls.toList.flatMap fun target =>
      compileClosureCandidatesForTarget ctx.program declId closureId resultKind
        argumentCode argumentKinds target),
      ∀ (ls' : LabelContext) (ts' : List LabelTarget) (s1' s2' : Option OperandStack) (fl1 fl2 : Flow),
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s1' cand.1 = .ok fl1 →
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s2' cand.2 = .ok fl2 →
        StrictFlow raw fn ls' [] cand.1 [.i32] ∧ StrictFlow raw fn (none :: ls') [] cand.2 [] := by
    intro cand hCandMem ls' ts' s1' s2' fl1 fl2 hC1 hC2
    obtain ⟨target, hTMem, hAtMem⟩ := List.mem_flatMap.mp hCandMem
    exact strictFlow_compileClosureCandidate hWF hLower hVal hProg hDeclLoc hDeclPhys hClo
      hArgFlow hTMem hAtMem hC1 hC2

  have hChFlow := strictFlow_compileClosureCandidateChainFrom (ls := ls) hFallbackFlow hCandOk hChkChain
  exact hChFlow.append (StrictFlow.push_flat (pre := []) (by simp [physSig?, hDeclLoc, hDeclPhys]))

end FirTalos.HostedValidate
