module

public import Fir.LeanIR.CoreBodies
public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedValidate.Arguments
import all Fir.Wasm.Emit.TailCall
import all FirTalos.HostedEntry

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open Fir.Wasm.Emit.TailCall (zeroValue)
open Fir.Wasm.Emit.TailCall (AssignmentFlow AssignmentFlow.fallthrough
  AssignmentFlow.needsInitialization parameterAssignments localInitializations
  localsNeedingInitialization analyzeInstructions analyzeInstruction)
open Fir.Wasm.Emit.TailCall (sameFVar)
open Fir.Wasm.Emit.TailCall (freshLoopLabel rewriteInstructions rewriteInstruction
  containsDirectSelfTailCall functionBodyFallsThrough)
open Fir.Wasm.Emit.TailCall (restartInstructions)

private theorem compileJump_code_shape {ctx : Fir.Wasm.Context} {j : FVarId}
    {args : Array Spec.Arg} {code : List Fir.Wasm.Instruction}
    (hJmp : compileJump ctx j args = .ok code) :
    ∃ (decl : LCNF.FunDecl .impure) (argCode : List Fir.Wasm.Instruction),
      code = argCode ++
        ((decl.params.toList.map fun p => Fir.Wasm.Instruction.localSet p.fvarId).reverse ++
          [.br j]) := by
  unfold compileJump at hJmp
  cases hFind : findJoinPoint? ctx.joins j with
  | none => rw [hFind] at hJmp; simp [throw, throwThe, MonadExceptOf.throw] at hJmp
  | some decl =>
      rw [hFind] at hJmp
      dsimp only at hJmp
      by_cases hEqSz : args.size = decl.params.size
      · simp only [bne_iff_ne, ne_eq, hEqSz, not_true_eq_false, ↓reduceIte] at hJmp
        obtain ⟨argCode, _, hEq⟩ := bind_success hJmp
        simp only [pure, Except.pure, Except.ok.injEq] at hEq
        refine ⟨decl, argCode, ?_⟩
        simpa [List.map_reverse] using hEq.symm
      · simp only [bne_iff_ne, ne_eq, hEqSz, not_false_eq_true, ↓reduceIte] at hJmp
        simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hJmp

private theorem analyzeInstructions_append_none {ln : Std.HashSet Name}
    {p q : List Fir.Wasm.Instruction}
    (hq : ∀ a n, AssignmentFlow.fallthrough (analyzeInstructions ln a n q) = none) :
    ∀ a n, AssignmentFlow.fallthrough (analyzeInstructions ln a n (p ++ q)) = none := by
  induction p with
  | nil => exact hq
  | cons inst rest ih =>
      intro a n
      rw [List.cons_append, analyzeInstructions]
      cases hF : AssignmentFlow.fallthrough (analyzeInstruction ln a n inst) with
      | none => simp [hF]
      | some a' =>
          simp only [hF]
          exact ih a' (AssignmentFlow.needsInitialization (analyzeInstruction ln a n inst))

private theorem analyzeInstructions_fallthrough_none_of_compileCode
    {ctx : Fir.Wasm.Context} (c : Spec.Code) :
    ∀ {code : List Fir.Wasm.Instruction},
      compileCode ctx c = .ok code →
      ∀ ln a n, AssignmentFlow.fallthrough (analyzeInstructions ln a n code) = none := by
  intro code hComp ln a n
  cases c with
  | «fun» _ _ imp => nomatch imp
  | unreach t =>
      rw [compileCode_unreach_inv hComp]
      simp [analyzeInstructions, analyzeInstruction]
  | «return» x =>
      obtain ⟨_, _, rfl⟩ := compileCode_return_inv hComp
      exact analyzeInstructions_append_none (p := [.localGet x]) (q := [.ret])
        (fun _ _ => by simp [analyzeInstructions, analyzeInstruction]) a n
  | jmp j args =>
      obtain ⟨jd, argC, rfl⟩ := compileJump_code_shape (HostedSteps.compileCode_jmp_inv_gen hComp)
      apply analyzeInstructions_append_none (p := argC)
      apply analyzeInstructions_append_none (q := [.br j])
      intro _ _
      simp [analyzeInstructions, analyzeInstruction]
  | «let» ld cont =>
      obtain ⟨vc, rc, _, hRC, rfl⟩ := Fir.Wasm.compileCode_let_inv hComp
      exact analyzeInstructions_append_none
        (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | jp jd cont =>
      obtain ⟨_, bc, _, hBC, rfl⟩ := HostedSteps.compileCode_jp_inv_gen hComp
      exact analyzeInstructions_append_none
        (analyzeInstructions_fallthrough_none_of_compileCode jd.value hBC ln) a n
  | oset _ _ _ cont =>
      obtain ⟨_, _, _, rc, _, _, hRC, rfl⟩ := compileCode_oset_inv' hComp
      exact analyzeInstructions_append_none
        (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | uset _ _ _ cont =>
      obtain ⟨_, _, rc, _, _, hRC, rfl⟩ := compileCode_uset_inv' hComp
      exact analyzeInstructions_append_none
        (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | sset _ _ _ _ _ cont =>
      obtain ⟨_, _, rc, _, _, hRC, rfl⟩ := compileCode_sset_inv' hComp
      exact analyzeInstructions_append_none
        (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | setTag _ _ cont =>
      obtain ⟨_, rc, _, hRC, rfl⟩ := compileCode_setTag_inv' hComp
      exact analyzeInstructions_append_none
        (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | del _ cont =>
      obtain ⟨_, rc, _, hRC, rfl⟩ := compileCode_del_inv' hComp
      exact analyzeInstructions_append_none
        (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | inc _ _ _ _ cont =>
      rcases compileCode_inc_inv' hComp with ⟨_, hRC⟩ | ⟨_, _, rc, _, hRC, rfl⟩
      · exact analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln a n
      · exact analyzeInstructions_append_none
          (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | dec _ _ _ _ _ cont =>
      rcases compileCode_dec_inv' hComp with ⟨_, hRC⟩ | ⟨_, _, rc, _, hRC, rfl⟩
      · exact analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln a n
      · exact analyzeInstructions_append_none
          (analyzeInstructions_fallthrough_none_of_compileCode cont hRC ln) a n
  | cases cs =>
      obtain ⟨fb, hFB, hCh⟩ := compileCode_cases_inv' hComp
      have hFBNone : ∀ a' n', AssignmentFlow.fallthrough (analyzeInstructions ln a' n' fb) = none := by
        rcases compileCaseFallback_of_core hFB with rfl | ⟨dc, hMem, hDC⟩
        · intro a' n'; simp [analyzeInstructions, analyzeInstruction]
        · have hLt : sizeOf dc < sizeOf (LCNF.Code.cases cs) := by
            have h1 := List.sizeOf_lt_of_mem hMem
            have h2 : sizeOf cs.alts.toList < sizeOf (LCNF.Code.cases cs) := by
              rcases cs with ⟨_, _, _, ⟨as⟩⟩; simp [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega
            simp only [LCNF.Alt.default.sizeOf_spec] at h1; omega
          exact analyzeInstructions_fallthrough_none_of_compileCode dc hDC ln
      have hChainNone : ∀ (alts : List (LCNF.Alt .impure)) (chCode : List Fir.Wasm.Instruction),
          (∀ alt ∈ alts, alt ∈ cs.alts.toList) →
          compileCaseChainWithM (compileCodeCore ctx)
            (caseDiscriminatorMode ctx cs.discr) cs.discr alts fb = some (.ok chCode) →
          ∀ a' n', AssignmentFlow.fallthrough (analyzeInstructions ln a' n' chCode) = none := by
        intro alts
        induction alts with
        | nil =>
            intro chCode _ hC a' n'
            rw [compileCaseChainWithM.eq_def] at hC
            have hEq : fb = chCode := Except.ok.inj (Option.some.inj hC)
            subst chCode; exact hFBNone a' n'
        | cons alt rest ih =>
            intro chCode hSub hC a' n'
            rw [compileCaseChainWithM.eq_def] at hC
            cases alt with
            | alt _ _ _ imp => nomatch imp
            | default _ =>
                exact ih chCode (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hC a' n'
            | ctorAlt info body =>
                dsimp only at hC
                by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx cs.discr) info = true
                · simp only [hFit, ↓reduceIte] at hC
                  cases hT : compileCodeCore ctx body with
                  | none => simp [hT, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hC
                  | some rT =>
                      cases rT with
                      | error _ => simp [hT, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hC; cases hC
                      | ok thnC =>
                          cases hE : compileCaseChainWithM (compileCodeCore ctx)
                              (caseDiscriminatorMode ctx cs.discr) cs.discr rest fb with
                          | none => simp [hT, hE, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hC
                          | some rE =>
                              cases rE with
                              | error _ => simp [hT, hE, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hC; cases hC
                              | ok elsC =>
                                  simp only [hT, hE, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                                    pure, ExceptT.pure] at hC
                                  have hEq := Except.ok.inj (Option.some.inj hC)
                                  subst chCode
                                  have hLt : sizeOf body < sizeOf (LCNF.Code.cases cs) := by
                                    have h1 := List.sizeOf_lt_of_mem (hSub _ (List.mem_cons_self ..))
                                    have h2 : sizeOf cs.alts.toList < sizeOf (LCNF.Code.cases cs) := by
                                      rcases cs with ⟨_, _, _, ⟨as⟩⟩; simp [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega
                                    simp only [LCNF.Alt.ctorAlt.sizeOf_spec] at h1; omega
                                  have hThnNone := analyzeInstructions_fallthrough_none_of_compileCode body
                                    (finishCompileResult_eq_ok_iff.mpr hT) ln
                                  have hElsNone := ih elsC (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hE
                                  rw [← List.singleton_append, ← List.append_assoc]
                                  apply analyzeInstructions_append_none
                                  intro a1 n1
                                  simp only [analyzeInstructions, analyzeInstruction, hThnNone, hElsNone]
                · simp [hFit, throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hC
                  cases hC
      exact hChainNone cs.alts.toList code (fun _ h => h) hCh a n
termination_by sizeOf c
decreasing_by
  all_goals subst c
  all_goals first | assumption | (simp; done) | (cases jd; simp [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega)

theorem functionBodyFallsThrough_false_of_lower {prog : ImpureProgram}
    {raw : Fir.Wasm.Module} (hLower : Fir.Wasm.lower prog = .ok raw) :
    ∀ fn ∈ raw.functions.toList, functionBodyFallsThrough fn = false := by
  intro fn hFnMem
  rcases Coverage.lower_success_function_source hLower (Array.mem_toList_iff.mp hFnMem) with
    ⟨d, _, hLowerD⟩ | ⟨n, rfl, _⟩
  case inr =>
    -- Every generated dispatch chain ends with a return.
    simp only [functionBodyFallsThrough, applyFunction]
    rw [analyzeInstructions_append_none (q := [.localGet applyResultId, .ret])
      (analyzeInstructions_append_none (p := [.localGet applyResultId]) (q := [.ret])
      (fun _ _ => by simp [analyzeInstructions, analyzeInstruction]))]
    rfl
  cases hValD : d.value with
  | extern _ =>
      unfold lowerDeclWithClosureCandidates at hLowerD
      rw [hValD] at hLowerD; cases hLowerD
  | code body =>
      obtain ⟨_, _, _, fnBody, _, _, _, _, hCompBody, _, _, _, _, _, hFnBody⟩ :=
        Fir.Compiler.Coverage.lowerDecl_code_success_fields hValD hLowerD
      simp only [functionBodyFallsThrough, hFnBody, analyzeInstructions_fallthrough_none_of_compileCode body hCompBody]
      rfl

end FirTalos.HostedValidate
