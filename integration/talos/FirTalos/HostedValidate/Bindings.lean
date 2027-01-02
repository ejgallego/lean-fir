module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedValidate.StackLaws
public import FirTalos.HostedValidate.Arguments
import all FirTalos.HostedEntry
import all FirTalos.HostedValidate.Stack
import all FirTalos.HostedValidate.StackLaws

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open Fir.Wasm.Emit.CachedExport (routeOne)
open private StrictFlow.push_flat from FirTalos.HostedValidate.Stack
open private checkedJoinParamKind_phys letValueKind_phys checkInstruction_runtime_callSignature?
  lower_decl_callSignature? effectiveDeclarationResultKind?_of_nonvoid
  checkInstruction_global_kind leanCompatible_abiKind impureType_beq_eq fits_physOfImpure
  isObjectLike_physOfImpure mayHeap_physOfImpure checkedAbiKind_phys
  effectiveDeclarationResultKind?_phys checkInstructions_append_inv array_mapM_ok_iff
  from FirTalos.HostedValidate.StackLaws
open FirTalos.HostedValidate (physOfImpure)

/-- A fallback passes the word zero for erased arguments. Each emitted
argument still pushes one physical lane, including erased local reads. -/
private theorem strictFlow_fallbackArgs {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ctx : Fir.Wasm.Context} {ls : LabelContext}
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    {args : Array (LCNF.Arg .impure)} {code : List Fir.Wasm.Instruction} {ks : Array AbiKind}
    (hComp : compileArgs ctx args = .ok (code, ks)) (pre : List Wasm.ValueType) :
    StrictFlow raw fn ls pre ((code.zip ks.toList).map (fun (i,k) =>
      if k == .erased then .i32Const .tobject 0 else i)) (pre ++ ks.toList.map abiKind) := by
  let emit := fun (p : Fir.Wasm.Instruction × AbiKind) =>
    if p.2 == .erased then Fir.Wasm.Instruction.i32Const .tobject 0 else p.1
  have single {a : LCNF.Arg .impure} {ins : List Fir.Wasm.Instruction} {k : AbiKind}
      (one : compileArg ctx a = .ok (ins, k)) :
      ∃ i, ins = [i] ∧ physSig? raw fn (emit (i,k)) = some ([], [abiKind k]) := by
    cases a with
    | type _ imp => nomatch imp
    | erased => cases one; exact ⟨_, rfl, rfl⟩
    | fvar x =>
      simp only [compileArg] at one
      cases loc : findLocalKind? ctx.localKinds x with
      | none => simp [loc] at one
      | some kind =>
        rw [loc] at one
        cases one
        rw [hLoc] at loc
        refine ⟨_, rfl, ?_⟩
        by_cases e : k = .erased
        · subst k; rfl
        · simp [emit, e, physSig?, loc]
  have go : ∀ (xs : List (LCNF.Arg .impure)) (acc : List Fir.Wasm.Instruction) (kinds : Array AbiKind),
      acc.length = kinds.toList.length →
      StrictFlow raw fn ls pre ((acc.zip kinds.toList).map emit) (pre ++ kinds.toList.map abiKind) →
      xs.foldlM (fun (is, ts) arg => do
        let (a,k) ← compileArg ctx arg
        return (is ++ a, ts.push k)) (acc, kinds) = .ok (code, ks) →
      StrictFlow raw fn ls pre ((code.zip ks.toList).map emit) (pre ++ ks.toList.map abiKind) := by
    intro xs
    induction xs with
    | nil =>
      intro acc kinds _ prior done
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      exact prior
    | cons x xs ih =>
      intro acc kinds len prior step
      rw [List.foldlM_cons] at step
      obtain ⟨mid, first, rest⟩ := bind_success step
      obtain ⟨⟨ins, k⟩, h, eq⟩ := bind_success first
      simp only [pure, Except.pure, Except.ok.injEq] at eq
      subst mid
      obtain ⟨i, rfl, sig⟩ := single h
      apply ih _ _ _ _ rest
      · simp [← len, show acc.length = kinds.size by simpa using len]
      · rw [Array.toList_push, List.zip_append len, List.map_append, List.map_append,
          ← List.append_assoc]
        exact prior.append (StrictFlow.push_flat sig)
  unfold compileArgs at hComp
  rw [← Array.foldlM_toList] at hComp
  exact go args.toList [] #[] rfl (by simpa using StrictFlow.nil) hComp

theorem strictFlow_compileLetValue
    {mod : Spec.Module} {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ctx : Fir.Wasm.Context} {g : Spec.Check.Context} {ls : LabelContext}
    {ts : List LabelTarget} {stk? : Option OperandStack} {flow : Flow}
    {ld : LCNF.LetDecl .impure} {t : Fir.LeanIR.ImpureType} {kDecl : AbiKind}
    {valCode : List Fir.Wasm.Instruction}
    (hWF : mod.WF .bits32)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (hProg : ctx.program = mod.program)
    (hGProg : g.program = mod.program)
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    (hNoCands : ctx.closureCandidates? = none)
    (hVars : ∀ x tx, g.vars.lookup x = some tx →
      ∃ kx, findLocalKind? ctx.localKinds x = some kx ∧ abiKind kx = physOfImpure tx)
    (hTy : ImpureType.ofExpr? ld.type = some t)
    (hLD : Spec.Check.letDecl g t ld.value = .ok ())
    (hDeclLoc : findLocalKind? ctx.localKinds ld.fvarId = some kDecl)
    (hDeclPhys : abiKind kDecl = physOfImpure t)
    (hComp : compileLetValue ctx ld = .ok valCode)
    (hChk : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts }
      stk? valCode = .ok flow)
    (hApps : ApplyRows mod.program raw valCode) :
    StrictFlow raw fn ls [] valCode [abiKind kDecl] := by
  unfold compileLetValue at hComp
  obtain ⟨rk, hRK, hBody⟩ := bind_success hComp
  have hRKPhys : abiKind rk = abiKind kDecl := by
    rw [hDeclPhys]; exact letValueKind_phys hTy hRK hLD
  cases hV : ld.value with
  | proj _ _ _ imp => nomatch imp
  | const _ _ _ imp => nomatch imp
  | reset _ _ =>
      rw [hV] at hLD
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      simp [throw, throwThe, MonadExceptOf.throw] at hLD
  | reuse _ _ _ _ =>
      rw [hV] at hLD
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      simp [throw, throwThe, MonadExceptOf.throw] at hLD
  | erased =>
      rw [hV] at hBody
      simp only [pure, Except.pure, Except.ok.injEq] at hBody; subst valCode
      have hRKEq : rk = .erased := by
        unfold letValueKind at hRK; rw [hV] at hRK; exact (Except.ok.inj hRK).symm
      rw [← hRKPhys, hRKEq]
      exact StrictFlow.push_flat (pre := []) rfl
  | lit l =>
      rw [hV] at hBody
      by_cases hAcc : rk.acceptsLiteral l = true
      · simp only [hAcc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hBody
        subst valCode
        cases l with
        | uint8 _ =>
            have hK : rk = .uint8 := beq_iff_eq.mp (by simpa [AbiKind.acceptsLiteral, literalKind] using hAcc)
            rw [← hRKPhys, hK]
            exact StrictFlow.push_flat (pre := []) rfl
        | uint16 _ =>
            have hK : rk = .uint16 := beq_iff_eq.mp (by simpa [AbiKind.acceptsLiteral, literalKind] using hAcc)
            rw [← hRKPhys, hK]
            exact StrictFlow.push_flat (pre := []) rfl
        | uint32 _ =>
            have hK : rk = .uint32 := beq_iff_eq.mp (by simpa [AbiKind.acceptsLiteral, literalKind] using hAcc)
            rw [← hRKPhys, hK]
            exact StrictFlow.push_flat (pre := []) rfl
        | uint64 _ =>
            have hK : rk = .uint64 := beq_iff_eq.mp (by simpa [AbiKind.acceptsLiteral, literalKind] using hAcc)
            rw [← hRKPhys, hK]
            exact StrictFlow.push_flat (pre := []) rfl
        | usize _ =>
            have hK : rk = .usize := beq_iff_eq.mp (by simpa [AbiKind.acceptsLiteral, literalKind] using hAcc)
            rw [← hRKPhys, hK]
            exact StrictFlow.push_flat (pre := []) rfl
        | nat n =>
            simp only [compileLiteral] at hChk ⊢
            rw [checkInstructions_cons] at hChk
            obtain ⟨_, hC, _⟩ := bind_success hChk
            have hSig := checkInstruction_runtime_callSignature? hVal hC
            rw [← hRKPhys]
            exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hSig, RuntimeOp.signature])
        | str s =>
            simp only [compileLiteral] at hChk ⊢
            rw [checkInstructions_cons] at hChk
            obtain ⟨_, hC, _⟩ := bind_success hChk
            have hSig := checkInstruction_runtime_callSignature? hVal hC
            rw [← hRKPhys]
            exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hSig, RuntimeOp.signature])
      · simp [hAcc, throw, throwThe, MonadExceptOf.throw] at hBody
  | fvar fvarId args =>
      rw [hV] at hBody hLD
      obtain ⟨⟨fi, fk⟩, hGL, hBody1⟩ := bind_success hBody
      obtain ⟨⟨argCode, argKinds⟩, hArgs, hBody2⟩ := bind_success hBody1
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      dsimp only at hLD
      obtain ⟨_, hCond, hLD1⟩ := bind_success hLD
      have hNE : args.isEmpty = false := by
        simp only [Spec.Check.requireThat] at hCond
        split at hCond
        · next hC =>
            have h1 := (Bool.and_eq_true _ _ |>.mp hC).1
            cases hE : args.isEmpty <;> simp_all
        · cases hCond
      obtain ⟨_, hHeap, _⟩ := bind_success hLD1
      have hClo : ∃ kc, findLocalKind? (fn.params.toList ++ fn.locals.toList) fvarId = some kc ∧
          abiKind kc = .i32 := by
        simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
        cases hL : g.vars.lookup fvarId with
        | none => simp [hL, bind, Except.bind] at hHeap
        | some tx =>
            simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
            split at hHeap
            · next hMH =>
                obtain ⟨kc, hKC, hKPhys⟩ := hVars fvarId tx hL
                exact ⟨kc, hLoc ▸ hKC, hKPhys.trans (mayHeap_physOfImpure hMH)⟩
            · cases hHeap
      simp only [hNE, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hBody2
      subst valCode
      rw [← hRKPhys]
      exact strictFlow_compileClosureDispatch hWF hLower hVal hProg hLoc hNoCands
        (hLoc ▸ hDeclLoc) hRKPhys.symm hClo
        (fun ls' => strictFlow_compileArgs hLoc hArgs) hChk hApps
        (fun ls' => strictFlow_fallbackArgs hLoc hArgs)
  | ctor info args =>
      rw [hV] at hBody
      by_cases hFits : constructorTagFitsI32 info = true
      · simp only [hFits, ↓reduceIte] at hBody
        obtain ⟨⟨argCode, argKinds⟩, hArgs, hBody1⟩ := bind_success hBody
        simp only [pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
        obtain ⟨_, fC, _, hChkC⟩ := checkInstructions_append_inv hChk
        rw [checkInstructions_cons] at hChkC
        obtain ⟨_, hCallChk, _⟩ := bind_success hChkC
        have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
        have hArgFlow := strictFlow_compileArgs (raw := raw) (fn := fn) (ls := ls) hLoc hArgs []
        rw [← hRKPhys]
        exact hArgFlow.append (StrictFlow.singleton_flat (pre := []) (by
          simp [physSig?, hSig, RuntimeOp.signature]))
      · simp [hFits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hBody
  | oproj index x =>
      rw [hV] at hBody hLD
      obtain ⟨⟨objI, objK⟩, hGL, hBody1⟩ := bind_success hBody
      simp only [pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
      unfold getLocal at hGL
      cases hFX : findLocalKind? ctx.localKinds x with
      | none => simp [hFX] at hGL
      | some kx =>
          simp only [hFX, Except.ok.injEq, Prod.mk.injEq] at hGL
          obtain ⟨rfl, rfl⟩ := hGL
          unfold Spec.Check.letDecl at hLD
          replace hLD := Spec.Check.after_require hLD
          dsimp only at hLD
          obtain ⟨_, hHeap, _⟩ := bind_success hLD
          have hKx32 : abiKind kx = .i32 := by
            simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
            cases hL : g.vars.lookup x with
            | none => simp [hL, bind, Except.bind] at hHeap
            | some tx =>
                simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
                split at hHeap
                · next hMH =>
                    obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                    have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                    exact hKPhys.trans (mayHeap_physOfImpure hMH)
                · cases hHeap
          rw [checkInstructions_cons] at hChk
          obtain ⟨_, _, hChk1⟩ := bind_success hChk
          obtain ⟨_, hChk2, _⟩ := bind_success hChk1
          rw [checkInstructions_cons] at hChk2
          obtain ⟨_, hCallChk, _⟩ := bind_success hChk2
          have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
          rw [← hRKPhys]
          have hGet : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
            rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
          exact hGet.append (StrictFlow.singleton_flat (pre := []) (by
            simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]))
  | uproj index x =>
      rw [hV] at hBody hLD
      obtain ⟨⟨objI, objK⟩, hGL, hBody1⟩ := bind_success hBody
      by_cases hU : (rk == .usize) = true
      · simp only [hU, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
        have hRKEq : rk = .usize := beq_iff_eq.mp hU
        unfold getLocal at hGL
        cases hFX : findLocalKind? ctx.localKinds x with
        | none => simp [hFX] at hGL
        | some kx =>
            simp only [hFX, Except.ok.injEq, Prod.mk.injEq] at hGL
            obtain ⟨rfl, rfl⟩ := hGL
            unfold Spec.Check.letDecl at hLD
            replace hLD := Spec.Check.after_require hLD
            dsimp only at hLD
            obtain ⟨_, hHeap, _⟩ := bind_success hLD
            have hKx32 : abiKind kx = .i32 := by
              simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
              cases hL : g.vars.lookup x with
              | none => simp [hL, bind, Except.bind] at hHeap
              | some tx =>
                  simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
                  split at hHeap
                  · next hMH =>
                      obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                      have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                      exact hKPhys.trans (mayHeap_physOfImpure hMH)
                  · cases hHeap
            rw [checkInstructions_cons] at hChk
            obtain ⟨_, _, hChk1⟩ := bind_success hChk
            obtain ⟨_, hChk2, _⟩ := bind_success hChk1
            rw [checkInstructions_cons] at hChk2
            obtain ⟨_, hCallChk, _⟩ := bind_success hChk2
            have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
            rw [← hRKPhys, hRKEq]
            have hGet : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
              rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
            exact hGet.append (StrictFlow.singleton_flat (pre := []) (by
              simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]))
      · simp [hU, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hBody1
  | sproj w o x =>
      rw [hV] at hBody hLD
      obtain ⟨⟨objI, objK⟩, hGL, hBody1⟩ := bind_success hBody
      simp only [pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
      unfold getLocal at hGL
      cases hFX : findLocalKind? ctx.localKinds x with
      | none => simp [hFX] at hGL
      | some kx =>
          simp only [hFX, Except.ok.injEq, Prod.mk.injEq] at hGL
          obtain ⟨rfl, rfl⟩ := hGL
          unfold Spec.Check.letDecl at hLD
          replace hLD := Spec.Check.after_require hLD
          dsimp only at hLD
          obtain ⟨_, hHeap, _⟩ := bind_success hLD
          have hKx32 : abiKind kx = .i32 := by
            simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
            cases hL : g.vars.lookup x with
            | none => simp [hL, bind, Except.bind] at hHeap
            | some tx =>
                simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
                split at hHeap
                · next hMH =>
                    obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                    have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                    exact hKPhys.trans (mayHeap_physOfImpure hMH)
                · cases hHeap
          rw [checkInstructions_cons] at hChk
          obtain ⟨_, _, hChk1⟩ := bind_success hChk
          obtain ⟨_, hChk2, _⟩ := bind_success hChk1
          rw [checkInstructions_cons] at hChk2
          obtain ⟨_, hCallChk, _⟩ := bind_success hChk2
          have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
          rw [← hRKPhys]
          have hGet : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
            rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
          exact hGet.append (StrictFlow.singleton_flat (pre := []) (by
            simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]))
  | fap name args =>
      rw [hV] at hBody hLD
      cases hFind : ctx.program.findDecl? name with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hBody
      | some target =>
          simp only [hFind] at hBody
          have hFindMod : mod.program.findDecl? name = some target := hProg ▸ hFind
          have hTMem : target ∈ mod.program.decls := by
            unfold Program.findDecl? at hFindMod
            exact Array.mem_of_find?_eq_some hFindMod
          have hTName : target.name = name := by
            unfold Program.findDecl? at hFindMod
            have hP0 := Array.find?_some hFindMod
            exact beq_iff_eq.mp hP0
          obtain ⟨paramKinds, sig, hPKs, hCallSig, hSigP, hSigR, _⟩ :=
            lower_decl_callSignature? hWF hLower hVal hTMem
          rw [hTName] at hCallSig
          have hCallResPhys : ∀ {td tCall : Fir.LeanIR.ImpureType},
              ImpureType.ofExpr? target.type = some td →
              Spec.Check.callResult g.arch target = .ok tCall →
              physOfImpure tCall = physOfImpure td := by
            intro td tCall hOT hCallRes
            unfold Spec.Check.callResult Spec.Check.classify at hCallRes
            rw [hOT] at hCallRes
            simp only [bind, Except.bind] at hCallRes
            by_cases hTo : ((td == .tobject) && target.params.isEmpty) = true
            · simp only [hTo, ↓reduceIte] at hCallRes
              have hTdTo : td = .tobject := impureType_beq_eq (Bool.and_eq_true _ _ |>.mp hTo).1
              cases hTV : target.value with
              | extern _ =>
                  rw [hTV] at hCallRes
                  simp only [pure, Except.pure, Except.ok.injEq] at hCallRes
                  subst tCall; rfl
              | code body =>
                  rw [hTV] at hCallRes
                  cases hB : body with
                  | «let» x cont =>
                      rw [hB] at hCallRes
                      cases hC : cont with
                      | «return» id =>
                          rw [hC] at hCallRes
                          by_cases hId : (x.fvarId == id) = true
                          · simp only [hId, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCallRes
                            subst tCall
                            rw [hTdTo]
                            cases x.value with
                            | lit l => cases l <;> first | rfl | (simp only [Spec.Check.produced]; split <;> rfl)
                            | box e _ =>
                                simp only [Spec.Check.produced]
                                cases hET : ImpureType.ofExpr? e with
                                | none => rfl
                                | some te =>
                                    cases te with
                                    | scalar st =>
                                        cases hBT : st.boxIsTagged g.arch <;>
                                          simp [hBT, physOfImpure]
                                    | _ => simp [physOfImpure]
                            | ctor info _ =>
                                simp only [Spec.Check.produced]
                                unfold ImpureType.ofCtor
                                split <;> rfl
                            | pap _ _ => rfl
                            | _ => rfl
                          · simp only [hId, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCallRes
                            subst tCall; rfl
                      | _ =>
                          rw [hC] at hCallRes
                          simp only [pure, Except.pure, Except.ok.injEq] at hCallRes
                          subst tCall; rfl
                  | _ =>
                      rw [hB] at hCallRes
                      simp only [pure, Except.pure, Except.ok.injEq] at hCallRes
                      subst tCall; rfl
            · simp only [hTo, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCallRes
              subst tCall; rfl
          by_cases hCache : (args.isEmpty && target.params.isEmpty) = true
          · simp only [hCache, ↓reduceIte] at hBody
            cases hEff : effectiveDeclarationResultKind? target with
            | none => simp [hEff, throw, throwThe, MonadExceptOf.throw] at hBody
            | some tk =>
                simp only [hEff] at hBody
                cases hCI : ctx.cachedDeclarations.findIdx? (· == name) with
                | none => simp [hCI, throw, throwThe, MonadExceptOf.throw] at hBody
                | some cidx =>
                    simp only [hCI, pure, Except.pure, Except.ok.injEq] at hBody
                    subst valCode
                    -- Extract globalKinds and cacheSet sig directly from hChk
                    rw [checkInstructions_cons] at hChk
                    obtain ⟨_, hGG1, hChk1⟩ := bind_success hChk
                    obtain ⟨_, hChk2, _⟩ := bind_success hChk1
                    rw [checkInstructions_cons] at hChk2
                    obtain ⟨_, hIfChk, hChk3⟩ := bind_success hChk2
                    obtain ⟨_, hChk4, _⟩ := bind_success hChk3
                    rw [checkInstructions_cons] at hChk4
                    obtain ⟨_, hGG2, _⟩ := bind_success hChk4
                    have hGFlag := checkInstruction_global_kind (Or.inl hGG1)
                    have hGVal := checkInstruction_global_kind (Or.inl hGG2)
                    simp only [checkInstruction] at hIfChk
                    obtain ⟨_, _, hIf1⟩ := bind_success hIfChk
                    obtain ⟨_, _, hIf2⟩ := bind_success hIf1
                    obtain ⟨_, hElseChk, _⟩ := bind_success hIf2
                    rw [checkInstructions_cons] at hElseChk
                    obtain ⟨_, _, hE1⟩ := bind_success hElseChk
                    obtain ⟨_, hE2, _⟩ := bind_success hE1
                    rw [checkInstructions_cons] at hE2
                    obtain ⟨_, hCSChk, _⟩ := bind_success hE2
                    have hCSSig := checkInstruction_runtime_callSignature? hVal hCSChk
                    have hPEmpty : paramKinds = #[] := by
                      have hTE : target.params.isEmpty = true := (Bool.and_eq_true _ _ |>.mp hCache).2
                      have hNil : target.params = #[] := Array.isEmpty_iff.mp hTE
                      unfold checkedDeclarationParameterKinds at hPKs
                      rw [array_mapM_ok_iff, hNil] at hPKs
                      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hPKs
                      exact Array.ext' hPKs.symm
                    have hSigRes := hSigR tk hEff
                    have hTkPhys : abiKind tk = abiKind kDecl := by
                      unfold Spec.Check.letDecl at hLD
                      replace hLD := Spec.Check.after_require hLD
                      simp only [hGProg, hFindMod] at hLD
                      obtain ⟨_, _, hLD1⟩ := bind_success hLD
                      obtain ⟨tCall, hCallRes, hLD2⟩ := bind_success hLD1
                      simp only [Spec.Check.requireThat] at hLD2
                      split at hLD2
                      · next hFit =>
                          obtain ⟨td, _, hOT, _, _⟩ := hWF.typed.declarations target hTMem
                          have hPCall := hCallResPhys hOT hCallRes
                          rw [hDeclPhys, ← fits_physOfImpure hFit, hPCall]
                          exact (effectiveDeclarationResultKind?_phys hOT hEff).1
                      · cases hLD2
                    have hElseFlow : StrictFlow raw fn (none :: ls) []
                        [.call (.declaration name),
                          .call (.runtime (.cacheSet name tk)),
                          .globalSet (2 * cidx + 1) tk,
                          .i32Const .uint32 1,
                          .globalSet (2 * cidx) .uint32] [] := by
                      refine (StrictFlow.push_flat (pre := []) (outs := [abiKind tk]) (by
                        simp [physSig?, hCallSig, hSigP, hPEmpty, hSigRes])).append ?_
                      refine .flat (pre := []) (inst := .call (.runtime (.cacheSet name tk)))
                        (ins := [abiKind tk]) (outs := [abiKind tk])
                        (by simp [physSig?, hCSSig, RuntimeOp.signature]) ?_
                      refine .flat (pre := []) (inst := .globalSet (2 * cidx + 1) tk)
                        (ins := [abiKind tk]) (outs := [])
                        (by simp [physSig?, hGVal]) ?_
                      refine (StrictFlow.push_flat (pre := []) (outs := [.i32]) rfl).append ?_
                      exact StrictFlow.singleton_flat (pre := []) (by
                        simp [physSig?, hGFlag, abiKind, FirTalos.valueType, AbiKind.valueType])
                    refine (StrictFlow.push_flat (pre := []) (outs := [.i32]) (by
                      simp [physSig?, hGFlag, abiKind, FirTalos.valueType, AbiKind.valueType])).append ?_
                    refine .ifElse (pre := []) .nil hElseFlow ?_
                    exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hGVal, hTkPhys])
          · simp only [hCache, Bool.false_eq_true, ↓reduceIte] at hBody
            obtain ⟨⟨argCode, argKinds⟩, hArgs, hBody1⟩ := bind_success hBody
            simp only [pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
            have hArgFlow := strictFlow_compileDeclarationArguments (raw := raw) (fn := fn)
              (ls := ls) hLoc hArgs (hProg.symm ▸ hPKs) []
            -- Match sig.results = #[kEff] with abiKind kEff = abiKind kDecl
            have hTdDecl := hWF.typed.declarations target hTMem
            obtain ⟨td, _, hOT, _, _⟩ := hTdDecl
            have hNonVoid : td ≠ .void := by
              intro hTdVoid; subst hTdVoid
              unfold Spec.Check.letDecl at hLD
              replace hLD := Spec.Check.after_require hLD
              simp only [hGProg, hFindMod] at hLD
              obtain ⟨_, _, hLD1⟩ := bind_success hLD
              obtain ⟨tCall, hCallRes, hLD2⟩ := bind_success hLD1
              have hTCV : tCall = .void := by
                unfold Spec.Check.callResult Spec.Check.classify at hCallRes
                rw [hOT] at hCallRes
                have hNeTo : (ImpureType.void == ImpureType.tobject) = false := rfl
                simp only [bind, Except.bind, hNeTo, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCallRes
                exact hCallRes.symm
              subst hTCV
              simp only [Spec.Check.requireThat] at hLD2
              split at hLD2
              · next hFit =>
                  have hTV : t = .void := by
                    cases t with
                    | void => rfl
                    | scalar s => cases s <;> exact absurd hFit (by decide)
                    | _ => exact absurd hFit (by decide)
                  unfold letValueKind at hRK; rw [hV] at hRK
                  exact (checkedAbiKind_phys hTy hRK).2 hTV
              · cases hLD2
            obtain ⟨kRet, hEffRet, hRetPhys⟩ := effectiveDeclarationResultKind?_of_nonvoid hOT hNonVoid
            have hSigRes := hSigR kRet hEffRet
            have hRetEqDecl : abiKind kRet = abiKind kDecl := by
              unfold Spec.Check.letDecl at hLD
              replace hLD := Spec.Check.after_require hLD
              simp only [hGProg, hFindMod] at hLD
              obtain ⟨_, _, hLD1⟩ := bind_success hLD
              obtain ⟨tCall, hCallRes, hLD2⟩ := bind_success hLD1
              simp only [Spec.Check.requireThat] at hLD2
              split at hLD2
              · next hFit =>
                  have hPCall := hCallResPhys hOT hCallRes
                  rw [hRetPhys, ← hPCall, fits_physOfImpure hFit, ← hDeclPhys]
              · cases hLD2
            exact hArgFlow.append (StrictFlow.singleton_flat (pre := []) (by
              simp [physSig?, hCallSig, hSigP, hSigRes, hRetEqDecl]))
  | pap name args =>
      rw [hV] at hBody
      cases hFind : ctx.program.findDecl? name with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hBody
      | some target =>
          simp only [hFind] at hBody
          by_cases hGe : args.size >= target.params.size
          · simp [hGe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hBody
          · simp only [hGe, ↓reduceIte] at hBody
            obtain ⟨⟨argCode, argKinds⟩, hArgs, hBody1⟩ := bind_success hBody
            simp only [pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
            obtain ⟨_, _, _, hChkC⟩ := checkInstructions_append_inv hChk
            rw [checkInstructions_cons] at hChkC
            obtain ⟨_, hCallChk, _⟩ := bind_success hChkC
            have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
            have hArgFlow := strictFlow_compilePartialArguments (raw := raw) (fn := fn)
              (ls := ls) hLoc hArgs []
            rw [← hRKPhys]
            exact hArgFlow.append (StrictFlow.singleton_flat (pre := []) (by
              simp [physSig?, hSig, RuntimeOp.signature]))
  | box e x =>
      rw [hV] at hBody
      obtain ⟨⟨scI, scK⟩, hGL, hBody1⟩ := bind_success hBody
      obtain ⟨annK, hAnn, hBody2⟩ := bind_success hBody1
      by_cases hNe : (annK != scK) = true
      · simp [hNe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hBody2
      · simp only [hNe, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hBody2
        subst valCode
        unfold getLocal at hGL
        cases hFX : findLocalKind? ctx.localKinds x with
        | none => simp [hFX] at hGL
        | some kx =>
            simp only [hFX, Except.ok.injEq, Prod.mk.injEq] at hGL
            obtain ⟨rfl, rfl⟩ := hGL
            rw [checkInstructions_cons] at hChk
            obtain ⟨_, _, hChk1⟩ := bind_success hChk
            obtain ⟨_, hChk2, _⟩ := bind_success hChk1
            rw [checkInstructions_cons] at hChk2
            obtain ⟨_, hCallChk, _⟩ := bind_success hChk2
            have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
            rw [← hRKPhys]
            exact (StrictFlow.push_flat (pre := []) (outs := [abiKind kx]) (by simp [physSig?, hLoc ▸ hFX])).append
              (StrictFlow.singleton_flat (pre := []) (by simp [physSig?, hSig, RuntimeOp.signature]))
  | unbox x =>
      rw [hV] at hBody hLD
      obtain ⟨⟨objI, objK⟩, hGL, hBody1⟩ := bind_success hBody
      simp only [pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
      unfold getLocal at hGL
      cases hFX : findLocalKind? ctx.localKinds x with
      | none => simp [hFX] at hGL
      | some kx =>
          simp only [hFX, Except.ok.injEq, Prod.mk.injEq] at hGL
          obtain ⟨rfl, rfl⟩ := hGL
          have hKx32 : abiKind kx = .i32 := by
            unfold Spec.Check.letDecl at hLD
            replace hLD := Spec.Check.after_require hLD
            simp only [Spec.Check.Context.get] at hLD
            cases hL : g.vars.lookup x with
            | none => simp [hL, bind, Except.bind] at hLD
            | some tx =>
                simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hLD
                split at hLD
                · next hC =>
                    have hOL := (Bool.and_eq_true _ _ |>.mp hC).1
                    obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                    have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                    exact hKPhys.trans (isObjectLike_physOfImpure hOL)
                · cases hLD
          rw [checkInstructions_cons] at hChk
          obtain ⟨_, _, hChk1⟩ := bind_success hChk
          obtain ⟨_, hChk2, _⟩ := bind_success hChk1
          rw [checkInstructions_cons] at hChk2
          obtain ⟨_, hCallChk, _⟩ := bind_success hChk2
          have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
          rw [← hRKPhys]
          have hGet : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
            rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
          exact hGet.append (StrictFlow.singleton_flat (pre := []) (by
            simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]))
  | isShared x =>
      rw [hV] at hBody hLD
      obtain ⟨⟨objI, objK⟩, hGL, hBody1⟩ := bind_success hBody
      by_cases hU8 : (rk == .uint8) = true
      · simp only [hU8, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hBody1; subst valCode
        have hRKEq : rk = .uint8 := beq_iff_eq.mp hU8
        unfold getLocal at hGL
        cases hFX : findLocalKind? ctx.localKinds x with
        | none => simp [hFX] at hGL
        | some kx =>
            simp only [hFX, Except.ok.injEq, Prod.mk.injEq] at hGL
            obtain ⟨rfl, rfl⟩ := hGL
            have hKx32 : abiKind kx = .i32 := by
              unfold Spec.Check.letDecl at hLD
              replace hLD := Spec.Check.after_require hLD
              simp only [Spec.Check.Context.get] at hLD
              cases hL : g.vars.lookup x with
              | none => simp [hL, bind, Except.bind] at hLD
              | some tx =>
                  simp only [hL, bind, Except.bind] at hLD
                  obtain ⟨_, hReq, _⟩ := bind_success hLD
                  simp only [Spec.Check.requireThat] at hReq
                  split at hReq
                  · next hEqO =>
                      have hTxO : tx = .object := impureType_beq_eq hEqO
                      obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                      have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                      rw [hKPhys, hTxO]; rfl
                  · cases hReq
            rw [checkInstructions_cons] at hChk
            obtain ⟨_, _, hChk1⟩ := bind_success hChk
            obtain ⟨_, hChk2, _⟩ := bind_success hChk1
            rw [checkInstructions_cons] at hChk2
            obtain ⟨_, hCallChk, _⟩ := bind_success hChk2
            have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
            rw [← hRKPhys, hRKEq]
            have hGet : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
              rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
            exact hGet.append (StrictFlow.singleton_flat (pre := []) (by
              simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]))
      · simp [hU8, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hBody1

theorem strictFlow_compileJump
    {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {ctx : Fir.Wasm.Context}
    {ls : LabelContext} {j : FVarId} {args : Array (LCNF.Arg .impure)}
    {jd : LCNF.FunDecl .impure} {code : List Fir.Wasm.Instruction}
    (hLoc : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    (hFindJ : findJoinPoint? ctx.joins j = some jd)
    (hLbl : (findLabel? ls j).isSome = true)
    (hParams : ∀ p ∈ jd.params.toList, ∃ kp tp, ImpureType.ofExpr? p.type = some tp ∧
      findLocalKind? ctx.localKinds p.fvarId = some kp ∧ abiKind kp = physOfImpure tp)
    (hComp : compileJump ctx j args = .ok code) :
    StrictFlow raw fn ls [] code [] := by
  unfold compileJump at hComp
  rw [hFindJ] at hComp
  by_cases hSz : (args.size != jd.params.size) = true
  · simp [hSz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hComp
  · simp only [hSz, Bool.false_eq_true, ↓reduceIte] at hComp
    have hSzEq : args.size = jd.params.size := by
      cases hE : (args.size == jd.params.size) <;> simp_all
    obtain ⟨argCode, hArgs, hRet⟩ := bind_success hComp
    simp only [pure, Except.pure, Except.ok.injEq] at hRet
    subst code
    -- Induction on jd.params.toList and args.toList to build stack of param physical types
    have hArgsL : (jd.params.toList.zip args.toList).foldlM (fun instrs pair => do
        let expected ← checkedJoinParamKind jd pair.1
        let (argument, actual) ←
          match pair.2, expected with
          | .erased, AbiKind.object => pure ([Fir.Wasm.Instruction.i32Const AbiKind.object 0], AbiKind.object)
          | arg@(.fvar fvarId), AbiKind.object => do
              let compiled@(_, actual) ← compileArg ctx arg
              if actual == AbiKind.tobject && guardedObjectJoinParam jd pair.1 then
                pure ([Fir.Wasm.Instruction.localGetObject fvarId], AbiKind.object)
              else
                pure compiled
          | arg, _ => compileArg ctx arg
        unless actual.leanCompatible expected do
          throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
        return instrs ++ argument) [] = .ok argCode := by
      rw [← Array.foldlM_toList, Array.toList_zip] at hArgs
      exact hArgs
    have hGo : ∀ (ps : List (LCNF.Param .impure)) (as : List (LCNF.Arg .impure))
        (acc : List Fir.Wasm.Instruction) (out : List Fir.Wasm.Instruction)
        (accT : List Wasm.ValueType),
        as.length = ps.length →
        (∀ p ∈ ps, ∃ kp tp, ImpureType.ofExpr? p.type = some tp ∧
          findLocalKind? ctx.localKinds p.fvarId = some kp ∧ abiKind kp = physOfImpure tp) →
        (ps.zip as).foldlM (fun instrs pair => do
          let expected ← checkedJoinParamKind jd pair.1
          let (argument, actual) ←
            match pair.2, expected with
            | .erased, AbiKind.object => pure ([Fir.Wasm.Instruction.i32Const AbiKind.object 0], AbiKind.object)
            | arg@(.fvar fvarId), AbiKind.object => do
                let compiled@(_, actual) ← compileArg ctx arg
                if actual == AbiKind.tobject && guardedObjectJoinParam jd pair.1 then
                  pure ([Fir.Wasm.Instruction.localGetObject fvarId], AbiKind.object)
                else
                  pure compiled
            | arg, _ => compileArg ctx arg
          unless actual.leanCompatible expected do
            throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
          return instrs ++ argument) acc = .ok out →
        StrictFlow raw fn ls [] acc accT →
        StrictFlow raw fn ls [] out (accT ++ ps.map fun p => (findLocalKind? ctx.localKinds p.fvarId).elim .i32 abiKind) := by
      intro ps
      induction ps with
      | nil =>
          intro as acc out accT hLen _ hF hAcc
          cases as with
          | cons _ _ => simp at hLen
          | nil =>
              simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
              subst out; simpa using hAcc
      | cons p prest ih =>
          intro as acc out accT hLen hPs hF hAcc
          cases as with
          | nil => simp at hLen
          | cons a arest =>
              rw [List.zip_cons_cons, List.foldlM_cons] at hF
              obtain ⟨mid, hMid, hF'⟩ := bind_success hF
              obtain ⟨exp, hExp, hMid1⟩ := bind_success hMid
              obtain ⟨kp, tp, hTP, hFP, hKPPhys⟩ := hPs p (List.mem_cons_self ..)
              have hExpPhys : abiKind exp = abiKind kp := by
                rw [hKPPhys]; exact checkedJoinParamKind_phys hTP hExp
              have hStepPair : ∃ ac act, act.leanCompatible exp = true ∧ mid = acc ++ ac ∧
                  StrictFlow raw fn ls accT ac (accT ++ [abiKind act]) := by
                dsimp only at hMid1
                cases a with
                | type _ imp => nomatch imp
                | erased =>
                    cases exp
                    case object =>
                        have hObj : AbiKind.object.leanCompatible .object = true := by decide
                        simp only [hObj, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
                          Except.ok.injEq] at hMid1
                        exact ⟨[.i32Const .object 0], .object, rfl, hMid1.symm, StrictFlow.push_flat rfl⟩
                    case tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64 | usize | float32 | float =>
                        obtain ⟨⟨ac, act⟩, hOne, hMid2⟩ := bind_success hMid1
                        simp only [Bind.bind, Except.bind, pure, Except.pure] at hMid2
                        split at hMid2
                        · simp only [Except.ok.injEq] at hMid2
                          exact ⟨ac, act, by assumption, hMid2.symm, strictFlow_compileArg hLoc hOne accT⟩
                        · simp [throw, throwThe, MonadExceptOf.throw] at hMid2
                | fvar x =>
                    cases exp
                    case object =>
                        obtain ⟨⟨ac0, act0⟩, hArg0, hMid2⟩ := bind_success hMid1
                        by_cases hCond : (act0 == .tobject && guardedObjectJoinParam jd p) = true
                        · have hObj : AbiKind.object.leanCompatible .object = true := by decide
                          simp only [hCond, hObj, ↓reduceIte, Bind.bind, Except.bind,
                            pure, Except.pure, Except.ok.injEq] at hMid2
                          have hTo : act0 = .tobject := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hCond).1
                          simp only [compileArg] at hArg0
                          cases hFX : findLocalKind? ctx.localKinds x with
                          | none => simp [hFX] at hArg0
                          | some kx =>
                              simp only [hFX, Except.ok.injEq, Prod.mk.injEq] at hArg0
                              have hkEq : kx = .tobject := hArg0.2.trans hTo
                              exact ⟨[.localGetObject x], .object, rfl, hMid2.symm,
                                StrictFlow.push_flat (by
                                  simp [physSig?, hLoc ▸ hFX, hkEq, abiKind, FirTalos.valueType, AbiKind.valueType])⟩
                        · simp only [hCond, Bool.false_eq_true, ↓reduceIte, Bind.bind,
                            Except.bind, pure, Except.pure] at hMid2
                          by_cases hLC : act0.leanCompatible .object = true
                          · simp only [hLC, ↓reduceIte, Except.ok.injEq] at hMid2
                            exact ⟨ac0, act0, hLC, hMid2.symm, strictFlow_compileArg hLoc hArg0 accT⟩
                          · simp [hLC, throw, throwThe, MonadExceptOf.throw] at hMid2
                    case tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64 | usize | float32 | float =>
                        obtain ⟨⟨ac, act⟩, hOne, hMid2⟩ := bind_success hMid1
                        simp only [Bind.bind, Except.bind, pure, Except.pure] at hMid2
                        split at hMid2
                        · simp only [Except.ok.injEq] at hMid2
                          exact ⟨ac, act, by assumption, hMid2.symm, strictFlow_compileArg hLoc hOne accT⟩
                        · simp [throw, throwThe, MonadExceptOf.throw] at hMid2
              obtain ⟨ac, act, hLC, rfl, hOneFlow⟩ := hStepPair
              rw [leanCompatible_abiKind hLC, hExpPhys] at hOneFlow
              have hAcc' : StrictFlow raw fn ls [] (acc ++ ac) (accT ++ [abiKind kp]) :=
                hAcc.append hOneFlow
              have hDone := ih arest (acc ++ ac) out (accT ++ [abiKind kp])
                (by simpa using hLen) (fun q hq => hPs q (List.mem_cons_of_mem _ hq)) hF' hAcc'
              simpa [List.map_cons, hFP, List.append_assoc] using hDone
    have hArgFlow := hGo jd.params.toList args.toList [] argCode [] (by simpa using hSzEq)
      hParams hArgsL .nil
    simp only [List.nil_append] at hArgFlow
    -- Pop all params via assignments
    have hPop : ∀ (ps : List (LCNF.Param .impure)),
        (∀ p ∈ ps, ∃ kp, findLocalKind? ctx.localKinds p.fvarId = some kp) →
        StrictFlow raw fn ls (ps.map fun p => (findLocalKind? ctx.localKinds p.fvarId).elim .i32 abiKind)
          (ps.reverse.map fun p => .localSet p.fvarId) [] := by
      intro ps
      induction ps using List.reverseRecOn with
      | nil => intro _; exact .nil
      | append_singleton ps' p ih =>
          intro hPs
          obtain ⟨kp, hFP⟩ := hPs p (by simp)
          simp only [List.map_append, List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.map_cons, hFP, Option.elim_some]
          have hFPFn : findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId = some kp := by
            simpa [hLoc] using hFP
          refine .flat (m := raw) (fn := fn) (ls := ls)
            (pre := ps'.map fun q => (findLocalKind? ctx.localKinds q.fvarId).elim .i32 abiKind)
            (inst := .localSet p.fvarId) (ins := [abiKind kp]) (outs := [])
            (by simp [physSig?, hFPFn]) ?_
          rw [List.append_nil]
          exact ih (fun q hq => hPs q (List.mem_append_left _ hq))
    have hPopFlow := hPop jd.params.toList (fun p hp => let ⟨kp, _, _, hF, _⟩ := hParams p hp; ⟨kp, hF⟩)
    have hBrFlow : StrictFlow raw fn ls [] [.br j] [] := .br hLbl .nil
    simpa [List.append_assoc] using (hArgFlow.append hPopFlow).append hBrFlow

end FirTalos.HostedValidate
