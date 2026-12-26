import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.TailCall
import FirTalos.HostedValidate.Restart

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private strictFlow_congr physSig?_congr from FirTalos.HostedValidate.StackLaws
open private functionBodyFallsThrough freshLoopLabel restartInstructions
  rewriteInstructions rewriteInstruction
  containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

private theorem rewriteInstructions_shape
    (fn : Fir.Wasm.Function) (loopLabel : FVarId) (restart : List Fir.Wasm.Instruction)
    (body : List Fir.Wasm.Instruction) :
    body = [] ∧ rewriteInstructions fn loopLabel restart body = ([], 0) ∨
    (∃ callee, body = [.call (.declaration callee), .ret] ∧
      rewriteInstructions fn loopLabel restart body =
        (if callee == fn.name then (restart, 1) else ([.call (.declaration callee), .ret], 0))) ∨
    (∃ callee result returned,
      body = [.call (.declaration callee), .localSet result, .localGet returned, .ret] ∧
      rewriteInstructions fn loopLabel restart body =
        (if callee == fn.name && Fir.Wasm.sameFVar result returned && fn.results.size == 1
         then (restart, 1)
         else ([.call (.declaration callee), .localSet result, .localGet returned, .ret], 0))) ∨
    (∃ instruction rest, body = instruction :: rest ∧
      rewriteInstructions fn loopLabel restart body =
        (let (instruction', instructionCount) := rewriteInstruction fn loopLabel restart instruction
         let (rest', restCount) := rewriteInstructions fn loopLabel restart rest
         (instruction' :: rest', instructionCount + restCount))) := by
  rw [rewriteInstructions.eq_def]
  split
  · exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))
  · exact Or.inl ⟨rfl, rfl⟩

private theorem strictFlow_empty_out {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {stk out : List Wasm.ValueType}
    (h : StrictFlow m fn ls stk [] out) : out = stk := by
  cases h with
  | nil => rfl

private theorem strictFlow_ret_out_nil {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {stk out : List Wasm.ValueType}
    (h : StrictFlow m fn ls stk [.ret] out) : out = [] := by
  cases h with
  | flat hSig _ => simp [physSig?] at hSig
  | ret hRest => exact strictFlow_empty_out hRest

private theorem strictFlow_finalRet_out_nil {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {stk out : List Wasm.ValueType} (beforeRet : List Fir.Wasm.Instruction)
    (h : StrictFlow m fn ls stk (beforeRet ++ [.ret]) out) : out = [] := by
  induction beforeRet generalizing stk out with
  | nil => simpa using strictFlow_ret_out_nil h
  | cons inst rest ih =>
      cases h with
      | flat _ hRest => exact ih hRest
      | block _ hRest => exact ih hRest
      | loop _ hRest => exact ih hRest
      | ifElse _ _ hRest => exact ih hRest
      | br _ hRest => exact ih hRest
      | ret hRest => exact ih hRest
      | unreachable hRest => exact ih hRest

private theorem strictFlow_rewriteInstructions
    {raw out : Fir.Wasm.Module} {fn fn' : Fir.Wasm.Function} {loopLabel : FVarId}
    (hMem : raw.memory = out.memory)
    (hGlob : raw.globalKinds = out.globalKinds)
    (hCall : ∀ t, raw.callSignature? t = out.callSignature? t)
    (hSelf : raw.callSignature? (.declaration fn.name) = some fn.signature)
    (hHdr : fn'.name = fn.name ∧ fn'.params = fn.params ∧ fn'.results = fn.results ∧ fn'.locals = fn.locals)
    (hNd : ((fn.params ++ fn.locals).map Prod.fst).toList.Nodup)
    (body : List Fir.Wasm.Instruction) :
    ∀ {ls ls' : LabelContext} {stk outStk : List Wasm.ValueType},
      (∀ l, (findLabel? ls l).isSome = true → (findLabel? ls' l).isSome = true) →
      (findLabel? ls' loopLabel).isSome = true →
      StrictFlow raw fn ls stk body outStk →
      StrictFlow out fn' ls' stk
        (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel) body).1 outStk := by
  intro ls ls' stk outStk hLbl hLoop hFlow
  have hLocEq : fn.params.toList ++ fn.locals.toList = fn'.params.toList ++ fn'.locals.toList := by
    rw [hHdr.2.1, hHdr.2.2.2]
  have hRestartFlow : ∀ pre,
      StrictFlow out fn' ls' (pre ++ fn.params.toList.map (abiKind ∘ Prod.snd))
        (restartInstructions fn loopLabel) [] := by
    intro pre
    have hRaw := strictFlow_restart (m := raw) (fn := fn) (ls := ls') hNd hLoop pre
    exact strictFlow_congr hMem hGlob (fun t sig h => (hCall t).symm.trans h) hLocEq
      hHdr.2.2.1.symm (fun _ h => h) hRaw
  rcases rewriteInstructions_shape fn loopLabel (restartInstructions fn loopLabel) body with
    hnil | hdirect | hlong | hgeneric
  · rcases hnil with ⟨rfl, hOut⟩
    cases hFlow
    rw [hOut]
    exact (StrictFlow.nil : StrictFlow out fn' ls' stk [] stk)
  · rcases hdirect with ⟨callee, rfl, hRewritePair⟩
    have hRewrite :
        (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel)
          [.call (.declaration callee), .ret]).1 =
        if callee == fn.name then restartInstructions fn loopLabel else
          [.call (.declaration callee), .ret] := by
      cases hTest : callee == fn.name <;>
        simpa [hTest] using congrArg Prod.fst hRewritePair
    by_cases hSelfCall : (callee == fn.name) = true
    · simp only [hSelfCall, ↓reduceIte] at hRewrite
      rw [hRewrite]
      have hEqName : callee = fn.name := beq_iff_eq.mp hSelfCall
      subst hEqName
      cases hFlow with
      | @flat _ _ _ pre ins outs _ hSig hRest =>
          simp only [physSig?, hSelf, Fir.Wasm.Function.signature, Array.toList_map,
            List.map_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hSig
          obtain ⟨rfl, rfl⟩ := hSig
          have hOutNil := strictFlow_ret_out_nil hRest
          rw [hOutNil]
          exact hRestartFlow pre
    · simp only [hSelfCall, Bool.false_eq_true, ↓reduceIte] at hRewrite
      rw [hRewrite]
      exact strictFlow_congr hMem hGlob (fun t sig h => (hCall t).symm.trans h) hLocEq
        hHdr.2.2.1.symm hLbl hFlow
  · rcases hlong with ⟨callee, result, returned, rfl, hRewritePair⟩
    have hRewrite :
        (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel)
          [.call (.declaration callee), .localSet result, .localGet returned, .ret]).1 =
        if callee == fn.name && sameFVar result returned && fn.results.size == 1 then
          restartInstructions fn loopLabel else
          [.call (.declaration callee), .localSet result, .localGet returned, .ret] := by
      cases hTest : (callee == fn.name && sameFVar result returned && fn.results.size == 1) <;>
        simpa [hTest] using congrArg Prod.fst hRewritePair
    by_cases hCond : (callee == fn.name && sameFVar result returned && fn.results.size == 1) = true
    · simp only [hCond, ↓reduceIte] at hRewrite
      rw [hRewrite]
      have hEqName : callee = fn.name :=
        beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hCond).1).1
      subst hEqName
      cases hFlow with
      | @flat _ _ _ pre ins outs _ hSig hRest1 =>
          simp only [physSig?, hSelf, Fir.Wasm.Function.signature, Array.toList_map,
            List.map_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hSig
          obtain ⟨rfl, rfl⟩ := hSig
          have hOutNil := strictFlow_finalRet_out_nil [.localSet result, .localGet returned] hRest1
          rw [hOutNil]
          exact hRestartFlow pre
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hRewrite
      rw [hRewrite]
      exact strictFlow_congr hMem hGlob (fun t sig h => (hCall t).symm.trans h) hLocEq
        hHdr.2.2.1.symm hLbl hFlow
  · rcases hgeneric with ⟨inst, rest, rfl, hOut⟩
    have hGeneral : (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel) (inst :: rest)).1 =
        (rewriteInstruction fn loopLabel (restartInstructions fn loopLabel) inst).1 ::
          (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel) rest).1 := by
      simpa only [Prod.fst] using congrArg Prod.fst hOut
    rw [hGeneral]
    cases hFlow with
    | flat hSig hRest =>
        have hInstEq : (rewriteInstruction fn loopLabel (restartInstructions fn loopLabel) inst).1 = inst := by
          cases inst <;> simp [physSig?, rewriteInstruction] at hSig ⊢
        rw [hInstEq]
        exact .flat (physSig?_congr hMem hGlob (fun t sig h => (hCall t).symm.trans h) hLocEq hSig)
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd rest hLbl hLoop hRest)
    | @block _ lbl b _ _ _ hB hRest =>
        simp only [rewriteInstruction]
        have hSubLbl : ∀ l, (findLabel? (some lbl :: ls) l).isSome = true →
            (findLabel? (some lbl :: ls') l).isSome = true := by
          intro l hl; simp only [findLabel?] at hl ⊢
          cases hE : (lbl.name == l.name) <;> simp only [hE, ↓reduceIte, Option.isSome_some,
            Option.isSome_map, Bool.false_eq_true] at hl ⊢
          exact hLbl l hl
        have hSubLoop : (findLabel? (some lbl :: ls') loopLabel).isSome = true := by
          simp only [findLabel?]
          cases hE : (lbl.name == loopLabel.name) <;> simp [hLoop]
        exact .block
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd b hSubLbl hSubLoop hB)
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd rest hLbl hLoop hRest)
    | @loop _ lbl b _ _ _ hB hRest =>
        simp only [rewriteInstruction]
        have hSubLbl : ∀ l, (findLabel? (some lbl :: ls) l).isSome = true →
            (findLabel? (some lbl :: ls') l).isSome = true := by
          intro l hl; simp only [findLabel?] at hl ⊢
          cases hE : (lbl.name == l.name) <;> simp only [hE, ↓reduceIte, Option.isSome_some,
            Option.isSome_map, Bool.false_eq_true] at hl ⊢
          exact hLbl l hl
        have hSubLoop : (findLabel? (some lbl :: ls') loopLabel).isSome = true := by
          simp only [findLabel?]
          cases hE : (lbl.name == loopLabel.name) <;> simp [hLoop]
        exact .loop
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd b hSubLbl hSubLoop hB)
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd rest hLbl hLoop hRest)
    | @ifElse _ thn els _ _ _ hT hE hRest =>
        simp only [rewriteInstruction]
        have hSubLbl : ∀ l, (findLabel? (none :: ls) l).isSome = true →
            (findLabel? (none :: ls') l).isSome = true := by
          intro l hl; simp only [findLabel?, Option.isSome_map] at hl ⊢; exact hLbl l hl
        have hSubLoop : (findLabel? (none :: ls') loopLabel).isSome = true := by
          simp [findLabel?, hLoop]
        exact .ifElse
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd thn hSubLbl hSubLoop hT)
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd els hSubLbl hSubLoop hE)
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd rest hLbl hLoop hRest)
    | br hL hRest =>
        simp only [rewriteInstruction]
        exact .br (hLbl _ hL)
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd rest hLbl hLoop hRest)
    | ret hRest =>
        simp only [rewriteInstruction]
        rw [← hHdr.2.2.1]
        exact .ret
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd rest hLbl hLoop hRest)
    | unreachable hRest =>
        simp only [rewriteInstruction]
        exact .unreachable
          (strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd rest hLbl hLoop hRest)
termination_by sizeOf body
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals omega

/-- Self-tail-call elimination preserves the empty-stack `StrictFlow` invariant
for every function whose body cannot fall through implicitly. -/
theorem strictFlow_of_tailCall {raw : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (hTC : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls raw true = .ok r)
    (hStrict : ∀ fn ∈ raw.functions.toList, StrictFlow raw fn [] [] fn.body [])
    (hNoFall : ∀ fn ∈ raw.functions.toList, functionBodyFallsThrough fn = false) :
    ∀ fn' ∈ r.module.functions.toList,
      StrictFlow r.module fn' [] [] fn'.body [] := by
  have hModEq : r.module = { raw with functions := raw.functions.map fun f => (rewriteFunction f).1 } := by
    unfold Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls at hTC
    simp only [ite_true, Bind.bind, Except.bind, hVal] at hTC
    let folded := raw.functions.foldl (init := (#[], 0)) fun (fs, c) f =>
      let (f', n) := rewriteFunction f; (fs.push f', c + n)
    have hFoldEq : folded.1 = raw.functions.map fun f => (rewriteFunction f).1 := by
      exact Fir.Wasm.Emit.TailCall.rewriteFold raw.functions
    cases hOut : Fir.Wasm.validateModule { raw with functions := folded.1 } with
    | error _ => rw [hOut] at hTC; cases hTC
    | ok _ =>
        rw [hOut] at hTC
        simp only [pure, Except.pure, Except.ok.injEq] at hTC
        rw [← hTC, hFoldEq]
  have hMem : raw.memory = r.module.memory := by rw [hModEq]
  have hGlob : raw.globalKinds = r.module.globalKinds := by
    rw [hModEq]; simp [Fir.Wasm.Module.globalKinds, Fir.Wasm.Emit.TailCall.rewriteFunctions_preservesCacheGlobalKinds]
  have hCall : ∀ t, raw.callSignature? t = r.module.callSignature? t := by
    intro t; rw [hModEq]; exact (Fir.Wasm.Emit.TailCall.rewriteFunctions_preservesCallSignature raw t).symm
  intro fn' hFn'Mem
  rw [hModEq, Array.toList_map] at hFn'Mem
  obtain ⟨fn, hFnMem, rfl⟩ := List.mem_map.mp hFn'Mem
  have hFlow := hStrict fn hFnMem
  have hValFn := validateFunction_ok_of_validateModule raw fn hVal hFnMem
  obtain ⟨hNd, _, _, _, _, _⟩ := validateFunction_facts hValFn
  have hSelf : raw.callSignature? (.declaration fn.name) = some fn.signature := by
    rw [← FirTalos.ValidateLaws.checkIndex_callSignature_eq]
    exact Fir.Wasm.checkIndex_self_of_validateModule raw fn hVal hFnMem
  have hHdr := Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader fn
  unfold rewriteFunction
  by_cases hHas : containsDirectSelfTailCall fn fn.body = true
  · simp only [hHas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNoFall fn hFnMem]
    have hBodyFlow := strictFlow_rewriteInstructions hMem hGlob hCall hSelf hHdr hNd fn.body
      (loopLabel := freshLoopLabel fn)
      (ls := []) (ls' := [some (freshLoopLabel fn)])
      (by intro l hl; simp [findLabel?] at hl)
      (by simp [findLabel?])
      hFlow
    have hHdrEq : ({ fn with body := [.loop (freshLoopLabel fn)
        (rewriteInstructions fn (freshLoopLabel fn)
          (restartInstructions fn (freshLoopLabel fn)) fn.body).1] } : Fir.Wasm.Function) =
        (rewriteFunction fn).1 := by
      unfold rewriteFunction
      simp only [hHas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNoFall fn hFnMem]
    rw [← hHdrEq] at hBodyFlow
    exact .loop hBodyFlow .nil
  · have hF : containsDirectSelfTailCall fn fn.body = false := by
      cases hC : containsDirectSelfTailCall fn fn.body with
      | false => exact rfl
      | true => exact False.elim (hHas hC)
    simp only [hF, Bool.not_false, ↓reduceIte]
    exact strictFlow_congr hMem hGlob (fun t sig h => (hCall t).symm.trans h) rfl rfl (fun _ h => h) hFlow

/-- Self-tail-call elimination preserves `StrictBody` for every function whose
body cannot fall through implicitly. -/
theorem strictBody_of_tailCall {raw : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (hTC : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls raw true = .ok r)
    (hStrict : ∀ fn ∈ raw.functions.toList, StrictFlow raw fn [] [] fn.body [])
    (hNoFall : ∀ fn ∈ raw.functions.toList, functionBodyFallsThrough fn = false) :
    ∀ fn' ∈ r.module.functions.toList, StrictBody r.module fn' := by
  intro fn' hFn'
  exact ⟨[], strictFlow_of_tailCall hVal hTC hStrict hNoFall fn' hFn'⟩

end FirTalos.HostedValidate
