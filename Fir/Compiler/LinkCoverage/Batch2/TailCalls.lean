import Fir.Compiler.LinkCoverage.Batch2.PlanTwo
import Fir.Compiler.LinkCoverage.Batch2.TailCallNames

/-! Turning helper tail calls into loops. -/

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

theorem noGlobalAccess_tcZeroValue (k : AbiKind) :
    (tcZeroValue k).all noGlobalAccessBool = true := by
  cases k <;> (unfold tcZeroValue; decide +kernel)

theorem noRuntimeOp_tcZeroValue (k : AbiKind) :
    (tcZeroValue k).all noRuntimeOpBool = true := by
  cases k <;> (unfold tcZeroValue; decide +kernel)

theorem tcRestartInstrs_noGlobal_noRt (fn : Function) (lbl : FVarId) :
    (∀ x ∈ tcRestartInstrs fn lbl, noGlobalAccessBool x = true) ∧
    (∀ x ∈ tcRestartInstrs fn lbl, NoRuntimeOpInstr x) := by
  have hPA : ∀ x ∈ tcParamAssigns fn, noGlobalAccessBool x = true ∧ NoRuntimeOpInstr x := by
    intro x hx; unfold tcParamAssigns at hx
    obtain ⟨⟨v, _⟩, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨by simp [noGlobalAccessBool], by simp [NoRuntimeOpInstr]⟩
  have hLI : ∀ x ∈ tcLocalInits fn, noGlobalAccessBool x = true ∧ NoRuntimeOpInstr x := by
    intro x hx; unfold tcLocalInits at hx; dsimp only at hx
    obtain ⟨⟨v, k⟩, _, hIn⟩ := List.mem_flatMap.mp hx
    split at hIn
    · rw [List.mem_append, List.mem_singleton] at hIn
      rcases hIn with hZ | rfl
      · exact ⟨List.all_eq_true.mp (noGlobalAccess_tcZeroValue k) x hZ,
          noRuntimeOp_of_bool x (List.all_eq_true.mp (noRuntimeOp_tcZeroValue k) x hZ)⟩
      · exact ⟨by simp [noGlobalAccessBool], by simp [NoRuntimeOpInstr]⟩
    · cases hIn
  constructor <;> (
    intro x hx
    unfold tcRestartInstrs at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (h1 | h2) | rfl)
  · exact (hPA x h1).1
  · exact (hLI x h2).1
  · simp [noGlobalAccessBool]
  · exact (hPA x h1).2
  · exact (hLI x h2).2
  · simp [NoRuntimeOpInstr]

theorem instructionCalls_mono (acc : List Name) (i : Instruction) (c : Name)
    (h : c ∈ acc) : c ∈ instructionCalls acc i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i acc with
  | _ sz ih =>
      subst hSz
      have hList : ∀ (xs : List Instruction) (s : List Name),
          (∀ y ∈ xs, sizeOf y < sizeOf i) → c ∈ s → c ∈ xs.foldl instructionCalls s := by
        intro xs; induction xs with
        | nil => intro _ _ hs; exact hs
        | cons u vs ihL =>
            intro s hLt hs; rw [List.foldl_cons]
            exact ihL _ (fun y hy => hLt y (List.mem_cons_of_mem _ hy))
              (ih (sizeOf u) (hLt u List.mem_cons_self) s u hs rfl)
      cases i with
      | call t =>
          cases t with
          | declaration _ => unfold instructionCalls; exact List.mem_cons_of_mem _ h
          | runtime _ => unfold instructionCalls; exact h
      | block _ b =>
          unfold instructionCalls
          exact hList b acc (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) h
      | loop _ b =>
          unfold instructionCalls
          exact hList b acc (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) h
      | ifElse t e =>
          unfold instructionCalls
          exact hList e (t.foldl instructionCalls acc)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega)
            (hList t acc (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) h)
      | _ => unfold instructionCalls; exact h

theorem tcContainsDirectSelf_false_of_no_self_call
    (fn : Function) (xs : List Instruction) :
    (∀ acc, fn.name ∉ xs.foldl instructionCalls acc → fn.name ∉ acc →
      tcContainsDirectSelf fn xs = false) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro acc hNot hNotAcc
      have hSub : ∀ (ys : List Instruction) (a : List Name),
          fn.name ∉ ys.foldl instructionCalls a → fn.name ∉ a := by
        intro ys; induction ys with
        | nil => intro a h; exact h
        | cons b tl ihY =>
            intro a h; rw [List.foldl_cons] at h
            have hA := ihY _ h
            intro hIn; exact hA (instructionCalls_mono a b fn.name hIn)
      have hInstrFalse : ∀ (i : Instruction) (a : List Name),
          sizeOf i < sizeOf xs → fn.name ∉ instructionCalls a i → fn.name ∉ a →
          tcInstrContainsDirectSelf fn i = false := by
        intro i a hLt hNi hNa
        cases i with
        | block lbl b =>
            unfold tcInstrContainsDirectSelf; unfold instructionCalls at hNi
            exact ih (sizeOf b) (by simp +arith at hLt ⊢; omega) b rfl a hNi hNa
        | loop lbl b =>
            unfold tcInstrContainsDirectSelf; unfold instructionCalls at hNi
            exact ih (sizeOf b) (by simp +arith at hLt ⊢; omega) b rfl a hNi hNa
        | ifElse t e =>
            unfold tcInstrContainsDirectSelf; unfold instructionCalls at hNi
            have hNt : fn.name ∉ t.foldl instructionCalls a := fun h => hNi (by
              have hMono : ∀ (ls : List Instruction) (s : List Name), fn.name ∈ s → fn.name ∈ ls.foldl instructionCalls s := by
                intro ls; induction ls with | nil => intro _ h; exact h | cons u vs ihM => intro s hs; exact ihM _ (instructionCalls_mono s u _ hs)
              exact hMono e _ h)
            have hHt := ih (sizeOf t) (by simp +arith at hLt ⊢; omega) t rfl a hNt hNa
            have hHe := ih (sizeOf e) (by simp +arith at hLt ⊢; omega) e rfl (t.foldl instructionCalls a) hNi hNt
            simp [hHt, hHe]
        | _ => rfl
      cases xs with
      | nil => rfl
      | cons hd tl =>
          have hNotHead : fn.name ∉ instructionCalls acc hd := by
            rw [List.foldl_cons] at hNot; exact hSub tl _ hNot
          have hRest : tcContainsDirectSelf fn tl = false :=
            ih (sizeOf tl) (by simp +arith) tl rfl (instructionCalls acc hd) (by rwa [← List.foldl_cons]) hNotHead
          have hHdF : tcInstrContainsDirectSelf fn hd = false :=
            hInstrFalse hd acc (by simp +arith) hNotHead hNotAcc
          cases hd with
          | call t =>
              cases t with
              | runtime _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
              | declaration callee =>
                  have hNe : callee ≠ fn.name := by
                    intro hEq; subst hEq; apply hNotHead
                    unfold instructionCalls; exact List.mem_cons_self
                  have hBNe : (callee == fn.name) = false := beq_false_of_ne hNe
                  cases tl with
                  | nil => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil => rw [tcContainsDirectSelf]; exact hBNe
                          | cons _ _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                      | localSet r1 =>
                          cases tl1 with
                          | nil => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil => rw [tcContainsDirectSelf]; simp [hBNe]
                                          | cons _ _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                                      | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                              | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                      | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
          | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]

theorem tailCall_rewriteFunction_eq_self_of_no_self_call
    (fn : Function) (hNoSelf : fn.name ∉ functionCalls fn []) :
    (TailCall.rewriteFunction fn).1 = fn := by
  unfold TailCall.rewriteFunction
  have hF : tcContainsDirectSelf fn fn.body = false :=
    tcContainsDirectSelf_false_of_no_self_call fn fn.body [] hNoSelf (by simp)
  simp [hF]

theorem foldl_instructionCalls_normRemap (g : Nat → Nat) (xs : List Instruction) :
    ∀ acc, (normRemapInstrs g xs).foldl instructionCalls acc = xs.foldl instructionCalls acc := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro acc
      cases xs with
      | nil => rfl
      | cons hd tl =>
          simp only [normRemapInstrs, List.foldl_cons]
          have hHd : instructionCalls acc (normRemapInstr g hd) = instructionCalls acc hd := by
            cases hd with
            | call _ => rfl
            | block _ b =>
                simp only [normRemapInstr, instructionCalls]
                exact ih (sizeOf b) (by simp +arith) b rfl acc
            | loop _ b =>
                simp only [normRemapInstr, instructionCalls]
                exact ih (sizeOf b) (by simp +arith) b rfl acc
            | ifElse t e =>
                simp only [normRemapInstr, instructionCalls]
                rw [ih (sizeOf t) (by simp +arith) t rfl acc,
                    ih (sizeOf e) (by simp +arith) e rfl _]
            | _ => simp [normRemapInstr, instructionCalls]
          rw [hHd]
          exact ih (sizeOf tl) (by simp +arith) tl rfl _

theorem functionCalls_of_normRemap_eq
    (f : Nat → Nat) (xs ys : List Instruction)
    (hNorm : normRemapInstrs id ys = normRemapInstrs f xs) :
    ∀ acc, ys.foldl instructionCalls acc = xs.foldl instructionCalls acc := by
  intro acc
  rw [← foldl_instructionCalls_normRemap id ys acc, hNorm, foldl_instructionCalls_normRemap f xs acc]

theorem allocator_tailCall_eq_self (frontIdx floorIdx : Nat) :
    (TailCall.rewriteFunction (ResidentAllocator.frontierFunction frontIdx)).1 =
      ResidentAllocator.frontierFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.setFrontierFunction frontIdx)).1 =
      ResidentAllocator.setFrontierFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.allocateFunction frontIdx)).1 =
      ResidentAllocator.allocateFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.recycleFunction frontIdx)).1 =
      ResidentAllocator.recycleFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.oomTrapFunction frontIdx)).1 =
      ResidentAllocator.oomTrapFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.rewindFunction frontIdx)).1 =
      ResidentAllocator.rewindFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.cacheAwareRewindFunction frontIdx floorIdx)).1 =
      ResidentAllocator.cacheAwareRewindFunction frontIdx floorIdx := by
  have hOf0 : ∀ (f0 f : Function) (g : Nat → Nat),
      f.name = f0.name →
      normRemapInstrs id f.body = normRemapInstrs g f0.body →
      decide (f0.name ∉ functionCalls f0 []) = true →
      (TailCall.rewriteFunction f).1 = f := by
    intro f0 f g hNm hNorm hDec
    apply tailCall_rewriteFunction_eq_self_of_no_self_call
    unfold functionCalls; rw [hNm, functionCalls_of_normRemap_eq g f0.body f.body hNorm []]
    exact of_decide_eq_true hDec
  refine ⟨
    hOf0 (ResidentAllocator.frontierFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.setFrontierFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.allocateFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.recycleFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.oomTrapFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.rewindFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.cacheAwareRewindFunction 0 1) _ (fun k => if k == 0 then frontIdx else floorIdx) rfl rfl (by decide +kernel)⟩

theorem panicReport_tailCall_eq_self (desc : ResidentPanicReport.Descriptor) :
    (TailCall.rewriteFunction (ResidentPanicReport.appendFunction desc)).1 =
      ResidentPanicReport.appendFunction desc ∧
    (TailCall.rewriteFunction (ResidentPanicReport.resetFunction desc)).1 =
      ResidentPanicReport.resetFunction desc := by
  constructor
  · apply tailCall_rewriteFunction_eq_self_of_no_self_call
    unfold functionCalls
    have hNorm : normRemapInstrs id (ResidentPanicReport.appendFunction desc).body =
        normRemapInstrs id (ResidentPanicReport.appendFunction floorReportDescriptor).body := rfl
    rw [functionCalls_of_normRemap_eq id _ _ hNorm []]
    exact of_decide_eq_true (by decide +kernel :
      decide (ResidentPanicReport.appendName ∉ functionCalls (ResidentPanicReport.appendFunction floorReportDescriptor) []) = true)
  · apply tailCall_rewriteFunction_eq_self_of_no_self_call
    unfold functionCalls
    have hNorm : normRemapInstrs id (ResidentPanicReport.resetFunction desc).body =
        normRemapInstrs id (ResidentPanicReport.resetFunction floorReportDescriptor).body := rfl
    rw [functionCalls_of_normRemap_eq id _ _ hNorm []]
    exact of_decide_eq_true (by decide +kernel :
      decide (ResidentPanicReport.resetName ∉ functionCalls (ResidentPanicReport.resetFunction floorReportDescriptor) []) = true)

theorem tcRewriteInstr_eq_match (fn : Function) (lbl : FVarId) (rst : List Instruction) :
    ∀ i : Instruction,
      tcRewriteInstr fn lbl rst i =
        match i with
        | .block l b =>
            let (b', c) := tcRewriteInstrs fn lbl rst b
            (.block l b', c)
        | .loop l b =>
            let (b', c) := tcRewriteInstrs fn lbl rst b
            (.loop l b', c)
        | .ifElse t e =>
            let (t', tc) := tcRewriteInstrs fn lbl rst t
            let (e', ec) := tcRewriteInstrs fn lbl rst e
            (.ifElse t' e', tc + ec)
        | other => (other, 0) := by
  intro i; cases i with
  | block _ _ => rw [tcRewriteInstr]
  | loop _ _ => rw [tcRewriteInstr]
  | ifElse _ _ => rw [tcRewriteInstr]
  | _ => rw [tcRewriteInstr] <;> simp

theorem tcRewriteInstrs_eq_match (fn : Function) (lbl : FVarId) (rst : List Instruction) :
    ∀ xs : List Instruction,
      tcRewriteInstrs fn lbl rst xs =
        match xs with
        | [.call (.declaration callee), .ret] =>
            if callee == fn.name then (rst, 1) else ([.call (.declaration callee), .ret], 0)
        | [.call (.declaration callee), .localSet result, .localGet returned, .ret] =>
            if callee == fn.name && (result.name == returned.name) && fn.results.size == 1 then
              (rst, 1)
            else
              ([.call (.declaration callee), .localSet result, .localGet returned, .ret], 0)
        | i :: rest =>
            let (i', ic) := tcRewriteInstr fn lbl rst i
            let (r', rc) := tcRewriteInstrs fn lbl rst rest
            (i' :: r', ic + rc)
        | [] => ([], 0) := by
  intro xs; cases xs with
  | nil => rw [tcRewriteInstrs]
  | cons a rest =>
      cases a with
      | call t =>
          cases t with
          | runtime _ => rw [tcRewriteInstrs] <;> simp
          | declaration c =>
              cases rest with
              | nil => rw [tcRewriteInstrs] <;> simp
              | cons b rest' =>
                  cases b with
                  | ret =>
                      cases rest' with
                      | nil => rw [tcRewriteInstrs]
                      | cons _ _ => rw [tcRewriteInstrs] <;> simp
                  | localSet r =>
                      cases rest' with
                      | nil => rw [tcRewriteInstrs] <;> simp
                      | cons x xs' =>
                          cases x with
                          | localGet r' =>
                              cases xs' with
                              | nil => rw [tcRewriteInstrs] <;> simp
                              | cons y ys' =>
                                  cases y with
                                  | ret =>
                                      cases ys' with
                                      | nil => rw [tcRewriteInstrs]; rfl
                                      | cons _ _ => rw [tcRewriteInstrs] <;> simp
                                  | _ => rw [tcRewriteInstrs] <;> simp
                          | _ => rw [tcRewriteInstrs] <;> simp
                  | _ => rw [tcRewriteInstrs] <;> simp
      | _ => rw [tcRewriteInstrs] <;> simp

theorem tcRewriteInstrs_preserves_noRt
    (fn : Function) (lbl : FVarId) (xs : List Instruction) :
    (∀ x ∈ xs, NoRuntimeOpInstr x) →
    ∀ y ∈ (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) xs).1, NoRuntimeOpInstr y := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hNR
      have hRestNR := (tcRestartInstrs_noGlobal_noRt fn lbl).2
      cases xs with
      | nil => intro y hy; rw [tcRewriteInstrs_eq_match] at hy; cases hy
      | cons hd tl =>
          have hSplit : ∀ (i : Instruction) (rest : List Instruction),
              sizeOf (i :: rest) = sizeOf (hd :: tl) →
              (∀ x ∈ i :: rest, NoRuntimeOpInstr x) →
              ∀ y ∈ (tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1 ::
                (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) rest).1, NoRuntimeOpInstr y := by
            intro i rest hEq hAll y hy
            rw [List.mem_cons] at hy
            rcases hy with rfl | hy
            · have hHi := hAll i List.mem_cons_self
              cases i with
              | block l b =>
                  rw [tcRewriteInstr_eq_match]; simp only [NoRuntimeOpInstr] at hHi ⊢
                  intro z hz; exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hHi z hz
              | loop l b =>
                  rw [tcRewriteInstr_eq_match]; simp only [NoRuntimeOpInstr] at hHi ⊢
                  intro z hz; exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hHi z hz
              | ifElse t e =>
                  rw [tcRewriteInstr_eq_match]; simp only [NoRuntimeOpInstr] at hHi ⊢
                  exact ⟨fun z hz => ih (sizeOf t) (by simp +arith at hEq ⊢; omega) t rfl hHi.1 z hz,
                    fun z hz => ih (sizeOf e) (by simp +arith at hEq ⊢; omega) e rfl hHi.2 z hz⟩
              | _ => rw [tcRewriteInstr_eq_match]; exact hHi
            · exact ih (sizeOf rest) (by simp +arith at hEq ⊢; omega) rest rfl
                (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) y hy
          rw [tcRewriteInstrs_eq_match]
          cases hd with
          | call t =>
              cases t with
              | runtime _ => exact absurd (hNR _ List.mem_cons_self) (by simp [NoRuntimeOpInstr])
              | declaration callee =>
                  cases tl with
                  | nil => exact hSplit _ _ rfl hNR
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil =>
                              by_cases hC : (callee == fn.name) = true
                              · simp only [hC, ↓reduceIte]; exact hRestNR
                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]; exact hNR
                          | cons _ _ => exact hSplit _ _ rfl hNR
                      | localSet r1 =>
                          cases tl1 with
                          | nil => exact hSplit _ _ rfl hNR
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => exact hSplit _ _ rfl hNR
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil =>
                                              by_cases hC : (callee == fn.name && (r1.name == r2.name) && fn.results.size == 1) = true
                                              · simp only [hC, ↓reduceIte]; exact hRestNR
                                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]; exact hNR
                                          | cons _ _ => exact hSplit _ _ rfl hNR
                                      | _ => exact hSplit _ _ rfl hNR
                              | _ => exact hSplit _ _ rfl hNR
                      | _ => exact hSplit _ _ rfl hNR
          | _ => exact hSplit _ _ rfl hNR

theorem tailCall_preserves_noRuntimeOp (fn : Function)
    (hNR : ∀ x ∈ fn.body, NoRuntimeOpInstr x) :
    ∀ x ∈ (TailCall.rewriteFunction fn).1.body, NoRuntimeOpInstr x := by
  unfold TailCall.rewriteFunction
  split
  · exact hNR
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    simp only [NoRuntimeOpInstr]
    intro y hy
    split at hy
    · rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact tcRewriteInstrs_preserves_noRt fn _ fn.body hNR y hy
      · simp [NoRuntimeOpInstr]
    · exact tcRewriteInstrs_preserves_noRt fn _ fn.body hNR y hy

theorem tcRewriteInstrs_preserves_nonSelfCalls
    (fn : Function) (lbl : FVarId) (xs : List Instruction) :
    ∀ (c : Name), c ≠ fn.name →
    ∀ acc1 acc2, (∀ x, x ∈ acc1 → x ≠ fn.name → x ∈ acc2) →
    c ∈ xs.foldl instructionCalls acc1 →
    c ∈ (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) xs).1.foldl instructionCalls acc2 := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro c hNe acc1 acc2 hSub hIn
      have hMonoAcc : ∀ (ls : List Instruction) (s : List Name),
          c ∈ s → c ∈ ls.foldl instructionCalls s := by
        intro ls; induction ls with | nil => intro _ h; exact h | cons u vs ihM => intro s hs; exact ihM _ (instructionCalls_mono s u _ hs)
      have hStepRec : ∀ (i : Instruction) (rest : List Instruction),
          sizeOf (i :: rest) = sizeOf xs →
          c ∈ (i :: rest).foldl instructionCalls acc1 →
          c ∈ ((tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1 ::
            (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) rest).1).foldl instructionCalls acc2 := by
        intro i rest hEq hInL
        rw [List.foldl_cons] at hInL ⊢
        apply ih (sizeOf rest) (by simp +arith at hEq ⊢; omega) rest rfl c hNe
          (instructionCalls acc1 i) (instructionCalls acc2 (tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1)
          (fun x hx hXNe => by
            cases i with
            | call t =>
                rw [tcRewriteInstr_eq_match]; cases t with
                | runtime _ => unfold instructionCalls at hx ⊢; exact hSub x hx hXNe
                | declaration d =>
                    unfold instructionCalls at hx ⊢; rw [List.mem_cons] at hx ⊢
                    rcases hx with rfl | hx
                    · exact Or.inl rfl
                    · exact Or.inr (hSub x hx hXNe)
            | block l b =>
                rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢
                exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl x hXNe acc1 acc2 hSub hx
            | loop l b =>
                rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢
                exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl x hXNe acc1 acc2 hSub hx
            | ifElse t e =>
                rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢
                exact ih (sizeOf e) (by simp +arith at hEq ⊢; omega) e rfl x hXNe
                  (t.foldl instructionCalls acc1) _
                  (fun y hy hYNe => ih (sizeOf t) (by simp +arith at hEq ⊢; omega) t rfl y hYNe acc1 acc2 hSub hy) hx
            | _ => rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢; exact hSub x hx hXNe)
          hInL
      cases xs with
      | nil => rw [tcRewriteInstrs_eq_match]; exact hSub c hIn hNe
      | cons hd tl =>
          rw [tcRewriteInstrs_eq_match]
          cases hd with
          | call t =>
              cases t with
              | runtime _ => exact hStepRec _ _ rfl hIn
              | declaration callee =>
                  cases tl with
                  | nil => exact hStepRec _ _ rfl hIn
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil =>
                              by_cases hEq : (callee == fn.name) = true
                              · simp only [hEq, ↓reduceIte]
                                have hCalEq := beq_iff_eq.mp hEq
                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn
                                rcases hIn with rfl | hIn
                                · exact absurd hCalEq hNe
                                · exact hMonoAcc _ _ (hSub c hIn hNe)
                              · simp only [Bool.eq_false_iff.mpr hEq, Bool.false_eq_true, ↓reduceIte]
                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn ⊢
                                rcases hIn with rfl | hIn
                                · exact Or.inl rfl
                                · exact Or.inr (hSub c hIn hNe)
                          | cons _ _ => exact hStepRec _ _ rfl hIn
                      | localSet r1 =>
                          cases tl1 with
                          | nil => exact hStepRec _ _ rfl hIn
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => exact hStepRec _ _ rfl hIn
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil =>
                                              by_cases hCond : (callee == fn.name && (r1.name == r2.name) && fn.results.size == 1) = true
                                              · simp only [hCond, ↓reduceIte]
                                                have hCalEq : callee = fn.name := by
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1
                                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn
                                                rcases hIn with rfl | hIn
                                                · exact absurd hCalEq hNe
                                                · exact hMonoAcc _ _ (hSub c hIn hNe)
                                              · simp only [Bool.eq_false_iff.mpr hCond, Bool.false_eq_true, ↓reduceIte]
                                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn ⊢
                                                rcases hIn with rfl | hIn
                                                · exact Or.inl rfl
                                                · exact Or.inr (hSub c hIn hNe)
                                          | cons _ _ => exact hStepRec _ _ rfl hIn
                                      | _ => exact hStepRec _ _ rfl hIn
                              | _ => exact hStepRec _ _ rfl hIn
                      | _ => exact hStepRec _ _ rfl hIn
          | _ => exact hStepRec _ _ rfl hIn

theorem tcRewriteInstrs_preserves_cacheGlobalBacked
    (m : Fir.Wasm.Module) (fn : Function) (lbl : FVarId) (calls1 calls2 : List Name)
    (hCalls : ∀ c ∈ calls1, c ≠ fn.name → c ∈ calls2)
    (xs : List Instruction) :
    CacheGlobalIndicesBackedInInstrs m fn.name calls1 xs →
    CacheGlobalIndicesBackedInInstrs m fn.name calls2
      (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) xs).1 := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hB
      have hRestBacked : CacheGlobalIndicesBackedInInstrs m fn.name calls2 (tcRestartInstrs fn lbl) :=
        cacheGlobalBacked_of_noCacheGlobal m fn.name calls2 _
          (noCacheGlobal_of_noGlobalAccess m.cacheGlobalCount _ (List.all_eq_true.mpr (tcRestartInstrs_noGlobal_noRt fn lbl).1))
      have hMonoItem : ∀ (g : Nat),
          (g < m.cacheGlobalCount → ∃ nm, m.initializers[g / 2]? = some nm ∧ (fn.name = nm ∨ nm ∈ calls1)) →
          (g < m.cacheGlobalCount → ∃ nm, m.initializers[g / 2]? = some nm ∧ (fn.name = nm ∨ nm ∈ calls2)) := by
        intro g h hg; obtain ⟨nm, hI, hOr⟩ := h hg
        refine ⟨nm, hI, ?_⟩
        rcases hOr with rfl | hC
        · exact Or.inl rfl
        · by_cases hEq : fn.name = nm
          · exact Or.inl hEq
          · exact Or.inr (hCalls nm hC (Ne.symm hEq))
      have hStepRec : ∀ (i : Instruction) (rest : List Instruction),
          sizeOf (i :: rest) = sizeOf xs →
          CacheGlobalIndicesBackedInInstrs m fn.name calls1 (i :: rest) →
          CacheGlobalIndicesBackedInInstrs m fn.name calls2
            ((tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1 ::
              (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) rest).1) := by
        intro i rest hEq hAll
        unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
        refine ⟨?_, ih (sizeOf rest) (by simp +arith at hEq ⊢; omega) rest rfl hAll.2⟩
        cases i with
        | globalGet g k => rw [tcRewriteInstr_eq_match]; exact hMonoItem g hAll.1
        | globalSet g k => rw [tcRewriteInstr_eq_match]; exact hMonoItem g hAll.1
        | block l b =>
            rw [tcRewriteInstr_eq_match]
            exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hAll.1
        | loop l b =>
            rw [tcRewriteInstr_eq_match]
            exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hAll.1
        | ifElse t e =>
            rw [tcRewriteInstr_eq_match]
            exact ⟨ih (sizeOf t) (by simp +arith at hEq ⊢; omega) t rfl hAll.1.1,
              ih (sizeOf e) (by simp +arith at hEq ⊢; omega) e rfl hAll.1.2⟩
        | _ => rw [tcRewriteInstr_eq_match]; trivial
      cases xs with
      | nil => rw [tcRewriteInstrs_eq_match]; simp [CacheGlobalIndicesBackedInInstrs]
      | cons hd tl =>
          rw [tcRewriteInstrs_eq_match]
          cases hd with
          | call t =>
              cases t with
              | runtime _ => exact hStepRec _ _ rfl hB
              | declaration callee =>
                  cases tl with
                  | nil => exact hStepRec _ _ rfl hB
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil =>
                              by_cases hC : (callee == fn.name) = true
                              · simp only [hC, ↓reduceIte]; exact hRestBacked
                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                                simp only [CacheGlobalIndicesBackedInInstrs]; exact ⟨trivial, trivial, trivial⟩
                          | cons _ _ => exact hStepRec _ _ rfl hB
                      | localSet r1 =>
                          cases tl1 with
                          | nil => exact hStepRec _ _ rfl hB
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => exact hStepRec _ _ rfl hB
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil =>
                                              by_cases hC : (callee == fn.name && (r1.name == r2.name) && fn.results.size == 1) = true
                                              · simp only [hC, ↓reduceIte]; exact hRestBacked
                                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                                                simp only [CacheGlobalIndicesBackedInInstrs]
                                                exact ⟨trivial, trivial, trivial, trivial, trivial⟩
                                          | cons _ _ => exact hStepRec _ _ rfl hB
                                      | _ => exact hStepRec _ _ rfl hB
                              | _ => exact hStepRec _ _ rfl hB
                      | _ => exact hStepRec _ _ rfl hB
          | _ => exact hStepRec _ _ rfl hB

theorem tailCall_rewriteFunction_preserves_cacheGlobalBacked
    (m : Fir.Wasm.Module) (fn : Function)
    (hB : CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) fn.body) :
    CacheGlobalIndicesBackedInInstrs m (TailCall.rewriteFunction fn).1.name
      (functionCalls (TailCall.rewriteFunction fn).1 []) (TailCall.rewriteFunction fn).1.body := by
  unfold TailCall.rewriteFunction
  split
  · exact hB
  · dsimp only
    cases hFT : tcBodyFallsThrough fn with
    | true =>
        simp only [hFT, ↓reduceIte]
        have hCalls : ∀ c ∈ functionCalls fn [], c ≠ fn.name →
            c ∈ functionCalls { fn with body := [.loop (tcFreshLoopLabel fn)
              ((tcRewriteInstrs fn (tcFreshLoopLabel fn) (tcRestartInstrs fn (tcFreshLoopLabel fn)) fn.body).1 ++ [.ret])] } [] := by
          intro c hc hNe
          unfold functionCalls; simp only [List.foldl_cons, List.foldl_nil, instructionCalls]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; unfold instructionCalls
          exact tcRewriteInstrs_preserves_nonSelfCalls fn (tcFreshLoopLabel fn) fn.body c hNe [] [] (fun _ h _ => h) hc
        simp only [CacheGlobalIndicesBackedInInstrs]
        refine ⟨?_, trivial⟩
        have hMain := tcRewriteInstrs_preserves_cacheGlobalBacked m fn (tcFreshLoopLabel fn)
          (functionCalls fn []) _ hCalls fn.body hB
        exact cacheGlobalBacked_append hMain (by simp [CacheGlobalIndicesBackedInInstrs])
    | false =>
        simp only [hFT, Bool.false_eq_true, ↓reduceIte]
        have hCalls : ∀ c ∈ functionCalls fn [], c ≠ fn.name →
            c ∈ functionCalls { fn with body := [.loop (tcFreshLoopLabel fn)
              (tcRewriteInstrs fn (tcFreshLoopLabel fn) (tcRestartInstrs fn (tcFreshLoopLabel fn)) fn.body).1] } [] := by
          intro c hc hNe
          unfold functionCalls; simp only [List.foldl_cons, List.foldl_nil, instructionCalls]
          exact tcRewriteInstrs_preserves_nonSelfCalls fn (tcFreshLoopLabel fn) fn.body c hNe [] [] (fun _ h _ => h) hc
        simp only [CacheGlobalIndicesBackedInInstrs]
        refine ⟨?_, trivial⟩
        exact tcRewriteInstrs_preserves_cacheGlobalBacked m fn (tcFreshLoopLabel fn)
          (functionCalls fn []) _ hCalls fn.body hB

/-- Phase D.1: `rlHelperTailCalls sources m4` succeeds and preserves `validateModule`,
`CacheGlobalsBacked`, zero imports, zero runtime ops, all functions `< sources` verbatim,
and all 6 allocator functions verbatim (including `cacheAwareRewindFunction`). -/
theorem helperTailCalls_ok_of_post_plan2
    (m4 : Fir.Wasm.Module) (sources : Nat)
    (hVal : validateModule m4 = .ok ())
    (hCache : CacheGlobalsBacked m4)
    (hMem : m4.memory = some ResidentRuntime.residentMemory)
    (hNoImp : m4.imports = #[])
    (hNoRt : m4.runtimeOperations = #[])
    (hFamFns : ∀ fn ∈ m4.functions.toList, coreFamilyOfName fn.name ≤ 19) :
    let m5 := rlHelperTailCalls sources m4
    validateModule m5 = .ok () ∧
    CacheGlobalsBacked m5 ∧
    m5.memory = some ResidentRuntime.residentMemory ∧
    m5.imports = #[] ∧
    m5.runtimeOperations = #[] ∧
    m5.exports = m4.exports ∧
    m5.globals = m4.globals ∧
    m5.initializers = m4.initializers ∧
    m5.closureDispatch = m4.closureDispatch ∧
    m5.closureDescriptors = m4.closureDescriptors ∧
    m5.dataSegments = m4.dataSegments ∧
    m5.functions.size = m4.functions.size ∧
    (∀ i (h1 : i < m4.functions.size) (h2 : i < m5.functions.size),
      m5.functions[i].name = m4.functions[i].name ∧
      m5.functions[i].params = m4.functions[i].params ∧
      m5.functions[i].results = m4.functions[i].results ∧
      (i < sources → m5.functions[i] = m4.functions[i]) ∧
      ((TailCall.rewriteFunction m4.functions[i]).1 = m4.functions[i] → m5.functions[i] = m4.functions[i])) ∧
    (∀ fn ∈ m5.functions.toList, coreFamilyOfName fn.name ≤ 19) := by
  intro m5
  have hParts4 := ecValidateModuleParts hVal
  have hFacts4 : ModuleShapeFacts m4 := (moduleShapeFacts_iff m4).mp hParts4.1
  have hAt : ∀ i (h1 : i < m4.functions.size) (h2 : i < m5.functions.size),
      m5.functions[i] = if i < sources then m4.functions[i] else (TailCall.rewriteFunction m4.functions[i]).1 := by
    intro i h1 h2; simp only [m5, rlHelperTailCalls, Array.getElem_mapIdx]
  have hShapeAt : ∀ i (h1 : i < m4.functions.size) (h2 : i < m5.functions.size),
      m5.functions[i].name = m4.functions[i].name ∧
      m5.functions[i].params = m4.functions[i].params ∧
      m5.functions[i].results = m4.functions[i].results ∧
      (i < sources → m5.functions[i] = m4.functions[i]) ∧
      ((TailCall.rewriteFunction m4.functions[i]).1 = m4.functions[i] → m5.functions[i] = m4.functions[i]) := by
    intro i h1 h2; rw [hAt i h1 h2]
    have hTC := Coverage.tailCall_rewrite_preserves_shape m4.functions[i]
    by_cases hLt : i < sources
    · simp [hLt]
    · simp only [hLt, ↓reduceIte]
      exact ⟨hTC.1, hTC.2.1, hTC.2.2.1, False.elim, fun h => h⟩
  have hM5Sz : m5.functions.size = m4.functions.size := by simp [m5, rlHelperTailCalls]
  have hM5Names : m5.functions.map (·.name) = m4.functions.map (·.name) := by
    apply Array.ext (by simp [hM5Sz]); intro i h1 h2
    have h1' : i < m4.functions.size := by simpa [hM5Sz] using h1
    simp only [Array.getElem_map]; exact (hShapeAt i h1' (hM5Sz ▸ h1')).1
  have hM5NoRt : collectRuntimeOps m5.functions = #[] := by
    apply collectRuntimeOps_empty_of_noRuntimeOp
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have h1 : i < m4.functions.size := hM5Sz ▸ hi
    have hNR4 : ∀ x ∈ m4.functions[i].body, NoRuntimeOpInstr x := by
      intro x hx; apply noRuntimeOp_of_forall_not_hasRuntimeOp x
      intro op hOp
      have hCov := (runtimeOperationsValid_iff m4 m4.checkIndex.callSignature? m4.runtimeOperations (collectRuntimeOps m4.functions)).mp hFacts4.rtOpsCover
      have hIn := hCov.1 op (Array.mem_toList_iff.mp (((collectRuntimeOps_nodup_and_mem m4.functions).2 op).mpr
        ⟨m4.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem h1), x, hx, hOp⟩))
      rw [hNoRt] at hIn; simp at hIn
    rw [hAt i h1 hi]; split
    · exact hNR4
    · exact tailCall_preserves_noRuntimeOp m4.functions[i] hNR4
  have hM5Find : ∀ nm, (m5.functions.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) =
      (m4.functions.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) := by
    intro nm
    have go : ∀ (k : Nat), k ≤ m4.functions.size →
        (m5.functions.toList.drop k |>.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) =
        (m4.functions.toList.drop k |>.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) := by
      intro k hk
      induction hRem : m4.functions.size - k generalizing k with
      | zero =>
          have hEq : k = m4.functions.size := by omega
          subst hEq; simp [List.drop_eq_nil_of_le, hM5Sz]
      | succ r ih =>
          have hK : k < m4.functions.size := by omega
          have hK5 : k < m5.functions.size := hM5Sz ▸ hK
          rw [List.drop_eq_getElem_cons (l := m5.functions.toList) (by simpa using hK5),
            List.drop_eq_getElem_cons (l := m4.functions.toList) (by simpa using hK)]
          simp only [List.find?_cons, Array.getElem_toList]
          have hSh := hShapeAt k hK hK5
          rw [hSh.1]
          cases (m4.functions[k].name == nm) with
          | true => simp [hSh.1, hSh.2.1, hSh.2.2.1]
          | false => exact ih (k + 1) (by omega) (by omega)
    simpa [← Array.find?_toList] using go 0 (Nat.zero_le _)
  have hM5CallSigEq : ∀ t, m5.callSignature? t = m4.callSignature? t := by
    intro t
    cases t with
    | runtime op => rfl
    | declaration nm =>
        have hF := hM5Find nm
        have hM5Imp : m5.imports = #[] := hNoImp
        unfold Module.callSignature?; simp only [hM5Imp, hNoImp, Array.find?_empty]
        cases h1 : m5.functions.find? (·.name == nm) with
        | none =>
            cases h2 : m4.functions.find? (·.name == nm) with
            | none => rfl
            | some _ => rw [h1, h2] at hF; cases hF
        | some f1 =>
            cases h2 : m4.functions.find? (·.name == nm) with
            | none => rw [h1, h2] at hF; cases hF
            | some f2 =>
                rw [h1, h2] at hF; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hF
                simp [Function.signature, hF.2.1, hF.2.2]
  have hM5CheckIdx : m5.checkIndex = m4.checkIndex := by
    have hFnFoldEq : ∀ (acc : Std.HashMap Name Signature),
        m5.functions.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc =
        m4.functions.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc := by
      intro acc
      have go : ∀ (k : Nat) (acc : Std.HashMap Name Signature), k ≤ m4.functions.size →
          (m5.functions.toList.drop k).foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc =
          (m4.functions.toList.drop k).foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc := by
        intro k acc hk
        induction hRem : m4.functions.size - k generalizing k acc with
        | zero =>
            have hEq : k = m4.functions.size := by omega
            subst hEq; simp [List.drop_eq_nil_of_le, hM5Sz]
        | succ r ih =>
            have hK : k < m4.functions.size := by omega
            have hK5 : k < m5.functions.size := hM5Sz ▸ hK
            rw [List.drop_eq_getElem_cons (l := m5.functions.toList) (by simpa using hK5),
              List.drop_eq_getElem_cons (l := m4.functions.toList) (by simpa using hK)]
            simp only [List.foldl_cons, Array.getElem_toList]
            have hSh := hShapeAt k hK hK5
            have hSig : m5.functions[k].signature = m4.functions[k].signature := by simp [Function.signature, hSh.2.1, hSh.2.2.1]
            rw [hSh.1, hSig]
            exact ih (k + 1) _ (by omega) (by omega)
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      simpa using go 0 acc (Nat.zero_le _)
    have hG : m5.globalKinds = m4.globalKinds := by
      unfold Module.globalKinds Module.cacheGlobalKinds
      congr 1; congr 1; funext kinds nm; rw [hM5CallSigEq]
    unfold Module.checkIndex
    have hImpEq : m5.imports = m4.imports := rfl
    have hRtEq : m5.runtimeOperations = m4.runtimeOperations := rfl
    have hSzSum : m4.imports.size + m5.functions.size = m4.imports.size + m4.functions.size := by rw [hM5Sz]
    simp only [hG, hImpEq, hRtEq, hSzSum]
    congr 1
    exact hFnFoldEq _
  have hM5Lazy : m5.lazyCacheInitializersValid = m4.lazyCacheInitializersValid := by
    unfold Module.lazyCacheInitializersValid
    congr 1; congr 1; funext init; rw [hM5CallSigEq]
  have hM5Shape : validateModuleShapeWithIndex m5.checkIndex m5 = .ok () := by
    apply (moduleShapeFacts_iff m5).mpr
    refine ⟨by rw [hM5Names]; exact hFacts4.fnNamesNodup,
      hFacts4.closureDispatchNodup, hFacts4.closureDescriptorsNodup,
      hFacts4.rtOpsClosures, runtimeOperationsValid_of_cover _ _ _ _ (by have hM5Rt : m5.runtimeOperations = #[] := hNoRt; rw [runtimeOperationsCover_iff]; intro op; simp [hM5Rt, hM5NoRt]),
      hFacts4.rtOpsValid, hFacts4.importPrefixValid, hFacts4.importKeysNodup, hFacts4.importNamesNodup,
      by have hI5 : m5.imports = #[] := hNoImp
         rw [hI5, Array.filterMap_empty, Array.empty_append, hM5Names]
         simpa [hNoImp, Array.filterMap_empty] using hFacts4.declNamesNodup,
      hFacts4.exportsNodup, by rw [hM5Names]; exact hFacts4.exportsInFns,
      hFacts4.noDataWithoutMem, hFacts4.memValid, hFacts4.initializersNodup,
      by intro init hInit; rw [hM5CheckIdx]; exact hFacts4.initializersValid init hInit,
      hFacts4.globalsValid⟩
  have hM5FnsVal : ∀ fn ∈ m5.functions.toList, validateFunctionWithIndex m5.checkIndex m5 fn = .ok () := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h1 : i < m4.functions.size := hM5Sz ▸ hi
    have hTransfer : ∀ g : Function, validateFunctionWithIndex m4.checkIndex m4 g = .ok () →
        validateFunctionWithIndex m5.checkIndex m5 g = .ok () := by
      intro g hV
      rw [hM5CheckIdx]
      unfold validateFunctionWithIndex at hV ⊢
      simp only [Bind.bind, Except.bind] at hV ⊢
      cases hLD : firstDuplicateIndexed? ((g.params ++ g.locals).map (·.fst)) with
      | some _ => rw [hLD] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
      | none =>
          rw [hLD] at hV; dsimp only at hV ⊢
          cases hLab : firstDuplicateIndexed? (collectLabels g.body).toArray with
          | some _ => rw [hLab] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
          | none =>
              rw [hLab] at hV; dsimp only at hV ⊢
              cases hC : checkInstructions (validationContext m4.checkIndex m4 g) (some []) g.body with
              | error _ => rw [hC] at hV; cases hV
              | ok flow =>
                  have hC2 := checkInstructions_mono
                    (ctx1 := validationContext m4.checkIndex m4 g)
                    (ctx2 := validationContext m4.checkIndex m5 g)
                    rfl ⟨rfl, rfl⟩ rfl (fun h => h)
                    (fun _ _ h => h) (fun _ _ h => h) hC
                  rw [hC] at hV; rw [hC2]; exact hV
    apply hTransfer
    rw [hAt i h1 hi]
    split
    · exact validateFunction_ok_of_validateModule m4 m4.functions[i] hVal (Array.getElem_mem_toList h1)
    · exact TailCall.validateFunction_rewriteFunction m4 m4.functions[i] (Array.getElem_mem_toList h1) hVal
  have hM5Val : validateModule m5 = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hM5Shape]
    have hInitOk : validateLazyCacheInitializers m5 = .ok () := by
      unfold validateLazyCacheInitializers; rw [hM5Lazy, hParts4.2.1]; rfl
    rw [hInitOk]; dsimp only
    have hGo : ∀ (xs : List Function),
        (∀ fn ∈ xs, validateFunctionWithIndex m5.checkIndex m5 fn = .ok ()) →
        xs.foldlM (fun _ fn => validateFunctionWithIndex m5.checkIndex m5 fn) PUnit.unit = .ok PUnit.unit := by
      intro xs hX; induction xs with
      | nil => rfl
      | cons a tl ih =>
          rw [List.foldlM_cons, hX a List.mem_cons_self]
          exact ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
    simpa [Array.forM, Array.foldlM_toList] using hGo m5.functions.toList hM5FnsVal
  have hM5Cache : CacheGlobalsBacked m5 := by
    have hCacheBridge : ∀ fnName calls xs,
        CacheGlobalIndicesBackedInInstrs m4 fnName calls xs →
        CacheGlobalIndicesBackedInInstrs m5 fnName calls xs := by
      intro fnName calls xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; cases xs with
          | nil => intro _; simp [CacheGlobalIndicesBackedInInstrs]
          | cons hd tl =>
              intro hAll
              unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
              refine ⟨?_, ih (sizeOf tl) (by simp +arith) tl rfl hAll.2⟩
              cases hd with
              | globalGet _ _ | globalSet _ _ => exact hAll.1
              | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hAll.1
              | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hAll.1.1, ih (sizeOf e) (by simp +arith) e rfl hAll.1.2⟩
              | _ => trivial
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hfn
    have h1 : i < m4.functions.size := hM5Sz ▸ hi
    have hB4 := hCache m4.functions[i] (Array.getElem_mem h1)
    rw [hAt i h1 hi]; split
    · exact hCacheBridge _ _ _ hB4
    · exact hCacheBridge _ _ _ (tailCall_rewriteFunction_preserves_cacheGlobalBacked m4 m4.functions[i] hB4)
  refine ⟨hM5Val, hM5Cache, hMem, hNoImp, hNoRt, rfl, rfl, rfl, rfl, rfl, rfl, hM5Sz, hShapeAt, ?_⟩
  intro fn hfn
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
  have h1 : i < m4.functions.size := hM5Sz ▸ hi
  rw [(hShapeAt i h1 hi).1]
  exact hFamFns m4.functions[i] (Array.getElem_mem_toList h1)

end Fir.Compiler.LinkCoverageGeneral
