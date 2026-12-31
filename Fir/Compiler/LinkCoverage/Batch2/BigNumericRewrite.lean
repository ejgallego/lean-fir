import Fir.Compiler.LinkCoverage.Batch2.PlanTwoHelpers

/-! The big number rewrite leaves other functions alone. -/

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

theorem rbn_targets_fam16 :
    ∀ r ∈ rbnIntRew.toList, ∃ nm, r.target = .declaration nm ∧ coreFamilyOfName nm = 16 := by
  rw [rbnIntRew_eq_lit]
  have hAll : (rbnIntRewLit.toList.all fun r =>
      match r.target with
      | .declaration nm => coreFamilyOfName nm == 16
      | .runtime _ => false) = true := by decide +kernel
  intro r hr
  have h := List.all_eq_true.mp hAll r hr
  cases hT : r.target with
  | runtime _ => rw [hT] at h; cases h
  | declaration nm => rw [hT] at h; exact ⟨nm, rfl, beq_iff_eq.mp h⟩

theorem rbn_replacementNames_none_of_ne16 (n : Name) (hNe : coreFamilyOfName n ≠ 16) :
    rbnReplLookup n = n := by
  have hPairs : ∀ p ∈ rbnReplPairsLit, coreFamilyOfName p.1 = 16 := by
    have hAll : (rbnReplPairsLit.all fun p => coreFamilyOfName p.1 == 16) = true := by decide +kernel
    intro p hp; exact beq_iff_eq.mp (List.all_eq_true.mp hAll p hp)
  unfold rbnReplLookup
  cases hF : rbnReplPairsLit.find? (·.1 == n) with
  | none => rfl
  | some p =>
      have hMem := List.mem_of_find?_eq_some hF
      have hEq : p.1 = n := beq_iff_eq.mp (List.find?_some (p := fun x : Name × Name => x.1 == n) hF)
      exact absurd (hEq ▸ hPairs p hMem) hNe

theorem rbn_rewrites_id_of_no_fam16_instrs (xs : List Instruction)
    (hNo16 : ∀ c ∈ xs.foldl instructionCalls [], coreFamilyOfName c ≠ 16) :
    (∀ r ∈ rbnIntRew.toList, xs.any (rcsInstructionCalls r.target) = false) ∧
    rcsRewriteInstrs rbnIntRew xs = xs ∧
    xs.map (rbnRewriteInstr rbnReplacementNames) = xs := by
  have hCallsFalse : ∀ (r : ResidentCallSite.Rewrite), r ∈ rbnIntRew.toList →
      ∀ (l : List Instruction), (∀ c ∈ l.foldl instructionCalls [], coreFamilyOfName c ≠ 16) →
      l.any (rcsInstructionCalls r.target) = false := by
    intro r hr l
    obtain ⟨nm, hT, h16⟩ := rbn_targets_fam16 r hr
    rw [hT]
    induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ sz ih =>
        subst hSz; intro hL
        cases l with
        | nil => rfl
        | cons hd tl =>
            have hHead : ∀ c ∈ instructionCalls [] hd, coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
            have hTail : ∀ c ∈ tl.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
            simp only [List.any_cons, ih (sizeOf tl) (by simp +arith) tl rfl hTail, Bool.or_false]
            cases hd with
            | call t =>
                cases t with
                | runtime _ => unfold rcsInstructionCalls; rfl
                | declaration d =>
                    unfold rcsInstructionCalls
                    have hNe : d ≠ nm := fun hEq => hHead d (by simp [instructionCalls]) (hEq ▸ h16)
                    simp [beq_false_of_ne hNe, hNe]
            | block _ b | loop _ b =>
                unfold rcsInstructionCalls
                exact ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)
            | ifElse t e =>
                unfold rcsInstructionCalls
                have hT' : ∀ c ∈ t.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
                have hE' : ∀ c ∈ e.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
                simp [ih (sizeOf t) (by simp +arith) t rfl hT', ih (sizeOf e) (by simp +arith) e rfl hE']
            | _ => unfold rcsInstructionCalls; rfl
  have hRcsId : ∀ (l : List Instruction), (∀ c ∈ l.foldl instructionCalls [], coreFamilyOfName c ≠ 16) →
      rcsRewriteInstrs rbnIntRew l = l := by
    intro l; induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ sz ih =>
        subst hSz; intro hL
        cases l with
        | nil => unfold rcsRewriteInstrs; rfl
        | cons hd tl =>
            have hHead : ∀ c ∈ instructionCalls [] hd, coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
            have hTail : ∀ c ∈ tl.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
            have hSp : rcsRewriteInstrs rbnIntRew (hd :: tl) =
                rcsRewriteInstr rbnIntRew hd ++ rcsRewriteInstrs rbnIntRew tl := by
              unfold rcsRewriteInstrs; rw [List.flatMap_cons]
            rw [hSp, ih (sizeOf tl) (by simp +arith) tl rfl hTail]
            have hHd : rcsRewriteInstr rbnIntRew hd = [hd] := by
              cases hd with
              | call t =>
                  unfold rcsRewriteInstr
                  cases t with
                  | runtime op =>
                      have hF : rbnIntRew.find? (fun r => r.target == .runtime op) = none := by
                        rw [← Array.find?_toList, List.find?_eq_none]
                        intro r hr; obtain ⟨nm, hT, _⟩ := rbn_targets_fam16 r hr; rw [hT]
                        intro hEq; have := beq_iff_eq.mp hEq; cases this
                      rw [hF]
                  | declaration d =>
                      have hF : rbnIntRew.find? (fun r => r.target == .declaration d) = none := by
                        rw [← Array.find?_toList, List.find?_eq_none]
                        intro r hr; obtain ⟨nm, hT, h16⟩ := rbn_targets_fam16 r hr
                        rw [hT]; intro hEq
                        have hDeq : nm = d := by injection (beq_iff_eq.mp hEq)
                        exact hHead d (by simp [instructionCalls]) (hDeq ▸ h16)
                      rw [hF]
              | block lbl b =>
                  unfold rcsRewriteInstr
                  rw [ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
              | loop lbl b =>
                  unfold rcsRewriteInstr
                  rw [ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
              | ifElse t e =>
                  unfold rcsRewriteInstr
                  have hT' : ∀ c ∈ t.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                    hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
                  have hE' : ∀ c ∈ e.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                    hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
                  rw [ih (sizeOf t) (by simp +arith) t rfl hT', ih (sizeOf e) (by simp +arith) e rfl hE']
              | _ => unfold rcsRewriteInstr; rfl
            rw [hHd]; rfl
  have hMapId : ∀ (l : List Instruction), (∀ c ∈ l.foldl instructionCalls [], coreFamilyOfName c ≠ 16) →
      l.map (rbnRewriteInstr rbnReplacementNames) = l := by
    intro l; induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ sz ih =>
        subst hSz; intro hL
        cases l with
        | nil => rfl
        | cons hd tl =>
            have hHead : ∀ c ∈ instructionCalls [] hd, coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
            have hTail : ∀ c ∈ tl.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
            rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl hTail]
            congr 1
            cases hd with
            | call t =>
                cases t with
                | runtime op => unfold rbnRewriteInstr Instruction.mapCalls; rfl
                | declaration d =>
                    unfold rbnRewriteInstr Instruction.mapCalls
                    rw [rbnReplLookup_eq_getD, rbn_replacementNames_none_of_ne16 d (hHead d (by simp [instructionCalls]))]
            | block lbl b =>
                unfold rbnRewriteInstr Instruction.mapCalls
                rw [show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) b =
                  b.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
            | loop lbl b =>
                unfold rbnRewriteInstr Instruction.mapCalls
                rw [show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) b =
                  b.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
            | ifElse t e =>
                unfold rbnRewriteInstr Instruction.mapCalls
                have hT' : ∀ c ∈ t.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
                have hE' : ∀ c ∈ e.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
                rw [show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) t =
                  t.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) e =
                  e.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  ih (sizeOf t) (by simp +arith) t rfl hT', ih (sizeOf e) (by simp +arith) e rfl hE']
            | _ => unfold rbnRewriteInstr Instruction.mapCalls; rfl
  exact ⟨fun r hr => hCallsFalse r hr xs hNo16, hRcsId xs hNo16, hMapId xs hNo16⟩

theorem rcsReserveLocals_id_of_no_call (rws : Array ResidentCallSite.Rewrite) (f : Function)
    (hNo : ∀ r ∈ rws.toList, f.body.any (rcsInstructionCalls r.target) = false) :
    ResidentCallSite.reserveLocals rws f = .ok f := by
  have hForIn : ∀ (xs : List ResidentCallSite.Rewrite) (acc : Array (FVarId × AbiKind))
      (body : ResidentCallSite.Rewrite → Array (FVarId × AbiKind) →
        Except ResidentCallSite.Error (ForInStep (Array (FVarId × AbiKind)))),
      (∀ r ∈ xs, f.body.any (rcsInstructionCalls r.target) = false) →
      ForIn.forIn (m := Except ResidentCallSite.Error) xs acc
        (fun rewrite __s =>
          have required := __s
          if f.body.any (rcsInstructionCalls rewrite.target) = true then body rewrite required
          else pure (ForInStep.yield required)) = .ok acc := by
    intro xs; induction xs with
    | nil => intro acc _ _; rfl
    | cons r tl ih =>
        intro acc body hR
        rw [List.forIn_cons]
        have hF := hR r List.mem_cons_self
        simp only [hF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
        exact ih acc body fun x hx => hR x (List.mem_cons_of_mem _ hx)
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList, hForIn rws.toList #[] _ hNo]
  simp only [Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]

theorem rbn_rewrites_id_of_empty_body (f : Function) (hBody : f.body = []) :
    rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f := by
  have hRef : ResidentCallSite.refineFunctionLocals rbnIntRew f = f :=
    lcRcsRefineEmptyBody rbnIntRew f hBody
  have ⟨hNoCall, hRcsI, hMapI⟩ := rbn_rewrites_id_of_no_fam16_instrs f.body (by rw [hBody]; intro _ h; cases h)
  constructor
  · unfold rcsRewriteFn
    dsimp only; rw [hRef, rcsReserveLocals_id_of_no_call rbnIntRew f hNoCall]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hRcsI]
  · unfold rbnRewriteFn; rw [hMapI]

theorem rbn_rewrites_id_of_no_locals_no_fam16 (f : Function)
    (hLocs : f.locals = #[])
    (hNo16 : ∀ c ∈ functionCalls f [], coreFamilyOfName c ≠ 16) :
    rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f := by
  have hRef : ResidentCallSite.refineFunctionLocals rbnIntRew f = f := by
    unfold ResidentCallSite.refineFunctionLocals
    simp [hLocs, ResidentCallSite.refineFunctionLocals.loop]
  have ⟨hNoCall, hRcsI, hMapI⟩ := rbn_rewrites_id_of_no_fam16_instrs f.body hNo16
  constructor
  · unfold rcsRewriteFn
    dsimp only; rw [hRef, rcsReserveLocals_id_of_no_call rbnIntRew f hNoCall]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hRcsI]
  · unfold rbnRewriteFn; rw [hMapI]

theorem sig_eq_of_beq (s1 s2 : Signature) (h : (s1 == s2) = true) : s1 = s2 := by
  rcases s1 with ⟨p1, r1⟩; rcases s2 with ⟨p2, r2⟩
  have h' : (p1 == p2 && r1 == r2) = true := h
  rw [Bool.and_eq_true] at h'
  rw [beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.2]

theorem rbn_rewrites_id_scalarBox (c : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : rsbRuntimeFn op = .ok fn) :
    rcsRewriteFn rbnIntRew fn = .ok fn ∧ rbnRewriteFn fn = fn ∧
    (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c fn.body ∧
    fn.signature = op.signature := by
  have hCheck : ∀ (f : Function),
      (match rcsRewriteFn rbnIntRewLit f with | .ok g => g == f | .error _ => false) = true →
      (rbnRewriteFnLit f == f) = true →
      f.body.all noRuntimeOpBool = true →
      f.body.all noGlobalAccessBool = true →
      rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f ∧
      (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c f.body := by
    intro f h1 h2 h3 h4
    refine ⟨?_, ?_, fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp h3 x hx),
      noCacheGlobal_of_noGlobalAccess c _ h4⟩
    · rw [rbnIntRew_eq_lit]
      cases hR : rcsRewriteFn rbnIntRewLit f with
      | error _ => rw [hR] at h1; cases h1
      | ok g => rw [hR] at h1; rw [beq_iff_eq.mp h1]
    · rw [rbnRewriteFn_eq_lit]; exact beq_iff_eq.mp h2
  cases op with
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, sig_eq_of_beq _ _ (by decide +kernel)⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  | unbox sk =>
      cases sk <;>
        (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, sig_eq_of_beq _ _ (by decide +kernel)⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  | _ => unfold rsbRuntimeFn at hFn; cases hFn

end Fir.Compiler.LinkCoverageGeneral
