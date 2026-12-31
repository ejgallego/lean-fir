import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! Facts about applying a step and a persistent plan. -/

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

/-! ### Part 5.3a: Core Linkable Operation Surface & Family Partition -/

/-- Every function in `ResidentAllocator.functions frontierIdx` contains zero runtime operations. -/
theorem allocator_functions_noRuntimeOp (frontierIdx : Nat) :
    ∀ f ∈ (ResidentAllocator.functions frontierIdx).toList, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
  have hDec : ((ResidentAllocator.functions 0).toList.all fun f => f.body.all noRuntimeOpBool) = true := by
    decide +kernel
  have hNormEq : ∀ f ∈ (ResidentAllocator.functions frontierIdx).toList,
      ∃ f0 ∈ (ResidentAllocator.functions 0).toList,
        normRemapInstrs id f.body = normRemapInstrs (fun _ => frontierIdx) f0.body := by
    intro f hf
    simp only [ResidentAllocator.functions, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ResidentAllocator.frontierFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.setFrontierFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.rewindFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.allocateFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.recycleFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.oomTrapFunction 0, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store8Function, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store16Function, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store32Function, by simp [ResidentAllocator.functions], rfl⟩
    · exact ⟨ResidentAllocator.store64Function, by simp [ResidentAllocator.functions], rfl⟩
  intro f hf i hi
  obtain ⟨f0, hf0, hN⟩ := hNormEq f hf
  have hAll0 := List.all_eq_true.mp hDec f0 hf0
  exact noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq (fun _ => frontierIdx) f.body f0.body hN hAll0) i hi)

theorem except_mapError_eq_ok {ε1 ε2 α : Type} {f : ε1 → ε2} {x : Except ε1 α} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x with
  | error _ => simp [Except.mapError] at h
  | ok a => simp only [Except.mapError, Except.ok.injEq] at h; rw [h]

theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_if_throw_left {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {k : PUnit → Except ε α} {rest : Except ε α} {v : α}
    (h : (if c then (throw e >>= k) else rest) = .ok v) : ¬ c ∧ rest = .ok v := by
  by_cases hc : c
  · simp [hc, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · exact ⟨hc, by simpa [hc] using h⟩

theorem except_if_throw_right {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {k : PUnit → Except ε α} {rest : Except ε α} {v : α}
    (h : (if c then rest else (throw e >>= k)) = .ok v) : c ∧ rest = .ok v := by
  by_cases hc : c
  · exact ⟨hc, by simpa [hc] using h⟩
  · simp [hc, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem except_if_err_left {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {rest : Except ε α} {v : α}
    (h : (if c then throw e else rest) = .ok v) : ¬ c ∧ rest = .ok v := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  · exact ⟨hc, by simpa [hc] using h⟩

theorem except_if_err_right {ε α : Type} {c : Prop} [Decidable c] {e : ε}
    {rest : Except ε α} {v : α}
    (h : (if c then rest else throw e) = .ok v) : c ∧ rest = .ok v := by
  by_cases hc : c
  · exact ⟨hc, by simpa [hc] using h⟩
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

/-- Any function whose body has `NoRuntimeOpInstr` is preserved verbatim across
`rlApplyPersistentPlan` on any closed module (where `externals = #[]` and `steps.count .getTag ≤ 1`). -/
theorem applyPersistentPlan_preserves_noRtFn
    (steps : Array ResidentLinker.Step) (m m2 : Fir.Wasm.Module)
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hImps : m.imports = m.runtimeOperations.mapIdx runtimeImport)
    (hCountGT : steps.toList.count .getTag ≤ 1)
    (hPlan : rlApplyPersistentPlan steps m = .ok m2)
    (i : Nat) (h1 : i < m.functions.size) (h2 : i < m2.functions.size)
    (hNoRt : ∀ j ∈ m.functions[i].body, NoRuntimeOpInstr j) :
    m2.functions[i] = m.functions[i] := by
  have hNoExtDecl : m.imports.filterMap (·.declaration?) = #[] := by
    rw [hImps]; exact runtimeImports_filterMap_decl _
  unfold rlApplyPersistentPlan at hPlan
  by_cases hEmp : steps.isEmpty = true
  · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPlan
    subst hPlan; rfl
  · have hEmpF : steps.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hPlan
    by_cases hPr : m.functions.any (·.name == rlRewriteProbeName) = true
    · simp [hPr, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hPlan
    · have hPrF : m.functions.any (·.name == rlRewriteProbeName) = false := Bool.eq_false_iff.mpr hPr
      simp only [hPrF, Bool.false_eq_true, ↓reduceIte, hNoExtDecl, Array.filter_empty,
        Array.map_empty, Array.append_empty] at hPlan
      obtain ⟨planned, _, hPlan⟩ := except_bind_eq_ok hPlan
      have ⟨_, hPlan⟩ := except_if_throw_right hPlan
      obtain ⟨_, _, hPlan⟩ := except_bind_eq_ok hPlan
      have ⟨_, hPlan⟩ := except_if_throw_right hPlan
      obtain ⟨callRewrites, hCR, hPlan⟩ := except_bind_eq_ok hPlan
      have hDeclNone : ∀ c, callRewrites.get? (.declaration c) = none := by
        have hInv : ∀ (xs : List ((CallTarget × Instruction) × Nat))
            (acc res : Std.HashMap CallTarget (List Instruction))
            (step : ((CallTarget × Instruction) × Nat) → Std.HashMap CallTarget (List Instruction) →
              Except Source.CompileError (ForInStep (Std.HashMap CallTarget (List Instruction)))),
            (∀ t ins idx a a', step ((t, ins), idx) a = .ok (.yield a') → (∃ op, t = .runtime op) →
              (∀ c, a.get? (.declaration c) = none) → ∀ c, a'.get? (.declaration c) = none) →
            (∀ p a v, step p a ≠ .ok (.done v)) →
            (∀ p ∈ xs, ∃ op, p.1.1 = .runtime op) →
            (∀ c, acc.get? (.declaration c) = none) →
            ForIn.forIn (m := Except Source.CompileError) xs acc step = .ok res →
            ∀ c, res.get? (.declaration c) = none := by
          intro xs; induction xs with
          | nil => intro acc res _ _ _ _ hA hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact hA
          | cons hd tl ih =>
              intro acc res step hStep hNoDone hAll hA hF
              rcases hd with ⟨⟨t, ins⟩, idx⟩
              rw [List.forIn_cons] at hF; simp only [Bind.bind, Except.bind] at hF
              cases h1 : step ((t, ins), idx) acc with
              | error _ => rw [h1] at hF; cases hF
              | ok st =>
                  cases st with
                  | done v => exact absurd h1 (hNoDone _ _ v)
                  | yield acc' =>
                      rw [h1] at hF; dsimp only at hF
                      exact ih acc' res step hStep hNoDone (fun p hp => hAll p (List.mem_cons_of_mem _ hp))
                        (hStep t ins idx acc acc' h1 (hAll ((t, ins), idx) List.mem_cons_self) hA) hF
        have hIte : ∀ {P : Prop} [Decidable P] {x y z : Std.HashMap CallTarget (List Instruction)},
            (if P then (pure (ForInStep.yield x) : Except Source.CompileError _) else pure (ForInStep.yield y)) = .ok (.yield z) →
            z = x ∨ z = y := fun {P} _ {x y z} h => by
          by_cases hP : P <;> simp [hP, pure, Except.pure] at h <;> simp [h]
        have hIteDone : ∀ {P : Prop} [Decidable P] {x y v : Std.HashMap CallTarget (List Instruction)},
            (if P then (pure (ForInStep.yield x) : Except Source.CompileError _) else pure (ForInStep.yield y)) ≠ .ok (.done v) :=
          fun {P} _ _ _ _ h => by by_cases hP : P <;> simp [hP, pure, Except.pure] at h
        rw [← Array.forIn_toList] at hCR
        exact hInv _ {} callRewrites _
          (fun t ins idx a a' h1 ⟨op, hOp⟩ hA c => by
            subst hOp; dsimp only at h1
            cases ins with
            | block lbl bd =>
                dsimp only at h1
                have ⟨_, h1⟩ := except_if_throw_right h1
                rcases hIte h1 with rfl | rfl
                · exact hA c
                · rw [Std.HashMap.get?_insert]
                  have hNe : (CallTarget.runtime op == CallTarget.declaration c) = false := rfl
                  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hA c
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h1)
          (fun p a v h1 => by
            rcases p with ⟨⟨t, ins⟩, idx⟩; dsimp only at h1
            cases ins with
            | block lbl bd =>
                dsimp only at h1; have ⟨_, h1⟩ := except_if_throw_right h1
                exact hIteDone h1
            | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h1)
          (fun p hp => by
            obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hp
            have hSzZ : (((m.runtimeOperations.map CallTarget.runtime).zip
                planned.functions[(m.functions.map fun f => { f with body := [] }).size]!.body.toArray).zipIdx).toList.length =
                min m.runtimeOperations.size
                  planned.functions[(m.functions.map fun f => { f with body := [] }).size]!.body.toArray.size := by
              simp only [Array.length_toList, Array.size_zipIdx, Array.size_zip, Array.size_map]
            rw [hSzZ] at hk
            have hk1 : k < m.runtimeOperations.size := by omega
            have hk2 : k < ((m.runtimeOperations.map CallTarget.runtime).zip
                planned.functions[(m.functions.map fun f => { f with body := [] }).size]!.body.toArray).size := by
              simp only [Array.size_zip, Array.size_map]; simp only [Array.size_map] at hk; exact hk
            rw [← hEq]
            exact ⟨m.runtimeOperations[k], by
              rw [Array.getElem_toList, Array.getElem_zipIdx, Array.getElem_zip, Array.getElem_map]⟩)
          (fun _ => by simp) hCR
      obtain ⟨_, _, hPlan⟩ := except_bind_eq_ok hPlan
      obtain ⟨rewFns, hMapM, hPlan⟩ := except_bind_eq_ok hPlan
      simp only [pure, Except.pure, Except.ok.injEq] at hPlan
      let plan : rlRewritePlan := rlRewritePlanMk callRewrites (rlAvailableCallSiteRewrites steps m)
      have hMapMList : ∀ (xs ys : List Function),
          xs.mapM (rlRewriteFunctionBatch plan) = .ok ys →
          ys.length = xs.length ∧ ∀ (j : Nat) (hj1 : j < xs.length) (hj2 : j < ys.length),
            rlRewriteFunctionBatch plan xs[j] = .ok ys[j] := by
        intro xs; induction xs with
        | nil =>
            intro ys hL; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hL; subst hL
            exact ⟨rfl, fun _ hj1 _ => by cases hj1⟩
        | cons hd tl ih =>
            intro ys hL; simp only [List.mapM_cons, Bind.bind, Except.bind] at hL
            cases h1 : rlRewriteFunctionBatch plan hd with
            | error _ => rw [h1] at hL; cases hL
            | ok y =>
                rw [h1] at hL
                cases h2 : tl.mapM (rlRewriteFunctionBatch plan) with
                | error _ => rw [h2] at hL; cases hL
                | ok ys' =>
                    rw [h2] at hL; simp only [pure, Except.pure, Except.ok.injEq] at hL; subst hL
                    have ⟨hLen, hAt⟩ := ih ys' h2
                    refine ⟨by simp [hLen], fun j hj1 hj2 => ?_⟩
                    cases j with
                    | zero => exact h1
                    | succ j' => exact hAt j' (by simp at hj1; omega) (by simp at hj2; omega)
      have hRewList : ∃ ys : List Function,
          m.functions.toList.mapM (rlRewriteFunctionBatch plan) = .ok ys ∧ rewFns = ys.toArray := by
        rw [Array.mapM_eq_mapM_toList] at hMapM
        cases hL : m.functions.toList.mapM (rlRewriteFunctionBatch plan) with
        | error e => rw [hL] at hMapM; simp [Functor.map, Except.map] at hMapM
        | ok ys => rw [hL] at hMapM; simp only [Functor.map, Except.map, Except.ok.injEq] at hMapM; exact ⟨ys, rfl, hMapM.symm⟩
      obtain ⟨ys, hL, hRewEq⟩ := hRewList
      obtain ⟨hYsLen, hYsAt⟩ := hMapMList _ _ hL
      have hSzRew : rewFns.size = m.functions.size := by rw [hRewEq]; simpa using hYsLen
      have hAtRew : rlRewriteFunctionBatch plan m.functions[i] = .ok (rewFns[i]'(by omega)) := by
        have hYsLt : i < ys.length := by rw [hYsLen]; simpa using h1
        have hG := hYsAt i (by simpa using h1) hYsLt
        subst hRewEq; simpa using hG
      have hBatchId : rlRewriteFunctionBatch plan m.functions[i] = .ok m.functions[i] := by
        unfold rlRewriteFunctionBatch
        have hCSNoRef : ∀ rw ∈ rlAvailableCallSiteRewrites steps m, rw.conditionalResultRefinement? = none := by
          intro rw hrw
          rw [availableCallSiteRewrites_of_no_externals steps m hNoExtDecl hCountGT] at hrw
          split at hrw
          · have hMemL : rw ∈ [rrGetTagCallSiteRewrite] := Array.mem_toList_iff.mpr hrw
            simp only [List.mem_singleton] at hMemL; subst hMemL; rfl
          · simp at hrw
        have hCallsFalse : ∀ (ins : Instruction), NoRuntimeOpInstr ins →
            rcsInstructionCalls (.runtime .getTag) ins = false := by
          intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
          | _ szI ihI =>
              subst hSzI; intro hNI; cases ins with
              | call t => cases t with
                  | declaration _ => unfold rcsInstructionCalls; rfl
                  | runtime _ => unfold NoRuntimeOpInstr at hNI; cases hNI
              | block l b =>
                  unfold rcsInstructionCalls; unfold NoRuntimeOpInstr at hNI
                  cases hA : b.any (rcsInstructionCalls (.runtime .getTag)) with
                  | false => rfl
                  | true =>
                      obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                      have hLT := List.sizeOf_lt_of_mem hx
                      rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI x hx)] at hX; cases hX
              | loop l b =>
                  unfold rcsInstructionCalls; unfold NoRuntimeOpInstr at hNI
                  cases hA : b.any (rcsInstructionCalls (.runtime .getTag)) with
                  | false => rfl
                  | true =>
                      obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                      have hLT := List.sizeOf_lt_of_mem hx
                      rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI x hx)] at hX; cases hX
              | ifElse t e =>
                  unfold rcsInstructionCalls; unfold NoRuntimeOpInstr at hNI
                  have hT : t.any (rcsInstructionCalls (.runtime .getTag)) = false := by
                    cases hA : t.any (rcsInstructionCalls (.runtime .getTag)) with
                    | false => rfl
                    | true =>
                        obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                        have hLT := List.sizeOf_lt_of_mem hx
                        rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI.1 x hx)] at hX; cases hX
                  have hE : e.any (rcsInstructionCalls (.runtime .getTag)) = false := by
                    cases hA : e.any (rcsInstructionCalls (.runtime .getTag)) with
                    | false => rfl
                    | true =>
                        obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                        have hLT := List.sizeOf_lt_of_mem hx
                        rw [ihI (sizeOf x) (by simp +arith; omega) x rfl (hNI.2 x hx)] at hX; cases hX
                  simp [hT, hE]
              | _ => unfold rcsInstructionCalls; rfl
        have hResId : ResidentCallSite.reserveLocals (rlAvailableCallSiteRewrites steps m) m.functions[i] = .ok m.functions[i] := by
          unfold ResidentCallSite.reserveLocals
          rw [availableCallSiteRewrites_of_no_externals steps m hNoExtDecl hCountGT]
          split
          · dsimp only; rw [← Array.forIn_toList]
            have hNoGTCall : m.functions[i].body.any (rcsInstructionCalls (.runtime .getTag)) = false := by
              cases hA : m.functions[i].body.any (rcsInstructionCalls (.runtime .getTag)) with
              | false => rfl
              | true =>
                  obtain ⟨x, hx, hX⟩ := List.any_eq_true.mp hA
                  rw [hCallsFalse x (hNoRt x hx)] at hX; cases hX
            simp only [rrGetTagCallSiteRewrite, List.forIn_cons, List.forIn_nil,
              Bind.bind, Except.bind, pure, Except.pure, hNoGTCall, Bool.false_eq_true,
              ↓reduceIte, Array.append_empty]
          · dsimp only; rw [← Array.forIn_toList]
            simp [List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]
        have hBodyId : ∀ (xs : List Instruction), (∀ j ∈ xs, NoRuntimeOpInstr j) →
            rlRewriteInstructionsBatch plan xs = xs := by
          intro xs; induction hSzX : sizeOf xs using Nat.strongRecOn generalizing xs with
          | _ szX ihX =>
              subst hSzX; intro hNR; cases xs with
              | nil => unfold rlRewriteInstructionsBatch; rfl
              | cons hd tl =>
                  have hSp : rlRewriteInstructionsBatch plan (hd :: tl) =
                      rlRewriteInstructionBatch plan hd ++ rlRewriteInstructionsBatch plan tl := by
                    conv => lhs; unfold rlRewriteInstructionsBatch
                    rw [List.flatMap_cons]
                    conv => rhs; arg 2; unfold rlRewriteInstructionsBatch
                  rw [hSp, ihX (sizeOf tl) (by simp +arith) tl rfl (fun j hj => hNR j (List.mem_cons_of_mem _ hj))]
                  have hHd := hNR hd List.mem_cons_self
                  cases hd with
                  | call t =>
                      cases t with
                      | declaration c =>
                          unfold rlRewriteInstructionBatch
                          rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?]
                          change Option.getD (callRewrites.get? (.declaration c)) _ ++ tl = _
                          rw [hDeclNone c]; rfl
                      | runtime op => unfold NoRuntimeOpInstr at hHd; cases hHd
                  | block l b =>
                      unfold rlRewriteInstructionBatch; unfold NoRuntimeOpInstr at hHd
                      have hB := ihX (sizeOf b) (by simp +arith) b rfl hHd
                      rw [hB]; rfl
                  | loop l b =>
                      unfold rlRewriteInstructionBatch; unfold NoRuntimeOpInstr at hHd
                      have hB := ihX (sizeOf b) (by simp +arith) b rfl hHd
                      rw [hB]; rfl
                  | ifElse t e =>
                      unfold rlRewriteInstructionBatch; unfold NoRuntimeOpInstr at hHd
                      have hT := ihX (sizeOf t) (by simp +arith) t rfl hHd.1
                      have hE := ihX (sizeOf e) (by simp +arith) e rfl hHd.2
                      rw [hT, hE]; rfl
                  | _ => unfold rlRewriteInstructionBatch; rfl
        dsimp only [plan]
        rw [refineFunctionLocals_eq_self_of_no_refinement _ _ hCSNoRef, hResId]
        simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
        split
        · rfl
        · rw [hBodyId m.functions[i].body hNoRt]
      rw [hBatchId, Except.ok.injEq] at hAtRew
      subst hPlan; dsimp only
      rw [Array.getElem_append_left (by omega), ← hAtRew]

theorem foldl_addUnique_mem_of_mem {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (acc : Array α) (e : α) (he : e ∈ acc.toList) :
    e ∈ (xs.foldl Fir.Wasm.addUnique acc).toList := by
  induction xs generalizing acc with
  | nil => exact he
  | cons a tl ih =>
      rw [List.foldl_cons]; apply ih
      unfold Fir.Wasm.addUnique
      split
      · exact he
      · rw [Array.toList_push, List.mem_append]; exact Or.inl he

theorem array_foldl_addUnique_mem_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    (xs : Array β) (f : β → α) (acc : Array α) (e : α) (he : e ∈ acc.toList) :
    e ∈ (xs.foldl (fun a b => Fir.Wasm.addUnique a (f b)) acc).toList := by
  rw [← Array.foldl_toList, ← List.foldl_map (f := f) (g := Fir.Wasm.addUnique)]
  exact foldl_addUnique_mem_of_mem (xs.toList.map f) acc e he

theorem list_foldl_addUnique_mem_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List β) (f : β → α) (acc : Array α) (e : α) (he : e ∈ acc.toList) :
    e ∈ (xs.foldl (fun a b => Fir.Wasm.addUnique a (f b)) acc).toList := by
  rw [← List.foldl_map (f := f) (g := Fir.Wasm.addUnique)]
  exact foldl_addUnique_mem_of_mem (xs.map f) acc e he

theorem mem_extract_of_map_append {fns : Array Function} {mSz : Nat} {g : Function → Function}
    {extra : Array Function} {f : Function}
    (hf : f ∈ (fns.extract mSz fns.size).toList) (hFix : g f = f) :
    f ∈ (((fns.map g) ++ extra).extract mSz ((fns.map g) ++ extra).size).toList := by
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hf
  have hk' : k < fns.size - mSz := by simpa [Array.size_extract] using hk
  have hLt : mSz + k < fns.size := by omega
  have hAt : fns[mSz + k] = f := by simpa [Array.getElem_extract] using hEq
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  refine ⟨k, by simp only [Array.size_extract, Array.size_append, Array.size_map]; omega, ?_⟩
  rw [Array.getElem_extract, Array.getElem_append_left (by simp; exact hLt), Array.getElem_map, hAt, hFix]

theorem rlApplyStep_allocator_inv (a b : Fir.Wasm.Module)
    (h : rlApplyStep false .allocator a = .ok b) :
    b.functions = a.functions ++ ResidentAllocator.functions (a.cacheGlobalCount + a.globals.size) ∧
    b.globals = a.globals.push rprHeapStartGlobal ∧
    b.exports = a.exports ++ ResidentAllocator.helperNames := by
  unfold rlApplyStep rlTransform at h
  have h := except_mapError_eq_ok h
  unfold ResidentAllocator.install at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hMem : a.memory with
  | none =>
      rw [hMem] at h; simp only [Bind.bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, rfl, rfl⟩
  | some mem =>
      rw [hMem] at h; dsimp only at h
      have ⟨_, h⟩ := except_if_throw_right h
      simp only [Bind.bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, rfl, rfl⟩

theorem rlApplyStep_plan1_exports_mono (s : ResidentLinker.Step) (a b : Fir.Wasm.Module)
    (hs : s ∈ ([.getTag, .isShared, .readProjections, .allocator,
      .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step))
    (h : rlApplyStep false s a = .ok b) :
    ∀ e ∈ a.exports.toList, e ∈ b.exports.toList := by
  have hAddU : ∀ (acc : Array Name) (x e : Name), e ∈ acc.toList → e ∈ (Fir.Wasm.addUnique acc x).toList := by
    intro acc x e he; unfold Fir.Wasm.addUnique; split
    · exact he
    · rw [Array.toList_push, List.mem_append]; exact Or.inl he
  have hRRBindExp : ∀ (bindings : Array rrRuntimeBinding) (mod out : Fir.Wasm.Module),
      rrInternalizeOpsUnchecked bindings mod = .ok out → ∀ e ∈ mod.exports.toList, e ∈ out.exports.toList := by
    intro bindings mod out hB e he
    unfold rrInternalizeOpsUnchecked at hB
    by_cases hEmp : bindings.isEmpty = true
    · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hB; subst hB; exact he
    · have hEmpF : bindings.isEmpty = false := Bool.eq_false_iff.mpr hEmp
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hB
      have hInv3 : ∀ (xs : List rrRuntimeBinding) (acc res : Array Name × Std.HashSet Name)
          (step : rrRuntimeBinding → Array Name × Std.HashSet Name → Except ResidentRuntime.LinkError (ForInStep (Array Name × Std.HashSet Name))),
          (∀ o n f ex sn, step (rrRuntimeBindingMk o n f) (ex, sn) =
            if sn.contains n then pure (ForInStep.yield (ex, sn))
            else pure (ForInStep.yield (ex.push n, sn.insert n))) →
          e ∈ acc.1.toList →
          ForIn.forIn (m := Except ResidentRuntime.LinkError) xs acc step = .ok res →
          e ∈ res.1.toList := by
        intro xs; induction xs with
        | nil => intro acc res _ _ hE hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact hE
        | cons hd tl ih =>
            intro acc res step hStep hE hF; rw [List.forIn_cons] at hF
            rcases hd with ⟨o, n, f⟩; rcases acc with ⟨ex, sn⟩
            rw [hStep] at hF
            split at hF
            · exact ih (ex, sn) res step hStep hE (by simpa [Bind.bind, Except.bind, pure, Except.pure] using hF)
            · apply ih (ex.push n, sn.insert n) res step hStep (by rw [Array.toList_push, List.mem_append]; exact Or.inl hE)
              simpa [Bind.bind, Except.bind, pure, Except.pure] using hF
      obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
      cases hMem : mod.memory with
      | none =>
          rw [hMem] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          obtain ⟨st3, hL3, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL3
          exact hInv3 bindings.toList _ st3 _ (fun o n f ex sn => by dsimp only; split <;> rfl) he hL3
      | some mem =>
          rw [hMem] at hB; dsimp only at hB
          have ⟨_, hB⟩ := except_if_throw_right hB
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          obtain ⟨st3, hL3, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL3
          exact hInv3 bindings.toList _ st3 _ (fun o n f ex sn => by dsimp only; split <;> rfl) he hL3
  have hRROpUnchExp : ∀ (op : RuntimeOp) (nm : Name) (fn : Function) (mod out : Fir.Wasm.Module),
      rrInternalizeOpUnchecked op nm fn mod = .ok out → ∀ e ∈ mod.exports.toList, e ∈ out.exports.toList := by
    intro op nm fn mod out hB e he
    unfold rrInternalizeOpUnchecked at hB
    have ⟨_, hB⟩ := except_if_throw_right hB
    have ⟨_, hB⟩ := except_if_throw_left hB
    cases hMem : mod.memory with
    | none =>
        rw [hMem] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
        cases hF : (mod.functions.map (rrRewriteRuntimeFn op nm)).find? (·.name == nm) with
        | none =>
            rw [hF] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
        | some existing =>
            rw [hF] at hB; dsimp only at hB; have ⟨_, hB⟩ := except_if_err_right hB
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
    | some mem =>
        rw [hMem] at hB; dsimp only at hB
        have ⟨_, hB⟩ := except_if_throw_right hB
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
        cases hF : (mod.functions.map (rrRewriteRuntimeFn op nm)).find? (·.name == nm) with
        | none =>
            rw [hF] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
        | some existing =>
            rw [hF] at hB; dsimp only at hB; have ⟨_, hB⟩ := except_if_err_right hB
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hB; subst hB
            exact hAddU _ _ e he
  unfold rlApplyStep rlTransform at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- .getTag
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeGetTag rrInternalizeOpCS rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => hRROpUnchExp _ _ _ _ out hOut e he
  · -- .isShared
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeIsShared rrInternalizeOp rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => hRROpUnchExp _ _ _ _ out hOut e he
  · -- .readProjections
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeReadProjections rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact hRRBindExp bs a out hOut
  · -- .allocator
    have ⟨_, _, hE⟩ := rlApplyStep_allocator_inv a b h
    intro e he; rw [hE, Array.toList_append]; exact List.mem_append_left _ he
  · -- .closureProjections
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureProjections rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have hModExp : (if a.runtimeOperations.any rrIsClosureAppOp = true then rrInstallClosureAppGlobals a else (a, rrClosureAppGlobalsMk 0 1)).1.exports = a.exports := by
      split
      · unfold rrInstallClosureAppGlobals; rfl
      · rfl
    intro e he
    exact hRRBindExp bs _ out hOut e (by rw [hModExp]; exact he)
  · -- .closureMatches
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureMatches rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact fun _ he => he
    · obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      have ⟨_, h⟩ := except_if_throw_left h
      obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
      obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact fun e he => hRRBindExp bs _ out hOut e he
  · -- .constructors
    have h := except_mapError_eq_ok h
    unfold ResidentConstructor.internalizeConstructors at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .immediateNaturals
    have h := except_mapError_eq_ok h
    unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .partialApplications
    have h := except_mapError_eq_ok h
    unfold ResidentClosureAllocation.internalizePartialApplications at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro e he; rw [Array.toList_append]; exact List.mem_append_left _ he
  · -- .setters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨_, _, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .increments
    have h := except_mapError_eq_ok h
    unfold ResidentReferenceCount.internalizeIncrements at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_left h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he
  · -- .releases
    have h := except_mapError_eq_ok h
    unfold ResidentRelease.internalizeReleases at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    cases hF : List.find? _ _ with
    | some _ => rw [hF] at h; simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
        rw [hF] at h; dsimp only at h
        obtain ⟨_, _, h⟩ := except_bind_eq_ok h
        obtain ⟨_, _, h⟩ := except_bind_eq_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact fun e he => list_foldl_addUnique_mem_of_mem _ Prod.snd a.exports e he
  · -- .tagSetters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeTagSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨_, _, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    exact fun e he => array_foldl_addUnique_mem_of_mem bs _ a.exports e he

theorem rlApplyStep_postAlloc_preserves (s : ResidentLinker.Step) (mSz : Nat)
    (a b : Fir.Wasm.Module)
    (hMSz : mSz ≤ a.functions.size)
    (hs : s ∈ ([.closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step))
    (h : rlApplyStep false s a = .ok b) :
    (∀ (k : Nat) (g : GlobalDecl), a.globals[k]? = some g → b.globals[k]? = some g) ∧
    (∀ f ∈ (a.functions.extract mSz a.functions.size).toList, (∀ i ∈ f.body, NoRuntimeOpInstr i) →
      f ∈ (b.functions.extract mSz b.functions.size).toList) ∧
    (s = .increments → rrcIncOnceFn ∈ (b.functions.extract mSz b.functions.size).toList) ∧
    (s = .releases → ∃ df ∈ (b.functions.extract mSz b.functions.size).toList,
      ResidentRelease.decrementOnceFunction a.closureDescriptors (a.functions.any (·.name == ResidentAllocator.recycleName)) = .ok df) := by
  have hMapRR : ∀ (bs : Array rrRuntimeBinding) (mod out : Fir.Wasm.Module),
      rrInternalizeOpsUnchecked bs mod = .ok out →
      out.globals = mod.globals ∧
      ∀ f ∈ (mod.functions.extract mSz mod.functions.size).toList, (∀ i ∈ f.body, NoRuntimeOpInstr i) →
        f ∈ (out.functions.extract mSz out.functions.size).toList := by
    intro bs mod out hB
    unfold rrInternalizeOpsUnchecked at hB
    by_cases hEmp : bs.isEmpty = true
    · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hB; subst hB; exact ⟨rfl, fun f hf _ => hf⟩
    · have hEmpF : bs.isEmpty = false := Bool.eq_false_iff.mpr hEmp
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hB
      obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
      have hInv2 : ∀ (xs : List rrRuntimeBinding) (acc res : Array Function × Std.HashMap Name Function × Array Function)
          (step : rrRuntimeBinding → Array Function × Std.HashMap Name Function × Array Function →
            Except ResidentRuntime.LinkError (ForInStep (Array Function × Std.HashMap Name Function × Array Function))),
          (∀ o n f fns byNm added, step (rrRuntimeBindingMk o n f) (fns, byNm, added) =
            match byNm.get? n with
            | none => pure (ForInStep.yield (fns.push f, byNm.insert n f, added.push f))
            | some existing =>
                if (existing == f) = true then pure (ForInStep.yield (fns, byNm, added))
                else throw (ResidentRuntime.LinkError.reservedDeclaration n)) →
          ForIn.forIn (m := Except ResidentRuntime.LinkError) xs acc step = .ok res →
          ∃ extra : Array Function, res.1 = acc.1 ++ extra := by
        intro xs; induction xs with
        | nil => intro acc res _ _ hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact ⟨#[], by simp⟩
        | cons hd tl ih =>
            intro acc res step hStep hF; rw [List.forIn_cons] at hF
            rcases hd with ⟨o, n, f⟩; rcases acc with ⟨fns, byNm, added⟩
            rw [hStep] at hF
            cases hG : byNm.get? n with
            | none =>
                simp only [hG, Bind.bind, Except.bind, pure, Except.pure] at hF
                obtain ⟨ex, hEx⟩ := ih _ res step hStep hF
                exact ⟨#[f] ++ ex, by rw [hEx]; apply Array.toList_inj.mp; simp [Array.toList_push]⟩
            | some existing =>
                by_cases hE : (existing == f) = true
                · simp only [hG, hE, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hF
                  exact ih (fns, byNm, added) res step hStep hF
                · have hEF : (existing == f) = false := Bool.eq_false_iff.mpr hE
                  simp only [hG, hEF, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hF
                  cases hF
      cases hMem : mod.memory with
      | none =>
          rw [hMem] at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨st2, hL2, hB⟩ := except_bind_eq_ok hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL2
          obtain ⟨extra, hEx⟩ := hInv2 bs.toList _ st2 _
            (fun o n f fns byNm added => by dsimp only; cases byNm.get? n <;> first | rfl | (split <;> rfl)) hL2
          refine ⟨rfl, fun f hf hNR => ?_⟩
          rw [hEx]
          exact mem_extract_of_map_append hf (by
            cases f; congr 1
            exact noRuntimeOp_map_runtimeCallMap_id _ _ (rrRewriteRuntimeInstrBatch_isRuntimeCallMap _) _ hNR)
      | some mem =>
          rw [hMem] at hB; dsimp only at hB
          have ⟨_, hB⟩ := except_if_throw_right hB
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
          obtain ⟨st2, hL2, hB⟩ := except_bind_eq_ok hB
          obtain ⟨_, _, hB⟩ := except_bind_eq_ok hB
          simp only [pure, Except.pure, Except.ok.injEq] at hB; subst hB
          rw [← Array.forIn_toList] at hL2
          obtain ⟨extra, hEx⟩ := hInv2 bs.toList _ st2 _
            (fun o n f fns byNm added => by dsimp only; cases byNm.get? n <;> first | rfl | (split <;> rfl)) hL2
          refine ⟨rfl, fun f hf hNR => ?_⟩
          rw [hEx]
          exact mem_extract_of_map_append hf (by
            cases f; congr 1
            exact noRuntimeOp_map_runtimeCallMap_id _ _ (rrRewriteRuntimeInstrBatch_isRuntimeCallMap _) _ hNR)
  have hFoldPush : ∀ {β : Type} {ε : Type} (step : Array Function → β → Except ε (Array Function))
      (hP : ∀ fns x fns', step fns x = .ok fns' → ∃ ex : Array Function, fns' = fns ++ ex)
      (xs : List β) (acc res : Array Function),
      xs.foldlM step acc = .ok res → ∃ ex : Array Function, res = acc ++ ex := by
    intro β ε step hP xs; induction xs with
    | nil => intro acc res hF; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact ⟨#[], by simp⟩
    | cons hd tl ih =>
        intro acc res hF; rw [List.foldlM_cons] at hF; simp only [Bind.bind, Except.bind] at hF
        cases h1 : step acc hd with
        | error _ => rw [h1] at hF; cases hF
        | ok acc' =>
            rw [h1] at hF; obtain ⟨e1, hE1⟩ := hP acc hd acc' h1
            obtain ⟨e2, hE2⟩ := ih acc' res hF
            exact ⟨e1 ++ e2, by rw [hE2, hE1, Array.append_assoc]⟩
  have hForInPush : ∀ {β : Type} {ε : Type} (step : β → Array Function → Except ε (ForInStep (Array Function)))
      (hP : ∀ x fns fns', step x fns = .ok (.yield fns') → ∃ ex : Array Function, fns' = fns ++ ex)
      (hNoDone : ∀ x fns fns', step x fns ≠ .ok (.done fns'))
      (xs : List β) (acc res : Array Function),
      ForIn.forIn (m := Except ε) xs acc step = .ok res → ∃ ex : Array Function, res = acc ++ ex := by
    intro β ε step hP hNoDone xs; induction xs with
    | nil => intro acc res hF; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF; subst hF; exact ⟨#[], by simp⟩
    | cons hd tl ih =>
        intro acc res hF; rw [List.forIn_cons] at hF; simp only [Bind.bind, Except.bind] at hF
        cases h1 : step hd acc with
        | error _ => rw [h1] at hF; cases hF
        | ok st =>
            cases st with
            | done v => exact absurd h1 (hNoDone hd acc v)
            | yield acc' =>
                rw [h1] at hF; dsimp only at hF
                obtain ⟨e1, hE1⟩ := hP hd acc acc' h1
                obtain ⟨e2, hE2⟩ := ih acc' res hF
                exact ⟨e1 ++ e2, by rw [hE2, hE1, Array.append_assoc]⟩
  unfold rlApplyStep rlTransform at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- .closureProjections
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureProjections rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have ⟨hG, hF⟩ := hMapRR bs _ out hOut
    have hModFns : (if a.runtimeOperations.any rrIsClosureAppOp = true then rrInstallClosureAppGlobals a else (a, rrClosureAppGlobalsMk 0 1)).1.functions = a.functions := by
      split
      · unfold rrInstallClosureAppGlobals; rfl
      · rfl
    have hModGlobs : ∀ (k : Nat) (g : GlobalDecl), a.globals[k]? = some g →
        (if a.runtimeOperations.any rrIsClosureAppOp = true then rrInstallClosureAppGlobals a else (a, rrClosureAppGlobalsMk 0 1)).1.globals[k]? = some g := by
      intro k g hk; split
      · unfold rrInstallClosureAppGlobals; dsimp only
        have hkLt : k < a.globals.size := (Array.getElem?_eq_some_iff.mp hk).1
        rw [Array.getElem?_append_left hkLt]; exact hk
      · exact hk
    exact ⟨fun k g hk => by rw [hG]; exact hModGlobs k g hk,
      fun f hf hNR => hF f (by rw [hModFns]; exact hf) hNR,
      (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
  · -- .closureMatches
    have h := except_mapError_eq_ok h
    unfold ResidentRuntime.internalizeClosureMatches rrValidateInput rrValidateOutput at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_eq_ok h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨fun _ _ hk => hk, fun f hf _ => hf, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    · obtain ⟨_, _, h⟩ := except_bind_eq_ok h
      have ⟨_, h⟩ := except_if_throw_left h
      obtain ⟨tkFn, _, h⟩ := except_bind_eq_ok h
      obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
      obtain ⟨out, hOut, h⟩ := except_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have ⟨hG2, hF2⟩ := hMapRR bs _ out hOut
      refine ⟨fun k g hk => by rw [hG2]; exact hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
      apply hF2 f _ hNR
      dsimp only
      obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hf
      have hk' : k < a.functions.size - mSz := by simpa [Array.size_extract] using hk
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      refine ⟨k, by simp only [Array.size_extract, Array.size_push]; omega, ?_⟩
      rw [Array.getElem_extract, Array.getElem_push_lt (by omega)]
      simpa [Array.getElem_extract] using hEq
  · -- .constructors
    have h := except_mapError_eq_ok h
    unfold ResidentConstructor.internalizeConstructors at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, hF, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    rw [← Array.foldlM_toList] at hF
    obtain ⟨extra, hEx⟩ := hFoldPush rctorInstallBinding (fun fs x fs' hI => by
      rcases x with ⟨_, _, fn⟩; unfold rctorInstallBinding at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩) bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rctorRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      dsimp only [rctorRewriteFn]; cases f; congr 1
      exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
  · -- .immediateNaturals
    have h := except_mapError_eq_ok h
    unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, hF, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    rw [← Array.foldlM_toList] at hF
    obtain ⟨extra, hEx⟩ := hFoldPush rlitInstallBinding (fun fs x fs' hI => by
      rcases x with ⟨_, _, fn⟩; unfold rlitInstallBinding at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩) bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rlitRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      dsimp only [rlitRewriteFn]; cases f; congr 1
      exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
  · -- .partialApplications
    have h := except_mapError_eq_ok h
    unfold ResidentClosureAllocation.internalizePartialApplications at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨rws, _, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    exact mem_extract_of_map_append hf (by
      cases f; congr 1
      exact rcaRewriteInstrs_id_of_none rws _ fun op ⟨x, hx, hX⟩ =>
        absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNR x hx) op))
  · -- .setters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨fns, hF, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    rw [← Array.forIn_toList] at hF
    obtain ⟨extra, hEx⟩ := hForInPush _ (fun x fs fs' hI => by
      rcases x with ⟨_, _, fn⟩; dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩)
      (fun x fs fs' hI => by dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI; simp [pure, Except.pure] at hI)
      bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      cases f; congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
  · -- .increments
    have h := except_mapError_eq_ok h
    unfold ResidentReferenceCount.internalizeIncrements at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    have ⟨_, h⟩ := except_if_throw_left h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨fns, hF, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    rw [← Array.forIn_toList] at hF
    obtain ⟨extra, hEx⟩ := hForInPush _ (fun x fs fs' hI => by
      rcases x with ⟨_, _, fn⟩; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩)
      (fun x fs fs' hI => by have ⟨_, hI⟩ := except_if_throw_left hI; simp [pure, Except.pure] at hI)
      bs.toList _ fns hF
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rrcRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    have hOnceNoRt : ∀ i ∈ rrcIncOnceFn.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, fun _ => ?_, (fun hEq => by cases hEq)⟩
    · rw [hEx, Array.map_push]
      have hPushApp : ∀ (arr : Array Function) (x : Function) (ex : Array Function),
          (arr.push x) ++ ex = arr ++ (#[x] ++ ex) := fun arr x ex => Array.toList_inj.mp (by simp [Array.toList_push])
      rw [hPushApp]
      exact mem_extract_of_map_append hf (by cases f; congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
    · rw [hEx, Array.map_push]
      have hFixOnce : ∀ (nmMap : Std.HashMap RuntimeOp Name),
          ({ rrcIncOnceFn with body := rrcIncOnceFn.body.map (rrcRewriteInstr nmMap) } : Function) = rrcIncOnceFn := by
        intro nmMap
        rw [noRuntimeOp_map_runtimeCallMap_id _ _ (hMap nmMap) rrcIncOnceFn.body hOnceNoRt]
      rw [hFixOnce]
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      refine ⟨a.functions.size - mSz, by simp only [Array.size_extract, Array.size_append, Array.size_push, Array.size_map]; omega, ?_⟩
      rw [Array.getElem_extract, Array.getElem_append_left (by simp only [Array.size_push, Array.size_map]; omega)]
      have hPushGet : ∀ (arr : Array Function) (x : Function) (j : Nat) (hj : j = arr.size) (hLt : j < (arr.push x).size),
          (arr.push x)[j]'hLt = x := fun arr x j hj hLt => by subst hj; exact Array.getElem_push_eq
      exact hPushGet _ _ _ (by rw [Array.size_map]; omega) _
  · -- .releases
    have h := except_mapError_eq_ok h
    unfold ResidentRelease.internalizeReleases at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    cases hF : List.find? _ _ with
    | some _ => rw [hF] at h; simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
        rw [hF] at h; dsimp only at h
        obtain ⟨df, hD, h⟩ := except_bind_eq_ok h
        obtain ⟨ws, _, h⟩ := except_bind_eq_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have hMap : ∀ (rws : List (RuntimeOp × Name)),
            IsRuntimeCallMap (fun op => (rws.find? (·.1 == op)).map (·.2)) (rrelRewriteInstr rws) :=
          fun rws => instruction_mapCalls_isRuntimeCallMap _
        have hSpId : (ResidentRelease.specializeCheckedDecrements a).functions = a.functions :=
          Array.ext (by simp [ResidentRelease.specializeCheckedDecrements]) fun i _ _ => by
            simp [ResidentRelease.specializeCheckedDecrements, ResidentRelease.specializeCheckedDecrementFunction_eq]
        rw [hSpId] at hD
        refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), fun _ => ?_⟩
        · rw [hSpId, Array.append_assoc]
          exact mem_extract_of_map_append hf (by
            unfold rrelRewriteFn
            cases f; dsimp only at hNR ⊢
            congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)
        · refine ⟨df, ?_, hD⟩
          rw [hSpId, Array.append_assoc]
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨a.functions.size - mSz + 1, by simp only [Array.size_extract, Array.size_append, Array.size_map, List.size_toArray, List.length_cons, Nat.min_self]; omega, ?_⟩
          rw [Array.getElem_extract, Array.getElem_append_right (by rw [Array.size_map]; omega)]
          rw [Array.getElem_append_left (by simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil]; omega)]
          have hIdx : ∀ (g : Function → Function), mSz + (a.functions.size - mSz + 1) - (a.functions.map g).size = 1 :=
            fun g => by rw [Array.size_map]; omega
          simp only [hIdx]; rfl
  · -- .tagSetters
    have h := except_mapError_eq_ok h
    unfold ResidentMutation.internalizeTagSetters at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_if_throw_right h
    obtain ⟨bs, _, h⟩ := except_bind_eq_ok h
    obtain ⟨res, hRes, h⟩ := except_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold rmutInternalizeBindings at hRes
    obtain ⟨fns, hF, hRes⟩ := except_bind_eq_ok hRes
    simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst hRes
    rw [← Array.forIn_toList] at hF
    obtain ⟨extra, hEx⟩ := hForInPush _ (fun x fs fs' hI => by
      rcases x with ⟨_, _, fn⟩; dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hI; subst hI
      exact ⟨#[fn], by apply Array.toList_inj.mp; simp [Array.toList_push]⟩)
      (fun x fs fs' hI => by dsimp only at hI; have ⟨_, hI⟩ := except_if_throw_left hI; simp [pure, Except.pure] at hI)
      bs.toList _ fns hF
    refine ⟨fun _ _ hk => hk, fun f hf hNR => ?_, (fun hEq => by cases hEq), (fun hEq => by cases hEq)⟩
    dsimp only; rw [hEx]
    have hMap : ∀ (names : Std.HashMap RuntimeOp Name), IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
      fun names => instruction_mapCalls_isRuntimeCallMap names.get?
    exact mem_extract_of_map_append hf (by
      cases f; congr 1; exact noRuntimeOp_map_runtimeCallMap_id _ _ (hMap _) _ hNR)

end Fir.Compiler.LinkCoverageGeneral
