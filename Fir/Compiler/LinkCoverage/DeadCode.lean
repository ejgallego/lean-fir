import Fir.Compiler.LinkCoverage.PanicInstall

/-! Removing dead code keeps the module valid. -/

namespace Fir.Compiler.LinkCoverage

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

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ## Part 3: General Dead-Code Pruning & Panic-Report Finalization Coverage -/

private theorem rdcInstructionCalls_eq_append :
    ∀ (i : Instruction) (p : List Name),
      rdcInstructionCalls p i = rdcInstructionCalls [] i ++ p := by
  intro i p
  cases hi : i with
  | call t =>
      cases t with
      | runtime _ => unfold rdcInstructionCalls; rfl
      | declaration nm => unfold rdcInstructionCalls; rfl
  | block label body =>
      unfold rdcInstructionCalls
      have go : ∀ (xs : List Instruction) (acc : List Name),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x rest ih =>
            intro acc hSz
            simp only [List.foldl_cons]
            rw [ih _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [ih (rdcInstructionCalls [] x) (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [rdcInstructionCalls_eq_append x acc, List.append_assoc]
      exact go body p (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | loop label body =>
      unfold rdcInstructionCalls
      have go : ∀ (xs : List Instruction) (acc : List Name),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x rest ih =>
            intro acc hSz
            simp only [List.foldl_cons]
            rw [ih _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [ih (rdcInstructionCalls [] x) (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [rdcInstructionCalls_eq_append x acc, List.append_assoc]
      exact go body p (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | ifElse t e =>
      unfold rdcInstructionCalls
      have go : ∀ (xs : List Instruction) (acc : List Name),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x rest ih =>
            intro acc hSz
            simp only [List.foldl_cons]
            rw [ih _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [ih (rdcInstructionCalls [] x) (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [rdcInstructionCalls_eq_append x acc, List.append_assoc]
      rw [go e _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)]
      rw [go e (t.foldl rdcInstructionCalls []) (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)]
      rw [go t p (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)]
      rw [List.append_assoc]
  | _ => unfold rdcInstructionCalls; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

private theorem rdcFunctionCalls_eq_append (fn : Function) (p : List Name) :
    rdcFunctionCalls fn p = rdcFunctionCalls fn [] ++ p := by
  unfold rdcFunctionCalls
  have go : ∀ (xs : List Instruction) (acc : List Name),
      xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, ih (rdcInstructionCalls [] x), rdcInstructionCalls_eq_append x acc, List.append_assoc]
  exact go fn.body p

private theorem rdcRemapInstruction_id_zero (oldInits : Array Name)
    (newIdx : Std.HashMap Name Nat) :
    ∀ (i : Instruction), rdcRemapInstruction oldInits newIdx 0 0 i = .ok i := by
  intro i
  cases hi : i with
  | globalGet idx kind =>
      unfold rdcRemapInstruction rdcRemapGlobalIndex
      simp [pure, Except.pure, Bind.bind, Except.bind]
  | globalSet idx kind =>
      unfold rdcRemapInstruction rdcRemapGlobalIndex
      simp [pure, Except.pure, Bind.bind, Except.bind]
  | block label body =>
      unfold rdcRemapInstruction
      have go : ∀ (xs : List Instruction),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          xs.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            simp only [List.mapM_cons, rdcRemapInstruction_id_zero oldInits newIdx x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind,
              pure, Except.pure]
      simp [go body (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        Bind.bind, Except.bind, pure, Except.pure]
  | loop label body =>
      unfold rdcRemapInstruction
      have go : ∀ (xs : List Instruction),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          xs.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            simp only [List.mapM_cons, rdcRemapInstruction_id_zero oldInits newIdx x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind,
              pure, Except.pure]
      simp [go body (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        Bind.bind, Except.bind, pure, Except.pure]
  | ifElse t e =>
      unfold rdcRemapInstruction
      have go : ∀ (xs : List Instruction),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          xs.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            simp only [List.mapM_cons, rdcRemapInstruction_id_zero oldInits newIdx x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind,
              pure, Except.pure]
      simp [go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        Bind.bind, Except.bind, pure, Except.pure]
  | _ => unfold rdcRemapInstruction; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

private theorem rdcRemapFunction_id_zero (oldInits : Array Name)
    (newIdx : Std.HashMap Name Nat) (fn : Function) :
    rdcRemapFunction oldInits newIdx 0 0 fn = .ok fn := by
  unfold rdcRemapFunction
  have hBody : fn.body.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok fn.body := by
    induction fn.body with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.mapM_cons, rdcRemapInstruction_id_zero, ih, Bind.bind, Except.bind,
          pure, Except.pure]
  simp [hBody, Bind.bind, Except.bind, pure, Except.pure]

private theorem rdcReachableNames_ok_of_closed
    (functions : Std.HashMap Name Function) (imports : Std.HashSet Name)
    (pending : List Name) (seen : Std.HashSet Name)
    (S : Name → Prop)
    (hDisj : ∀ x, seen.contains x = true → functions.contains x = false)
    (hClosedPending : ∀ nm ∈ pending,
      functions.contains nm = true ∨ seen.contains nm = true ∨ imports.contains nm = true)
    (hClosedFns : ∀ (nm : Name) fn, functions[nm]? = some fn →
      ∀ c ∈ rdcFunctionCalls fn [],
        functions.contains c = true ∨ seen.contains c = true ∨ imports.contains c = true)
    (hSPending : ∀ nm ∈ pending, S nm)
    (hSSeen : ∀ nm, seen.contains nm = true → S nm)
    (hSFns : ∀ (nm : Name) fn, functions[nm]? = some fn → S nm → ∀ c ∈ rdcFunctionCalls fn [], S c) :
    ∃ reach, rdcReachableNames functions imports pending seen = .ok reach ∧
      (∀ x, seen.contains x = true → reach.contains x = true) ∧
      (∀ x ∈ pending, reach.contains x = true) ∧
      (∀ x, reach.contains x = true → S x) ∧
      (∀ (nm : Name) fn, functions[nm]? = some fn → reach.contains nm = true →
        ∀ c ∈ rdcFunctionCalls fn [], reach.contains c = true) := by
  have hStrong : ∀ (n : Nat) (functions : Std.HashMap Name Function) (pending : List Name)
      (seen : Std.HashSet Name),
      functions.size ≤ n →
      (∀ x, seen.contains x = true → functions.contains x = false) →
      (∀ nm ∈ pending,
        functions.contains nm = true ∨ seen.contains nm = true ∨ imports.contains nm = true) →
      (∀ (nm : Name) fn, functions[nm]? = some fn →
        ∀ c ∈ rdcFunctionCalls fn [],
          functions.contains c = true ∨ seen.contains c = true ∨ imports.contains c = true) →
      (∀ nm ∈ pending, S nm) →
      (∀ nm, seen.contains nm = true → S nm) →
      (∀ (nm : Name) fn, functions[nm]? = some fn → S nm → ∀ c ∈ rdcFunctionCalls fn [], S c) →
      ∃ reach, rdcReachableNames functions imports pending seen = .ok reach ∧
        (∀ x, seen.contains x = true → reach.contains x = true) ∧
        (∀ x ∈ pending, reach.contains x = true) ∧
        (∀ x, reach.contains x = true → S x) ∧
        (∀ (nm : Name) fn, functions[nm]? = some fn → reach.contains nm = true →
          ∀ c ∈ rdcFunctionCalls fn [], reach.contains c = true) := by
    intro n
    induction n with
    | zero =>
        intro functions pending
        induction pending with
        | nil =>
            intro seen _ hDisj _ _ _ hSSeen _
            unfold rdcReachableNames
            refine ⟨seen, rfl, (fun x hx => hx), (fun _ h => by cases h), hSSeen, ?_⟩
            intro nm fn hGet hSeen
            have hCont : functions.contains nm = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, hGet]; rfl
            rw [hDisj nm hSeen] at hCont; cases hCont
        | cons name rest ihP =>
            intro seen hSz hDisj hCP hCF hSP hSS hSF
            unfold rdcReachableNames
            by_cases hSeen : seen.contains name = true
            · rw [ite_eq_left hSeen]
              obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                ihP seen hSz hDisj
                  (fun nm hnm => hCP nm (List.mem_cons_of_mem _ hnm)) hCF
                  (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm)) hSS hSF
              refine ⟨reach, hOk, hSub, ?_, hS, hClosed⟩
              intro x hx
              rcases List.mem_cons.mp hx with hEq | hR
              · rw [hEq]; exact hSub name hSeen
              · exact hPend x hR
            · rw [ite_eq_right hSeen]
              have hFound : functions[name]? = none := by
                cases hF : functions[name]? with
                | none => rfl
                | some fn =>
                    have hMem : name ∈ functions := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hF])
                    have hEmp : functions.isEmpty = true := by
                      rw [Std.HashMap.isEmpty_eq_size_eq_zero]
                      exact beq_iff_eq.mpr (Nat.eq_zero_of_le_zero hSz)
                    exact absurd hMem (Std.HashMap.not_mem_of_isEmpty hEmp)
              rw [hFound]
              have hInImp : imports.contains name = true := by
                rcases hCP name List.mem_cons_self with hF | hSn | hI
                · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound] at hF; cases hF
                · exact absurd hSn hSeen
                · exact hI
              rw [ite_eq_left hInImp]
              obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                ihP (seen.insert name) hSz
                  (fun x hx => by
                    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                    rcases hx with rfl | hOld
                    · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound]; rfl
                    · exact hDisj x hOld)
                  (fun nm hnm => by
                    rcases hCP nm (List.mem_cons_of_mem _ hnm) with h1 | h2 | h3
                    · exact Or.inl h1
                    · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                    · exact Or.inr (Or.inr h3))
                  (fun nm fn' hGet' c hc => by
                    rcases hCF nm fn' hGet' c hc with h1 | h2 | h3
                    · exact Or.inl h1
                    · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                    · exact Or.inr (Or.inr h3))
                  (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm))
                  (fun nm hnm => by
                    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hnm
                    rcases hnm with rfl | hOld
                    · exact hSP name List.mem_cons_self
                    · exact hSS nm hOld)
                  hSF
              refine ⟨reach, hOk,
                fun x hx => hSub x (by simp [Std.HashSet.contains_insert, hx]),
                fun x hx => ?_, hS, hClosed⟩
              rcases List.mem_cons.mp hx with hEq | hR
              · rw [hEq]; exact hSub name (by simp [Std.HashSet.contains_insert])
              · exact hPend x hR
    | succ n ihN =>
        intro functions pending
        induction pending with
        | nil =>
            intro seen _ hDisj _ _ _ hSSeen _
            unfold rdcReachableNames
            refine ⟨seen, rfl, (fun x hx => hx), (fun _ h => by cases h), hSSeen, ?_⟩
            intro nm fn hGet hSeen
            have hCont : functions.contains nm = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, hGet]; rfl
            rw [hDisj nm hSeen] at hCont; cases hCont
        | cons name rest ihP =>
            intro seen hSz hDisj hCP hCF hSP hSS hSF
            unfold rdcReachableNames
            by_cases hSeen : seen.contains name = true
            · rw [ite_eq_left hSeen]
              obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                ihP seen hSz hDisj
                  (fun nm hnm => hCP nm (List.mem_cons_of_mem _ hnm)) hCF
                  (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm)) hSS hSF
              refine ⟨reach, hOk, hSub, ?_, hS, hClosed⟩
              intro x hx
              rcases List.mem_cons.mp hx with hEq | hR
              · rw [hEq]; exact hSub name hSeen
              · exact hPend x hR
            · rw [ite_eq_right hSeen]
              cases hFound : functions[name]? with
              | some fn =>
                  have hMem : name ∈ functions := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hFound])
                  have hEraseSz : (functions.erase name).size ≤ n := by
                    have hNZ : functions.size ≠ 0 := by
                      intro hZ
                      have hEmp : functions.isEmpty = true := by
                        rw [Std.HashMap.isEmpty_eq_size_eq_zero]
                        exact beq_iff_eq.mpr hZ
                      exact Std.HashMap.not_mem_of_isEmpty hEmp hMem
                    rw [Std.HashMap.size_erase, ite_eq_left hMem]; omega
                  have hSubDom : ∀ x,
                      (functions.contains x = true ∨ seen.contains x = true ∨ imports.contains x = true) →
                      ((functions.erase name).contains x = true ∨
                        (seen.insert name).contains x = true ∨ imports.contains x = true) := by
                    intro x hx
                    by_cases hEq : x = name
                    · subst hEq; right; left; simp [Std.HashSet.contains_insert]
                    · rcases hx with h1 | h2 | h3
                      · left; simp [Std.HashMap.contains_erase, Ne.symm hEq, h1]
                      · right; left; simp [Std.HashSet.contains_insert, h2]
                      · exact Or.inr (Or.inr h3)
                  obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                    ihN (functions.erase name) (rdcFunctionCalls fn rest) (seen.insert name) hEraseSz
                      (fun x hx => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                        rcases hx with rfl | hOld
                        · simp [Std.HashMap.contains_erase]
                        · by_cases hEq : name = x
                          · subst hEq; simp [Std.HashMap.contains_erase]
                          · simp [Std.HashMap.contains_erase, hDisj x hOld])
                      (fun nm hnm => by
                        rw [rdcFunctionCalls_eq_append, List.mem_append] at hnm
                        rcases hnm with hC | hR
                        · exact hSubDom nm (hCF name fn hFound nm hC)
                        · exact hSubDom nm (hCP nm (List.mem_cons_of_mem _ hR)))
                      (fun nm fn' hGet' c hc => by
                        by_cases hEq : name = nm
                        · subst hEq; simp at hGet'
                        · simp [Std.HashMap.getElem?_erase, hEq] at hGet'
                          exact hSubDom c (hCF nm fn' hGet' c hc))
                      (fun nm hnm => by
                        rw [rdcFunctionCalls_eq_append, List.mem_append] at hnm
                        rcases hnm with hC | hR
                        · exact hSF name fn hFound (hSP name List.mem_cons_self) nm hC
                        · exact hSP nm (List.mem_cons_of_mem _ hR))
                      (fun nm hnm => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hnm
                        rcases hnm with rfl | hOld
                        · exact hSP name List.mem_cons_self
                        · exact hSS nm hOld)
                      (fun nm fn' hGet' hSnm c hc => by
                        by_cases hEq : name = nm
                        · subst hEq; simp at hGet'
                        · simp [Std.HashMap.getElem?_erase, hEq] at hGet'
                          exact hSF nm fn' hGet' hSnm c hc)
                  refine ⟨reach, hOk,
                    fun x hx => hSub x (by simp [Std.HashSet.contains_insert, hx]),
                    fun x hx => ?_, hS, ?_⟩
                  · rcases List.mem_cons.mp hx with hEq | hR
                    · rw [hEq]; exact hSub name (by simp [Std.HashSet.contains_insert])
                    · exact hPend x (by rw [rdcFunctionCalls_eq_append, List.mem_append]; exact Or.inr hR)
                  · intro nm fn' hGet' hIn c hc
                    by_cases hEq : name = nm
                    · subst hEq
                      have : fn' = fn := Option.some.inj (hGet'.symm.trans hFound)
                      subst this
                      exact hPend c (by rw [rdcFunctionCalls_eq_append, List.mem_append]; exact Or.inl hc)
                    · exact hClosed nm fn' (by simp [Std.HashMap.getElem?_erase, hEq, hGet']) hIn c hc
              | none =>
                  have hInImp : imports.contains name = true := by
                    rcases hCP name List.mem_cons_self with hF | hSn | hI
                    · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound] at hF; cases hF
                    · exact absurd hSn hSeen
                    · exact hI
                  rw [ite_eq_left hInImp]
                  obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                    ihP (seen.insert name) hSz
                      (fun x hx => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                        rcases hx with rfl | hOld
                        · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound]; rfl
                        · exact hDisj x hOld)
                      (fun nm hnm => by
                        rcases hCP nm (List.mem_cons_of_mem _ hnm) with h1 | h2 | h3
                        · exact Or.inl h1
                        · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                        · exact Or.inr (Or.inr h3))
                      (fun nm fn' hGet' c hc => by
                        rcases hCF nm fn' hGet' c hc with h1 | h2 | h3
                        · exact Or.inl h1
                        · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                        · exact Or.inr (Or.inr h3))
                      (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm))
                      (fun nm hnm => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hnm
                        rcases hnm with rfl | hOld
                        · exact hSP name List.mem_cons_self
                        · exact hSS nm hOld)
                      hSF
                  refine ⟨reach, hOk,
                    fun x hx => hSub x (by simp [Std.HashSet.contains_insert, hx]),
                    fun x hx => ?_, hS, hClosed⟩
                  rcases List.mem_cons.mp hx with hEq | hR
                  · rw [hEq]; exact hSub name (by simp [Std.HashSet.contains_insert])
                  · exact hPend x hR
  exact hStrong functions.size functions pending seen (Nat.le_refl _)
    hDisj hClosedPending hClosedFns hSPending hSSeen hSFns

theorem rdcInstructionCalls_foldl_append :
    ∀ (ys : List Instruction) (p : List Name),
      ys.foldl rdcInstructionCalls p = ys.foldl rdcInstructionCalls [] ++ p
  | [], _ => rfl
  | y :: rest, p => by
      simp only [List.foldl_cons]
      rw [rdcInstructionCalls_foldl_append rest, rdcInstructionCalls_foldl_append rest (rdcInstructionCalls [] y),
        rdcInstructionCalls_eq_append y p, List.append_assoc]

theorem checkInstructions_mono_used
    {m1 m2 : Fir.Wasm.Module} {fn : Function}
    (hMem : m1.memory.isSome = true → m2.memory.isSome = true)
    (hGlob : ∀ (i : Nat) k, (validationContext m1.checkIndex m1 fn).globalKinds[i]? = some k →
      (validationContext m2.checkIndex m2 fn).globalKinds[i]? = some k)
    (hRtCall : ∀ op s, m1.checkIndex.callSignature? (.runtime op) = some s →
      m2.checkIndex.callSignature? (.runtime op) = some s) :
    ∀ (instrs : List Instruction) (labels : List LabelTarget) (stack : Option OperandStack)
      (flow : Flow),
      (∀ c ∈ instrs.foldl rdcInstructionCalls [],
        ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
          m2.checkIndex.callSignature? (.declaration c) = some s) →
      checkInstructions { validationContext m1.checkIndex m1 fn with labels } stack instrs = .ok flow →
      checkInstructions { validationContext m2.checkIndex m2 fn with labels } stack instrs = .ok flow
  | [], _, _, _, _, hOk => hOk
  | op :: rest, labels, stack, flow, hCalls, hOk => by
      rw [checkInstructions_cons] at hOk ⊢
      let ctx1 : CheckContext := { validationContext m1.checkIndex m1 fn with labels }
      let ctx2 : CheckContext := { validationContext m2.checkIndex m2 fn with labels }
      change (checkInstruction ctx1 stack op >>= fun f =>
        checkInstructions ctx1 f.fallthrough rest >>= fun g =>
          pure { fallthrough := g.fallthrough, branches := f.branches ++ g.branches }) = .ok flow at hOk
      change (checkInstruction ctx2 stack op >>= fun f =>
        checkInstructions ctx2 f.fallthrough rest >>= fun g =>
          pure { fallthrough := g.fallthrough, branches := f.branches ++ g.branches }) = .ok flow
      have hCallOp : ∀ c ∈ rdcInstructionCalls [] op,
          ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
            m2.checkIndex.callSignature? (.declaration c) = some s := by
        intro c hc; apply hCalls c
        rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inr hc
      have hCallRest : ∀ c ∈ rest.foldl rdcInstructionCalls [],
          ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
            m2.checkIndex.callSignature? (.declaration c) = some s := by
        intro c hc; apply hCalls c
        rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inl hc
      cases hFirst : checkInstruction ctx1 stack op with
      | error e => simp [hFirst, Bind.bind, Except.bind] at hOk
      | ok f =>
          simp only [hFirst, Bind.bind, Except.bind] at hOk
          cases hTail : checkInstructions ctx1 f.fallthrough rest with
          | error e => simp [hTail] at hOk
          | ok g =>
              simp only [hTail, pure, Except.pure, Except.ok.injEq] at hOk
              have hLoadMono : ∀ k, valCheckLoadPhysical ctx1 stack k = .ok f →
                  valCheckLoadPhysical ctx2 stack k = .ok f := by
                intro k hk
                unfold valCheckLoadPhysical at hk ⊢
                cases hM1 : m1.memory.isSome with
                | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hk
                | true =>
                    simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hk ⊢
                    exact hk
              have hStoreMono : ∀ k, valCheckStorePhysical ctx1 stack k = .ok f →
                  valCheckStorePhysical ctx2 stack k = .ok f := by
                intro k hk
                unfold valCheckStorePhysical at hk ⊢
                cases hM1 : m1.memory.isSome with
                | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hk
                | true =>
                    simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hk ⊢
                    exact hk
              have hOne : ∀ (op' : Instruction), sizeOf op' < sizeOf (op :: rest) →
                  (∀ c ∈ rdcInstructionCalls [] op',
                    ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
                      m2.checkIndex.callSignature? (.declaration c) = some s) →
                  checkInstruction ctx1 stack op' = .ok f →
                  checkInstruction ctx2 stack op' = .ok f := by
                intro op' hOpLt hCallOp' hFirst'
                cases op' with
                | globalGet idx k =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hG : (validationContext m1.checkIndex m1 fn).globalKinds[idx]? with
                    | none =>
                        have hG1 : ctx1.globalKinds[idx]? = none := hG
                        simp [hG1, throw, throwThe, MonadExceptOf.throw] at hFirst'
                    | some gk =>
                        have hG1 : ctx1.globalKinds[idx]? = some gk := hG
                        have hG2 : ctx2.globalKinds[idx]? = some gk := hGlob idx gk hG
                        rw [hG1] at hFirst'; rw [hG2]; exact hFirst'
                | globalSet idx k =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hG : (validationContext m1.checkIndex m1 fn).globalKinds[idx]? with
                    | none =>
                        have hG1 : ctx1.globalKinds[idx]? = none := hG
                        simp [hG1, throw, throwThe, MonadExceptOf.throw] at hFirst'
                    | some gk =>
                        have hG1 : ctx1.globalKinds[idx]? = some gk := hG
                        have hG2 : ctx2.globalKinds[idx]? = some gk := hGlob idx gk hG
                        rw [hG1] at hFirst'; rw [hG2]; exact hFirst'
                | call t =>
                    cases t with
                    | runtime ro =>
                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                        cases hC : m1.checkIndex.callSignature? (.runtime ro) with
                        | none => simp [ctx1, validationContext, CheckContext.callSignature?, hC, throw, throwThe, MonadExceptOf.throw] at hFirst'
                        | some sig =>
                            simp only [ctx1, ctx2, validationContext, CheckContext.callSignature?, hC, hRtCall ro sig hC] at hFirst' ⊢
                            exact hFirst'
                    | declaration nm =>
                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                        cases hC : m1.checkIndex.callSignature? (.declaration nm) with
                        | none => simp [ctx1, validationContext, CheckContext.callSignature?, hC, throw, throwThe, MonadExceptOf.throw] at hFirst'
                        | some sig =>
                            have hIn : nm ∈ rdcInstructionCalls [] (.call (.declaration nm)) := by
                              unfold rdcInstructionCalls; exact List.mem_cons_self
                            simp only [ctx1, ctx2, validationContext, CheckContext.callSignature?, hC, hCallOp' nm hIn sig hC] at hFirst' ⊢
                            exact hFirst'
                | i32Load k _ | i32Load8U k _ | i32Load8S k _ | i32Load16U k _ | i32Load16S k _
                | i64Load k _ | i64Load8S k _ | i64Load8U k _ | i64Load16S k _ | i64Load16U k _
                | i64Load32S k _ | i64Load32U k _ =>
                    simp only [checkInstruction] at hFirst' ⊢
                    split at hFirst'
                    · next hvt => rw [ite_eq_left hvt]; exact hLoadMono k hFirst'
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                | f32Load _ => simp only [checkInstruction] at hFirst' ⊢; exact hLoadMono .float32 hFirst'
                | f64Load _ => simp only [checkInstruction] at hFirst' ⊢; exact hLoadMono .float hFirst'
                | i32Store k _ | i32Store8 k _ | i32Store16 k _
                | i64Store k _ | i64Store8 k _ | i64Store16 k _ | i64Store32 k _ =>
                    simp only [checkInstruction] at hFirst' ⊢
                    split at hFirst'
                    · next hvt => rw [ite_eq_left hvt]; exact hStoreMono k hFirst'
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                | f32Store _ => simp only [checkInstruction] at hFirst' ⊢; exact hStoreMono .float32 hFirst'
                | f64Store _ => simp only [checkInstruction] at hFirst' ⊢; exact hStoreMono .float hFirst'
                | memorySize =>
                    simp only [checkInstruction] at hFirst' ⊢
                    cases hM1 : m1.memory.isSome with
                    | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                    | true => simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hFirst' ⊢; exact hFirst'
                | memoryGrow =>
                    simp only [checkInstruction] at hFirst' ⊢
                    cases hM1 : m1.memory.isSome with
                    | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                    | true => simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hFirst' ⊢; exact hFirst'
                | block label body =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: labels } stack body with
                    | error e => simp [ctx1, hB] at hFirst'
                    | ok bf =>
                        have hB2 := checkInstructions_mono_used hMem hGlob hRtCall body
                          (⟨label, stack⟩ :: labels) stack bf
                          (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; exact hc)) hB
                        rw [hB] at hFirst'; rw [hB2]; exact hFirst'
                | loop label body =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: labels } stack body with
                    | error e => simp [ctx1, hB] at hFirst'
                    | ok bf =>
                        have hB2 := checkInstructions_mono_used hMem hGlob hRtCall body
                          (⟨label, stack⟩ :: labels) stack bf
                          (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; exact hc)) hB
                        rw [hB] at hFirst'; rw [hB2]; exact hFirst'
                | ifElse t e =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hIn : stack.mapM (fun s => popKinds fn.name s [.uint32]) with
                    | error err =>
                        have hIn1 : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) = .error err := hIn
                        rw [hIn1] at hFirst'; cases hFirst'
                    | ok bIn =>
                        have hIn1 : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) = .ok bIn := hIn
                        have hIn2 : stack.mapM (fun s => popKinds ctx2.function.name s [.uint32]) = .ok bIn := hIn
                        rw [hIn1] at hFirst'; rw [hIn2]
                        dsimp only at hFirst' ⊢
                        cases hT : checkInstructions ctx1 bIn t with
                        | error err => rw [hT] at hFirst'; cases hFirst'
                        | ok tf =>
                            rw [hT] at hFirst'; dsimp only at hFirst'
                            cases hE : checkInstructions ctx1 bIn e with
                            | error err => rw [hE] at hFirst'; cases hFirst'
                            | ok ef =>
                                have hT2 := checkInstructions_mono_used hMem hGlob hRtCall t labels bIn tf
                                  (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; rw [rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inr hc)) hT
                                have hE2 := checkInstructions_mono_used hMem hGlob hRtCall e labels bIn ef
                                  (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; rw [rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inl hc)) hE
                                rw [hE] at hFirst'; rw [hT2, hE2]; exact hFirst'
                | _ => exact hFirst'
              have hRest2 := checkInstructions_mono_used hMem hGlob hRtCall rest labels f.fallthrough g hCallRest hTail
              rw [hOne op (by simp_wf; omega) hCallOp hFirst]
              simp only [Bind.bind, Except.bind]
              rw [hRest2]
              simp only [pure, Except.pure, hOk]
termination_by instrs => sizeOf instrs
decreasing_by
  all_goals
    (try simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec,
      Instruction.ifElse.sizeOf_spec, List.cons.sizeOf_spec] at hOpLt)
    simp_wf; omega

private theorem foldl_insert_fn_getElem? (fns : List Function) (acc : Std.HashMap Name Function)
    (hNd : fns.map (·.name) |>.Nodup)
    (hDisj : ∀ f ∈ fns, acc[f.name]? = none) :
    ∀ k, (fns.foldl (fun m f => m.insert f.name f) acc)[k]? =
      match fns.find? (·.name == k) with
      | some f => some f
      | none => acc[k]? := by
  induction fns generalizing acc with
  | nil => intro k; rfl
  | cons f rest ih =>
      intro k
      have hNotInRest : f.name ∉ rest.map (·.name) := (List.nodup_cons.mp hNd).1
      have hRestNd : (rest.map (·.name)).Nodup := (List.nodup_cons.mp hNd).2
      simp only [List.foldl_cons, List.find?_cons]
      rw [ih (acc.insert f.name f) hRestNd (fun g hg => by
        have hNe : f.name ≠ g.name := fun hEq => hNotInRest (List.mem_map.mpr ⟨g, hg, hEq.symm⟩)
        rw [Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
        exact hDisj g (List.mem_cons_of_mem _ hg))]
      by_cases hEq : f.name = k
      · subst hEq
        have hNone : rest.find? (·.name == f.name) = none := by
          rw [List.find?_eq_none]
          intro g hg hB
          exact hNotInRest (List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hB⟩)
        simp [hNone]
      · have hB : (f.name == k) = false := beq_false_of_ne hEq
        rw [hB]
        cases rest.find? (·.name == k) with
        | some g => rfl
        | none => simp [Std.HashMap.getElem?_insert, hB]

theorem nodup_getElem_inj {α : Type} {xs : List α} (hNd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hEq : xs[i]'hi = xs[j]'hj) :
    i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
      have ⟨hNotIn, hRest⟩ := List.nodup_cons.mp hNd
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
              have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              exact absurd (hEq ▸ List.getElem_mem hj') hNotIn
      | succ i' =>
          cases j with
          | zero =>
              have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              exact absurd (hEq.symm ▸ List.getElem_mem hi') hNotIn
          | succ j' =>
              have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
              have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
              simp only [List.getElem_cons_succ] at hEq
              exact congrArg Nat.succ (ih hRest hi' hj' hEq)

theorem array_contains_of_mem {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {x : α}
    (hx : x ∈ xs) : xs.contains x = true := by
  rw [← Array.contains_toList, List.contains_iff_exists_mem_beq]
  exact ⟨x, Array.mem_toList_iff.mpr hx, by simp⟩

theorem array_mapM_except_eq_ok {ε α β : Type} (xs : Array α) (f : α → Except ε β)
    (g : α → β) (hf : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  have go : ∀ (k i : Nat) (acc : Array β), i + k = xs.size →
      Array.mapM.map f xs i acc = .ok (acc ++ (xs.extract i xs.size).map g) := by
    intro k
    induction k with
    | zero =>
        intro i acc hEq
        unfold Array.mapM.map
        have hNotLt : ¬ i < xs.size := by omega
        simp only [hNotLt, ↓reduceDIte]
        have hExt : xs.extract i xs.size = #[] := by
          apply Array.ext
          · simp; omega
          · intro j hj _; simp at hj; omega
        rw [hExt]; simp [pure, Except.pure]
    | succ k ih =>
        intro i acc hEq
        unfold Array.mapM.map
        have hLt : i < xs.size := by omega
        simp only [hLt, ↓reduceDIte]
        have hMem : xs[i]'hLt ∈ xs := Array.getElem_mem hLt
        rw [hf _ hMem]
        simp only [Bind.bind, Except.bind]
        rw [ih (i + 1) (acc.push (g (xs[i]'hLt))) (by omega)]
        congr 1
        apply Array.ext'
        have hSplit : xs.extract i xs.size = #[xs[i]'hLt] ++ xs.extract (i + 1) xs.size := by
          apply Array.ext
          · simp; omega
          · intro j hj1 hj2
            simp only [Array.getElem_extract]
            cases j with
            | zero => simp
            | succ j' =>
                rw [Array.getElem_append_right (by simp)]
                simp only [List.size_toArray, List.length_cons, List.length_nil,
                  Array.getElem_extract, Nat.add_sub_cancel]
                congr 1; omega
        rw [hSplit, Array.map_append]
        simp
  unfold Array.mapM
  rw [go xs.size 0 (Array.emptyWithCapacity xs.size) (by omega)]
  congr 1
  apply Array.ext
  · simp
  · intro j hj1 hj2
    simp

theorem validateModule_memory_ok_of_valid {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    match m.memory with
    | none => m.dataSegments.isEmpty = true
    | some mem =>
        mem.pagesMin.toNat ≤ 65536 ∧
        (∀ pMax, mem.pagesMax = some pMax → mem.pagesMin.toNat ≤ pMax.toNat ∧ pMax.toNat ≤ 65536) ∧
        (∀ expName, mem.exportName = some expName → ∀ e ∈ m.exports, e.toString ≠ expName) ∧
        (∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536) := by
  have ⟨hShape, _, _⟩ := ecValidateModuleParts hValid
  unfold validateModuleShape valModuleShapeWithIndex at hShape
  dsimp only at hShape
  have hBindOk : ∀ {α : Type} {x : Except SymbolicError α} {f : α → Except SymbolicError Unit},
      (x >>= f) = .ok () → ∃ a, x = .ok a ∧ f a = .ok () := by
    intro α x f h; cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
  cases hD1 : valFirstDup? (m.functions.map (·.name)) with
  | some _ => simp [hD1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hShape
  | none =>
  simp only [hD1, Bind.bind, Except.bind] at hShape
  cases hD2 : valFirstDup? m.closureDispatch with
  | some _ => simp [hD2, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD2] at hShape
  cases hD3 : valFirstDup? m.closureDescriptors with
  | some _ => simp [hD3, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD3] at hShape
  have ⟨u1, _, hShape⟩ := hBindOk hShape; cases u1
  cases hCov : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
  | false => simp [hCov, throw, throwThe, MonadExceptOf.throw] at hShape
  | true =>
  simp only [hCov, ↓reduceIte] at hShape
  have ⟨u2, _, hShape⟩ := hBindOk hShape; cases u2
  have ⟨u3, _, hShape⟩ := hBindOk hShape; cases u3
  cases hD4 : valFirstDup? (m.imports.map (·.key)) with
  | some _ => simp [hD4, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD4] at hShape
  cases hD5 : valFirstDup? (m.imports.map fun i => (i.moduleName, i.itemName)) with
  | some _ => simp [hD5, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD5] at hShape
  cases hD6 : valFirstDup? ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)) with
  | some _ => simp [hD6, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD6] at hShape
  cases hD7 : valFirstDup? m.exports with
  | some _ => simp [hD7, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD7] at hShape
  have ⟨u4, _, hShape⟩ := hBindOk hShape; cases u4
  cases hM : m.memory with
  | none =>
      rw [hM] at hShape
      cases hDS : m.dataSegments.isEmpty with
      | true => rfl
      | false => simp [hDS, throw, throwThe, MonadExceptOf.throw] at hShape
  | some mem =>
      rw [hM] at hShape
      by_cases hMin : mem.pagesMin.toNat ≤ 65536
      · simp only [hMin, ↓reduceIte] at hShape
        have hDataOk : ∀ (r : Except SymbolicError Unit), r = .ok () →
            r = (do
              for (segment, index) in m.dataSegments.toList.zipIdx do
                unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                  throw (SymbolicError.dataSegmentOutOfBounds index)
              if (valFirstDup? m.initializers).isSome then
                throw (SymbolicError.invalidInitializer m.initializers[0]!)
              for initializer in m.initializers do
                let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                  throw (SymbolicError.invalidInitializer initializer)
                unless signature.params.isEmpty && signature.results.size == 1 do
                  throw (SymbolicError.invalidInitializer initializer)
              for (global, index) in m.globals.toList.zipIdx do
                unless global.kind.valueType == global.init.valueType do
                  throw (SymbolicError.invalidGlobalInitializer index)) →
            ∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536 := by
          intro r hOk hr seg hseg
          rw [hr] at hOk
          have ⟨uD, hDL, _⟩ := hBindOk hOk
          cases uD
          obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hseg
          have hZipLen : idx < (m.dataSegments.toList.zipIdx).length := by simp [hIdx]
          have hMemZip : (seg, idx) ∈ m.dataSegments.toList.zipIdx := by
            have hZipAt : (m.dataSegments.toList.zipIdx)[idx]'hZipLen = (seg, idx) := by
              simp [List.getElem_zipIdx, hAt]
            rw [← hZipAt]; exact List.getElem_mem hZipLen
          have hGo : ∀ (ys : List (DataSegment × Nat)),
              (forIn ys PUnit.unit (fun (segment, index) _ =>
                if segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 then
                  pure (ForInStep.yield PUnit.unit)
                else throw (SymbolicError.dataSegmentOutOfBounds index)) : Except SymbolicError PUnit) = .ok () →
              ∀ p ∈ ys, p.1.offset.toNat + p.1.bytes.size ≤ mem.pagesMin.toNat * 65536 := by
            intro ys
            induction ys with
            | nil => intro _ _ h; cases h
            | cons y rest ih =>
                intro hys p hp
                rw [List.forIn_cons] at hys
                by_cases hB : y.1.offset.toNat + y.1.bytes.size ≤ mem.pagesMin.toNat * 65536
                · simp only [hB, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hys
                  rcases List.mem_cons.mp hp with rfl | hR
                  · exact hB
                  · exact ih hys p hR
                · simp [hB, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hys
          exact hGo m.dataSegments.toList.zipIdx hDL (seg, idx) hMemZip
        have hCheckExpAndData : ∀ (r : Except SymbolicError Unit), r = .ok () →
            r = (do
              if let some exportName := mem.exportName then
                if m.exports.any (fun name => name.toString == exportName) then
                  throw (SymbolicError.duplicateExport (Name.mkSimple exportName))
              for (segment, index) in m.dataSegments.toList.zipIdx do
                unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                  throw (SymbolicError.dataSegmentOutOfBounds index)
              if (valFirstDup? m.initializers).isSome then
                throw (SymbolicError.invalidInitializer m.initializers[0]!)
              for initializer in m.initializers do
                let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                  throw (SymbolicError.invalidInitializer initializer)
                unless signature.params.isEmpty && signature.results.size == 1 do
                  throw (SymbolicError.invalidInitializer initializer)
              for (global, index) in m.globals.toList.zipIdx do
                unless global.kind.valueType == global.init.valueType do
                  throw (SymbolicError.invalidGlobalInitializer index)) →
            (∀ expName, mem.exportName = some expName → ∀ e ∈ m.exports, e.toString ≠ expName) ∧
            (∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536) := by
          intro r hOk hr
          rw [hr] at hOk
          cases hEN : mem.exportName with
          | none =>
              rw [hEN] at hOk
              exact ⟨(fun _ h => by cases h), hDataOk _ hOk rfl⟩
          | some en =>
              rw [hEN] at hOk
              cases hA : m.exports.any (·.toString == en) with
              | true => simp [hA, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
              | false =>
                  simp only [hA, Bool.false_eq_true, ↓reduceIte] at hOk
                  refine ⟨fun expName hEq e he hStr => ?_, hDataOk _ hOk rfl⟩
                  have hEnEq : expName = en := Option.some.inj hEq.symm
                  subst hEnEq
                  have hAny : m.exports.any (·.toString == expName) = true :=
                    Array.any_eq_true.mpr (by
                      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp he
                      exact ⟨i, hi, by simp [hAt, hStr]⟩)
                  rw [hAny] at hA; cases hA
        cases hPM : mem.pagesMax with
        | none =>
            rw [hPM] at hShape
            have ⟨h1, h2⟩ := hCheckExpAndData _ hShape rfl
            exact ⟨hMin, (fun _ h => by simp [hPM] at h), h1, h2⟩
        | some pMax =>
            rw [hPM] at hShape
            by_cases hLim : (decide (mem.pagesMin.toNat ≤ pMax.toNat) && decide (pMax.toNat ≤ 65536)) = true
            · simp only [hLim, ↓reduceIte] at hShape
              have ⟨h1, h2⟩ := hCheckExpAndData _ hShape rfl
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hLim
              exact ⟨hMin, (fun p h => by rw [hPM] at h; cases Option.some.inj h; exact hLim), h1, h2⟩
            · simp [hLim, throw, throwThe, MonadExceptOf.throw] at hShape
      · simp [hMin, throw, throwThe, MonadExceptOf.throw] at hShape

theorem checkIndex_decl_of_empty_imports (m : Fir.Wasm.Module)
    (hImp : m.imports = #[])
    (hNd : (m.functions.map (·.name)).toList.Nodup) :
    ∀ nm, m.checkIndex.callSignature? (.declaration nm) =
      (m.functions.toList.find? (·.name == nm)).map (·.signature) := by
  intro nm
  simp only [CheckIndex.callSignature?, Module.checkIndex, hImp, ← Array.foldl_toList,
    List.foldl_nil, Std.HashMap.get?_eq_getElem?]
  have go : ∀ (fns : List Function) (acc : Std.HashMap Name Signature),
      (fns.map (·.name)).Nodup →
      (∀ f ∈ fns, acc[f.name]? = none) →
      (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc)[nm]? =
        match fns.find? (·.name == nm) with
        | some f => some f.signature
        | none => acc[nm]? := by
    intro fns
    induction fns with
    | nil => intro acc _ _; rfl
    | cons f rest ih =>
        intro acc hN hD
        have hNotIn : f.name ∉ rest.map (·.name) := (List.nodup_cons.mp hN).1
        have hRN : (rest.map (·.name)).Nodup := (List.nodup_cons.mp hN).2
        simp only [List.foldl_cons, List.find?_cons]
        have hAbsent : acc.contains f.name = false := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, hD f List.mem_cons_self]; rfl
        have hStep : valInsertDeclCall acc f.name f.signature = acc.insert f.name f.signature := by
          unfold valInsertDeclCall; simp [hAbsent]
        rw [hStep, ih _ hRN (fun g hg => by
          have hNe : f.name ≠ g.name := fun hEq => hNotIn (List.mem_map.mpr ⟨g, hg, hEq.symm⟩)
          rw [Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
          exact hD g (List.mem_cons_of_mem _ hg))]
        by_cases hEq : f.name = nm
        · subst hEq
          have hNone : rest.find? (·.name == f.name) = none := by
            rw [List.find?_eq_none]
            intro g hg hB
            exact hNotIn (List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hB⟩)
          simp [hNone]
        · have hB : (f.name == nm) = false := beq_false_of_ne hEq
          rw [hB]
          cases rest.find? (·.name == nm) with
          | some g => rfl
          | none => simp [Std.HashMap.getElem?_insert, hB]
  rw [go m.functions.toList _ (by simpa [Array.toList_map] using hNd) (fun _ _ => by simp)]
  cases m.functions.toList.find? (·.name == nm) with
  | some _ => rfl
  | none => simp

/-- **Part 3A (General `ResidentDeadCode.pruneToExports` Coverage):**
For ANY closed, initializer-free module `m` (`m.imports = #[]`, `m.initializers = #[]`)
with distinct function names, where every requested export in `exports` is already
in `m.exports` and defined in `m.functions`, and every call target reachable from
`exports` is defined in `m.functions`:
1. `ResidentDeadCode.pruneToExports m exports false` ALWAYS succeeds;
2. `pruned.exports = exports`, `pruned.imports = #[]`, `pruned.runtimeOperations = #[]`,
   `pruned.initializers = #[]`, `pruned.memory = m.memory`, `pruned.globals = m.globals`,
   `pruned.dataSegments = m.dataSegments`;
3. Every `e ∈ exports` survives in `pruned.functions`, and every surviving function
   satisfies any call-closed upper bound `S` containing `exports`;
4. When `Fir.Wasm.validateModule m = .ok ()` and `exports.toList.Nodup`, `pruned` is
   also symbolically valid (`Fir.Wasm.validateModule pruned = .ok ()`) and
   `ResidentDeadCode.pruneToExports m exports true = .ok pruned`. -/
theorem pruneToExports_ok_of_closed_noInit
    {m : Fir.Wasm.Module} {exports : Array Name} (S : Name → Prop)
    (hImpEmpty : m.imports = #[])
    (hInitEmpty : m.initializers = #[])
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (hNoOps : ∀ f ∈ m.functions, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i)
    (hExpSub : ∀ e ∈ exports, e ∈ m.exports)
    (hExpDef : ∀ e ∈ exports, e ∈ m.functions.map (·.name))
    (hCallsDef : ∀ f ∈ m.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m.functions.map (·.name))
    (hSExp : ∀ e ∈ exports, S e)
    (hSFn : ∀ f ∈ m.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c) :
    ∃ pruned,
      ResidentDeadCode.pruneToExports m exports false = .ok pruned ∧
      pruned.exports = exports ∧
      pruned.imports = #[] ∧
      pruned.runtimeOperations = #[] ∧
      pruned.initializers = #[] ∧
      pruned.memory = m.memory ∧
      pruned.globals = m.globals ∧
      pruned.dataSegments = m.dataSegments ∧
      (∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name) ∧
      (∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e) ∧
      (∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [], ∃ g ∈ pruned.functions, g.name = c) ∧
      (pruned.functions.map (·.name)).toList.Nodup ∧
      pruned.closureDescriptors = m.closureDescriptors ∧
      pruned.closureDispatch = m.closureDispatch ∧
      (Fir.Wasm.validateModule m = .ok () → exports.toList.Nodup →
        Fir.Wasm.validateModule pruned = .ok () ∧
        ResidentDeadCode.pruneToExports m exports true = .ok pruned) := by
  let fnsByName : Std.HashMap Name Function :=
    m.functions.foldl (init := Std.HashMap.emptyWithCapacity m.functions.size)
      fun acc fn => acc.insert fn.name fn
  have hFnsMap : ∀ k, fnsByName[k]? = m.functions.toList.find? (·.name == k) := by
    intro k
    change (m.functions.foldl (fun acc fn => acc.insert fn.name fn)
      (Std.HashMap.emptyWithCapacity m.functions.size))[k]? = _
    rw [← Array.foldl_toList]
    have hEq := foldl_insert_fn_getElem? m.functions.toList
      (Std.HashMap.emptyWithCapacity m.functions.size)
      (by simpa [Array.toList_map] using hFnNd)
      (fun _ _ => by simp) k
    rw [hEq]
    cases m.functions.toList.find? (·.name == k) <;> simp
  have hContFn : ∀ nm, fnsByName.contains nm = true ↔ nm ∈ m.functions.map (·.name) := by
    intro nm
    rw [Std.HashMap.contains_eq_isSome_getElem?, hFnsMap nm]
    constructor
    · intro hSome
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => simp [hF] at hSome
      | some f =>
          exact Array.mem_map.mpr ⟨f, Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF),
            beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hF)⟩
    · intro hMem
      obtain ⟨f, hf, hEq⟩ := Array.mem_map.mp hMem
      have hNE : m.functions.toList.find? (·.name == nm) ≠ none := by
        intro hN
        have := List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hf)
        exact this (beq_iff_eq.mpr hEq)
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => exact absurd hF hNE
      | some _ => rfl
  let impSet : Std.HashSet Name :=
    m.imports.foldl (init := Std.HashSet.emptyWithCapacity m.imports.size)
      fun declarations import_ =>
        match import_.declaration? with | some name => declarations.insert name | none => declarations
  obtain ⟨reach, hReachOk, _, hReachPend, hReachS, hReachClosed⟩ :=
    rdcReachableNames_ok_of_closed fnsByName impSet exports.toList
      (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) S
      (fun x hx => by simp at hx)
      (fun nm hnm => Or.inl ((hContFn nm).mpr (hExpDef nm (Array.mem_toList_iff.mp hnm))))
      (fun nm fn hGet c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        exact Or.inl ((hContFn c).mpr (hCallsDef fn hMemFn c hc)))
      (fun nm hnm => hSExp nm (Array.mem_toList_iff.mp hnm))
      (fun nm hnm => by simp at hnm)
      (fun nm fn hGet hSnm c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        have hEqNm : fn.name = nm :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hGet)
        exact hSFn fn hMemFn (hEqNm.symm ▸ hSnm) c hc)
  let keptFns := m.functions.filter fun fn => reach.contains fn.name
  have hOpsEmpty : collectRuntimeOps keptFns = #[] :=
    collectRuntimeOps_eq_empty_of_no_ops keptFns (fun f hf =>
      hNoOps f (Array.mem_filter.mp hf).1)
  let pruned : Fir.Wasm.Module := {
    m with
    exports := exports
    functions := keptFns
    initializers := #[]
    runtimeOperations := #[]
    imports := #[] }
  have hMapId : ∀ (newIdx : Std.HashMap Name Nat),
      keptFns.mapM (rdcRemapFunction #[] newIdx 0 0) = .ok keptFns := by
    intro newIdx
    rw [array_mapM_except_eq_ok keptFns (rdcRemapFunction #[] newIdx 0 0) id
      (fun f _ => rdcRemapFunction_id_zero #[] newIdx f)]
    simp
  have hFalse : ResidentDeadCode.pruneToExports m exports false = .ok pruned := by
    unfold ResidentDeadCode.pruneToExports
    simp only [Bind.bind, Except.bind]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left (array_contains_of_mem (hExpSub e he))]; rfl)]
    unfold ResidentDeadCode.prune
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left ((hContFn e).mpr (hExpDef e he))])]
    simp only []
    change (rdcReachableNames fnsByName impSet exports.toList
        (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) >>= fun _ => _) = _
    rw [hReachOk]
    simp only [Bind.bind, Except.bind]
    have hCacheZero : ∀ (mod : Fir.Wasm.Module), mod.initializers = #[] → mod.cacheGlobalCount = 0 := by
      intro mod hI; simp [Module.cacheGlobalCount, hI]
    simp only [hInitEmpty, Array.filter_empty]
    rw [hCacheZero _ rfl, hCacheZero _ rfl, hMapId]
    dsimp only
    have hExtFilt : m.imports.filter (fun import_ =>
        match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] := by
      rw [hImpEmpty]; rfl
    simp only [hOpsEmpty, hImpEmpty, Array.filter_empty, Array.mapIdx_empty, Array.append_empty]
    rfl
  have hKeptMem : ∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name := by
    intro f hf
    have hF := Array.mem_filter.mp hf
    exact ⟨hF.1, hReachS f.name hF.2⟩
  have hExpSurv : ∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e := by
    intro e he
    obtain ⟨f, hf, hNm⟩ := Array.mem_map.mp (hExpDef e he)
    refine ⟨f, Array.mem_filter.mpr ⟨hf, ?_⟩, hNm⟩
    rw [hNm]
    exact hReachPend e (Array.mem_toList_iff.mpr he)
  have hKeptClosed : ∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [],
      ∃ g ∈ pruned.functions, g.name = c := by
    intro f hf c hc
    have hFM := Array.mem_filter.mp hf
    have hFGet : fnsByName[f.name]? = some f := by
      rw [hFnsMap f.name]
      have hNE : m.functions.toList.find? (·.name == f.name) ≠ none := by
        intro hN
        exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hFM.1) (by simp)
      cases hFF : m.functions.toList.find? (·.name == f.name) with
      | none => exact absurd hFF hNE
      | some f' =>
          have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFF)
          have hEqNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == f.name) hFF)
          have hEq : f' = f := by
            obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMem'
            obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hFM.1
            have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = f'.name := by
              simp [hAt1]
            have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = f.name := by
              simp [hAt2]
            have hI : i1 = i2 :=
              nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqNm'])
            subst hI; rw [← hAt1, hAt2]
          rw [hEq]
    have hReachC : reach.contains c = true := hReachClosed f.name f hFGet hFM.2 c hc
    obtain ⟨g, hg, hNmG⟩ := Array.mem_map.mp (hCallsDef f hFM.1 c hc)
    exact ⟨g, Array.mem_filter.mpr ⟨hg, hNmG ▸ hReachC⟩, hNmG⟩
  have hKeptNdOuter : (pruned.functions.map (·.name)).toList.Nodup := by
    have hSub : (keptFns.map (·.name)).toList.Sublist (m.functions.map (·.name)).toList := by
      simp only [keptFns, Array.toList_map, Array.toList_filter]
      exact (List.filter_sublist).map Function.name
    exact hFnNd.sublist hSub
  refine ⟨pruned, hFalse, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hKeptMem, hExpSurv, hKeptClosed,
    hKeptNdOuter, rfl, rfl, ?_⟩
  intro hValid hExpNd
  have ⟨_, hCDNd, hCDsNd, _, _, _, _, _, _, _, _, _, _, _, _, _, hGlobOk, hFnsOk⟩ :=
    validateModuleShape_facts hValid
  have hMemFacts := validateModule_memory_ok_of_valid hValid
  have hKeptNd : (keptFns.map (·.name)).toList.Nodup := by
    have hSub : (keptFns.map (·.name)).toList.Sublist (m.functions.map (·.name)).toList := by
      simp only [keptFns, Array.toList_map, Array.toList_filter]
      exact (List.filter_sublist).map Function.name
    exact hFnNd.sublist hSub
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hKeptNd
    · exact hCDNd
    · exact hCDsNd
    · intro op hop; simp [pruned] at hop
    · apply runtimeOperationsValid_of_cover; simp [pruned, hOpsEmpty, runtimeOperationsCover]
    · intro op hop; simp [pruned] at hop
    · intro op hop; simp [pruned] at hop
    · rfl
    · simp [pruned]
    · simp [pruned]
    · simpa [pruned] using hKeptNd
    · exact hExpNd
    · intro e he
      obtain ⟨f, hf, hNm⟩ := hExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · cases hM : m.memory with
      | none =>
          rw [hM] at hMemFacts
          simpa [pruned, hM] using hMemFacts
      | some mem =>
          rw [hM] at hMemFacts
          refine ⟨hMemFacts.1, hMemFacts.2.1, ?_, hMemFacts.2.2.2⟩
          intro expName hEN e he
          exact hMemFacts.2.2.1 expName hEN e (hExpSub e he)
    · simp [pruned]
    · intro init hinit; simp [pruned] at hinit
    · simp [pruned, Module.lazyCacheInitializersValid, listAllUnique]
    · exact hGlobOk
    · intro f hf
      have hFM := Array.mem_filter.mp hf
      have hOkOld := hFnsOk f hFM.1
      unfold Fir.Wasm.validateFunction valFunctionWithIndex at hOkOld ⊢
      cases hLD : valFirstDup? ((f.params ++ f.locals).map (·.1)) with
      | some p =>
          dsimp only at hOkOld
          rw [hLD] at hOkOld
          simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOkOld
      | none =>
          dsimp only at hOkOld ⊢
          rw [hLD] at hOkOld ⊢
          simp only [Bind.bind, Except.bind] at hOkOld ⊢
          cases hLbD : valFirstDup? (collectLabels f.body).toArray with
          | some p =>
              rw [hLbD] at hOkOld
              simp [throw, throwThe, MonadExceptOf.throw] at hOkOld
          | none =>
              rw [hLbD] at hOkOld
              simp only [] at hOkOld ⊢
              cases hChk : checkInstructions (validationContext m.checkIndex m f) (some []) f.body with
              | error _ => simp [hChk] at hOkOld
              | ok outcome =>
                  rw [hChk] at hOkOld
                  have hChkNew : checkInstructions (validationContext pruned.checkIndex pruned f)
                      (some []) f.body = .ok outcome := by
                    have hCtxEq2 : (validationContext pruned.checkIndex pruned f) =
                        { validationContext pruned.checkIndex pruned f with labels := [] } := rfl
                    rw [hCtxEq2]
                    apply checkInstructions_mono_used (m1 := m) (m2 := pruned)
                      (fun h => h)
                      (fun i k hk => by
                        simp only [validationContext, CheckContext.globalKinds, Module.checkIndex,
                          Module.globalKinds, Module.cacheGlobalKinds, hInitEmpty, pruned] at hk ⊢
                        exact hk)
                      (fun op s hs => by
                        simp [CheckIndex.callSignature?, Module.checkIndex, hImpEmpty] at hs)
                      f.body [] (some []) outcome _ hChk
                    intro c hc s hs
                    rw [checkIndex_decl_of_empty_imports m hImpEmpty hFnNd c] at hs
                    rw [checkIndex_decl_of_empty_imports pruned rfl hKeptNd c]
                    cases hFind : m.functions.toList.find? (·.name == c) with
                    | none => simp [hFind] at hs
                    | some g =>
                        simp only [hFind, Option.map_some, Option.some.injEq] at hs
                        have hMemG : g ∈ m.functions :=
                          Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFind)
                        have hEqG : g.name = c :=
                          beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hFind)
                        have hFGet : fnsByName[f.name]? = some f := by
                          rw [hFnsMap f.name]
                          have hNE : m.functions.toList.find? (·.name == f.name) ≠ none := by
                            intro hN
                            exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hFM.1) (by simp)
                          cases hFF : m.functions.toList.find? (·.name == f.name) with
                          | none => exact absurd hFF hNE
                          | some f' =>
                              have hMemF' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFF)
                              have hEqF' : f'.name = f.name :=
                                beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == f.name) hFF)
                              have hSame : f' = f := by
                                obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMemF'
                                obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hFM.1
                                have hIdxEq : i1 = i2 := by
                                  have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = f'.name := by simp [hAt1]
                                  have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = f.name := by simp [hAt2]
                                  exact nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqF'])
                                subst hIdxEq; rw [← hAt1, hAt2]
                              subst hSame; rfl
                        have hReachC : reach.contains c = true :=
                          hReachClosed f.name f hFGet hFM.2 c hc
                        have hInKept : g ∈ keptFns := Array.mem_filter.mpr ⟨hMemG, hEqG.symm ▸ hReachC⟩
                        have hFindK : keptFns.toList.find? (·.name == c) = some g := by
                          have hNE : keptFns.toList.find? (·.name == c) ≠ none := by
                            intro hN
                            exact List.find?_eq_none.mp hN g (Array.mem_toList_iff.mpr hInKept) (beq_iff_eq.mpr hEqG)
                          cases hFK : keptFns.toList.find? (·.name == c) with
                          | none => exact absurd hFK hNE
                          | some g' =>
                              have hMemG' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFK)
                              have hEqG' : g'.name = c :=
                                beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hFK)
                              have hSame : g' = g := by
                                obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMemG'
                                obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hInKept
                                have hIdxEq : i1 = i2 := by
                                  have h1 : (keptFns.map (·.name)).toList[i1]'(by simpa using hi1) = g'.name := by simp [hAt1]
                                  have h2 : (keptFns.map (·.name)).toList[i2]'(by simpa using hi2) = g.name := by simp [hAt2]
                                  exact nodup_getElem_inj hKeptNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqG', hEqG])
                                subst hIdxEq; rw [← hAt1, hAt2]
                              subst hSame; rfl
                        change (keptFns.toList.find? (·.name == c)).map Function.signature = some s
                        rw [hFindK]; simp [hs]
                  rw [hChkNew]
                  exact hOkOld
  have hValWithExp : Fir.Wasm.validateModule { m with exports := exports } = .ok () := by
    have ⟨hFN, hCD, hCDs, hOC, hCov, hOWF, hONC, hIP, hIK, hIN, hDN, _, _, hINd, hIS, hLV, hGO, hFO⟩ :=
      validateModuleShape_facts hValid
    apply validateModule_ok_of_parts
    · exact hFN
    · exact hCD
    · exact hCDs
    · exact hOC
    · exact hCov
    · exact hOWF
    · exact hONC
    · exact hIP
    · exact hIK
    · exact hIN
    · exact hDN
    · exact hExpNd
    · exact hExpDef
    · cases hM : m.memory with
      | none => rw [hM] at hMemFacts; exact hMemFacts
      | some mem =>
          rw [hM] at hMemFacts
          exact ⟨hMemFacts.1, hMemFacts.2.1, fun expName hEN e he => hMemFacts.2.2.1 expName hEN e (hExpSub e he), hMemFacts.2.2.2⟩
    · exact hINd
    · exact hIS
    · exact hLV
    · exact hGO
    · intro fn hfn
      exact validateFunction_mono (m1 := m) (m2 := { m with exports := exports })
        (fun h => h) (fun _ _ hk => hk) (fun _ _ hs => hs) (hFO fn hfn)
  refine ⟨hValPruned, ?_⟩
  unfold ResidentDeadCode.pruneToExports
  simp only [Bind.bind, Except.bind]
  rw [forIn_array_except_ok (h := fun e he => by
    rw [ite_eq_left (array_contains_of_mem (hExpSub e he))]; rfl)]
  unfold ResidentDeadCode.prune
  simp only [↓reduceIte, hValWithExp, Bind.bind, Except.bind, pure, Except.pure]
  rw [forIn_array_except_ok (h := fun e he => by
    rw [ite_eq_left ((hContFn e).mpr (hExpDef e he))])]
  simp only []
  change (rdcReachableNames fnsByName impSet exports.toList
      (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) >>= fun _ => _) = _
  rw [hReachOk]
  simp only [Bind.bind, Except.bind]
  have hCacheZero : ∀ (mod : Fir.Wasm.Module), mod.initializers = #[] → mod.cacheGlobalCount = 0 := by
    intro mod hI; simp [Module.cacheGlobalCount, hI]
  simp only [hInitEmpty, Array.filter_empty]
  rw [hCacheZero _ rfl, hCacheZero _ rfl, hMapId]
  dsimp only
  have hExtFilt : m.imports.filter (fun import_ =>
      match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] := by
    rw [hImpEmpty]; rfl
  simp only [hOpsEmpty, hImpEmpty, Array.filter_empty, Array.mapIdx_empty, Array.append_empty]
  change (match Fir.Wasm.validateModule pruned with
    | .ok () => pure pruned
    | .error error => throw (ResidentDeadCode.PruneError.invalidOutput error)) =
    Except.ok (ε := ResidentDeadCode.PruneError) pruned
  rw [hValPruned]
  rfl

/-- Runtime-op-aware variant of `pruneToExports_ok_of_closed_noInit` (`validate := false`):
for any external-import-free, initializer-free module whose declarations are unique and closed,
`ResidentDeadCode.pruneToExports m exports false` succeeds and retains only functions in a
call-closed superset `S` of `exports`, recomputing `runtimeOperations` and `imports` from the
retained functions. -/
private theorem pruneToExports_false_ok_of_runtime_only
    {m : Fir.Wasm.Module} {exports : Array Name} (S : Name → Prop)
    (_hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hNoExtDecl : m.imports.filterMap (·.declaration?) = #[])
    (hInitEmpty : m.initializers = #[])
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (hExpSub : ∀ e ∈ exports, e ∈ m.exports)
    (hExpDef : ∀ e ∈ exports, e ∈ m.functions.map (·.name))
    (hCallsDef : ∀ f ∈ m.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m.functions.map (·.name))
    (hSExp : ∀ e ∈ exports, S e)
    (hSFn : ∀ f ∈ m.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c) :
    ∃ pruned,
      ResidentDeadCode.pruneToExports m exports false = .ok pruned ∧
      pruned.exports = exports ∧
      pruned.runtimeOperations = collectRuntimeOps pruned.functions ∧
      pruned.imports = (collectRuntimeOps pruned.functions).mapIdx Fir.Wasm.runtimeImport ∧
      pruned.initializers = #[] ∧
      pruned.memory = m.memory ∧
      pruned.globals = m.globals ∧
      pruned.dataSegments = m.dataSegments ∧
      (∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name) ∧
      (∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e) ∧
      (∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [], ∃ g ∈ pruned.functions, g.name = c) ∧
      (pruned.functions.map (·.name)).toList.Nodup ∧
      pruned.closureDescriptors = m.closureDescriptors ∧
      pruned.closureDispatch = m.closureDispatch := by
  let fnsByName : Std.HashMap Name Function :=
    m.functions.foldl (init := Std.HashMap.emptyWithCapacity m.functions.size)
      fun acc fn => acc.insert fn.name fn
  have hFnsMap : ∀ k, fnsByName[k]? = m.functions.toList.find? (·.name == k) := by
    intro k
    change (m.functions.foldl (fun acc fn => acc.insert fn.name fn)
      (Std.HashMap.emptyWithCapacity m.functions.size))[k]? = _
    rw [← Array.foldl_toList]
    have hEq := foldl_insert_fn_getElem? m.functions.toList
      (Std.HashMap.emptyWithCapacity m.functions.size)
      (by simpa [Array.toList_map] using hFnNd)
      (fun _ _ => by simp) k
    rw [hEq]
    cases m.functions.toList.find? (·.name == k) <;> simp
  have hContFn : ∀ nm, fnsByName.contains nm = true ↔ nm ∈ m.functions.map (·.name) := by
    intro nm
    rw [Std.HashMap.contains_eq_isSome_getElem?, hFnsMap nm]
    constructor
    · intro h
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => simp [hF] at h
      | some f =>
          exact Array.mem_map.mpr ⟨f, Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF),
            beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hF)⟩
    · intro h
      obtain ⟨f, hf, hNm⟩ := Array.mem_map.mp h
      have hNE : m.functions.toList.find? (·.name == nm) ≠ none := by
        intro hN
        exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hf) (beq_iff_eq.mpr hNm)
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => exact absurd hF hNE
      | some _ => rfl
  let impSet : Std.HashSet Name :=
    m.imports.foldl (init := Std.HashSet.emptyWithCapacity m.imports.size)
      fun declarations import_ =>
        match import_.declaration? with | some name => declarations.insert name | none => declarations
  obtain ⟨reach, hReachOk, _, hReachPend, hReachSub, hReachClosed⟩ :=
    rdcReachableNames_ok_of_closed fnsByName impSet exports.toList
      (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) S
      (fun x hx => by simp at hx)
      (fun nm hnm => Or.inl ((hContFn nm).mpr (hExpDef nm (Array.mem_toList_iff.mp hnm))))
      (fun nm fn hGet c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        exact Or.inl ((hContFn c).mpr (hCallsDef fn hMemFn c hc)))
      (fun nm hnm => hSExp nm (Array.mem_toList_iff.mp hnm))
      (fun nm hnm => by simp at hnm)
      (fun nm fn hGet hSnm c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        have hEqNm : fn.name = nm :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hGet)
        exact hSFn fn hMemFn (hEqNm.symm ▸ hSnm) c hc)
  let keptFns := m.functions.filter fun fn => reach.contains fn.name
  let keptOps := collectRuntimeOps keptFns
  let pruned : Fir.Wasm.Module := {
    m with
    imports := keptOps.mapIdx Fir.Wasm.runtimeImport
    functions := keptFns
    exports := exports
    initializers := #[]
    runtimeOperations := keptOps }
  have hMapId : ∀ (newIdx : Std.HashMap Name Nat),
      keptFns.mapM (rdcRemapFunction #[] newIdx 0 0) = .ok keptFns := by
    intro newIdx
    rw [array_mapM_except_eq_ok keptFns (rdcRemapFunction #[] newIdx 0 0) id
      (fun f _ => rdcRemapFunction_id_zero #[] newIdx f)]
    simp
  have hExtFilt : m.imports.filter (fun import_ =>
      match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] := by
    rw [Array.filter_eq_empty_iff]
    intro imp himp
    have hNone : imp.declaration? = none := by
      cases hD : imp.declaration? with
      | none => rfl
      | some d =>
          have hIn : d ∈ m.imports.filterMap (·.declaration?) :=
            Array.mem_filterMap.mpr ⟨imp, himp, hD⟩
          rw [hNoExtDecl] at hIn; simp at hIn
    simp [hNone]
  have hFalse : ResidentDeadCode.pruneToExports m exports false = .ok pruned := by
    unfold ResidentDeadCode.pruneToExports
    simp only [Bind.bind, Except.bind]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left (array_contains_of_mem (hExpSub e he))]; rfl)]
    unfold ResidentDeadCode.prune
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left ((hContFn e).mpr (hExpDef e he))])]
    simp only []
    change (rdcReachableNames fnsByName impSet exports.toList
        (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) >>= fun _ => _) = _
    rw [hReachOk]
    simp only [Bind.bind, Except.bind]
    have hCacheZero : ∀ (mod : Fir.Wasm.Module), mod.initializers = #[] → mod.cacheGlobalCount = 0 := by
      intro mod hI; simp [Module.cacheGlobalCount, hI]
    simp only [hInitEmpty, Array.filter_empty]
    rw [hCacheZero _ rfl, hCacheZero _ rfl, hMapId]
    dsimp only
    congr 1
    simp only [pruned, keptOps]
    congr 1
    have hEF : m.imports.filter (fun import_ =>
        match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] :=
      hExtFilt
    change _ ++ m.imports.filter (fun import_ =>
        match import_.declaration? with | some declaration => reach.contains declaration | none => false) = _
    rw [hEF, Array.append_empty]
  have hKeptMem : ∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name := by
    intro f hf
    have hFM := Array.mem_filter.mp hf
    exact ⟨hFM.1, hReachSub f.name hFM.2⟩
  have hExpSurv : ∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e := by
    intro e he
    obtain ⟨f, hf, hNm⟩ := Array.mem_map.mp (hExpDef e he)
    refine ⟨f, Array.mem_filter.mpr ⟨hf, ?_⟩, hNm⟩
    rw [hNm]
    exact hReachPend e (Array.mem_toList_iff.mpr he)
  have hKeptClosed : ∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [],
      ∃ g ∈ pruned.functions, g.name = c := by
    intro f hf c hc
    have hFM := Array.mem_filter.mp hf
    have hFGet : fnsByName[f.name]? = some f := by
      rw [hFnsMap f.name]
      have hNE : m.functions.toList.find? (·.name == f.name) ≠ none := by
        intro hN
        exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hFM.1) (by simp)
      cases hFF : m.functions.toList.find? (·.name == f.name) with
      | none => exact absurd hFF hNE
      | some f' =>
          have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFF)
          have hEqNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == f.name) hFF)
          have hEq : f' = f := by
            obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMem'
            obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hFM.1
            have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = f'.name := by
              simp [hAt1]
            have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = f.name := by
              simp [hAt2]
            have hI : i1 = i2 :=
              nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqNm'])
            subst hI; rw [← hAt1, hAt2]
          rw [hEq]
    have hReachC : reach.contains c = true := hReachClosed f.name f hFGet hFM.2 c hc
    obtain ⟨g, hg, hNmG⟩ := Array.mem_map.mp (hCallsDef f hFM.1 c hc)
    exact ⟨g, Array.mem_filter.mpr ⟨hg, hNmG ▸ hReachC⟩, hNmG⟩
  have hKeptNdOuter : (pruned.functions.map (·.name)).toList.Nodup := by
    have hSub : (keptFns.map (·.name)).toList.Sublist (m.functions.map (·.name)).toList := by
      simp only [keptFns, Array.toList_map, Array.toList_filter]
      exact (List.filter_sublist).map Function.name
    exact hFnNd.sublist hSub
  exact ⟨pruned, hFalse, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hKeptMem, hExpSurv, hKeptClosed,
    hKeptNdOuter, rfl, rfl⟩

end Fir.Compiler.LinkCoverage
