import Fir.Compiler.LinkCoverage.Validation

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

/-! ## Part 4: General `specializeCheckedDecrements`, Call-Site Rewrites & Persistent Probe Planning -/

namespace Internal

scoped instance : LawfulBEq ResidentLinker.Step where
  rfl {a} := by cases a <;> decide
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h

scoped instance : LawfulBEq ImportKey where
  rfl {a} := by
    cases a with
    | runtime op =>
        change Fir.Wasm.instBEqImportKey.beq (.runtime op) (.runtime op) = true
        unfold Fir.Wasm.instBEqImportKey.beq
        exact beq_self_eq_true op
    | external n =>
        change Fir.Wasm.instBEqImportKey.beq (.external n) (.external n) = true
        unfold Fir.Wasm.instBEqImportKey.beq
        exact beq_self_eq_true n
  eq_of_beq {a b} h := by
    cases a with
    | runtime op1 =>
        cases b with
        | runtime op2 =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            exact congrArg ImportKey.runtime (LawfulBEq.eq_of_beq h)
        | external _ =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h; cases h
    | external n1 =>
        cases b with
        | runtime _ =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h; cases h
        | external n2 =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            exact congrArg ImportKey.external (LawfulBEq.eq_of_beq h)

scoped instance : LawfulHashable ImportKey where
  hash_eq a b h := by rw [LawfulBEq.eq_of_beq h]

scoped instance : LawfulBEq FVarId where
  rfl {a} := by cases a with | mk n => exact beq_self_eq_true n
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg FVarId.mk (LawfulBEq.eq_of_beq h)

scoped instance : LawfulHashable FVarId where
  hash_eq a b h := by rw [LawfulBEq.eq_of_beq h]

end Internal

theorem list_nodup_iff_getElem_inj {α : Type} (xs : List α) :
    xs.Nodup ↔ ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] → i = j := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons, ih]
      constructor
      · intro ⟨hNot, hTl⟩ i j hi hj hEq
        cases i with
        | zero =>
            cases j with
            | zero => rfl
            | succ j' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
                exact absurd (hEq ▸ List.getElem_mem (by simpa using hj)) hNot
        | succ i' =>
            cases j with
            | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
                exact absurd (hEq.symm ▸ List.getElem_mem (by simpa using hi)) hNot
            | succ j' =>
                simp only [List.getElem_cons_succ] at hEq
                exact congrArg Nat.succ (hTl i' j' (by simpa using hi) (by simpa using hj) hEq)
      · intro hInj
        refine ⟨?_, fun i j hi hj hEq => ?_⟩
        · intro hMem
          obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hMem
          have h0 := hInj 0 (j + 1) (by simp) (by simp [hj]) (by simpa using hEq.symm)
          omega
        · have := hInj (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by simpa using hEq)
          omega

theorem list_nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map.mpr ⟨a, hm, rfl⟩), ih h.2⟩

theorem nat_toDigitsCore_no_underscore (fuel n : Nat) (acc : List Char)
    (hAcc : '_' ∉ acc) : '_' ∉ Nat.toDigitsCore 10 fuel n acc := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ f ih =>
      unfold Nat.toDigitsCore
      dsimp only
      have hDig : Nat.digitChar (n % 10) ≠ '_' := by
        have hLt : n % 10 < 10 := Nat.mod_lt _ (by omega)
        match hM : n % 10 with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
        | k + 10 => omega
      split
      · intro hMem
        rcases List.mem_cons.mp hMem with hEq | hIn
        · exact hDig hEq.symm
        · exact hAcc hIn
      · exact ih (n / 10) (Nat.digitChar (n % 10) :: acc) fun hMem => by
          rcases List.mem_cons.mp hMem with hEq | hIn
          · exact hDig hEq.symm
          · exact hAcc hIn

theorem nat_toString_no_underscore (n : Nat) :
    '_' ∉ (toString n).toList := by
  change '_' ∉ (Nat.repr n).toList
  unfold Nat.repr Nat.toDigits
  have hL : (String.ofList (Nat.toDigitsCore 10 (n + 1) n [])).toList =
      Nat.toDigitsCore 10 (n + 1) n [] := by simp
  rw [hL]
  exact nat_toDigitsCore_no_underscore (n + 1) n [] (by simp)

theorem list_append_sep_inj_right {α : Type} (sep : α)
    (a b c d : List α) (hc : sep ∉ c) (hd : sep ∉ d)
    (hEq : a ++ sep :: c = b ++ sep :: d) : c = d := by
  have hRev : c.reverse ++ sep :: a.reverse = d.reverse ++ sep :: b.reverse := by
    have := congrArg List.reverse hEq
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using this
  have hc' : sep ∉ c.reverse := by simpa using hc
  have hd' : sep ∉ d.reverse := by simpa using hd
  have go : ∀ (x y u v : List α), sep ∉ x → sep ∉ y →
      x ++ sep :: u = y ++ sep :: v → x = y := by
    intro x
    induction x with
    | nil =>
        intro y u v _ hy h
        cases y with
        | nil => rfl
        | cons y0 ys =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exact absurd h.1.symm (by intro hEq'; exact hy (hEq' ▸ List.mem_cons_self))
    | cons x0 xs ih =>
        intro y u v hx hy h
        cases y with
        | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exact absurd h.1 (by intro hEq'; exact hx (hEq' ▸ List.mem_cons_self))
        | cons y0 ys =>
            simp only [List.cons_append, List.cons.injEq] at h
            have hXs := ih ys u v
              (fun hm => hx (List.mem_cons_of_mem _ hm))
              (fun hm => hy (List.mem_cons_of_mem _ hm)) h.2
            rw [h.1, hXs]
  have hCR := go c.reverse d.reverse a.reverse b.reverse hc' hd' hRev
  exact List.reverse_inj.mp hCR

theorem nat_toString_inj {i j : Nat} (h : toString i = toString j) : i = j := by
  have hRepr : Nat.repr i = Nat.repr j := h
  have hDig : ∀ (n : Nat), (Nat.repr n).toList.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0 = n := by
    have hCore : ∀ (fuel n : Nat) (acc : List Char), n < 10 ^ fuel →
        (Nat.toDigitsCore 10 fuel n acc).foldl (fun s c => s * 10 + (c.toNat - '0'.toNat)) 0 =
        acc.foldl (fun s c => s * 10 + (c.toNat - '0'.toNat)) n := by
      intro fuel
      induction fuel with
      | zero =>
          intro n acc hLt
          simp only [Nat.pow_zero] at hLt
          have hZ : n = 0 := by omega
          subst hZ; rfl
      | succ f ih =>
          intro n acc hLt
          unfold Nat.toDigitsCore
          dsimp only
          have hDigVal : ∀ d, d < 10 → (Nat.digitChar d).toNat - '0'.toNat = d := by
            intro d hd
            match d with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
            | k + 10 => omega
          split
          · rename_i hDiv0
            have hN10 : n < 10 := by
              have hEq0 : n / 10 = 0 := by simpa using hDiv0
              omega
            have hMod : n % 10 = n := Nat.mod_eq_of_lt hN10
            rw [List.foldl_cons, hMod, hDigVal n hN10]
            simp
          · rename_i hDivNe
            have hDivLt : n / 10 < 10 ^ f := by
              have : 10 ^ (f + 1) = 10 ^ f * 10 := Nat.pow_succ _ _
              omega
            rw [ih (n / 10) (Nat.digitChar (n % 10) :: acc) hDivLt, List.foldl_cons]
            rw [hDigVal (n % 10) (Nat.mod_lt _ (by omega))]
            have hRe : n / 10 * 10 + n % 10 = n := by omega
            rw [hRe]
    intro n
    have hPow : n < 10 ^ (n + 1) := by
      induction n with
      | zero => decide
      | succ k ihk =>
          have hPos : 0 < 10 ^ (k + 1) := Nat.pow_pos (by decide : 0 < 10)
          have hMul : 10 ^ (k + 1) * 10 = 10 ^ (k + 2) := (Nat.pow_succ 10 (k + 1)).symm
          omega
    unfold Nat.repr Nat.toDigits
    have hL : (String.ofList (Nat.toDigitsCore 10 (n + 1) n [])).toList =
        Nat.toDigitsCore 10 (n + 1) n [] := by simp
    rw [hL]
    simpa using hCore (n + 1) n [] hPow
  have hi := hDig i
  have hj := hDig j
  rw [hRepr] at hi
  exact hi.symm.trans hj

theorem runtimeImport_itemName_inj {i j : Nat} {op1 op2 : RuntimeOp}
    (h : (runtimeImport i op1).itemName = (runtimeImport j op2).itemName) : i = j := by
  unfold runtimeImport at h
  have hStr : op1.stem ++ "_" ++ toString i = op2.stem ++ "_" ++ toString j := by
    simpa [toString, String.append_assoc] using h
  have hList : op1.stem.toList ++ '_' :: (toString i).toList =
      op2.stem.toList ++ '_' :: (toString j).toList := by
    have h1 := congrArg String.toList hStr
    have hU : "_".toList = ['_'] := by decide
    have hA1 : (op1.stem ++ "_" ++ toString i).toList =
        op1.stem.toList ++ '_' :: (toString i).toList := by
      rw [String.toList_append, String.toList_append, hU, List.append_assoc]; rfl
    have hA2 : (op2.stem ++ "_" ++ toString j).toList =
        op2.stem.toList ++ '_' :: (toString j).toList := by
      rw [String.toList_append, String.toList_append, hU, List.append_assoc]; rfl
    rw [hA1, hA2] at h1; exact h1
  have hEqList := list_append_sep_inj_right '_' op1.stem.toList op2.stem.toList
    (toString i).toList (toString j).toList
    (nat_toString_no_underscore i) (nat_toString_no_underscore j) hList
  have hEqStr : toString i = toString j := String.ext hEqList
  exact nat_toString_inj hEqStr

theorem validateOperations_iff (ops : List RuntimeOp) (idx : Nat) :
    validateOperations ops idx = .ok () ↔
      ∀ op ∈ ops, op.abiWellFormed = true ∧ op.isClosure = false := by
  induction ops generalizing idx with
  | nil =>
      constructor
      · intro _ op h; cases h
      · intro _; rfl
  | cons op rest ih =>
      unfold validateOperations
      simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      by_cases hWf : op.abiWellFormed = true
      · simp only [hWf, ↓reduceIte]
        by_cases hCl : op.isClosure = true
        · simp only [hCl, ↓reduceIte, reduceCtorEq, false_iff]
          intro hAll
          have := (hAll op List.mem_cons_self).2
          rw [hCl] at this; cases this
        · have hClF : op.isClosure = false := by cases hc : op.isClosure <;> simp_all
          simp only [hClF, Bool.false_eq_true, ↓reduceIte]
          rw [ih (idx + 1)]
          constructor
          · intro hR x hx
            rcases List.mem_cons.mp hx with rfl | hIn
            · exact ⟨hWf, hClF⟩
            · exact hR x hIn
          · intro hAll x hx
            exact hAll x (List.mem_cons_of_mem _ hx)
      · simp only [hWf, ↓reduceIte, reduceCtorEq, false_iff]
        intro hAll
        exact hWf (hAll op List.mem_cons_self).1

theorem signature_beq_refl (s : Signature) : (s == s) = true := by
  cases s with
  | mk ps rs =>
      change Fir.Wasm.instBEqSignature.beq ⟨ps, rs⟩ ⟨ps, rs⟩ = true
      unfold Fir.Wasm.instBEqSignature.beq
      have hArr : ∀ (xs : Array AbiKind), (xs == xs) = true := by
        intro xs
        exact beq_self_eq_true xs
      simp only [hArr ps, hArr rs, Bool.and_self]

theorem runtimeImport_beq_refl (idx : Nat) (op : RuntimeOp) :
    (runtimeImport idx op == runtimeImport idx op) = true := by
  change Fir.Wasm.instBEqImport.beq (runtimeImport idx op) (runtimeImport idx op) = true
  unfold Fir.Wasm.instBEqImport.beq runtimeImport
  have hK : (ImportKey.runtime op == ImportKey.runtime op) = true := beq_self_eq_true _
  have hM : ("fir" == "fir") = true := rfl
  have hI : (s!"{op.stem}_{idx}" == s!"{op.stem}_{idx}") = true := beq_self_eq_true _
  have hS : (op.signature == op.signature) = true := signature_beq_refl _
  have hE : ((none : Option ExternalTypes) == none) = true := rfl
  simp only [hK, hM, hI, hS, hE, Bool.and_self]

theorem validateImportPrefix_runtime_refl (ops : Array RuntimeOp) :
    validateImportPrefix (ops.mapIdx runtimeImport).toList (ops.mapIdx runtimeImport).toList 0 = .ok () := by
  have hGo : ∀ (xs : List Fir.Wasm.Import) (idx : Nat),
      (∀ a ∈ xs, (a == a) = true) →
      validateImportPrefix xs xs idx = .ok () := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons a rest ih =>
        intro idx hAll
        unfold validateImportPrefix
        simp only [hAll a List.mem_cons_self, ↓reduceIte]
        exact ih (idx + 1) (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
  apply hGo
  intro imp hMem
  obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp (Array.mem_toList_iff.mp hMem)
  exact runtimeImport_beq_refl i ops[i]

theorem runtimeImports_filter_none (ops : Array RuntimeOp) :
    (ops.mapIdx runtimeImport).filter (·.operation?.isNone) = #[] := by
  rw [← Array.toList_eq_nil_iff, Array.toList_filter, List.filter_eq_nil_iff]
  intro imp hMem
  have hIn : imp ∈ ops.mapIdx runtimeImport := Array.mem_toList_iff.mp hMem
  obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp hIn
  simp [runtimeImport, Import.operation?]

theorem runtimeImports_filterMap_decl (ops : Array RuntimeOp) :
    (ops.mapIdx runtimeImport).filterMap (·.declaration?) = #[] := by
  rw [← Array.toList_eq_nil_iff, Array.toList_filterMap, List.filterMap_eq_nil_iff]
  intro imp hMem
  have hIn : imp ∈ ops.mapIdx runtimeImport := Array.mem_toList_iff.mp hMem
  obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp hIn
  simp [runtimeImport, Import.declaration?]

theorem runtimeImports_keys_nodup (ops : Array RuntimeOp)
    (hNd : ops.toList.Nodup) :
    firstDuplicateIndexed? ((ops.mapIdx runtimeImport).map (·.key)) = none := by
  apply firstDuplicateIndexed?_none_of_nodup_poly
  have hEq : ((ops.mapIdx runtimeImport).map (·.key)) = ops.map ImportKey.runtime := by
    apply Array.ext (by simp)
    intro i h1 h2
    simp [runtimeImport]
  rw [hEq, Array.toList_map, list_nodup_iff_getElem_inj]
  intro i j hi hj hE
  simp only [List.getElem_map] at hE
  injection hE with hOp
  exact (list_nodup_iff_getElem_inj _).mp hNd i j (by simpa using hi) (by simpa using hj) hOp

theorem runtimeImports_names_nodup (ops : Array RuntimeOp) :
    firstDuplicateIndexed? ((ops.mapIdx runtimeImport).map fun i => (i.moduleName, i.itemName)) = none := by
  apply firstDuplicateIndexed?_none_of_nodup_poly
  rw [list_nodup_iff_getElem_inj]
  intro i j hi hj hEq
  simp only [Array.toList_map, List.getElem_map, Array.getElem_toList, Array.getElem_mapIdx] at hEq
  exact runtimeImport_itemName_inj (Prod.mk.inj hEq).2

/-- Syntactic occurrence of `.call (.runtime op)` anywhere inside an instruction. -/
def HasRuntimeOpInstr (op : RuntimeOp) : Instruction → Prop
  | .call (.runtime r) => op = r
  | .block _ b => ∃ (i : Instruction) (_ : i ∈ b), HasRuntimeOpInstr op i
  | .loop _ b => ∃ (i : Instruction) (_ : i ∈ b), HasRuntimeOpInstr op i
  | .ifElse t e => (∃ (i : Instruction) (_ : i ∈ t), HasRuntimeOpInstr op i) ∨
      (∃ (i : Instruction) (_ : i ∈ e), HasRuntimeOpInstr op i)
  | _ => False
termination_by instr => sizeOf instr
decreasing_by
  · have h := List.sizeOf_lt_of_mem ‹_ ∈ b›; simp only [Instruction.block.sizeOf_spec]; omega
  · have h := List.sizeOf_lt_of_mem ‹_ ∈ b›; simp only [Instruction.loop.sizeOf_spec]; omega
  · have h := List.sizeOf_lt_of_mem ‹_ ∈ t›; simp only [Instruction.ifElse.sizeOf_spec]; omega
  · have h := List.sizeOf_lt_of_mem ‹_ ∈ e›; simp only [Instruction.ifElse.sizeOf_spec]; omega

theorem collectInstruction_foldl_spec
    (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hNd : st.1.toList.Nodup)
    (hInv : ∀ x, st.2.contains x = true ↔ x ∈ st.1.toList) :
    let res := xs.foldl collectRuntimeOpsFrom.collectInstruction st
    res.1.toList.Nodup ∧
    (∀ x, res.2.contains x = true ↔ x ∈ res.1.toList) ∧
    (∀ x, x ∈ res.1.toList ↔ x ∈ st.1.toList ∨ ∃ i ∈ xs, HasRuntimeOpInstr x i) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs st with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => exact ⟨hNd, hInv, by intro x; simp⟩
      | cons i rest =>
          have hOne :
              let st1 := collectRuntimeOpsFrom.collectInstruction st i
              st1.1.toList.Nodup ∧
              (∀ x, st1.2.contains x = true ↔ x ∈ st1.1.toList) ∧
              (∀ x, x ∈ st1.1.toList ↔ x ∈ st.1.toList ∨ HasRuntimeOpInstr x i) := by
            cases i with
            | call t =>
                cases t with
                | declaration _ =>
                    unfold collectRuntimeOpsFrom.collectInstruction
                    exact ⟨hNd, hInv, by intro x; simp [HasRuntimeOpInstr]⟩
                | runtime rop =>
                    unfold collectRuntimeOpsFrom.collectInstruction
                    by_cases hC : st.2.contains rop = true
                    · simp only [hC, ↓reduceIte]
                      have hMemRop : rop ∈ st.1.toList := (hInv rop).mp hC
                      refine ⟨hNd, hInv, fun x => ?_⟩
                      simp only [HasRuntimeOpInstr]
                      constructor
                      · intro hx; exact Or.inl hx
                      · rintro (hx | hEq); exact hx; rw [hEq]; exact hMemRop
                    · have hCF : st.2.contains rop = false := Bool.eq_false_iff.mpr hC
                      simp only [hCF, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨?_, ?_, ?_⟩
                      · rw [Array.toList_push, List.nodup_append]
                        refine ⟨hNd, by simp, fun a ha b hb => ?_⟩
                        simp only [List.mem_singleton] at hb; subst hb
                        intro hEq; subst hEq
                        exact hC ((hInv a).mpr ha)
                      · intro x
                        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
                          hInv x, Array.toList_push, List.mem_append, List.mem_singleton]
                        constructor
                        · rintro (hEq | h); exact Or.inr hEq.symm; exact Or.inl h
                        · rintro (h | hEq); exact Or.inr h; exact Or.inl hEq.symm
                      · intro x
                        rw [Array.toList_push, List.mem_append, List.mem_singleton]
                        simp [HasRuntimeOpInstr]
            | block _ b =>
                unfold collectRuntimeOpsFrom.collectInstruction
                have hB := ih (sizeOf b) (by simp +arith) b st hNd hInv rfl
                refine ⟨hB.1, hB.2.1, fun x => ?_⟩
                rw [hB.2.2 x]; simp only [HasRuntimeOpInstr]
                exact ⟨fun h => h.imp_right fun ⟨j, hj, hJ⟩ => ⟨j, hj, hJ⟩,
                       fun h => h.imp_right fun ⟨j, hj, hJ⟩ => ⟨j, hj, hJ⟩⟩
            | loop _ b =>
                unfold collectRuntimeOpsFrom.collectInstruction
                have hB := ih (sizeOf b) (by simp +arith) b st hNd hInv rfl
                refine ⟨hB.1, hB.2.1, fun x => ?_⟩
                rw [hB.2.2 x]; simp only [HasRuntimeOpInstr]
                exact ⟨fun h => h.imp_right fun ⟨j, hj, hJ⟩ => ⟨j, hj, hJ⟩,
                       fun h => h.imp_right fun ⟨j, hj, hJ⟩ => ⟨j, hj, hJ⟩⟩
            | ifElse t e =>
                unfold collectRuntimeOpsFrom.collectInstruction
                have h1 := ih (sizeOf t) (by simp +arith) t st hNd hInv rfl
                have h2 := ih (sizeOf e) (by simp +arith) e _ h1.1 h1.2.1 rfl
                refine ⟨h2.1, h2.2.1, fun x => ?_⟩
                rw [h2.2.2 x, h1.2.2 x]
                simp only [HasRuntimeOpInstr]
                constructor
                · rintro ((hS | ⟨j, hj, hJ⟩) | ⟨j, hj, hJ⟩)
                  · exact Or.inl hS
                  · exact Or.inr (Or.inl ⟨j, hj, hJ⟩)
                  · exact Or.inr (Or.inr ⟨j, hj, hJ⟩)
                · rintro (hS | ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩)
                  · exact Or.inl (Or.inl hS)
                  · exact Or.inl (Or.inr ⟨j, hj, hJ⟩)
                  · exact Or.inr ⟨j, hj, hJ⟩
            | _ =>
                unfold collectRuntimeOpsFrom.collectInstruction
                exact ⟨hNd, hInv, by intro x; simp [HasRuntimeOpInstr]⟩
          rw [List.foldl_cons]
          have h2 := ih (sizeOf rest) (by simp +arith) rest _ hOne.1 hOne.2.1 rfl
          refine ⟨h2.1, h2.2.1, fun x => ?_⟩
          rw [h2.2.2 x, hOne.2.2 x]
          constructor
          · rintro ((hS | hI) | ⟨j, hj, hJ⟩)
            · exact Or.inl hS
            · exact Or.inr ⟨i, List.mem_cons_self, hI⟩
            · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hJ⟩
          · rintro (hS | ⟨j, hj, hJ⟩)
            · exact Or.inl (Or.inl hS)
            · rcases List.mem_cons.mp hj with rfl | hR
              · exact Or.inl (Or.inr hJ)
              · exact Or.inr ⟨j, hR, hJ⟩

theorem collectRuntimeOps_nodup_and_mem (fns : Array Function) :
    (collectRuntimeOps fns).toList.Nodup ∧
    ∀ op, op ∈ (collectRuntimeOps fns).toList ↔
      ∃ fn ∈ fns.toList, ∃ i ∈ fn.body, HasRuntimeOpInstr op i := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  have hGo : ∀ (ls : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      st.1.toList.Nodup → (∀ x, st.2.contains x = true ↔ x ∈ st.1.toList) →
      let res := ls.foldl (fun state fn =>
        fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st
      res.1.toList.Nodup ∧
      (∀ x, res.2.contains x = true ↔ x ∈ res.1.toList) ∧
      (∀ x, x ∈ res.1.toList ↔ x ∈ st.1.toList ∨ ∃ fn ∈ ls, ∃ i ∈ fn.body, HasRuntimeOpInstr x i) := by
    intro ls
    induction ls with
    | nil => intro st hNd hInv; exact ⟨hNd, hInv, by intro x; simp⟩
    | cons fn rest ih =>
        intro st hNd hInv
        rw [List.foldl_cons]
        have h1 := collectInstruction_foldl_spec fn.body st hNd hInv
        have h2 := ih _ h1.1 h1.2.1
        refine ⟨h2.1, h2.2.1, fun x => ?_⟩
        rw [h2.2.2 x, h1.2.2 x]
        constructor
        · rintro ((hS | hFn) | ⟨g, hg, hG⟩)
          · exact Or.inl hS
          · exact Or.inr ⟨fn, List.mem_cons_self, hFn⟩
          · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hG⟩
        · rintro (hS | ⟨g, hg, hG⟩)
          · exact Or.inl (Or.inl hS)
          · rcases List.mem_cons.mp hg with rfl | hR
            · exact Or.inl (Or.inr hG)
            · exact Or.inr ⟨g, hR, hG⟩
  have hInit : (#[] : Array RuntimeOp).toList.Nodup ∧
      (∀ x, (Std.HashSet.emptyWithCapacity (0 + fns.size) : Std.HashSet RuntimeOp).contains x = true ↔
        x ∈ (#[] : Array RuntimeOp).toList) := ⟨by simp, fun x => by simp⟩
  have hF := hGo fns.toList (#[], Std.HashSet.emptyWithCapacity (0 + fns.size)) hInit.1 hInit.2
  have hEqStart : ((#[], Array.foldl (fun seen operation => seen.insert operation)
      (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + fns.size)) #[]) :
      Array RuntimeOp × Std.HashSet RuntimeOp) =
      (#[], Std.HashSet.emptyWithCapacity (0 + fns.size)) := rfl
  dsimp only
  rw [hEqStart, ← Array.foldl_toList]
  refine ⟨hF.1, fun op => ?_⟩
  simpa using hF.2.2 op

theorem checkIndex_eq_of_runtimeImports (m : Fir.Wasm.Module)
    (hImps : m.imports = m.runtimeOperations.mapIdx runtimeImport)
    (hFnNd : (m.functions.map (·.name)).toList.Nodup) :
    (∀ op, m.checkIndex.callSignature? (.runtime op) =
      if op ∈ m.runtimeOperations.toList then some op.signature else none) ∧
    (∀ nm, m.checkIndex.callSignature? (.declaration nm) =
      (m.functions.find? (·.name == nm)).map Function.signature) ∧
    (∀ t, m.callSignature? t = m.checkIndex.callSignature? t) := by
  have hRtFold : ∀ (ops : List RuntimeOp) (s : Std.HashSet RuntimeOp) (op : RuntimeOp),
      (ops.foldl (fun acc o => acc.insert o) s).contains op = true ↔
        s.contains op = true ∨ op ∈ ops := by
    intro ops
    induction ops with
    | nil => intro s op; simp
    | cons a tl ih =>
        intro s op
        rw [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ((rfl | hS) | hTl); exact Or.inr List.mem_cons_self
          exact Or.inl hS; exact Or.inr (List.mem_cons_of_mem _ hTl)
        · rintro (hS | hM)
          · exact Or.inl (Or.inr hS)
          · rcases List.mem_cons.mp hM with rfl | hTl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hTl
  have hRt : ∀ op, m.checkIndex.callSignature? (.runtime op) =
      if op ∈ m.runtimeOperations.toList then some op.signature else none := by
    intro op
    dsimp only [Module.checkIndex, CheckIndex.callSignature?]
    rw [hImps]
    have hFoldImp : ∀ (ls : List Fir.Wasm.Import) (s : Std.HashSet RuntimeOp),
        (ls.foldl (fun calls imp => match imp.operation? with
          | some o => calls.insert o | none => calls) s).contains op = true ↔
          s.contains op = true ∨ ∃ imp ∈ ls, imp.operation? = some op := by
      intro ls
      induction ls with
      | nil => intro s; simp
      | cons imp tl ih =>
          intro s
          rw [List.foldl_cons, ih]
          cases hOp : imp.operation? with
          | none =>
              constructor
              · rintro (hS | ⟨x, hx, hX⟩)
                · exact Or.inl hS
                · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hX⟩
              · rintro (hS | ⟨x, hx, hX⟩)
                · exact Or.inl hS
                · rcases List.mem_cons.mp hx with rfl | hT
                  · rw [hOp] at hX; cases hX
                  · exact Or.inr ⟨x, hT, hX⟩
          | some rop =>
              rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
              constructor
              · rintro ((rfl | hS) | ⟨x, hx, hX⟩)
                · exact Or.inr ⟨imp, List.mem_cons_self, hOp⟩
                · exact Or.inl hS
                · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hX⟩
              · rintro (hS | ⟨x, hx, hX⟩)
                · exact Or.inl (Or.inr hS)
                · rcases List.mem_cons.mp hx with rfl | hT
                  · rw [hOp] at hX; injection hX with hEq; exact Or.inl (Or.inl hEq)
                  · exact Or.inr ⟨x, hT, hX⟩
    have hC : ((m.runtimeOperations.mapIdx runtimeImport).foldl
        (init := Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
        fun calls import_ =>
          match import_.operation? with
          | some operation => calls.insert operation
          | none => calls).contains op = true ↔
        op ∈ m.runtimeOperations.toList := by
      rw [← Array.foldl_toList, hFoldImp]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨imp, hImp, hOp⟩
        obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp (Array.mem_toList_iff.mp hImp)
        simp only [runtimeImport, Import.operation?, Option.some.injEq] at hOp
        rw [← hOp]; exact Array.getElem_mem_toList hi
      · intro hMem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
        exact ⟨runtimeImport i m.runtimeOperations[i],
          Array.mem_toList_iff.mpr (Array.mem_mapIdx.mpr ⟨i, hi, rfl⟩), rfl⟩
    by_cases hMem : op ∈ m.runtimeOperations.toList
    · have hT := hC.mpr hMem
      change (if ((m.runtimeOperations.mapIdx runtimeImport).foldl
          (init := Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
          fun calls import_ =>
            match import_.operation? with
            | some operation => calls.insert operation
            | none => calls).contains op = true then some op.signature else none) = _
      rw [hT]; simp [hMem]
    · have hF : ((m.runtimeOperations.mapIdx runtimeImport).foldl
          (init := Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
          fun calls import_ =>
            match import_.operation? with
            | some operation => calls.insert operation
            | none => calls).contains op = false := by
        cases hB : ((m.runtimeOperations.mapIdx runtimeImport).foldl
          (init := Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
          fun calls import_ =>
            match import_.operation? with
            | some operation => calls.insert operation
            | none => calls).contains op
        · rfl
        · exact absurd (hC.mp hB) hMem
      change (if ((m.runtimeOperations.mapIdx runtimeImport).foldl
          (init := Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
          fun calls import_ =>
            match import_.operation? with
            | some operation => calls.insert operation
            | none => calls).contains op = true then some op.signature else none) = _
      rw [hF]; simp [hMem]
  have hImpFoldNone : ∀ (f : Std.HashMap Name Signature → Fir.Wasm.Import → Std.HashMap Name Signature)
      (ops : Array RuntimeOp) (acc : Std.HashMap Name Signature),
      (∀ acc imp, imp.declaration? = none → f acc imp = acc) →
      (ops.mapIdx runtimeImport).toList.foldl f acc = acc := by
    intro f ops acc hf
    have go : ∀ (ls : List Fir.Wasm.Import) (a : Std.HashMap Name Signature),
        (∀ i ∈ ls, i.declaration? = none) → ls.foldl f a = a := by
      intro ls
      induction ls with
      | nil => intro a _; rfl
      | cons i tl ih =>
          intro a hN
          rw [List.foldl_cons, hf a i (hN i List.mem_cons_self)]
          exact ih a (fun x hx => hN x (List.mem_cons_of_mem _ hx))
    apply go
    intro imp hM
    obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp (Array.mem_toList_iff.mp hM)
    rfl
  have hDecl : ∀ nm, m.checkIndex.callSignature? (.declaration nm) =
      (m.functions.find? (·.name == nm)).map Function.signature := by
    intro nm
    dsimp only [Module.checkIndex, CheckIndex.callSignature?]
    rw [hImps]
    simp only [← Array.foldl_toList]
    rw [hImpFoldNone _ m.runtimeOperations _ (fun acc imp hN => by simp [hN])]
    have hFold : ∀ (fns : List Function) (acc : Std.HashMap Name Signature),
        (fns.map (·.name)).Nodup →
        (∀ fn ∈ fns, acc.contains fn.name = false) →
        ∀ q, (fns.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc).get? q =
          match fns.find? (·.name == q) with
          | some fn => some fn.signature
          | none => acc.get? q := by
      intro fns
      induction fns with
      | nil => intro acc _ _ q; rfl
      | cons fn rest ih =>
          intro acc hNd hFresh q
          simp only [List.map_cons, List.nodup_cons] at hNd
          have hInsEq : insertDeclarationCall acc fn.name fn.signature = acc.insert fn.name fn.signature := by
            unfold insertDeclarationCall
            simp [hFresh fn List.mem_cons_self]
          rw [List.foldl_cons, hInsEq, ih]
          · simp only [List.find?_cons]
            by_cases hEq : (fn.name == q) = true
            · have hEq' : fn.name = q := beq_iff_eq.mp hEq
              subst hEq'
              have hNone : rest.find? (·.name == fn.name) = none := by
                rw [List.find?_eq_none]
                intro g hg
                simp only [beq_iff_eq]
                intro hG
                exact hNd.1 (List.mem_map.mpr ⟨g, hg, hG⟩)
              rw [hEq, hNone, Std.HashMap.get?_insert]
              simp
            · simp only [hEq]
              cases rest.find? (·.name == q) with
              | some g => rfl
              | none =>
                  have hNe : fn.name ≠ q := fun h => hEq (beq_iff_eq.mpr h)
                  rw [Std.HashMap.get?_insert]
                  simp [beq_iff_eq, hNe]
          · exact hNd.2
          · intro g hg
            have hNe : (fn.name == g.name) = false := by
              cases hb : (fn.name == g.name)
              · rfl
              · exact absurd (List.mem_map.mpr ⟨g, hg, (beq_iff_eq.mp hb).symm⟩) hNd.1
            rw [Std.HashMap.contains_insert]
            simp [hNe, hFresh g (List.mem_cons_of_mem _ hg)]
    have hMain := hFold m.functions.toList
      (Std.HashMap.emptyWithCapacity ((m.runtimeOperations.mapIdx runtimeImport).size + m.functions.size))
      (by simpa [Array.toList_map] using hFnNd) (fun _ _ => by simp) nm
    rw [hMain, ← Array.find?_toList]
    cases m.functions.toList.find? (·.name == nm) <;> simp
  have hCall : ∀ t, m.callSignature? t = m.checkIndex.callSignature? t := by
    intro t
    cases t with
    | runtime op =>
        rw [hRt op]
        dsimp only [Module.callSignature?]
        rw [hImps]
        have hAnyIff : ((m.runtimeOperations.mapIdx runtimeImport).any
            fun imp => imp.key == ImportKey.runtime op) = true ↔
            op ∈ m.runtimeOperations.toList := by
          rw [← Array.any_toList, List.any_eq_true]
          constructor
          · rintro ⟨imp, hImp, hEq⟩
            obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp (Array.mem_toList_iff.mp hImp)
            have hK : ImportKey.runtime m.runtimeOperations[i] = ImportKey.runtime op := beq_iff_eq.mp hEq
            injection hK with hOpEq; rw [← hOpEq]; exact Array.getElem_mem_toList hi
          · intro hMem
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
            exact ⟨runtimeImport i m.runtimeOperations[i],
              Array.mem_toList_iff.mpr (Array.mem_mapIdx.mpr ⟨i, hi, rfl⟩), beq_self_eq_true _⟩
        by_cases hMem : op ∈ m.runtimeOperations.toList
        · rw [hAnyIff.mpr hMem]; simp [hMem]
        · have hF : ((m.runtimeOperations.mapIdx runtimeImport).any
              fun imp => imp.key == ImportKey.runtime op) = false := by
            cases hb : (m.runtimeOperations.mapIdx runtimeImport).any (fun imp => imp.key == ImportKey.runtime op)
            · rfl
            · exact absurd (hAnyIff.mp hb) hMem
          rw [hF]; simp [hMem]
    | declaration nm =>
        rw [hDecl nm]
        simp only [Module.callSignature?, hImps]
        have hImpNone : (m.runtimeOperations.mapIdx runtimeImport).find?
            (·.declaration? == some nm) = none := by
          rw [← Array.find?_toList, List.find?_eq_none]
          intro imp hM
          obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp (Array.mem_toList_iff.mp hM)
          simp [runtimeImport, Import.declaration?]
        rw [hImpNone]
  exact ⟨hRt, hDecl, hCall⟩

/-- Checking instructions depends only on `callSignature?` for runtime operations
that actually appear syntactically in `xs`. -/
theorem checkInstructions_mono_rt
    {ctx1 ctx2 : CheckContext} {st : Option OperandStack}
    {xs : List Instruction} {flow : Flow}
    (hFnName : ctx1.function.name = ctx2.function.name)
    (hFnRes : ctx1.function.results = ctx2.function.results)
    (hLoc : ∀ v k, ctx1.localKind? v = some k → ctx2.localKind? v = some k)
    (hLab : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlob : ∀ (idx : Nat) (k : AbiKind), ctx1.globalKinds[idx]? = some k → ctx2.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, ctx1.callSignature? (.declaration c) = some s →
      ctx2.callSignature? (.declaration c) = some s)
    (hRt : ∀ op s, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      ctx1.callSignature? (.runtime op) = some s →
      ctx2.callSignature? (.runtime op) = some s)
    (hOk : checkInstructions ctx1 st xs = .ok flow) :
    checkInstructions ctx2 st xs = .ok flow := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing ctx1 ctx2 st xs flow with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => exact hOk
      | cons i rest =>
          rw [checkInstructions_cons] at hOk ⊢
          simp only [Bind.bind, Except.bind] at hOk ⊢
          cases hI1 : checkInstruction ctx1 st i with
          | error e => rw [hI1] at hOk; cases hOk
          | ok f1 =>
              rw [hI1] at hOk
              have hI2 : checkInstruction ctx2 st i = .ok f1 := by
                have hPop : ∀ s exp, popKinds ctx1.function.name s exp = popKinds ctx2.function.name s exp := by
                  intro s exp; rw [hFnName]
                cases i with
                | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
                | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _ | i64Store _ _
                | f32Store _ | f64Store _
                | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
                | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
                | i64Load32S _ _ | i64Load32U _ _ | f32Load _ | f64Load _
                | memorySize | memoryGrow =>
                    unfold checkInstruction at hI1 ⊢
                    simp only [checkStorePhysical, checkLoadPhysical, Bind.bind, Except.bind,
                      pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hI1 ⊢
                    first
                    | (cases hm1 : ctx1.module.memory.isSome with
                       | false => simp [hm1] at hI1
                       | true => simpa [hm1, hMem hm1, hFnName] using hI1)
                    | (split at hI1
                       · split
                         · cases hm1 : ctx1.module.memory.isSome with
                           | false => simp [hm1] at hI1
                           | true => simpa [hm1, hMem hm1, hFnName] using hI1
                         · contradiction
                       · cases hI1)
                | localGet v =>
                    unfold checkInstruction at hI1 ⊢
                    cases hl : ctx1.localKind? v with
                    | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at hI1
                    | some k =>
                        rw [hl] at hI1; rw [hLoc v k hl]; exact hI1
                | localGetObject v =>
                    unfold checkInstruction at hI1 ⊢
                    cases hl : ctx1.localKind? v with
                    | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at hI1
                    | some k =>
                        rw [hl] at hI1; rw [hLoc v k hl]; simpa [hFnName] using hI1
                | localSet v =>
                    unfold checkInstruction at hI1 ⊢
                    cases hl : ctx1.localKind? v with
                    | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at hI1
                    | some k =>
                        rw [hl] at hI1; rw [hLoc v k hl]; simpa [hFnName] using hI1
                | globalGet idx k =>
                    unfold checkInstruction at hI1 ⊢
                    cases hg : ctx1.globalKinds[idx]? with
                    | none => simp [hg, throw, throwThe, MonadExceptOf.throw] at hI1
                    | some ek =>
                        rw [hg] at hI1; rw [hGlob idx ek hg]; simpa [hFnName] using hI1
                | globalSet idx k =>
                    unfold checkInstruction at hI1 ⊢
                    cases hg : ctx1.globalKinds[idx]? with
                    | none => simp [hg, throw, throwThe, MonadExceptOf.throw] at hI1
                    | some ek =>
                        rw [hg] at hI1; rw [hGlob idx ek hg]; simpa [hFnName] using hI1
                | call t =>
                    unfold checkInstruction at hI1 ⊢
                    cases t with
                    | declaration c =>
                        cases hc : ctx1.callSignature? (.declaration c) with
                        | none => simp [hc, throw, throwThe, MonadExceptOf.throw] at hI1
                        | some sig =>
                            rw [hc] at hI1; rw [hDecl c sig hc]; simpa [hFnName] using hI1
                    | runtime op =>
                        cases hc : ctx1.callSignature? (.runtime op) with
                        | none => simp [hc, throw, throwThe, MonadExceptOf.throw] at hI1
                        | some sig =>
                            rw [hc] at hI1
                            rw [hRt op sig ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩ hc]
                            simpa [hFnName] using hI1
                | br lbl =>
                    unfold checkInstruction at hI1 ⊢
                    have hFind : ctx1.findLabel? lbl = ctx2.findLabel? lbl := by
                      simp [CheckContext.findLabel?, hLab]
                    simpa [hFind, hFnName] using hI1
                | ret =>
                    simpa [checkInstruction, hFnName, hFnRes] using hI1
                | block lbl b =>
                    unfold checkInstruction at hI1 ⊢
                    simp only [Bind.bind, Except.bind] at hI1 ⊢
                    cases hb : checkInstructions { ctx1 with labels := { fvarId := lbl, stack? := st } :: ctx1.labels } st b with
                    | error e => rw [hb] at hI1; cases hI1
                    | ok bf =>
                        rw [hb] at hI1
                        have hb2 := ih (sizeOf b) (by simp +arith)
                          (ctx1 := { ctx1 with labels := { fvarId := lbl, stack? := st } :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := { fvarId := lbl, stack? := st } :: ctx2.labels })
                          hFnName hFnRes hLoc (by simp [hLab]) hMem hGlob hDecl
                          (fun op s ⟨j, hj, hJ⟩ => hRt op s ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                          hb rfl
                        rw [hb2]; simpa [hFnName] using hI1
                | loop lbl b =>
                    unfold checkInstruction at hI1 ⊢
                    simp only [Bind.bind, Except.bind] at hI1 ⊢
                    cases hb : checkInstructions { ctx1 with labels := { fvarId := lbl, stack? := st } :: ctx1.labels } st b with
                    | error e => rw [hb] at hI1; cases hI1
                    | ok bf =>
                        rw [hb] at hI1
                        have hb2 := ih (sizeOf b) (by simp +arith)
                          (ctx1 := { ctx1 with labels := { fvarId := lbl, stack? := st } :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := { fvarId := lbl, stack? := st } :: ctx2.labels })
                          hFnName hFnRes hLoc (by simp [hLab]) hMem hGlob hDecl
                          (fun op s ⟨j, hj, hJ⟩ => hRt op s ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                          hb rfl
                        rw [hb2]; simpa [hFnName] using hI1
                | ifElse t e =>
                    unfold checkInstruction at hI1 ⊢
                    simp only [Bind.bind, Except.bind] at hI1 ⊢
                    cases hIn : st.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                    | error err => rw [hIn] at hI1; cases hI1
                    | ok bIn =>
                        rw [hIn] at hI1
                        have hIn2 : st.mapM (fun s => popKinds ctx2.function.name s [.uint32]) = .ok bIn := by
                          simpa [hFnName] using hIn
                        rw [hIn2]; dsimp only at hI1 ⊢
                        cases ht : checkInstructions ctx1 bIn t with
                        | error err => rw [ht] at hI1; cases hI1
                        | ok tf =>
                            rw [ht] at hI1
                            have ht2 := ih (sizeOf t) (by simp +arith)
                              hFnName hFnRes hLoc hLab hMem hGlob hDecl
                              (fun op s ⟨j, hj, hJ⟩ => hRt op s ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨j, hj, hJ⟩⟩)
                              ht rfl
                            rw [ht2]; dsimp only at hI1 ⊢
                            cases he : checkInstructions ctx1 bIn e with
                            | error err => rw [he] at hI1; cases hI1
                            | ok ef =>
                                rw [he] at hI1
                                have he2 := ih (sizeOf e) (by simp +arith)
                                  hFnName hFnRes hLoc hLab hMem hGlob hDecl
                                  (fun op s ⟨j, hj, hJ⟩ => hRt op s ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨j, hj, hJ⟩⟩)
                                  he rfl
                                rw [he2]; simpa [hFnName] using hI1
                | _ =>
                    simpa [checkInstruction, checkUnaryPhysical, checkBinaryPhysical, hFnName] using hI1
              rw [hI2]; dsimp only at hOk ⊢
              cases hR1 : checkInstructions ctx1 f1.fallthrough rest with
              | error e => rw [hR1] at hOk; cases hOk
              | ok f2 =>
                  rw [hR1] at hOk
                  have hR2 := ih (sizeOf rest) (by simp +arith)
                    hFnName hFnRes hLoc hLab hMem hGlob hDecl
                    (fun op s ⟨j, hj, hJ⟩ => hRt op s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
                    hR1 rfl
                  rw [hR2]; exact hOk

/-- Checking instructions under `specializeCheckedDecrementInstructions` preserves
symbolic stack flow, labels, function calls, cache-global backing, and subsets
runtime operations. -/
theorem specializeCheckedDecrementInstructions_props
    (ctx : CheckContext)
    (hLocIdx : ∀ v, ctx.localKind? v = findLocalKind? ctx.locals v)
    (hDecSig : ∀ amount objFields sig,
      ctx.callSignature? (.runtime (.dec amount true objFields)) = some sig →
      sig = { params := #[.tobject], results := #[] })
    (xs : List Instruction) :
    (∀ st flow, checkInstructions ctx st xs = .ok flow →
      checkInstructions ctx st (rrSpecDecInstrs ctx.locals xs) = .ok flow) ∧
    collectLabels (rrSpecDecInstrs ctx.locals xs) = collectLabels xs ∧
    (∀ acc, (rrSpecDecInstrs ctx.locals xs).foldl instructionCalls acc =
      xs.foldl instructionCalls acc) ∧
    (∀ m fnName calls, CacheGlobalIndicesBackedInInstrs m fnName calls xs →
      CacheGlobalIndicesBackedInInstrs m fnName calls (rrSpecDecInstrs ctx.locals xs)) ∧
    (∀ op i, i ∈ rrSpecDecInstrs ctx.locals xs → HasRuntimeOpInstr op i →
      ∃ j ∈ xs, HasRuntimeOpInstr op j) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing ctx xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil =>
          have hNil : rrSpecDecInstrs ctx.locals [] = [] := by unfold rrSpecDecInstrs; rfl
          rw [hNil]
          refine ⟨fun _ _ h => h, rfl, fun _ => rfl, fun _ _ _ h => h, fun _ _ hi => by cases hi⟩
      | cons i rest =>
          let i' : Instruction := match i with
            | .block label body => .block label (rrSpecDecInstrs ctx.locals body)
            | .loop label body => .loop label (rrSpecDecInstrs ctx.locals body)
            | .ifElse t e => .ifElse (rrSpecDecInstrs ctx.locals t) (rrSpecDecInstrs ctx.locals e)
            | _ => i
          have hMatchCheck :
              (∃ val amount objFields rest2,
                i = .localGet val ∧ rest = .call (.runtime (.dec amount true objFields)) :: rest2 ∧
                findLocalKind? ctx.locals val = some .tagged) ∨
              (rrSpecDecInstrs ctx.locals (i :: rest) = i' :: rrSpecDecInstrs ctx.locals rest) := by
            have hDef : rrSpecDecInstrs ctx.locals (i :: rest) =
                (match i :: rest with
                  | [] => []
                  | .localGet value :: .call (.runtime (.dec amount true objectFields?)) :: rest0 =>
                      match findLocalKind? ctx.locals value with
                      | some .tagged => rrSpecDecInstrs ctx.locals rest0
                      | _ =>
                          .localGet value :: .call (.runtime (.dec amount true objectFields?)) ::
                            rrSpecDecInstrs ctx.locals rest0
                  | instruction :: rest0 =>
                      (match instruction with
                        | .block label body => .block label (rrSpecDecInstrs ctx.locals body)
                        | .loop label body => .loop label (rrSpecDecInstrs ctx.locals body)
                        | .ifElse t e => .ifElse (rrSpecDecInstrs ctx.locals t) (rrSpecDecInstrs ctx.locals e)
                        | instruction => instruction) :: rrSpecDecInstrs ctx.locals rest0) := by
              conv => lhs; unfold rrSpecDecInstrs
              rfl
            split at hDef
            · rename_i hEqNil; cases hEqNil
            · rename_i val amount objFields rest2 hEqList
              simp only [List.cons.injEq] at hEqList
              rcases hEqList with ⟨rfl, rfl⟩
              cases hK : findLocalKind? ctx.locals val with
              | some k =>
                  cases k with
                  | tagged => exact Or.inl ⟨val, amount, objFields, rest2, rfl, rfl, hK⟩
                  | _ =>
                      right
                      rw [hDef, hK]
                      dsimp only [i']
                      congr 1
                      conv => rhs; unfold rrSpecDecInstrs
              | none =>
                  right
                  rw [hDef, hK]
                  dsimp only [i']
                  congr 1
                  conv => rhs; unfold rrSpecDecInstrs
            · rename_i i0 rest0 _ _ hEqList
              simp only [List.cons.injEq] at hEqList
              rcases hEqList with ⟨rfl, rfl⟩
              right; rw [hDef]; dsimp only [i']
              cases i <;> rfl
          rcases hMatchCheck with ⟨val, amount, objFields, rest2, rfl, rfl, hTagged⟩ | hNonDrop
          · have hEqSpec : rrSpecDecInstrs ctx.locals
                (.localGet val :: .call (.runtime (.dec amount true objFields)) :: rest2) =
                rrSpecDecInstrs ctx.locals rest2 := by
              conv => lhs; unfold rrSpecDecInstrs
              simp [hTagged]
            rw [hEqSpec]
            have hIH := ih (sizeOf rest2) (by simp +arith) ctx hLocIdx hDecSig rest2 rfl
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro st flow hCk
              rw [checkInstructions_cons] at hCk
              simp only [Bind.bind, Except.bind] at hCk
              have hLK : ctx.localKind? val = some .tagged := by
                rw [hLocIdx, hTagged]
              have hI1 : checkInstruction ctx st (.localGet val) =
                  .ok { fallthrough := st.map (· ++ [.tagged]), branches := [] } := by
                simp [checkInstruction, hLK, pure, Except.pure]
              rw [hI1] at hCk
              dsimp only at hCk
              rw [checkInstructions_cons] at hCk
              simp only [Bind.bind, Except.bind] at hCk
              cases hCS : ctx.callSignature? (.runtime (.dec amount true objFields)) with
              | none =>
                  simp [checkInstruction, hCS, throw, throwThe, MonadExceptOf.throw] at hCk
              | some sig =>
                  have hSigEq := hDecSig amount objFields sig hCS
                  subst hSigEq
                  have hI2 : checkInstruction ctx (st.map (· ++ [.tagged]))
                      (.call (.runtime (.dec amount true objFields))) =
                      .ok { fallthrough := st, branches := [] } := by
                    cases st with
                    | none =>
                        simp [checkInstruction, hCS, Bind.bind, Except.bind, pure, Except.pure]
                    | some s =>
                        have hPop : popKinds ctx.function.name (s ++ [AbiKind.tagged]) [AbiKind.tobject] = .ok s := by
                          unfold popKinds
                          have hSm : stackMatches [AbiKind.tagged] [AbiKind.tobject] = true := by decide
                          simp [hSm, pure, Except.pure]
                        simp [checkInstruction, hCS, hPop, Functor.map, Except.map]
                  rw [hI2] at hCk
                  dsimp only at hCk
                  cases hR : checkInstructions ctx st rest2 with
                  | error e => rw [hR] at hCk; cases hCk
                  | ok rFlow =>
                      rw [hR] at hCk
                      simp only [List.nil_append, pure, Except.pure, Except.ok.injEq] at hCk
                      subst hCk
                      exact hIH.1 st rFlow hR
            · rw [hIH.2.1]
              simp [collectLabels_eq_flatMap, collectLabelsInstruction]
            · intro acc
              rw [hIH.2.2.1 acc]
              simp [List.foldl_cons, instructionCalls]
            · intro m fnName calls hB
              unfold CacheGlobalIndicesBackedInInstrs at hB
              unfold CacheGlobalIndicesBackedInInstrs at hB
              exact hIH.2.2.2.1 m fnName calls hB.2.2
            · intro op x hx hOp
              obtain ⟨j, hj, hJ⟩ := hIH.2.2.2.2 op x hx hOp
              exact ⟨j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj), hJ⟩
          · rw [hNonDrop]
            have hIHRest := ih (sizeOf rest) (by simp +arith) ctx hLocIdx hDecSig rest rfl
            have hOne :
                (∀ st f1, checkInstruction ctx st i = .ok f1 → checkInstruction ctx st i' = .ok f1) ∧
                collectLabelsInstruction i' = collectLabelsInstruction i ∧
                (∀ acc, instructionCalls acc i' = instructionCalls acc i) ∧
                (∀ m fnName calls,
                  CacheGlobalIndicesBackedInInstrs m fnName calls [i] →
                  CacheGlobalIndicesBackedInInstrs m fnName calls [i']) ∧
                (∀ op, HasRuntimeOpInstr op i' → HasRuntimeOpInstr op i) := by
              cases i with
              | block lbl b =>
                  dsimp only [i']
                  have hB := ih (sizeOf b) (by simp +arith) ctx hLocIdx hDecSig b rfl
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · intro st f1 hCk
                    unfold checkInstruction at hCk ⊢
                    simp only [Bind.bind, Except.bind] at hCk ⊢
                    let ctx' := { ctx with labels := { fvarId := lbl, stack? := st } :: ctx.labels }
                    have hB' := ih (sizeOf b) (by simp +arith) ctx' hLocIdx hDecSig b rfl
                    cases hBody : checkInstructions ctx' st b with
                    | error e => rw [hBody] at hCk; cases hCk
                    | ok bf =>
                        rw [hBody] at hCk
                        have hBody2 : checkInstructions ctx' st (rrSpecDecInstrs ctx.locals b) = .ok bf :=
                          hB'.1 st bf hBody
                        rw [hBody2]; exact hCk
                  · simp [collectLabelsInstruction, hB.2.1]
                  · intro acc; simp [instructionCalls, hB.2.2.1]
                  · intro m fnName calls hG
                    unfold CacheGlobalIndicesBackedInInstrs at hG ⊢
                    exact ⟨hB.2.2.2.1 m fnName calls hG.1, hG.2⟩
                  · intro op hOp
                    simp only [HasRuntimeOpInstr] at hOp ⊢
                    obtain ⟨x, hx, hX⟩ := hOp
                    obtain ⟨j, hj, hJ⟩ := hB.2.2.2.2 op x hx hX
                    exact ⟨j, hj, hJ⟩
              | loop lbl b =>
                  dsimp only [i']
                  have hB := ih (sizeOf b) (by simp +arith) ctx hLocIdx hDecSig b rfl
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · intro st f1 hCk
                    unfold checkInstruction at hCk ⊢
                    simp only [Bind.bind, Except.bind] at hCk ⊢
                    let ctx' := { ctx with labels := { fvarId := lbl, stack? := st } :: ctx.labels }
                    have hB' := ih (sizeOf b) (by simp +arith) ctx' hLocIdx hDecSig b rfl
                    cases hBody : checkInstructions ctx' st b with
                    | error e => rw [hBody] at hCk; cases hCk
                    | ok bf =>
                        rw [hBody] at hCk
                        have hBody2 : checkInstructions ctx' st (rrSpecDecInstrs ctx.locals b) = .ok bf :=
                          hB'.1 st bf hBody
                        rw [hBody2]; exact hCk
                  · simp [collectLabelsInstruction, hB.2.1]
                  · intro acc; simp [instructionCalls, hB.2.2.1]
                  · intro m fnName calls hG
                    unfold CacheGlobalIndicesBackedInInstrs at hG ⊢
                    exact ⟨hB.2.2.2.1 m fnName calls hG.1, hG.2⟩
                  · intro op hOp
                    simp only [HasRuntimeOpInstr] at hOp ⊢
                    obtain ⟨x, hx, hX⟩ := hOp
                    obtain ⟨j, hj, hJ⟩ := hB.2.2.2.2 op x hx hX
                    exact ⟨j, hj, hJ⟩
              | ifElse t e =>
                  dsimp only [i']
                  have hT := ih (sizeOf t) (by simp +arith) ctx hLocIdx hDecSig t rfl
                  have hE := ih (sizeOf e) (by simp +arith) ctx hLocIdx hDecSig e rfl
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · intro st f1 hCk
                    unfold checkInstruction at hCk ⊢
                    simp only [Bind.bind, Except.bind] at hCk ⊢
                    cases hIn : st.mapM (fun s => popKinds ctx.function.name s [.uint32]) with
                    | error err => rw [hIn] at hCk; cases hCk
                    | ok bIn =>
                        rw [hIn] at hCk; dsimp only at hCk ⊢
                        cases ht : checkInstructions ctx bIn t with
                        | error err => rw [ht] at hCk; cases hCk
                        | ok tf =>
                            rw [ht] at hCk; rw [hT.1 bIn tf ht]; dsimp only at hCk ⊢
                            cases he : checkInstructions ctx bIn e with
                            | error err => rw [he] at hCk; cases hCk
                            | ok ef =>
                                rw [he] at hCk; rw [hE.1 bIn ef he]; exact hCk
                  · simp [collectLabelsInstruction, hT.2.1, hE.2.1]
                  · intro acc; simp [instructionCalls, hT.2.2.1, hE.2.2.1]
                  · intro m fnName calls hG
                    unfold CacheGlobalIndicesBackedInInstrs at hG ⊢
                    exact ⟨⟨hT.2.2.2.1 m fnName calls hG.1.1, hE.2.2.2.1 m fnName calls hG.1.2⟩, hG.2⟩
                  · intro op hOp
                    simp only [HasRuntimeOpInstr] at hOp ⊢
                    rcases hOp with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                    · obtain ⟨j, hj, hJ⟩ := hT.2.2.2.2 op x hx hX; exact Or.inl ⟨j, hj, hJ⟩
                    · obtain ⟨j, hj, hJ⟩ := hE.2.2.2.2 op x hx hX; exact Or.inr ⟨j, hj, hJ⟩
              | _ =>
                  dsimp only [i']
                  exact ⟨fun _ _ h => h, rfl, fun _ => rfl, fun _ _ _ h => h, fun _ h => h⟩
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro st flow hCk
              rw [checkInstructions_cons] at hCk ⊢
              simp only [Bind.bind, Except.bind] at hCk ⊢
              cases h1 : checkInstruction ctx st i with
              | error e => rw [h1] at hCk; cases hCk
              | ok f1 =>
                  rw [h1] at hCk
                  rw [hOne.1 st f1 h1]; dsimp only at hCk ⊢
                  cases h2 : checkInstructions ctx f1.fallthrough rest with
                  | error e => rw [h2] at hCk; cases hCk
                  | ok f2 =>
                      rw [h2] at hCk
                      rw [hIHRest.1 f1.fallthrough f2 h2]
                      exact hCk
            · simp only [collectLabels_eq_flatMap, List.flatMap_cons]
              rw [hOne.2.1, ← collectLabels_eq_flatMap, hIHRest.2.1, collectLabels_eq_flatMap]
            · intro acc
              rw [List.foldl_cons, List.foldl_cons, hOne.2.2.1 acc, hIHRest.2.2.1]
            · intro m fnName calls hB
              unfold CacheGlobalIndicesBackedInInstrs at hB ⊢
              have hS1 : CacheGlobalIndicesBackedInInstrs m fnName calls [i] := by
                unfold CacheGlobalIndicesBackedInInstrs; exact ⟨hB.1, by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩
              have hS2 := hOne.2.2.2.1 m fnName calls hS1
              unfold CacheGlobalIndicesBackedInInstrs at hS2
              exact ⟨hS2.1, hIHRest.2.2.2.1 m fnName calls hB.2⟩
            · intro op x hx hOp
              rcases List.mem_cons.mp hx with rfl | hInR
              · exact ⟨i, List.mem_cons_self, hOne.2.2.2.2 op hOp⟩
              · obtain ⟨j, hj, hJ⟩ := hIHRest.2.2.2.2 op x hInR hOp
                exact ⟨j, List.mem_cons_of_mem _ hj, hJ⟩

theorem validationContext_localKind?_of_nodup (idx : CheckIndex) (m : Fir.Wasm.Module)
    (fn : Function)
    (hLD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) = none) :
    ∀ v, (validationContext idx m fn).localKind? v =
      findLocalKind? (validationContext idx m fn).locals v := by
  have hNd : (((fn.params ++ fn.locals).map (·.fst)).toList).Nodup :=
    firstDuplicateIndexed?_none_nodup _ hLD
  have hNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by
    rw [Array.toList_map] at hNd
    rw [list_nodup_iff_getElem_inj] at hNd ⊢
    intro i j hi hj hEq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hEq
    have hFV : ((fn.params ++ fn.locals).toList.map Prod.fst)[i]'(by simpa using hi) =
        ((fn.params ++ fn.locals).toList.map Prod.fst)[j]'(by simpa using hj) := by
      simp only [List.getElem_map]
      cases hA : (fn.params ++ fn.locals).toList[i].1
      cases hB : (fn.params ++ fn.locals).toList[j].1
      rw [hA, hB] at hEq; exact congrArg FVarId.mk hEq
    exact hNd i j (by simpa using hi) (by simpa using hj) hFV
  have hGo : ∀ (ls : List (FVarId × AbiKind)) (acc : Std.HashMap Name AbiKind),
      (ls.map (·.1.name)).Nodup →
      (∀ p ∈ ls, acc.contains p.1.name = false) →
      ∀ v, (ls.foldl (fun mp (f, k) => mp.insert f.name k) acc).get? v.name =
        match findLocalKind? ls v with
        | some k => some k
        | none => acc.get? v.name := by
    intro ls
    induction ls with
    | nil => intro acc _ _ v; rfl
    | cons p rest ih =>
        intro acc hN hFr v
        simp only [List.map_cons, List.nodup_cons] at hN
        rw [List.foldl_cons, ih (acc.insert p.1.name p.2) hN.2 (fun q hq => by
          rw [Std.HashMap.contains_insert, Bool.or_eq_false_iff]
          refine ⟨?_, hFr q (List.mem_cons_of_mem _ hq)⟩
          cases hB : (p.1.name == q.1.name)
          · rfl
          · exact absurd (beq_iff_eq.mp hB ▸ List.mem_map_of_mem (f := fun x : FVarId × AbiKind => x.1.name) hq) hN.1) v]
        have hFindCons : findLocalKind? (p :: rest) v =
            if sameFVar p.1 v then some p.2 else findLocalKind? rest v := by
          rcases p with ⟨pf, pk⟩; rfl
        rw [hFindCons]
        by_cases hSame : sameFVar p.1 v = true
        · have hNmEq : p.1.name = v.name := beq_iff_eq.mp hSame
          have hRestNone : findLocalKind? rest v = none := by
            clear ih hFr hFindCons hSame
            induction rest with
            | nil => rfl
            | cons q tl ihR =>
                simp only [List.map_cons, List.mem_cons, not_or] at hN
                have hQNe : sameFVar q.1 v = false := by
                  cases hb : sameFVar q.1 v
                  · rfl
                  · have hQEq : q.1.name = p.1.name := (beq_iff_eq.mp hb).trans hNmEq.symm
                    exact absurd hQEq.symm hN.1.1
                rcases q with ⟨qf, qk⟩
                change (if sameFVar qf v = true then some qk else findLocalKind? tl v) = none
                simp only [hQNe, Bool.false_eq_true, ↓reduceIte]
                exact ihR ⟨hN.1.2, (List.nodup_cons.mp hN.2).2⟩
          simp only [hSame, ↓reduceIte, hRestNone]
          simp only [Std.HashMap.get?_insert, hNmEq, beq_self_eq_true, ↓reduceIte]
        · have hNmNe : p.1.name ≠ v.name := fun h => hSame (beq_iff_eq.mpr h)
          simp only [hSame]
          cases hF : findLocalKind? rest v with
          | some _ => rfl
          | none =>
              have hBeqF : (p.1.name == v.name) = false := by
                cases hb : (p.1.name == v.name)
                · rfl
                · exact absurd (beq_iff_eq.mp hb) hNmNe
              simp only [Std.HashMap.get?_insert, hBeqF, Bool.false_eq_true, ↓reduceIte]
  intro v
  unfold validationContext CheckContext.localKind?
  dsimp only
  rw [← Array.foldl_toList, hGo (fn.params ++ fn.locals).toList _ hNameNd
    (fun _ _ => by simp)]
  cases findLocalKind? (fn.params ++ fn.locals).toList v <;> simp

theorem validationContext_localKind?_of_valid (idx : CheckIndex) (m : Fir.Wasm.Module)
    (fn : Function) (hV : validateFunctionWithIndex idx m fn = .ok ()) :
    ∀ v, (validationContext idx m fn).localKind? v =
      findLocalKind? (validationContext idx m fn).locals v := by
  unfold validateFunctionWithIndex at hV
  simp only [Bind.bind, Except.bind] at hV
  cases hLD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
  | some _ => rw [hLD] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
  | none => exact validationContext_localKind?_of_nodup idx m fn hLD

theorem imports_eq_runtimeImports_of_noExt (m : Fir.Wasm.Module)
    (hPre : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[]) :
    m.imports = m.runtimeOperations.mapIdx runtimeImport := by
  have hExtNone : ∀ imp ∈ m.imports.toList, imp.operation?.isNone = false := by
    intro imp hM
    have hEmp : (m.imports.filter (·.operation?.isNone)).toList = [] := by
      simp [hNoExt]
    have hFil := List.filter_eq_nil_iff.mp (by rw [← Array.toList_filter]; exact hEmp)
    have hNe := hFil imp hM
    cases hB : imp.operation?.isNone
    · rfl
    · exact absurd hB hNe
  have go : ∀ (exp act : List Fir.Wasm.Import) (idx : Nat),
      (∀ e ∈ exp, e.externalTypes? = none) →
      validateImportPrefix exp act idx = .ok () →
      (∀ imp ∈ act, imp.operation?.isNone = false) →
      act = exp := by
    intro exp
    induction exp with
    | nil =>
        intro act idx _ hP hNo
        cases act with
        | nil => rfl
        | cons a rest =>
            unfold validateImportPrefix at hP
            have hN := hNo a List.mem_cons_self
            cases a with
            | mk k mn iname sig ext =>
                cases k with
                | runtime _ =>
                    change validateImportPrefix.go ({ key := .runtime _, moduleName := mn, itemName := iname, signature := sig, externalTypes? := ext } :: rest) idx = .ok () at hP
                    unfold validateImportPrefix.go at hP
                    cases hP
                | external _ =>
                    simp [Import.operation?] at hN
    | cons e erest ih =>
        intro act idx hExpNone hP hNo
        cases act with
        | nil => simp [validateImportPrefix, throw, throwThe, MonadExceptOf.throw] at hP
        | cons a arest =>
            unfold validateImportPrefix at hP
            simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hP
            by_cases hEq : (a == e) = true
            · simp only [hEq, ↓reduceIte] at hP
              have hENone : e.externalTypes? = none := hExpNone e List.mem_cons_self
              have hAE : a = e := by
                cases a with
                | mk k1 m1 i1 s1 e1 =>
                    cases e with
                    | mk k2 m2 i2 s2 e2 =>
                        dsimp only at hENone; subst hENone
                        change Fir.Wasm.instBEqImport.beq _ _ = true at hEq
                        unfold Fir.Wasm.instBEqImport.beq at hEq
                        simp only [Bool.and_eq_true] at hEq
                        have h1 := hEq.1
                        have h2 := hEq.2.1
                        have h3 := hEq.2.2.1
                        have h4 := hEq.2.2.2.1
                        have h5 := hEq.2.2.2.2
                        have h1' : k1 = k2 := by
                          change (k1 == k2) = true at h1
                          exact beq_iff_eq.mp h1
                        have h2' : m1 = m2 := beq_iff_eq.mp h2
                        have h3' : i1 = i2 := beq_iff_eq.mp h3
                        have h4' : s1 = s2 := by
                          cases s1; cases s2
                          change Fir.Wasm.instBEqSignature.beq _ _ = true at h4
                          unfold Fir.Wasm.instBEqSignature.beq at h4
                          simp only [Bool.and_eq_true] at h4
                          rw [beq_iff_eq.mp h4.1, beq_iff_eq.mp h4.2]
                        have h5' : e1 = none := by
                          cases e1 with
                          | none => rfl
                          | some _ => cases h5
                        clear hEq h1 h2 h3 h4 h5
                        subst h1'; subst h2'; subst h3'; subst h4'; subst h5'; rfl
              rw [hAE, ih arest (idx + 1) (fun x hx => hExpNone x (List.mem_cons_of_mem _ hx)) hP
                (fun x hx => hNo x (List.mem_cons_of_mem _ hx))]
            · simp [hEq] at hP
  apply Array.ext'
  apply go _ _ 0 _ hPre hExtNone
  intro e he
  obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp (Array.mem_toList_iff.mp he)
  rfl

/-- `ResidentRelease.specializeCheckedDecrements` preserves `validateModule`,
`CacheGlobalsBacked`, all module tables, function headers, and subsets
`runtimeOperations` for any validated module without external imports. -/
theorem specializeCheckedDecrements_ok_of_validated_closed
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hCacheBacked : CacheGlobalsBacked m) :
    let m' := ResidentRelease.specializeCheckedDecrements m
    validateModule m' = .ok () ∧
    CacheGlobalsBacked m' ∧
    m'.imports = m'.runtimeOperations.mapIdx runtimeImport ∧
    m'.imports.filter (·.operation?.isNone) = #[] ∧
    m'.functions.size = m.functions.size ∧
    (∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < m'.functions.size),
      m'.functions[i].name = m.functions[i].name ∧
      m'.functions[i].params = m.functions[i].params ∧
      m'.functions[i].results = m.functions[i].results ∧
      m'.functions[i].locals = m.functions[i].locals) ∧
    (∀ op ∈ m'.runtimeOperations.toList, op ∈ m.runtimeOperations.toList) ∧
    m'.exports = m.exports ∧
    m'.initializers = m.initializers ∧
    m'.globals = m.globals ∧
    m'.memory = m.memory ∧
    m'.dataSegments = m.dataSegments ∧
    m'.closureDispatch = m.closureDispatch ∧
    m'.closureDescriptors = m.closureDescriptors := by
  intro m'
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hFnNd : (m.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
  -- Show `m.imports = m.runtimeOperations.mapIdx runtimeImport` from `hNoExt` + `importPrefixValid`
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  have ⟨hMIdxRt, hMIdxDecl, hMCall⟩ := checkIndex_eq_of_runtimeImports m hMImps hFnNd
  have hM'Imps : m'.imports = m'.runtimeOperations.mapIdx runtimeImport := by
    simp [m', ResidentRelease.specializeCheckedDecrements, hNoExt]
  have hM'NoExt : m'.imports.filter (·.operation?.isNone) = #[] := by
    rw [hM'Imps]; exact runtimeImports_filter_none _
  have hM'FnSz : m'.functions.size = m.functions.size := by
    simp [m', ResidentRelease.specializeCheckedDecrements]
  have hM'FnHdr : ∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < m'.functions.size),
      m'.functions[i].name = m.functions[i].name ∧
      m'.functions[i].params = m.functions[i].params ∧
      m'.functions[i].results = m.functions[i].results ∧
      m'.functions[i].locals = m.functions[i].locals := by
    intro i h1 h2
    simp [m', ResidentRelease.specializeCheckedDecrements,
      ResidentRelease.specializeCheckedDecrementFunction]
  have hM'FnNames : m'.functions.map (·.name) = m.functions.map (·.name) := by
    apply Array.ext (by simp [hM'FnSz])
    intro i h1 h2
    simp [m', ResidentRelease.specializeCheckedDecrements,
      ResidentRelease.specializeCheckedDecrementFunction]
  have hM'Find : ∀ nm, (m'.functions.find? (·.name == nm)).map Function.signature =
      (m.functions.find? (·.name == nm)).map Function.signature := by
    intro nm
    have go : ∀ (xs : List Function),
        ((xs.map ResidentRelease.specializeCheckedDecrementFunction).find? (·.name == nm)).map Function.signature =
        (xs.find? (·.name == nm)).map Function.signature := by
      intro xs
      induction xs with
      | nil => rfl
      | cons f rest ih =>
          simp only [List.map_cons, List.find?_cons]
          have hNm : (ResidentRelease.specializeCheckedDecrementFunction f).name = f.name := rfl
          have hSig : (ResidentRelease.specializeCheckedDecrementFunction f).signature = f.signature := rfl
          rw [hNm]
          by_cases hE : (f.name == nm) = true
          · simp [hE, hSig]
          · have hEF : (f.name == nm) = false := Bool.eq_false_iff.mpr hE
            rw [hEF]; exact ih
    simpa [m', ResidentRelease.specializeCheckedDecrements, ← Array.find?_toList, Array.toList_map] using
      go m.functions.toList
  have ⟨hM'IdxRt, hM'IdxDecl, hM'Call⟩ :=
    checkIndex_eq_of_runtimeImports m' hM'Imps (by rw [hM'FnNames]; exact hFnNd)
  have hM'RtNdAndMem := collectRuntimeOps_nodup_and_mem m'.functions
  have hMRtNdAndMem := collectRuntimeOps_nodup_and_mem m.functions
  have hMRtCover := (runtimeOperationsValid_iff m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions)).mp hFacts.rtOpsCover
  have hRtSub : ∀ op ∈ m'.runtimeOperations.toList, op ∈ m.runtimeOperations.toList := by
    intro op hMem
    have hIn : ∃ fn ∈ m'.functions.toList, ∃ i ∈ fn.body, HasRuntimeOpInstr op i :=
      (hM'RtNdAndMem.2 op).mp hMem
    obtain ⟨fn', hFn', i, hi, hOp⟩ := hIn
    have hFnMap : fn' ∈ (m.functions.map ResidentRelease.specializeCheckedDecrementFunction).toList := hFn'
    rw [Array.toList_map, List.mem_map] at hFnMap
    obtain ⟨fn, hFn, rfl⟩ := hFnMap
    have hi' : i ∈ fn.body := by
      rw [ResidentRelease.specializeCheckedDecrementFunction_eq] at hi; exact hi
    have hInCol : op ∈ collectRuntimeOps m.functions :=
      Array.mem_toList_iff.mp ((hMRtNdAndMem.2 op).mpr ⟨fn, hFn, i, hi', hOp⟩)
    exact Array.mem_toList_iff.mpr (hMRtCover.1 op hInCol)
  have hM'Shape : validateModuleShapeWithIndex m'.checkIndex m' = .ok () := by
    apply (moduleShapeFacts_iff m').mpr
    refine ⟨?_, hFacts.closureDispatchNodup, hFacts.closureDescriptorsNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hFacts.exportsNodup, ?_, hFacts.noDataWithoutMem, hFacts.memValid, hFacts.initializersNodup, ?_,
      hFacts.globalsValid⟩
    · rw [hM'FnNames]; exact hFacts.fnNamesNodup
    · intro op hOp; exact hFacts.rtOpsClosures op (hRtSub op hOp)
    · exact runtimeOperationsValid_of_cover _ _ _ _ (by simp [m', ResidentRelease.specializeCheckedDecrements, runtimeOperationsCover])
    · rw [validateOperations_iff]
      intro op hOp
      exact ((validateOperations_iff m.runtimeOperations.toList 0).mp hFacts.rtOpsValid) op (hRtSub op hOp)
    · rw [hM'Imps]; exact validateImportPrefix_runtime_refl _
    · rw [hM'Imps]; exact runtimeImports_keys_nodup _ hM'RtNdAndMem.1
    · rw [hM'Imps]; exact runtimeImports_names_nodup _
    · rw [hM'Imps, runtimeImports_filterMap_decl, Array.empty_append, hM'FnNames]
      exact hFacts.fnNamesNodup
    · rw [hM'FnNames]; exact hFacts.exportsInFns
    · intro init hInit
      rw [hM'IdxDecl init, hM'Find init, ← hMIdxDecl init]
      exact hFacts.initializersValid init hInit
  have hM'CacheKinds : m'.cacheGlobalKinds = m.cacheGlobalKinds := by
    rw [cacheGlobalKinds_eq_foldl m', cacheGlobalKinds_eq_foldl m]
    change m.initializers.toList.foldl (fun kinds name =>
        match m'.callSignature? (.declaration name) with
        | some signature => match signature.results[0]? with
          | some result => (kinds.push .uint32).push result
          | none => kinds
        | none => kinds) #[] = _
    congr 1; funext kinds name
    rw [hM'Call, hM'IdxDecl, hM'Find, ← hMIdxDecl, ← hMCall]; rfl
  have hM'InitValid : validateLazyCacheInitializers m' = .ok () := by
    have hV := lazyCacheInitializersValid_of_validateModule hVal
    unfold validateLazyCacheInitializers
    have hEq : m'.lazyCacheInitializersValid = m.lazyCacheInitializersValid := by
      unfold Module.lazyCacheInitializersValid
      congr 1; congr 1; funext name
      rw [hM'Call, hM'IdxDecl, hM'Find, ← hMIdxDecl, ← hMCall]
    rw [hEq, hV]; rfl
  have hM'FnsVal : ∀ fn' ∈ m'.functions.toList, validateFunctionWithIndex m'.checkIndex m' fn' = .ok () := by
    intro fn' hMem
    have hMap : fn' ∈ (m.functions.map ResidentRelease.specializeCheckedDecrementFunction).toList := hMem
    rw [Array.toList_map, List.mem_map] at hMap
    obtain ⟨fn, hFn, rfl⟩ := hMap
    have hV : validateFunctionWithIndex m.checkIndex m fn = .ok () :=
      validateFunction_ok_of_validateModule m fn hVal hFn
    rw [ResidentRelease.specializeCheckedDecrementFunction_eq] at hMem ⊢
    unfold validateFunctionWithIndex at hV ⊢
    simp only [Bind.bind, Except.bind] at hV ⊢
    cases hLD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
    | some _ => rw [hLD] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
    | none =>
        rw [hLD] at hV; dsimp only at hV ⊢
        cases hLab : firstDuplicateIndexed? (collectLabels fn.body).toArray with
        | some _ => rw [hLab] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
        | none =>
            rw [hLab] at hV; dsimp only at hV ⊢
            cases hC : checkInstructions (validationContext m.checkIndex m fn) (some []) fn.body with
            | error _ => rw [hC] at hV; cases hV
            | ok flow =>
                rw [hC] at hV
                have hC2 := checkInstructions_mono_rt
                  (ctx1 := validationContext m.checkIndex m fn)
                  (ctx2 := validationContext m'.checkIndex m' fn)
                  rfl rfl
                  (fun v k h => h)
                  rfl (fun h => h)
                  (fun idx k h => by
                    change m.globalKinds[idx]? = some k at h
                    change m'.globalKinds[idx]? = some k
                    have hGEq : m'.globalKinds = m.globalKinds := by
                      unfold Module.globalKinds
                      rw [hM'CacheKinds]; rfl
                    rw [hGEq]; exact h)
                  (fun c s h => by
                    change m.checkIndex.callSignature? (.declaration c) = some s at h
                    change m'.checkIndex.callSignature? (.declaration c) = some s
                    rw [hM'IdxDecl, hM'Find, ← hMIdxDecl]; exact h)
                  (fun op s hUsed h => by
                    change m.checkIndex.callSignature? (.runtime op) = some s at h
                    change m'.checkIndex.callSignature? (.runtime op) = some s
                    rw [hMIdxRt] at h; rw [hM'IdxRt]
                    have hInM' : op ∈ m'.runtimeOperations.toList :=
                      (hM'RtNdAndMem.2 op).mpr ⟨fn, hMem, hUsed⟩
                    simp only [hInM', ↓reduceIte]
                    split at h
                    · exact h
                    · cases h)
                  hC
                rw [hC2]; exact hV
  have hM'Val : validateModule m' = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hM'Shape, hM'InitValid]
    have hGo : ∀ (xs : List Function),
        (∀ fn ∈ xs, validateFunctionWithIndex m'.checkIndex m' fn = .ok ()) →
        xs.foldlM (fun _ fn => validateFunctionWithIndex m'.checkIndex m' fn) PUnit.unit = .ok PUnit.unit := by
      intro xs hX
      induction xs with
      | nil => rfl
      | cons a tl ih =>
          rw [List.foldlM_cons, hX a List.mem_cons_self]
          exact ih (fun g hg => hX g (List.mem_cons_of_mem _ hg))
    simpa [Array.forM, Array.foldlM_toList] using hGo m'.functions.toList hM'FnsVal
  have hM'CacheBacked : CacheGlobalsBacked m' := by
    intro fn' hMem
    have hMap : fn' ∈ (m.functions.map ResidentRelease.specializeCheckedDecrementFunction).toList :=
      Array.mem_toList_iff.mpr hMem
    rw [Array.toList_map, List.mem_map] at hMap
    obtain ⟨fn, hFn, rfl⟩ := hMap
    rw [ResidentRelease.specializeCheckedDecrementFunction_eq]
    have hBack : CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) fn.body :=
      hCacheBacked fn (Array.mem_toList_iff.mp hFn)
    have hTr : ∀ (xs : List Instruction),
        CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) xs →
        CacheGlobalIndicesBackedInInstrs m' fn.name (functionCalls fn []) xs := by
      intro xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; intro hB
          cases xs with
          | nil => unfold CacheGlobalIndicesBackedInInstrs; trivial
          | cons i rest =>
              unfold CacheGlobalIndicesBackedInInstrs at hB ⊢
              refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hB.2⟩
              cases i with
              | globalGet _ _ | globalSet _ _ => exact hB.1
              | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hB.1
              | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hB.1.1, ih (sizeOf e) (by simp +arith) e rfl hB.1.2⟩
              | _ => trivial
    exact hTr fn.body hBack
  exact ⟨hM'Val, hM'CacheBacked, hM'Imps, hM'NoExt, hM'FnSz, hM'FnHdr, hRtSub,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every step in `ResidentLinker.Step` whose `callSiteRewritesForStep` has a `.runtime`
target is `.getTag`, and its sole rewrite is `rrGetTagCallSiteRewrite`. -/
theorem callSiteRewritesForStep_runtime_only_getTag
    (s : ResidentLinker.Step) (rw : ResidentCallSite.Rewrite)
    (hMem : rw ∈ rlCallSiteRewritesForStep s) :
    (s = .getTag ∧ rw = rrGetTagCallSiteRewrite) ∨
    ∃ decl, rw.target = .declaration decl := by
  have hCheck : ∀ (rws : Array ResidentCallSite.Rewrite),
      (rws.all fun r => match r.target with | .declaration _ => true | .runtime _ => false) = true →
      ∀ r ∈ rws, ∃ decl, r.target = .declaration decl := by
    intro rws hAll r hr
    have h := Array.all_eq_true'.mp hAll r hr
    cases ht : r.target with
    | declaration d => exact ⟨d, rfl⟩
    | runtime _ => simp [ht] at h
  cases s with
  | getTag =>
      left
      have : rw ∈ #[rrGetTagCallSiteRewrite] := hMem
      simp only [Array.mem_toList_iff.symm, List.mem_singleton] at this
      exact ⟨rfl, this⟩
  | bigNumeric => exact Or.inr (hCheck _ (by decide +kernel) rw hMem)
  | natArithmeticAvailable => exact Or.inr (hCheck _ (by decide +kernel) rw hMem)
  | arraysTrustedStrict | arraysTrustedAvailable => exact Or.inr (hCheck _ (by decide +kernel) rw hMem)
  | natShiftAvailable => exact Or.inr (hCheck _ (by decide +kernel) rw hMem)
  | usizeAvailable => exact Or.inr (hCheck _ (by decide +kernel) rw hMem)
  | _ => simp [rlCallSiteRewritesForStep, rlCallSitePolicyForStep] at hMem

/-- When `m` has no external declaration imports and `steps` contains `.getTag` at most once,
`availableCallSiteRewrites steps m` is either `#[rrGetTagCallSiteRewrite]` (if `.getTag ∈ steps`
and `.getTag ∈ m.runtimeOperations`) or `#[]`. -/
theorem availableCallSiteRewrites_of_no_externals
    (steps : Array ResidentLinker.Step) (m : Fir.Wasm.Module)
    (hNoExt : m.imports.filterMap (·.declaration?) = #[])
    (hCount : steps.toList.count .getTag ≤ 1) :
    rlAvailableCallSiteRewrites steps m =
      if (steps.contains ResidentLinker.Step.getTag && m.runtimeOperations.contains RuntimeOp.getTag)
      then #[rrGetTagCallSiteRewrite] else #[] := by
  unfold rlAvailableCallSiteRewrites
  rw [hNoExt]
  have hList : ∀ (ss : List ResidentLinker.Step), ss.count .getTag ≤ 1 →
      (ss.flatMap (fun s => (rlCallSiteRewritesForStep s).toList)).filter
        (fun rw => match rw.target with
          | .declaration d => (#[] : Array Name).contains d
          | .runtime op => m.runtimeOperations.contains op) =
      if (ss.contains ResidentLinker.Step.getTag && m.runtimeOperations.contains RuntimeOp.getTag)
      then [rrGetTagCallSiteRewrite] else [] := by
    intro ss
    induction ss with
    | nil => intro _; simp
    | cons s rest ih =>
        intro hC
        rw [List.flatMap_cons, List.filter_append]
        by_cases hIsGt : s = .getTag
        · subst hIsGt
          have hNotIn : ResidentLinker.Step.getTag ∉ rest := by
            rw [List.count_cons_self] at hC
            have hZ : rest.count .getTag = 0 := by omega
            exact List.count_eq_zero.mp hZ
          have hR := ih (by rw [List.count_eq_zero.mpr hNotIn]; omega)
          have hNotCont : rest.contains ResidentLinker.Step.getTag = false := by
            cases hb : rest.contains ResidentLinker.Step.getTag
            · rfl
            · exact absurd (List.contains_iff_mem.mp hb) hNotIn
          simp only [hNotCont, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hR
          rw [hR, List.append_nil]
          have hHead : (rlCallSiteRewritesForStep .getTag).toList = [rrGetTagCallSiteRewrite] := rfl
          rw [hHead]
          have hMemHd : (ResidentLinker.Step.getTag :: rest).contains ResidentLinker.Step.getTag = true := by
            simp
          cases hCont : m.runtimeOperations.contains RuntimeOp.getTag with
          | true =>
              simp [rrGetTagCallSiteRewrite, Array.contains_iff_mem.mp hCont]
          | false =>
              have hNMem : RuntimeOp.getTag ∉ m.runtimeOperations := fun h => by
                rw [Array.contains_iff_mem.mpr h] at hCont; cases hCont
              simp [rrGetTagCallSiteRewrite, hNMem]
        · have hNe2 : (s == ResidentLinker.Step.getTag) = false := by
            cases hb : (s == ResidentLinker.Step.getTag)
            · rfl
            · exact absurd (beq_iff_eq.mp hb) hIsGt
          have hC' : rest.count .getTag ≤ 1 := by
            simpa [List.count_cons, hNe2] using hC
          have hHeadEmp : ((rlCallSiteRewritesForStep s).toList).filter
              (fun rw => match rw.target with
                | .declaration d => (#[] : Array Name).contains d
                | .runtime op => m.runtimeOperations.contains op) = [] := by
            rw [List.filter_eq_nil_iff]
            intro rw hrw
            rcases callSiteRewritesForStep_runtime_only_getTag s rw (Array.mem_toList_iff.mp hrw) with ⟨hEq, _⟩ | ⟨d, hT⟩
            · exact absurd hEq hIsGt
            · simp [hT]
          rw [hHeadEmp, List.nil_append, ih hC']
          have hNe1 : (ResidentLinker.Step.getTag == s) = false := by
            cases hb : (ResidentLinker.Step.getTag == s)
            · rfl
            · exact absurd (beq_iff_eq.mp hb).symm hIsGt
          have hNotHead : ((s :: rest).contains ResidentLinker.Step.getTag) = rest.contains ResidentLinker.Step.getTag := by
            simp only [List.contains_cons, hNe1, Bool.false_or]
          rw [hNotHead]
  apply Array.ext'
  have hFlat : (steps.flatMap rlCallSiteRewritesForStep).toList =
      steps.toList.flatMap (fun s => (rlCallSiteRewritesForStep s).toList) := by
    rw [Array.toList_flatMap]
  have hContEq : steps.contains ResidentLinker.Step.getTag = steps.toList.contains ResidentLinker.Step.getTag := by
    cases hb : steps.toList.contains ResidentLinker.Step.getTag
    · cases hb2 : steps.contains ResidentLinker.Step.getTag
      · rfl
      · have hm : ResidentLinker.Step.getTag ∈ steps.toList :=
          Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hb2)
        rw [List.contains_iff_mem.mpr hm] at hb; cases hb
    · exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (List.contains_iff_mem.mp hb))
  dsimp only
  rw [Array.toList_filter, hFlat]
  exact Eq.trans (hList steps.toList hCount) (by rw [hContEq]; split <;> simp)

/-- `ResidentCallSite.validateRewrites` succeeds on `availableCallSiteRewrites steps m`
whenever `m` has `m.imports = m.runtimeOperations.mapIdx runtimeImport` and `steps`
contains `.getTag` at most once. -/
theorem validateRewrites_closed_ok
    (steps : Array ResidentLinker.Step) (m : Fir.Wasm.Module)
    (hImps : m.imports = m.runtimeOperations.mapIdx runtimeImport)
    (hCount : steps.toList.count .getTag ≤ 1) :
    ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites steps m) m = .ok () := by
  have hNoExt : m.imports.filterMap (·.declaration?) = #[] := by
    rw [hImps]; exact runtimeImports_filterMap_decl _
  rw [availableCallSiteRewrites_of_no_externals steps m hNoExt hCount]
  by_cases hBoth : (steps.contains ResidentLinker.Step.getTag && m.runtimeOperations.contains RuntimeOp.getTag) = true
  · simp only [hBoth, ↓reduceIte]
    have hGtCont : m.runtimeOperations.contains RuntimeOp.getTag = true := (Bool.and_eq_true_iff.mp hBoth).2
    have hGtMem : RuntimeOp.getTag ∈ m.runtimeOperations.toList :=
      Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hGtCont)
    have hSig : m.callSignature? (.runtime .getTag) = some { params := #[.tobject], results := #[.uint64] } := by
      dsimp only [Module.callSignature?]
      rw [hImps]
      obtain ⟨i, hi, hEqOp⟩ := List.mem_iff_getElem.mp hGtMem
      have hAny : ((m.runtimeOperations.mapIdx runtimeImport).any
          fun imp => imp.key == ImportKey.runtime .getTag) = true := by
        rw [← Array.any_toList, List.any_eq_true]
        exact ⟨runtimeImport i m.runtimeOperations[i],
          Array.mem_toList_iff.mpr (Array.mem_mapIdx.mpr ⟨i, hi, rfl⟩),
          by
            have hGet : m.runtimeOperations[i] = RuntimeOp.getTag := hEqOp
            simp [runtimeImport, hGet]⟩
      rw [hAny]; rfl
    unfold ResidentCallSite.validateRewrites
    dsimp only
    rw [← Array.forIn_toList]
    have hSigRefl : (({ params := #[AbiKind.tobject], results := #[AbiKind.uint64] } : Signature) ==
        { params := #[AbiKind.tobject], results := #[AbiKind.uint64] }) = true := by decide
    simp [hSig, rrGetTagCallSiteRewrite, hSigRefl, Bind.bind, Except.bind, pure, Except.pure, Array.zipIdx]
  · simp only [hBoth, Bool.false_eq_true, ↓reduceIte]
    unfold ResidentCallSite.validateRewrites
    dsimp only
    rw [← Array.forIn_toList]
    simp [Bind.bind, Except.bind, pure, Except.pure, Array.zipIdx]

/-- When no rewrite carries a `conditionalResultRefinement?`,
`ResidentCallSite.refineFunctionLocals` is the exact identity. -/
theorem refineFunctionLocals_eq_self_of_no_refinement
    (rewrites : Array ResidentCallSite.Rewrite) (fn : Function)
    (hNoRef : ∀ rw ∈ rewrites, rw.conditionalResultRefinement? = none) :
    ResidentCallSite.refineFunctionLocals rewrites fn = fn := by
  have hAddIdem : ∀ (xs : List (FVarId × ResidentCallSite.ValueFact))
      (facts : Array (FVarId × ResidentCallSite.ValueFact)),
      (∀ p ∈ xs, p ∈ facts.toList) →
      xs.foldl (fun f entry => rcsAddFact f entry.1 entry.2) facts = facts := by
    intro xs
    induction xs with
    | nil => intro facts _; rfl
    | cons p rest ih =>
        intro facts hIn
        rw [List.foldl_cons]
        have hHas : rcsHasFact facts p.1 p.2 = true := by
          unfold rcsHasFact
          rw [← Array.any_toList, List.any_eq_true]
          have hFRefl : (p.2 == p.2) = true := by cases p.2 <;> rfl
          exact ⟨p, hIn p List.mem_cons_self, by simp [hFRefl]⟩
        have hAdd : rcsAddFact facts p.1 p.2 = facts := by
          unfold rcsAddFact; simp [hHas]
        rw [hAdd]
        exact ih facts (fun q hq => hIn q (List.mem_cons_of_mem _ hq))
  have hCandEmp : (rewrites.filterMap fun rw =>
      rw.conditionalResultRefinement?.map fun ref =>
        (ref, rcsRefinedResultLocals rw.target
          (fn.params.toList ++ fn.locals.toList)
          (rcsIntrinsicFacts (fn.params.toList ++ fn.locals.toList)) ref fn.body)) = #[] := by
    rw [← Array.toList_eq_nil_iff, Array.toList_filterMap, List.filterMap_eq_nil_iff]
    intro rw hrw
    rw [hNoRef rw (Array.mem_toList_iff.mp hrw)]; rfl
  have hOnce : rcsRefineFunctionLocalsOnce rewrites
      (rcsRefinementStateMk fn (rcsIntrinsicFacts (fn.params.toList ++ fn.locals.toList))) =
      rcsRefinementStateMk fn (rcsIntrinsicFacts (fn.params.toList ++ fn.locals.toList)) := by
    unfold rcsRefineFunctionLocalsOnce
    dsimp only
    rw [hCandEmp]
    have hMapId : ∀ (f : FVarId × AbiKind → FVarId × AbiKind), (∀ x, f x = x) → fn.locals.map f = fn.locals := by
      intro f hf; apply Array.ext (by simp); intro i h1 h2; rw [Array.getElem_map]; exact hf _
    have hFoldId : ∀ (f : Array (FVarId × ResidentCallSite.ValueFact) → FVarId × AbiKind → Array (FVarId × ResidentCallSite.ValueFact))
        (init : Array (FVarId × ResidentCallSite.ValueFact)),
        (∀ acc x, f acc x = acc) → fn.locals.foldl f init = init := by
      intro f init hf
      rw [← Array.foldl_toList]
      have go : ∀ (ls : List (FVarId × AbiKind)) (a : Array (FVarId × ResidentCallSite.ValueFact)),
          ls.foldl f a = a := by
        intro ls; induction ls with
        | nil => intro a; rfl
        | cons hd tl ih => intro a; rw [List.foldl_cons, hf]; exact ih a
      exact go fn.locals.toList init
    rw [hMapId _ (fun x => by rw [Array.filterMap_empty]; rfl)]
    rw [hFoldId _ _ (fun acc x => by rw [Array.filter_empty, Array.filterMap_empty]; rfl)]
    rw [← Array.foldl_toList, hAddIdem _ _ (fun _ h => h)]
  unfold ResidentCallSite.refineFunctionLocals
  dsimp only
  cases hN : fn.locals.size * (rewrites.size + 1) with
  | zero => rfl
  | succ fuel =>
      unfold ResidentCallSite.refineFunctionLocals.loop
      dsimp only
      have hOnce' : rcsRefineFunctionLocalsOnce rewrites
          (rcsRefinementStateMk fn (rcsIntrinsicFacts (fn.params.toList ++ fn.locals.toList))) =
          rcsRefinementStateMk fn (rcsIntrinsicFacts (fn.params.toList ++ fn.locals.toList)) := hOnce
      rw [hOnce']
      have hArrRefl : ∀ {α : Type} [BEq α] (hP : ∀ x : α, (x == x) = true) (xs : Array α), (xs == xs) = true := by
        intro α _ hP xs
        cases xs with
        | mk l =>
            change Array.isEqv (Array.mk l) (Array.mk l) (· == ·) = true
            have go : ∀ (k : Nat) (hk : k ≤ l.length),
                Array.isEqvAux (Array.mk l) (Array.mk l) rfl (fun a b => a == b) k hk = true := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ k' ihk =>
                  intro hk
                  unfold Array.isEqvAux
                  have hAt : (Array.mk l)[k'] = l[k'] := rfl
                  simp only [hAt, hP l[k']]
                  exact ihk (by omega)
            unfold Array.isEqv
            simp only [↓reduceDIte]
            exact go l.length (Nat.le_refl _)
      have hEqL : (fn.locals == fn.locals) = true := hArrRefl (fun ⟨a, b⟩ => by
        change (a == a && b == b) = true
        simp) fn.locals
      have hFactRefl : ∀ (fs : Array (FVarId × ResidentCallSite.ValueFact)), (fs == fs) = true :=
        hArrRefl fun ⟨a, b⟩ => by
          have hb : (b == b) = true := by cases b <;> rfl
          change (a == a && b == b) = true
          simp [hb]
      simp [hFactRefl]

/-- Locals requested by one rewrite in this particular caller. -/
def requestedLocals (fn : Function) (r : ResidentCallSite.Rewrite) : List (FVarId × AbiKind) :=
  if fn.body.any (rcsInstructionCalls r.target) then r.locals.toList else []

/-- Both nested loops of `reserveLocals` append lists of requirements in
encounter order when their names are fresh. -/
private theorem reserveLoop {α : Type} (items : α → List (FVarId × AbiKind))
    (xs : List α) (acc : Array (FVarId × AbiKind))
    (step : α → Array (FVarId × AbiKind) →
      Except ResidentCallSite.Error (ForInStep (Array (FVarId × AbiKind))))
    (hNd : ((acc.toList ++ xs.flatMap items).map Prod.fst).Nodup)
    (hStep : ∀ x ∈ xs, ∀ prev : Array (FVarId × AbiKind),
      ((prev.toList ++ items x).map Prod.fst).Nodup →
      step x prev = .ok (.yield (prev ++ (items x).toArray))) :
    ForIn.forIn xs acc step = .ok (acc ++ (xs.flatMap items).toArray) := by
  induction xs generalizing acc with
  | nil => simp [List.forIn_nil, pure, Except.pure]
  | cons x xs ih =>
    rw [List.flatMap_cons, ← List.append_assoc, List.map_append, List.nodup_append] at hNd
    rw [List.forIn_cons, hStep x List.mem_cons_self acc hNd.1]
    simp only [Bind.bind, Except.bind, List.flatMap_cons, ← List.append_toArray, ← Array.append_assoc]
    exact ih (acc ++ (items x).toArray) (by
      rw [Array.toList_append, List.toList_toArray, List.map_append, List.nodup_append]
      exact hNd) (fun y hy => hStep y (List.mem_cons_of_mem _ hy))

/-- Caller-local reservation, including multiple external targets. No
disjointness is required for rewrites which are never invoked here. -/
theorem reserveLocals_distinct_ok (rws : Array ResidentCallSite.Rewrite) (fn : Function)
    (hNd : ((rws.toList.flatMap (requestedLocals fn)).map Prod.fst).Nodup)
    (hFresh : ∀ l ∈ rws.toList.flatMap (requestedLocals fn),
      fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false) :
    ResidentCallSite.reserveLocals rws fn = .ok
      { fn with locals := fn.locals ++ (rws.toList.flatMap (requestedLocals fn)).toArray } := by
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList, reserveLoop (requestedLocals fn) _ _ _ (by simpa using hNd)]
  · rw [Array.empty_append]; rfl
  intro r hr acc ha
  unfold requestedLocals at ha ⊢
  split
  · rename_i hCall
    simp only [hCall, ↓reduceIte] at ha ⊢
    have hItems : r.locals.toList.flatMap (fun x => [x]) = r.locals.toList := by simp
    rw [← Array.forIn_toList, reserveLoop (fun x => [x]) _ _ _ (by rwa [hItems])]
    · rw [hItems]; rfl
    intro l hl prev hp
    have hF := hFresh l (List.mem_flatMap.mpr ⟨r, hr, by simpa [requestedLocals, hCall] using hl⟩)
    have hNone : prev.find? (·.1 == l.1) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      rw [List.map_append, List.nodup_append] at hp
      intro q hq hEq
      exact hp.2.2 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) l.1 (by simp) (beq_iff_eq.mp hEq)
    simp only [hF.1, hF.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNone,
      pure, Except.pure, Bind.bind, Except.bind]
    simp
  · rename_i hCall
    simp [hCall, pure, Except.pure]


/-- Specification of `ResidentCallSite.reserveLocals` on the closed-module call-site
rewrite array (either `#[]` or `#[rrGetTagCallSiteRewrite]`). -/
theorem reserveLocals_closed_ok
    (steps : Array ResidentLinker.Step) (m : Fir.Wasm.Module) (fn : Function)
    (hNoExt : m.imports.filterMap (·.declaration?) = #[])
    (hCount : steps.toList.count .getTag ≤ 1)
    (hNoCollide :
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false)) :
    ∃ fn',
      ResidentCallSite.reserveLocals (rlAvailableCallSiteRewrites steps m) fn = .ok fn' ∧
      fn'.name = fn.name ∧
      fn'.params = fn.params ∧
      fn'.results = fn.results ∧
      fn'.body = fn.body ∧
      (fn'.locals = fn.locals ∨
        (fn.body.any (rcsInstructionCalls (.runtime .getTag)) = true ∧
         fn'.locals = fn.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)])) ∧
      ((.getTag ∈ steps.toList ∧ .getTag ∈ m.runtimeOperations.toList ∧
        fn.body.any (rcsInstructionCalls (.runtime .getTag)) = true) →
        fn'.locals = fn.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)]) := by
  rw [availableCallSiteRewrites_of_no_externals steps m hNoExt hCount]
  by_cases hBoth : (steps.contains ResidentLinker.Step.getTag && m.runtimeOperations.contains RuntimeOp.getTag) = true
  · simp only [hBoth, ↓reduceIte]
    by_cases hCalls : fn.body.any (rcsInstructionCalls (.runtime .getTag)) = true
    · refine ⟨{ fn with locals := fn.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)] },
        ?_, rfl, rfl, rfl, rfl, Or.inr ⟨hCalls, rfl⟩, fun _ => rfl⟩
      have hReq : [rrGetTagCallSiteRewrite].flatMap (requestedLocals fn) =
          [(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)] := by
        simp [requestedLocals, rrGetTagCallSiteRewrite, hCalls]
      rw [reserveLocals_distinct_ok]
      · simp only [hReq]
      · simp only [hReq]
        simp
        intro h
        have := congrArg FVarId.name h
        contradiction
      · simp only [hReq, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · exact hNoCollide.1
        · exact hNoCollide.2
    · have hCallsF : fn.body.any (rcsInstructionCalls (.runtime .getTag)) = false := by
        cases hb : fn.body.any (rcsInstructionCalls (.runtime .getTag)) <;> simp_all
      refine ⟨fn, ?_, rfl, rfl, rfl, rfl, Or.inl rfl, fun h => absurd h.2.2 hCalls⟩
      unfold ResidentCallSite.reserveLocals
      dsimp only
      rw [← Array.forIn_toList]
      simp only [List.forIn_cons, List.forIn_nil, rrGetTagCallSiteRewrite,
        hCallsF, Bool.false_eq_true, ↓reduceIte, Array.append_empty,
        Bind.bind, Except.bind, pure, Except.pure]
  · simp only [hBoth, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fn, ?_, rfl, rfl, rfl, rfl, Or.inl rfl, fun h => ?_⟩
    · unfold ResidentCallSite.reserveLocals
      dsimp only
      rw [← Array.forIn_toList]
      simp only [List.forIn_nil, Array.append_empty, Bind.bind, Except.bind, pure, Except.pure]
    · have h1 : steps.contains ResidentLinker.Step.getTag = true :=
        Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h.1)
      have h2 : m.runtimeOperations.contains RuntimeOp.getTag = true :=
        Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h.2.1)
      rw [h1, h2] at hBoth; simp at hBoth

/-- Syntactic call occurrence anywhere in an instruction list (matching `rcsInstructionCalls`). -/
theorem rcsInstructionCalls_of_hasRuntimeOp (op : RuntimeOp) (i : Instruction)
    (h : HasRuntimeOpInstr op i) :
    rcsInstructionCalls (.runtime op) i = true := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i with
  | _ sz ih =>
      subst hSz
      cases i with
      | call t =>
          cases t with
          | declaration _ => simp [HasRuntimeOpInstr] at h
          | runtime r =>
              simp only [HasRuntimeOpInstr] at h; subst h
              simp [rcsInstructionCalls]
      | block lbl b =>
          simp only [HasRuntimeOpInstr] at h
          obtain ⟨j, hj, hJ⟩ := h
          simp only [rcsInstructionCalls, List.any_eq_true]
          have hLt : sizeOf j < sizeOf (Instruction.block lbl b) := by
            have := List.sizeOf_lt_of_mem hj; simp only [Instruction.block.sizeOf_spec]; omega
          exact ⟨j, hj, ih (sizeOf j) hLt j hJ rfl⟩
      | loop lbl b =>
          simp only [HasRuntimeOpInstr] at h
          obtain ⟨j, hj, hJ⟩ := h
          simp only [rcsInstructionCalls, List.any_eq_true]
          have hLt : sizeOf j < sizeOf (Instruction.loop lbl b) := by
            have := List.sizeOf_lt_of_mem hj; simp only [Instruction.loop.sizeOf_spec]; omega
          exact ⟨j, hj, ih (sizeOf j) hLt j hJ rfl⟩
      | ifElse t e =>
          simp only [HasRuntimeOpInstr] at h
          simp only [rcsInstructionCalls, Bool.or_eq_true, List.any_eq_true]
          rcases h with ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩
          · left
            have hLt : sizeOf j < sizeOf (Instruction.ifElse t e) := by
              have := List.sizeOf_lt_of_mem hj; simp only [Instruction.ifElse.sizeOf_spec]; omega
            exact ⟨j, hj, ih (sizeOf j) hLt j hJ rfl⟩
          · right
            have hLt : sizeOf j < sizeOf (Instruction.ifElse t e) := by
              have := List.sizeOf_lt_of_mem hj; simp only [Instruction.ifElse.sizeOf_spec]; omega
            exact ⟨j, hj, ih (sizeOf j) hLt j hJ rfl⟩
      | _ => simp [HasRuntimeOpInstr] at h

/-- Stack-polymorphic validation contract for a call-site rewrite body replacing
`.call target` of signature `sig`. Matches `popKinds` (`stackMatches actual sig.params.toList`)
and is polymorphic over any enclosing structured label stack `labs`. -/
structure StackPolymorphicFor (ctx : CheckContext) (sig : Signature)
    (body : List Instruction) : Prop where
  noLabels : collectLabels body = []
  onStack : ∀ (labs : List LabelTarget) (remaining actual : OperandStack),
    stackMatches actual sig.params.toList = true →
    checkInstructions { ctx with labels := labs } (some (remaining ++ actual)) body =
      .ok { fallthrough := some (remaining ++ sig.results.toList), branches := [] }
  onUnreach : ∀ (labs : List LabelTarget),
    checkInstructions { ctx with labels := labs } none body =
      .ok { fallthrough := none, branches := [] }

/-- No cache-global accesses (`idx < cacheCount`) anywhere in an instruction list. -/
def NoCacheGlobalAccessInInstrs (cacheCount : Nat) : List Instruction → Prop
  | [] => True
  | i :: rest =>
      (match i with
        | .globalGet idx _ | .globalSet idx _ => cacheCount ≤ idx
        | .block _ b | .loop _ b => NoCacheGlobalAccessInInstrs cacheCount b
        | .ifElse t e =>
            NoCacheGlobalAccessInInstrs cacheCount t ∧ NoCacheGlobalAccessInInstrs cacheCount e
        | _ => True) ∧
      NoCacheGlobalAccessInInstrs cacheCount rest
termination_by xs => sizeOf xs

theorem noCacheGlobalAccess_append {c : Nat} {xs ys : List Instruction}
    (hx : NoCacheGlobalAccessInInstrs c xs) (hy : NoCacheGlobalAccessInInstrs c ys) :
    NoCacheGlobalAccessInInstrs c (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a tl ih =>
      unfold NoCacheGlobalAccessInInstrs at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

theorem cacheGlobalBacked_of_noCacheAccess {m : Fir.Wasm.Module}
    {fnName : Name} {calls : List Name} {xs : List Instruction}
    (hNo : NoCacheGlobalAccessInInstrs m.cacheGlobalCount xs) :
    CacheGlobalIndicesBackedInInstrs m fnName calls xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => unfold CacheGlobalIndicesBackedInInstrs; trivial
      | cons i rest =>
          unfold NoCacheGlobalAccessInInstrs at hNo
          unfold CacheGlobalIndicesBackedInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) hNo.2 rfl⟩
          cases i with
          | globalGet idx _ | globalSet idx _ =>
              intro hLt; have := hNo.1; omega
          | block _ b | loop _ b =>
              exact ih (sizeOf b) (by simp +arith) hNo.1 rfl
          | ifElse t e =>
              exact ⟨ih (sizeOf t) (by simp +arith) hNo.1.1 rfl,
                     ih (sizeOf e) (by simp +arith) hNo.1.2 rfl⟩
          | _ => trivial

theorem cacheGlobalBacked_append {m : Fir.Wasm.Module}
    {fnName : Name} {calls : List Name} {xs ys : List Instruction}
    (hx : CacheGlobalIndicesBackedInInstrs m fnName calls xs)
    (hy : CacheGlobalIndicesBackedInInstrs m fnName calls ys) :
    CacheGlobalIndicesBackedInInstrs m fnName calls (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a tl ih =>
      unfold CacheGlobalIndicesBackedInInstrs at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

theorem checkInstructions_append (ctx : CheckContext) :
    ∀ (xs ys : List Instruction) (st : Option OperandStack),
      checkInstructions ctx st (xs ++ ys) = (do
        let f1 ← checkInstructions ctx st xs
        let f2 ← checkInstructions ctx f1.fallthrough ys
        pure { fallthrough := f2.fallthrough, branches := f1.branches ++ f2.branches })
  | [], ys, st => by
      simp only [List.nil_append, checkInstructions, Bind.bind, Except.bind, pure, Except.pure, List.nil_append]
      cases checkInstructions ctx st ys <;> rfl
  | x :: xs, ys, st => by
      rw [List.cons_append, checkInstructions_cons, checkInstructions_cons]
      simp only [Bind.bind, Except.bind]
      cases checkInstruction ctx st x with
      | error e => rfl
      | ok f1 =>
          dsimp only
          rw [checkInstructions_append ctx xs ys f1.fallthrough]
          simp only [Bind.bind, Except.bind]
          cases checkInstructions ctx f1.fallthrough xs with
          | error e => rfl
          | ok f2 =>
              dsimp only
              cases hY : checkInstructions ctx f2.fallthrough ys with
              | error e => simp [pure, Except.pure, hY]
              | ok f3 => simp [pure, Except.pure, hY, List.append_assoc]

theorem cacheGlobalBacked_mono_calls {m : Fir.Wasm.Module}
    {fnName : Name} {c1 c2 : List Name} {xs : List Instruction}
    (hSub : ∀ c ∈ c1, c ∈ c2)
    (hB : CacheGlobalIndicesBackedInInstrs m fnName c1 xs) :
    CacheGlobalIndicesBackedInInstrs m fnName c2 xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => unfold CacheGlobalIndicesBackedInInstrs; trivial
      | cons i rest =>
          unfold CacheGlobalIndicesBackedInInstrs at hB ⊢
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) hB.2 rfl⟩
          cases i with
          | globalGet idx _ | globalSet idx _ =>
              intro hLt
              obtain ⟨initNm, hGet, hOr⟩ := hB.1 hLt
              exact ⟨initNm, hGet, hOr.imp_right (hSub initNm)⟩
          | block _ b | loop _ b =>
              exact ih (sizeOf b) (by simp +arith) hB.1 rfl
          | ifElse t e =>
              exact ⟨ih (sizeOf t) (by simp +arith) hB.1.1 rfl,
                     ih (sizeOf e) (by simp +arith) hB.1.2 rfl⟩
          | _ => trivial

/-- Batch rewriting may replace external declarations with whole instruction
lists. Only unchanged declaration calls (in particular cache initializers)
must survive. A replacement is checked under any enclosing label stack,
and its local requirements need only hold where the target occurs. -/
theorem rewriteInstructionsBatch_props_of_declarations
    (plan : rlRewritePlan)
    {origCtx newCtx : CheckContext}
    (hFnName : origCtx.function.name = newCtx.function.name)
    (hFnRes : origCtx.function.results = newCtx.function.results)
    (hLoc : ∀ v k, origCtx.localKind? v = some k → newCtx.localKind? v = some k)
    (hLab : origCtx.labels = newCtx.labels)
    (hMem : origCtx.module.memory.isSome = true → newCtx.module.memory.isSome = true)
    (hGlob : ∀ (idx : Nat) (k : AbiKind), origCtx.globalKinds[idx]? = some k → newCtx.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, (rlPlanCallRewrites plan).get? (.declaration c) = none →
      origCtx.callSignature? (.declaration c) = some s →
      newCtx.callSignature? (.declaration c) = some s)
    (hLeaf : ∀ (i : Instruction) (labs : List LabelTarget),
      (∀ rename resolve, i.mapCalls rename resolve = i) →
      (∀ op, ¬ HasRuntimeOpInstr op i) →
      ∀ st fl, checkInstruction { origCtx with labels := labs } st i = .ok fl →
        checkInstructions { newCtx with labels := labs } st [i] = .ok fl)
    (xs : List Instruction)
    (hInline : ∀ c body, xs.any (rcsInstructionCalls (.declaration c)) = true →
      (rlPlanCallRewrites plan).get? (.declaration c) = some body →
      (∀ labs st fl, checkInstruction { origCtx with labels := labs } st (.call (.declaration c)) = .ok fl →
        checkInstructions { newCtx with labels := labs } st body = .ok fl) ∧
      collectLabels body = [] ∧ NoCacheGlobalAccessInInstrs newCtx.module.cacheGlobalCount body ∧
      ∀ op i, i ∈ body → ¬ HasRuntimeOpInstr op i)
    (hRtPoly : ∀ op body sig, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = some body →
      origCtx.callSignature? (.runtime op) = some sig →
      StackPolymorphicFor newCtx sig body)
    (hRtKept : ∀ op sig, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = none →
      origCtx.callSignature? (.runtime op) = some sig →
      newCtx.callSignature? (.runtime op) = some sig)
    (hNoLabAll : ∀ op body, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = some body →
      collectLabels body = [])
    (hNoCacheAll : ∀ op body, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = some body →
      NoCacheGlobalAccessInInstrs newCtx.module.cacheGlobalCount body) :
    (∀ st flow, checkInstructions origCtx st xs = .ok flow →
      checkInstructions newCtx st (rlRewriteInstructionsBatch plan xs) = .ok flow) ∧
    collectLabels (rlRewriteInstructionsBatch plan xs) = collectLabels xs ∧
    (∀ c acc, (rlPlanCallRewrites plan).get? (.declaration c) = none → c ∈ xs.foldl instructionCalls acc →
      c ∈ (rlRewriteInstructionsBatch plan xs).foldl instructionCalls acc) ∧
    (∀ fnName calls, origCtx.module.cacheGlobalCount = newCtx.module.cacheGlobalCount →
      origCtx.module.initializers = newCtx.module.initializers →
      CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls xs →
      CacheGlobalIndicesBackedInInstrs newCtx.module fnName calls (rlRewriteInstructionsBatch plan xs)) ∧
    (∀ op i, i ∈ rlRewriteInstructionsBatch plan xs → HasRuntimeOpInstr op i →
      (∃ j ∈ xs, HasRuntimeOpInstr op j ∧ (rlPlanCallRewrites plan).get? (.runtime op) = none) ∨
      (∃ op0 body, (∃ j ∈ xs, HasRuntimeOpInstr op0 j) ∧
        (rlPlanCallRewrites plan).get? (.runtime op0) = some body ∧
        ∃ k ∈ body, HasRuntimeOpInstr op k)) := by
  have hUnfold : ∀ (l : List Instruction),
      rlRewriteInstructionsBatch plan l = l.flatMap (rlRewriteInstructionBatch plan) := by
    intro l; unfold rlRewriteInstructionsBatch; rfl
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing origCtx newCtx xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil =>
          refine ⟨fun st flow h => by rw [hUnfold]; simpa [checkInstructions] using h,
            by simp [hUnfold], fun c acc _ hc => by simpa [hUnfold] using hc,
            fun _ _ _ _ _ => by rw [hUnfold]; unfold CacheGlobalIndicesBackedInInstrs; trivial,
            fun _ _ hi => by simp [hUnfold] at hi⟩
      | cons i rest =>
          have hSplit : rlRewriteInstructionsBatch plan (i :: rest) =
              rlRewriteInstructionBatch plan i ++ rlRewriteInstructionsBatch plan rest := by
            rw [hUnfold, List.flatMap_cons, ← hUnfold]
          rw [hSplit]
          have hIHRest := ih (sizeOf rest) (by simp +arith)
            hFnName hFnRes hLoc hLab hMem hGlob hDecl hLeaf rest
              (fun c body hc => hInline c body (by simp [hc]))
            (fun op b s ⟨j, hj, hJ⟩ => hRtPoly op b s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
            (fun op s ⟨j, hj, hJ⟩ => hRtKept op s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
            (fun op b ⟨j, hj, hJ⟩ => hNoLabAll op b ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
            (fun op b ⟨j, hj, hJ⟩ => hNoCacheAll op b ⟨j, List.mem_cons_of_mem _ hj, hJ⟩) rfl
          have hOne :
              (∀ st f1, checkInstruction origCtx st i = .ok f1 →
                checkInstructions newCtx st (rlRewriteInstructionBatch plan i) = .ok f1) ∧
              collectLabels (rlRewriteInstructionBatch plan i) = collectLabelsInstruction i ∧
              (∀ c acc, (rlPlanCallRewrites plan).get? (.declaration c) = none → c ∈ instructionCalls acc i →
                c ∈ (rlRewriteInstructionBatch plan i).foldl instructionCalls acc) ∧
              (∀ fnName calls, origCtx.module.cacheGlobalCount = newCtx.module.cacheGlobalCount →
                origCtx.module.initializers = newCtx.module.initializers →
                (match i with
                  | .globalGet idx _ | .globalSet idx _ =>
                      idx < origCtx.module.cacheGlobalCount →
                        ∃ initName, origCtx.module.initializers[idx / 2]? = some initName ∧
                          (fnName = initName ∨ initName ∈ calls)
                  | .block _ b | .loop _ b => CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls b
                  | .ifElse t e =>
                      CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls t ∧
                      CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls e
                  | _ => True) →
                CacheGlobalIndicesBackedInInstrs newCtx.module fnName calls (rlRewriteInstructionBatch plan i)) ∧
              (∀ op x, x ∈ rlRewriteInstructionBatch plan i → HasRuntimeOpInstr op x →
                (HasRuntimeOpInstr op i ∧ (rlPlanCallRewrites plan).get? (.runtime op) = none) ∨
                (∃ op0 body, HasRuntimeOpInstr op0 i ∧
                  (rlPlanCallRewrites plan).get? (.runtime op0) = some body ∧
                  ∃ k ∈ body, HasRuntimeOpInstr op k)) := by
            have hSimpleCase : ∀ (hEq : rlRewriteInstructionBatch plan i = [i])
                (hMap : ∀ rename resolve, i.mapCalls rename resolve = i)
                (hNoRt : ∀ op, ¬ HasRuntimeOpInstr op i)
                (hGlobCase : ∀ fnName calls, origCtx.module.cacheGlobalCount = newCtx.module.cacheGlobalCount →
                  origCtx.module.initializers = newCtx.module.initializers →
                  (match i with
                    | .globalGet idx _ | .globalSet idx _ =>
                        idx < origCtx.module.cacheGlobalCount →
                          ∃ initName, origCtx.module.initializers[idx / 2]? = some initName ∧
                            (fnName = initName ∨ initName ∈ calls)
                    | .block _ b | .loop _ b => CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls b
                    | .ifElse t e =>
                        CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls t ∧
                        CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls e
                    | _ => True) →
                  CacheGlobalIndicesBackedInInstrs newCtx.module fnName calls [i]),
                (∀ st f1, checkInstruction origCtx st i = .ok f1 →
                  checkInstructions newCtx st (rlRewriteInstructionBatch plan i) = .ok f1) ∧
                collectLabels (rlRewriteInstructionBatch plan i) = collectLabelsInstruction i ∧
                (∀ c acc, (rlPlanCallRewrites plan).get? (.declaration c) = none → c ∈ instructionCalls acc i →
                  c ∈ (rlRewriteInstructionBatch plan i).foldl instructionCalls acc) ∧
                (∀ fnName calls, origCtx.module.cacheGlobalCount = newCtx.module.cacheGlobalCount →
                  origCtx.module.initializers = newCtx.module.initializers →
                  (match i with
                    | .globalGet idx _ | .globalSet idx _ =>
                        idx < origCtx.module.cacheGlobalCount →
                          ∃ initName, origCtx.module.initializers[idx / 2]? = some initName ∧
                            (fnName = initName ∨ initName ∈ calls)
                    | .block _ b | .loop _ b => CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls b
                    | .ifElse t e =>
                        CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls t ∧
                        CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls e
                    | _ => True) →
                  CacheGlobalIndicesBackedInInstrs newCtx.module fnName calls (rlRewriteInstructionBatch plan i)) ∧
                (∀ op x, x ∈ rlRewriteInstructionBatch plan i → HasRuntimeOpInstr op x →
                  (HasRuntimeOpInstr op i ∧ (rlPlanCallRewrites plan).get? (.runtime op) = none) ∨
                  (∃ op0 body, HasRuntimeOpInstr op0 i ∧
                    (rlPlanCallRewrites plan).get? (.runtime op0) = some body ∧
                    ∃ k ∈ body, HasRuntimeOpInstr op k)) := by
              intro hEq hMap hNoRt hGlobCase
              rw [hEq]
              refine ⟨?_, by simp [collectLabels_eq_flatMap],
                fun c acc _ hc => by simpa [List.foldl_cons] using hc, hGlobCase, ?_⟩
              · intro st f1 hCk
                have hCtx : { origCtx with labels := newCtx.labels } = origCtx := by rw [← hLab]
                have hOk := hLeaf i newCtx.labels hMap hNoRt st f1
                rw [hCtx] at hOk
                exact hOk hCk
              · intro op x hx hOp
                simp only [List.mem_singleton] at hx; subst hx
                exact absurd hOp (hNoRt op)
            cases i with
            | call t =>
                cases t with
                | declaration c =>
                    cases hGet : (rlPlanCallRewrites plan).get? (.declaration c) with
                    | some body =>
                      have hD : rlRewriteInstructionBatch plan (.call (.declaration c)) = body := by
                        unfold rlRewriteInstructionBatch
                        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hGet]; rfl
                      rw [hD]
                      obtain ⟨hCk, hLabBody, hCache, hNoRt⟩ := hInline c body
                        (by simp [rcsInstructionCalls]) hGet
                      refine ⟨?_, by simp [hLabBody, collectLabelsInstruction], ?_,
                        fun _ _ _ _ _ => cacheGlobalBacked_of_noCacheAccess hCache,
                        fun op j hj hop => absurd hop (hNoRt op j hj)⟩
                      · have hCtx : { origCtx with labels := newCtx.labels } = origCtx := by rw [← hLab]
                        have hOk := hCk newCtx.labels
                        rw [hCtx] at hOk
                        exact hOk
                      · intro x acc hKeep hx
                        simp only [instructionCalls, List.mem_cons] at hx
                        rcases hx with rfl | hx
                        · rw [hGet] at hKeep; cases hKeep
                        · rw [foldl_instructionCalls_append]
                          exact List.mem_append_right _ hx
                    | none =>
                      have hD : rlRewriteInstructionBatch plan (.call (.declaration c)) = [.call (.declaration c)] := by
                        unfold rlRewriteInstructionBatch
                        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hGet]; rfl
                      rw [hD]
                      refine ⟨?_, by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
                        fun x acc _ hx => by simpa [List.foldl_cons] using hx,
                        fun _ _ _ _ _ => by unfold CacheGlobalIndicesBackedInInstrs; exact ⟨trivial, by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩,
                        fun op x hx hOp => by simp only [List.mem_singleton] at hx; subst hx; simp [HasRuntimeOpInstr] at hOp⟩
                      intro st f1 hCk
                      rw [checkInstructions_cons]
                      have hC2 : checkInstruction newCtx st (.call (.declaration c)) = .ok f1 := by
                        unfold checkInstruction at hCk ⊢
                        cases hS : origCtx.callSignature? (.declaration c) with
                        | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at hCk
                        | some sig =>
                            rw [hS] at hCk; rw [hDecl c sig hGet hS]; simpa [hFnName] using hCk
                      rw [hC2]
                      simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure]
                | runtime op =>
                    unfold rlRewriteInstructionBatch
                    cases hGet : (rlPlanCallRewrites plan).get? (.runtime op) with
                    | none =>
                        have hEqD : (rlPlanCallRewrites plan).getD (.runtime op) [.call (.runtime op)] = [.call (.runtime op)] := by
                          rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hGet]; rfl
                        rw [hEqD]
                        refine ⟨?_, by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
                          fun x acc _ hx => by simpa [List.foldl_cons, instructionCalls] using hx,
                          fun _ _ _ _ _ => by unfold CacheGlobalIndicesBackedInInstrs; exact ⟨trivial, by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩, ?_⟩
                        · intro st f1 hCk
                          rw [checkInstructions_cons]
                          have hC2 : checkInstruction newCtx st (.call (.runtime op)) = .ok f1 := by
                            unfold checkInstruction at hCk ⊢
                            cases hS : origCtx.callSignature? (.runtime op) with
                            | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at hCk
                            | some sig =>
                                rw [hS] at hCk
                                rw [hRtKept op sig ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩ hGet hS]
                                simpa [hFnName] using hCk
                          rw [hC2]
                          simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure]
                        · intro op' x hx hOp
                          simp only [List.mem_singleton] at hx; subst hx
                          simp only [HasRuntimeOpInstr] at hOp; subst hOp
                          exact Or.inl ⟨by simp [HasRuntimeOpInstr], hGet⟩
                    | some body =>
                        have hEqD : (rlPlanCallRewrites plan).getD (.runtime op) [.call (.runtime op)] = body := by
                          rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hGet]; rfl
                        rw [hEqD]
                        have hMemOp : ∃ j ∈ Instruction.call (.runtime op) :: rest, HasRuntimeOpInstr op j :=
                          ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                        refine ⟨?_, ?_, ?_, ?_, ?_⟩
                        · intro st f1 hCk
                          unfold checkInstruction at hCk
                          cases hS : origCtx.callSignature? (.runtime op) with
                          | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at hCk
                          | some sig =>
                              rw [hS] at hCk
                              have hPoly := hRtPoly op body sig hMemOp hGet hS
                              cases st with
                              | none =>
                                  simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
                                    Except.ok.injEq] at hCk
                                  subst hCk
                                  simpa using hPoly.onUnreach newCtx.labels
                              | some s =>
                                  simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure] at hCk
                                  cases hPop : popKinds origCtx.function.name s sig.params.toList with
                                  | error err => rw [hPop] at hCk; cases hCk
                                  | ok rem =>
                                      rw [hPop] at hCk
                                      simp only [Functor.map, Except.map, Except.ok.injEq] at hCk
                                      subst hCk
                                      unfold popKinds at hPop
                                      simp only [Bind.bind, Except.bind, pure, Except.pure,
                                        throw, throwThe, MonadExceptOf.throw] at hPop
                                      split at hPop
                                      · cases hPop
                                      · split at hPop
                                        · rename_i hNotLt hSm
                                          simp only [Except.ok.injEq] at hPop
                                          have hApp : rem ++ s.drop (s.length - sig.params.toList.length) = s := by
                                            rw [← hPop, List.take_append_drop]
                                          rw [← hApp]
                                          simpa using hPoly.onStack newCtx.labels rem _ hSm
                                        · cases hPop
                        · rw [hNoLabAll op body hMemOp hGet]; simp [collectLabelsInstruction]
                        · intro c acc hKeep hc
                          simp only [instructionCalls] at hc
                          rw [foldl_instructionCalls_append]
                          exact List.mem_append_right _ hc
                        · intro fnName calls _ _ _
                          exact cacheGlobalBacked_of_noCacheAccess (hNoCacheAll op body hMemOp hGet)
                        · intro op' x hx hOp
                          exact Or.inr ⟨op, body, by simp [HasRuntimeOpInstr], hGet, x, hx, hOp⟩
            | block lbl b =>
                have hEqB : rlRewriteInstructionBatch plan (.block lbl b) =
                    [.block lbl (rlRewriteInstructionsBatch plan b)] := by
                  unfold rlRewriteInstructionBatch; rfl
                rw [hEqB]
                have hIHB := ih (sizeOf b) (by simp +arith)
                  hFnName hFnRes hLoc hLab hMem hGlob hDecl hLeaf b
                    (fun c body hc => hInline c body (by simp [rcsInstructionCalls, hc]))
                  (fun op bd s ⟨j, hj, hJ⟩ => hRtPoly op bd s ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                  (fun op s ⟨j, hj, hJ⟩ => hRtKept op s ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoLabAll op bd ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoCacheAll op bd ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩) rfl
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro st f1 hCk
                  rw [checkInstructions_cons]
                  have hC2 : checkInstruction newCtx st (.block lbl (rlRewriteInstructionsBatch plan b)) = .ok f1 := by
                    unfold checkInstruction at hCk ⊢
                    simp only [Bind.bind, Except.bind] at hCk ⊢
                    let o1 := { origCtx with labels := { fvarId := lbl, stack? := st } :: origCtx.labels }
                    let n1 := { newCtx with labels := { fvarId := lbl, stack? := st } :: newCtx.labels }
                    have hB2 := ih (sizeOf b) (by simp +arith)
                      (origCtx := o1) (newCtx := n1)
                      hFnName hFnRes hLoc (by simp [o1, n1, hLab]) hMem hGlob hDecl hLeaf b
                        (fun c body hc => hInline c body (by simp [rcsInstructionCalls, hc]))
                      (fun op bd s ⟨j, hj, hJ⟩ hG hS => by
                        have hP := hRtPoly op bd s ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩ hG hS
                        exact ⟨hP.noLabels, fun labs rem act hSm => hP.onStack labs rem act hSm,
                          fun labs => hP.onUnreach labs⟩)
                      (fun op s ⟨j, hj, hJ⟩ => hRtKept op s ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                      (fun op bd ⟨j, hj, hJ⟩ => hNoLabAll op bd ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                      (fun op bd ⟨j, hj, hJ⟩ => hNoCacheAll op bd ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩) rfl
                    cases hb : checkInstructions o1 st b with
                    | error e => rw [hb] at hCk; cases hCk
                    | ok bf =>
                        rw [hb] at hCk; rw [hB2.1 st bf hb]; simpa [hFnName] using hCk
                  rw [hC2]; simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure]
                · rw [collectLabels_eq_flatMap]; simp [collectLabelsInstruction, hIHB.2.1]
                · intro c acc hKeep hc
                  simp only [List.foldl_cons, List.foldl_nil, instructionCalls] at hc ⊢
                  exact hIHB.2.2.1 c acc hKeep hc
                · intro fnName calls hCC hIn hG
                  unfold CacheGlobalIndicesBackedInInstrs
                  exact ⟨hIHB.2.2.2.1 fnName calls hCC hIn hG, by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩
                · intro op x hx hOp
                  simp only [List.mem_singleton] at hx; subst hx
                  simp only [HasRuntimeOpInstr] at hOp
                  obtain ⟨y, hy, hY⟩ := hOp
                  rcases hIHB.2.2.2.2 op y hy hY with ⟨j, hj, hJ, hN⟩ | ⟨op0, bd, ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
                  · exact Or.inl ⟨by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩, hN⟩
                  · exact Or.inr ⟨op0, bd, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
            | loop lbl b =>
                have hEqB : rlRewriteInstructionBatch plan (.loop lbl b) =
                    [.loop lbl (rlRewriteInstructionsBatch plan b)] := by
                  unfold rlRewriteInstructionBatch; rfl
                rw [hEqB]
                have hIHB := ih (sizeOf b) (by simp +arith)
                  hFnName hFnRes hLoc hLab hMem hGlob hDecl hLeaf b
                    (fun c body hc => hInline c body (by simp [rcsInstructionCalls, hc]))
                  (fun op bd s ⟨j, hj, hJ⟩ => hRtPoly op bd s ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                  (fun op s ⟨j, hj, hJ⟩ => hRtKept op s ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoLabAll op bd ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoCacheAll op bd ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩) rfl
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro st f1 hCk
                  rw [checkInstructions_cons]
                  have hC2 : checkInstruction newCtx st (.loop lbl (rlRewriteInstructionsBatch plan b)) = .ok f1 := by
                    unfold checkInstruction at hCk ⊢
                    simp only [Bind.bind, Except.bind] at hCk ⊢
                    let o1 := { origCtx with labels := { fvarId := lbl, stack? := st } :: origCtx.labels }
                    let n1 := { newCtx with labels := { fvarId := lbl, stack? := st } :: newCtx.labels }
                    have hB2 := ih (sizeOf b) (by simp +arith)
                      (origCtx := o1) (newCtx := n1)
                      hFnName hFnRes hLoc (by simp [o1, n1, hLab]) hMem hGlob hDecl hLeaf b
                        (fun c body hc => hInline c body (by simp [rcsInstructionCalls, hc]))
                      (fun op bd s ⟨j, hj, hJ⟩ hG hS => by
                        have hP := hRtPoly op bd s ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩ hG hS
                        exact ⟨hP.noLabels, fun labs rem act hSm => hP.onStack labs rem act hSm,
                          fun labs => hP.onUnreach labs⟩)
                      (fun op s ⟨j, hj, hJ⟩ => hRtKept op s ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                      (fun op bd ⟨j, hj, hJ⟩ => hNoLabAll op bd ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩)
                      (fun op bd ⟨j, hj, hJ⟩ => hNoCacheAll op bd ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩⟩) rfl
                    cases hb : checkInstructions o1 st b with
                    | error e => rw [hb] at hCk; cases hCk
                    | ok bf =>
                        rw [hb] at hCk; rw [hB2.1 st bf hb]; simpa [hFnName] using hCk
                  rw [hC2]; simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure]
                · rw [collectLabels_eq_flatMap]; simp [collectLabelsInstruction, hIHB.2.1]
                · intro c acc hKeep hc
                  simp only [List.foldl_cons, List.foldl_nil, instructionCalls] at hc ⊢
                  exact hIHB.2.2.1 c acc hKeep hc
                · intro fnName calls hCC hIn hG
                  unfold CacheGlobalIndicesBackedInInstrs
                  exact ⟨hIHB.2.2.2.1 fnName calls hCC hIn hG, by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩
                · intro op x hx hOp
                  simp only [List.mem_singleton] at hx; subst hx
                  simp only [HasRuntimeOpInstr] at hOp
                  obtain ⟨y, hy, hY⟩ := hOp
                  rcases hIHB.2.2.2.2 op y hy hY with ⟨j, hj, hJ, hN⟩ | ⟨op0, bd, ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
                  · exact Or.inl ⟨by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩, hN⟩
                  · exact Or.inr ⟨op0, bd, by simp only [HasRuntimeOpInstr]; exact ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
            | ifElse t e =>
                have hEqIf : rlRewriteInstructionBatch plan (.ifElse t e) =
                    [.ifElse (rlRewriteInstructionsBatch plan t) (rlRewriteInstructionsBatch plan e)] := by
                  unfold rlRewriteInstructionBatch; rfl
                rw [hEqIf]
                have hIHT := ih (sizeOf t) (by simp +arith)
                  hFnName hFnRes hLoc hLab hMem hGlob hDecl hLeaf t
                    (fun c body hc => hInline c body (by simp [rcsInstructionCalls, hc]))
                  (fun op bd s ⟨j, hj, hJ⟩ => hRtPoly op bd s ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨j, hj, hJ⟩⟩)
                  (fun op s ⟨j, hj, hJ⟩ => hRtKept op s ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoLabAll op bd ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoCacheAll op bd ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨j, hj, hJ⟩⟩) rfl
                have hIHE := ih (sizeOf e) (by simp +arith)
                  hFnName hFnRes hLoc hLab hMem hGlob hDecl hLeaf e
                    (fun c body hc => hInline c body (by simp [rcsInstructionCalls, hc]))
                  (fun op bd s ⟨j, hj, hJ⟩ => hRtPoly op bd s ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨j, hj, hJ⟩⟩)
                  (fun op s ⟨j, hj, hJ⟩ => hRtKept op s ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoLabAll op bd ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨j, hj, hJ⟩⟩)
                  (fun op bd ⟨j, hj, hJ⟩ => hNoCacheAll op bd ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨j, hj, hJ⟩⟩) rfl
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro st f1 hCk
                  rw [checkInstructions_cons]
                  have hC2 : checkInstruction newCtx st (.ifElse (rlRewriteInstructionsBatch plan t) (rlRewriteInstructionsBatch plan e)) = .ok f1 := by
                    unfold checkInstruction at hCk ⊢
                    simp only [Bind.bind, Except.bind] at hCk ⊢
                    cases hIn : st.mapM (fun s => popKinds origCtx.function.name s [.uint32]) with
                    | error err => rw [hIn] at hCk; cases hCk
                    | ok bIn =>
                        rw [hIn] at hCk
                        have hIn2 : st.mapM (fun s => popKinds newCtx.function.name s [.uint32]) = .ok bIn := by
                          simpa [hFnName] using hIn
                        rw [hIn2]; dsimp only at hCk ⊢
                        cases ht : checkInstructions origCtx bIn t with
                        | error err => rw [ht] at hCk; cases hCk
                        | ok tf =>
                            rw [ht] at hCk; rw [hIHT.1 bIn tf ht]; dsimp only at hCk ⊢
                            cases he : checkInstructions origCtx bIn e with
                            | error err => rw [he] at hCk; cases hCk
                            | ok ef =>
                                rw [he] at hCk; rw [hIHE.1 bIn ef he]; simpa [hFnName] using hCk
                  rw [hC2]; simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure]
                · rw [collectLabels_eq_flatMap]; simp [collectLabelsInstruction, hIHT.2.1, hIHE.2.1]
                · intro c acc hKeep hc
                  simp only [List.foldl_cons, List.foldl_nil, instructionCalls] at hc ⊢
                  rw [foldl_instructionCalls_append] at hc ⊢
                  simp only [List.mem_append] at hc ⊢
                  rcases hc with hcE | hcT
                  · exact Or.inl (by
                      have := hIHE.2.2.1 c [] hKeep (by simpa using hcE)
                      simpa using this)
                  · exact Or.inr (hIHT.2.2.1 c acc hKeep hcT)
                · intro fnName calls hCC hIn ⟨hT, hE⟩
                  unfold CacheGlobalIndicesBackedInInstrs
                  exact ⟨⟨hIHT.2.2.2.1 fnName calls hCC hIn hT, hIHE.2.2.2.1 fnName calls hCC hIn hE⟩,
                    by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩
                · intro op x hx hOp
                  simp only [List.mem_singleton] at hx; subst hx
                  simp only [HasRuntimeOpInstr] at hOp
                  rcases hOp with ⟨y, hy, hY⟩ | ⟨y, hy, hY⟩
                  · rcases hIHT.2.2.2.2 op y hy hY with ⟨j, hj, hJ, hN⟩ | ⟨op0, bd, ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
                    · exact Or.inl ⟨by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨j, hj, hJ⟩, hN⟩
                    · exact Or.inr ⟨op0, bd, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
                  · rcases hIHE.2.2.2.2 op y hy hY with ⟨j, hj, hJ, hN⟩ | ⟨op0, bd, ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
                    · exact Or.inl ⟨by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨j, hj, hJ⟩, hN⟩
                    · exact Or.inr ⟨op0, bd, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
            | globalGet _ _ | globalSet _ _ =>
                exact hSimpleCase (by unfold rlRewriteInstructionBatch; rfl)
                  (by intros; simp [Instruction.mapCalls])
                  (by intro op h; simp [HasRuntimeOpInstr] at h)
                  (fun fnName calls hCC hIn hG => by
                    unfold CacheGlobalIndicesBackedInInstrs
                    refine ⟨?_, by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩
                    dsimp only at hG ⊢
                    rw [← hCC, ← hIn]; exact hG)
            | _ =>
                exact hSimpleCase (by unfold rlRewriteInstructionBatch; rfl)
                  (by intros; simp [Instruction.mapCalls])
                  (by intro op h; simp [HasRuntimeOpInstr] at h)
                  (fun _ _ _ _ _ => by
                    unfold CacheGlobalIndicesBackedInInstrs
                    exact ⟨trivial, by unfold CacheGlobalIndicesBackedInInstrs; trivial⟩)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro st flow hCk
            rw [checkInstructions_cons] at hCk
            simp only [Bind.bind, Except.bind] at hCk
            cases h1 : checkInstruction origCtx st i with
            | error e => rw [h1] at hCk; cases hCk
            | ok f1 =>
                rw [h1] at hCk; dsimp only at hCk
                cases h2 : checkInstructions origCtx f1.fallthrough rest with
                | error e => rw [h2] at hCk; cases hCk
                | ok f2 =>
                    rw [h2] at hCk
                    simp only [pure, Except.pure, Except.ok.injEq] at hCk
                    subst hCk
                    rw [checkInstructions_append, hOne.1 st f1 h1]
                    simp only [Bind.bind, Except.bind, hIHRest.1 f1.fallthrough f2 h2,
                      pure, Except.pure]
          · rw [collectLabels_eq_flatMap, List.flatMap_append, ← collectLabels_eq_flatMap,
              ← collectLabels_eq_flatMap, hOne.2.1, hIHRest.2.1, collectLabels_eq_flatMap]
            conv => rhs; rw [collectLabels_eq_flatMap, List.flatMap_cons]
          · intro c acc hKeep hc
            rw [List.foldl_cons] at hc
            rw [List.foldl_append]
            apply hIHRest.2.2.1 c _ hKeep
            rw [foldl_instructionCalls_append] at hc ⊢
            exact List.mem_append.mpr ((List.mem_append.mp hc).imp_right (hOne.2.2.1 c acc hKeep))
          · intro fnName calls hCC hIn hB
            unfold CacheGlobalIndicesBackedInInstrs at hB
            exact cacheGlobalBacked_append
              (hOne.2.2.2.1 fnName calls hCC hIn hB.1)
              (hIHRest.2.2.2.1 fnName calls hCC hIn hB.2)
          · intro op x hx hOp
            rcases List.mem_append.mp hx with hL | hR
            · rcases hOne.2.2.2.2 op x hL hOp with ⟨hI, hN⟩ | ⟨op0, bd, hI, hG, k, hk, hK⟩
              · exact Or.inl ⟨i, List.mem_cons_self, hI, hN⟩
              · exact Or.inr ⟨op0, bd, ⟨i, List.mem_cons_self, hI⟩, hG, k, hk, hK⟩
            · rcases hIHRest.2.2.2.2 op x hR hOp with ⟨j, hj, hJ, hN⟩ | ⟨op0, bd, ⟨j, hj, hJ⟩, hG, k, hk, hK⟩
              · exact Or.inl ⟨j, List.mem_cons_of_mem _ hj, hJ, hN⟩
              · exact Or.inr ⟨op0, bd, ⟨j, List.mem_cons_of_mem _ hj, hJ⟩, hG, k, hk, hK⟩

/-- Compositional soundness of `rlRewriteInstructionsBatch` for instruction checking,
labels, declaration calls, cache-global backing, and runtime-op tracking when all
rewrites target `.runtime` operations and satisfy `StackPolymorphicFor`. -/
theorem rewriteInstructionsBatch_props
    (plan : rlRewritePlan)
    (hOnlyRt : ∀ c, (rlPlanCallRewrites plan).get? (.declaration c) = none)
    {origCtx newCtx : CheckContext}
    (hFnName : origCtx.function.name = newCtx.function.name)
    (hFnRes : origCtx.function.results = newCtx.function.results)
    (hLoc : ∀ v k, origCtx.localKind? v = some k → newCtx.localKind? v = some k)
    (hLab : origCtx.labels = newCtx.labels)
    (hMem : origCtx.module.memory.isSome = true → newCtx.module.memory.isSome = true)
    (hGlob : ∀ (idx : Nat) (k : AbiKind), origCtx.globalKinds[idx]? = some k → newCtx.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, origCtx.callSignature? (.declaration c) = some s →
      newCtx.callSignature? (.declaration c) = some s)
    (xs : List Instruction)
    (hRtPoly : ∀ op body sig, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = some body →
      origCtx.callSignature? (.runtime op) = some sig →
      StackPolymorphicFor newCtx sig body)
    (hRtKept : ∀ op sig, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = none →
      origCtx.callSignature? (.runtime op) = some sig →
      newCtx.callSignature? (.runtime op) = some sig)
    (hNoLabAll : ∀ op body, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = some body →
      collectLabels body = [])
    (hNoCacheAll : ∀ op body, (∃ i ∈ xs, HasRuntimeOpInstr op i) →
      (rlPlanCallRewrites plan).get? (.runtime op) = some body →
      NoCacheGlobalAccessInInstrs newCtx.module.cacheGlobalCount body) :
    (∀ st flow, checkInstructions origCtx st xs = .ok flow →
      checkInstructions newCtx st (rlRewriteInstructionsBatch plan xs) = .ok flow) ∧
    collectLabels (rlRewriteInstructionsBatch plan xs) = collectLabels xs ∧
    (∀ c acc, c ∈ xs.foldl instructionCalls acc →
      c ∈ (rlRewriteInstructionsBatch plan xs).foldl instructionCalls acc) ∧
    (∀ fnName calls, origCtx.module.cacheGlobalCount = newCtx.module.cacheGlobalCount →
      origCtx.module.initializers = newCtx.module.initializers →
      CacheGlobalIndicesBackedInInstrs origCtx.module fnName calls xs →
      CacheGlobalIndicesBackedInInstrs newCtx.module fnName calls (rlRewriteInstructionsBatch plan xs)) ∧
    (∀ op i, i ∈ rlRewriteInstructionsBatch plan xs → HasRuntimeOpInstr op i →
      (∃ j ∈ xs, HasRuntimeOpInstr op j ∧ (rlPlanCallRewrites plan).get? (.runtime op) = none) ∨
      (∃ op0 body, (∃ j ∈ xs, HasRuntimeOpInstr op0 j) ∧
        (rlPlanCallRewrites plan).get? (.runtime op0) = some body ∧
        ∃ k ∈ body, HasRuntimeOpInstr op k)) := by
  have h := rewriteInstructionsBatch_props_of_declarations plan hFnName hFnRes hLoc hLab hMem
    hGlob (fun c sig _ => hDecl c sig) (by
      intro i labs _ hNoRt st fl hCk
      have hSingle : checkInstructions { origCtx with labels := labs } st [i] = .ok fl := by
        rw [checkInstructions_cons, hCk]
        simp [checkInstructions, Bind.bind, Except.bind, pure, Except.pure]
      exact checkInstructions_mono_rt (ctx1 := { origCtx with labels := labs })
        hFnName hFnRes hLoc rfl hMem hGlob hDecl (by
          rintro op sig ⟨j, hj, hJ⟩
          simp only [List.mem_singleton] at hj
          subst j
          exact absurd hJ (hNoRt op)) hSingle)
    xs (by intro c b _ hg; rw [hOnlyRt c] at hg; cases hg)
    hRtPoly hRtKept hNoLabAll hNoCacheAll
  exact ⟨h.1, h.2.1, fun c acc => h.2.2.1 c acc (hOnlyRt c), h.2.2.2⟩

/-- Structured postcondition on the skeleton+probe view after running `applySteps false steps.toList`
inside `applyPersistentPlan`. Discharging this structure yields a fully validated materialized
module directly from `applyPersistentPlan_ok_of_probe_steps`. -/
structure ProbePlanOutcome (steps : Array ResidentLinker.Step)
    (m planned : Fir.Wasm.Module) : Prop where
  probeStepsOk :
    let targets := m.runtimeOperations.map CallTarget.runtime
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := targets.toList.zipIdx.map fun (target, index) =>
        .block (rlRewriteProbeLabel index) [.call target] }
    let skeletons := m.functions.map fun f => { f with body := [] }
    rlApplySteps false steps.toList { m with functions := skeletons.push probe } = .ok planned
  prefixSizeLe : m.functions.size + 1 ≤ planned.functions.size
  skeletonsKept : ∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < planned.functions.size),
    planned.functions[i].name = m.functions[i].name ∧
    planned.functions[i].params = m.functions[i].params ∧
    planned.functions[i].results = m.functions[i].results ∧
    planned.functions[i].locals = m.functions[i].locals ∧
    planned.functions[i].body = []
  probeKept : ∃ (hP : m.functions.size < planned.functions.size),
    planned.functions[m.functions.size].name = rlRewriteProbeName ∧
    planned.functions[m.functions.size].body.length = m.runtimeOperations.size ∧
    ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size)
        (h2 : idx < planned.functions[m.functions.size].body.length),
      ∃ body,
        planned.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        collectLabels body = [] ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount body ∧
        (body = [.call (.runtime m.runtimeOperations[idx])] ∨
          ∀ (fn' : Function) (res : Fir.Wasm.Module),
            (∀ c, c ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList →
              res.checkIndex.callSignature? (.declaration c.name) = some c.signature) →
            (∀ op, (∃ k ∈ body, HasRuntimeOpInstr op k) →
              res.checkIndex.callSignature? (.runtime op) = some op.signature) →
            (planned.memory.isSome = true → res.memory.isSome = true) →
            (∀ (gIdx : Nat) (k : AbiKind), planned.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
            (m.runtimeOperations[idx] = .getTag →
              (validationContext res.checkIndex res fn').localKind? rrInlineGetTagObjectLocal = some .tobject ∧
              (validationContext res.checkIndex res fn').localKind? rrInlineGetTagResultLocal = some .uint64) →
            StackPolymorphicFor (validationContext res.checkIndex res fn')
              m.runtimeOperations[idx].signature body)
  noExtImports : planned.imports.filter (·.operation?.isNone) = #[]
  newFnsNodup : ((planned.functions.extract (m.functions.size + 1) planned.functions.size).map (·.name)).toList.Nodup
  newFnsDisjoint : ∀ nf ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList,
    nf.name ∉ (m.functions.map (·.name)).toList
  newFnsNoCache : ∀ nf ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList,
    NoCacheGlobalAccessInInstrs m.cacheGlobalCount nf.body
  newFnsValid : ∀ (res : Fir.Wasm.Module),
    res.functions.size = m.functions.size + (planned.functions.size - (m.functions.size + 1)) →
    (∀ fn ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList,
      res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
    (∀ fn ∈ m.functions.toList,
      res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
    (∀ op, (∃ nf ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList,
      ∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
      res.checkIndex.callSignature? (.runtime op) = some op.signature) →
    res.memory = planned.memory →
    res.globals = planned.globals →
    res.initializers = planned.initializers →
    res.cacheGlobalKinds = m.cacheGlobalKinds →
    ∀ nf ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList,
      validateFunctionWithIndex res.checkIndex res nf = .ok ()
  allSurvivingRtValid : ∀ op,
    ((∃ nf ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList,
        ∃ i ∈ nf.body, HasRuntimeOpInstr op i) ∨
     (∃ (idx : Nat) (_h1 : idx < m.runtimeOperations.size) (hP : m.functions.size < planned.functions.size)
        (h2 : idx < planned.functions[m.functions.size].body.length) (body : List Instruction),
        planned.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        ∃ k ∈ body, HasRuntimeOpInstr op k)) →
    op.abiWellFormed = true ∧ op.isClosure = false ∧
    (∀ nm, op.closureTarget? = some nm → nm ∈ planned.closureDispatch.toList) ∧
    (∀ d, op.closureDescriptor? = some d → d ∈ planned.closureDescriptors.toList)
  initializersSame : planned.initializers = m.initializers
  closureDispatchSame : planned.closureDispatch = m.closureDispatch
  closureDescriptorsSame : planned.closureDescriptors = m.closureDescriptors
  dataSegmentsSame : planned.dataSegments = m.dataSegments
  globalsExtend : planned.globals.size ≥ m.globals.size ∧
    (∀ i, i < m.globals.size → planned.globals[i]? = m.globals[i]?) ∧
    (∀ g ∈ planned.globals.toList, g.kind.valueType = g.init.valueType)
  memoryOk : (m.memory.isSome = true → planned.memory.isSome = true) ∧
    (planned.memory = none → planned.dataSegments.isEmpty = true) ∧
    (∀ mem, planned.memory = some mem →
      mem.pagesMin.toNat ≤ 65536 ∧
      (∀ pm, mem.pagesMax = some pm → mem.pagesMin.toNat ≤ pm.toNat ∧ pm.toNat ≤ 65536) ∧
      (∀ en, mem.exportName = some en → planned.exports.any (·.toString == en) = false) ∧
      (∀ seg ∈ planned.dataSegments.toList, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536))
  exportsOk : firstDuplicateIndexed? planned.exports = none ∧
    ∀ e ∈ planned.exports.toList,
      e ∈ (m.functions.map (·.name)).toList ∨
      e ∈ ((planned.functions.extract (m.functions.size + 1) planned.functions.size).map (·.name)).toList
  getTagInStepsIfRewritten : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size)
      (hP : m.functions.size < planned.functions.size)
      (h2 : idx < planned.functions[m.functions.size].body.length) body,
      m.runtimeOperations[idx] = .getTag →
      planned.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body →
      body ≠ [.call (.runtime .getTag)] →
      .getTag ∈ steps.toList

theorem match_single_call_eq_beq (b : List Instruction) (t : CallTarget) :
    (match b with | [.call callee] => callee == t | _ => false) = (b == [.call t]) := by
  cases b with
  | nil => rfl
  | cons a bs =>
      cases bs with
      | nil =>
          cases a with
          | call c =>
              change (c == t) = (Instruction.same (.call c) (.call t) && true)
              simp [Instruction.same, Instruction.sameLeaf]
          | _ => rfl
      | cons b' bs' =>
          simp [BEq.beq, List.beq]

theorem hasRuntimeOp_of_rewriteInstructionsBatch_some
    (plan : rlRewritePlan) (op op' : RuntimeOp) (bd : List Instruction) (k : Instruction)
    (hGet : (rlPlanCallRewrites plan).get? (.runtime op) = some bd)
    (hk : k ∈ bd) (hK : HasRuntimeOpInstr op' k)
    (xs : List Instruction) (hUsed : ∃ j ∈ xs, HasRuntimeOpInstr op j) :
    ∃ x ∈ rlRewriteInstructionsBatch plan xs, HasRuntimeOpInstr op' x := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; obtain ⟨j, hj, hJ⟩ := hUsed
      cases xs with
      | nil => cases hj
      | cons a tl =>
          have hSp : rlRewriteInstructionsBatch plan (a :: tl) =
              rlRewriteInstructionBatch plan a ++ rlRewriteInstructionsBatch plan tl := by
            unfold rlRewriteInstructionsBatch; rw [List.flatMap_cons]
          rw [hSp]
          rcases List.mem_cons.mp hj with rfl | hInTl
          · cases j with
            | call t =>
                cases t with
                | declaration _ => simp [HasRuntimeOpInstr] at hJ
                | runtime op1 =>
                    simp only [HasRuntimeOpInstr] at hJ; subst hJ
                    have hR : rlRewriteInstructionBatch plan (.call (.runtime op)) = bd := by
                      unfold rlRewriteInstructionBatch
                      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hGet]; rfl
                    rw [hR]; exact ⟨k, List.mem_append_left _ hk, hK⟩
            | block lbl b =>
                simp only [HasRuntimeOpInstr] at hJ
                obtain ⟨i0, hi0, hI0⟩ := hJ
                obtain ⟨x, hx, hX⟩ := ih (sizeOf b) (by simp +arith) b ⟨i0, hi0, hI0⟩ rfl
                refine ⟨.block lbl (rlRewriteInstructionsBatch plan b), ?_, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩
                unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
            | loop lbl b =>
                simp only [HasRuntimeOpInstr] at hJ
                obtain ⟨i0, hi0, hI0⟩ := hJ
                obtain ⟨x, hx, hX⟩ := ih (sizeOf b) (by simp +arith) b ⟨i0, hi0, hI0⟩ rfl
                refine ⟨.loop lbl (rlRewriteInstructionsBatch plan b), ?_, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩
                unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
            | ifElse t e =>
                simp only [HasRuntimeOpInstr] at hJ
                rcases hJ with ⟨i0, hi0, hI0⟩ | ⟨i0, hi0, hI0⟩
                · obtain ⟨x, hx, hX⟩ := ih (sizeOf t) (by simp +arith) t ⟨i0, hi0, hI0⟩ rfl
                  refine ⟨.ifElse (rlRewriteInstructionsBatch plan t) (rlRewriteInstructionsBatch plan e), ?_,
                    by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨x, hx, hX⟩⟩
                  unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
                · obtain ⟨x, hx, hX⟩ := ih (sizeOf e) (by simp +arith) e ⟨i0, hi0, hI0⟩ rfl
                  refine ⟨.ifElse (rlRewriteInstructionsBatch plan t) (rlRewriteInstructionsBatch plan e), ?_,
                    by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨x, hx, hX⟩⟩
                  unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
            | _ => simp [HasRuntimeOpInstr] at hJ
          · obtain ⟨x, hx, hX⟩ := ih (sizeOf tl) (by simp +arith) tl ⟨j, hInTl, hJ⟩ rfl
            exact ⟨x, List.mem_append_right _ hx, hX⟩

theorem hasRuntimeOp_of_rewriteInstructionsBatch_none
    (plan : rlRewritePlan) (op : RuntimeOp)
    (hNone : (rlPlanCallRewrites plan).get? (.runtime op) = none)
    (xs : List Instruction) (hUsed : ∃ j ∈ xs, HasRuntimeOpInstr op j) :
    ∃ x ∈ rlRewriteInstructionsBatch plan xs, HasRuntimeOpInstr op x := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; obtain ⟨j, hj, hJ⟩ := hUsed
      cases xs with
      | nil => cases hj
      | cons a tl =>
          have hSp : rlRewriteInstructionsBatch plan (a :: tl) =
              rlRewriteInstructionBatch plan a ++ rlRewriteInstructionsBatch plan tl := by
            unfold rlRewriteInstructionsBatch; rw [List.flatMap_cons]
          rw [hSp]
          rcases List.mem_cons.mp hj with rfl | hInTl
          · cases j with
            | call t =>
                cases t with
                | declaration _ => simp [HasRuntimeOpInstr] at hJ
                | runtime op1 =>
                    simp only [HasRuntimeOpInstr] at hJ; subst hJ
                    have hR : rlRewriteInstructionBatch plan (.call (.runtime op)) = [.call (.runtime op)] := by
                      unfold rlRewriteInstructionBatch
                      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hNone]; rfl
                    rw [hR]; exact ⟨.call (.runtime op), List.mem_append_left _ List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
            | block lbl b =>
                simp only [HasRuntimeOpInstr] at hJ
                obtain ⟨i0, hi0, hI0⟩ := hJ
                obtain ⟨x, hx, hX⟩ := ih (sizeOf b) (by simp +arith) b ⟨i0, hi0, hI0⟩ rfl
                refine ⟨.block lbl (rlRewriteInstructionsBatch plan b), ?_, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩
                unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
            | loop lbl b =>
                simp only [HasRuntimeOpInstr] at hJ
                obtain ⟨i0, hi0, hI0⟩ := hJ
                obtain ⟨x, hx, hX⟩ := ih (sizeOf b) (by simp +arith) b ⟨i0, hi0, hI0⟩ rfl
                refine ⟨.loop lbl (rlRewriteInstructionsBatch plan b), ?_, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩
                unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
            | ifElse t e =>
                simp only [HasRuntimeOpInstr] at hJ
                rcases hJ with ⟨i0, hi0, hI0⟩ | ⟨i0, hi0, hI0⟩
                · obtain ⟨x, hx, hX⟩ := ih (sizeOf t) (by simp +arith) t ⟨i0, hi0, hI0⟩ rfl
                  refine ⟨.ifElse (rlRewriteInstructionsBatch plan t) (rlRewriteInstructionsBatch plan e), ?_,
                    by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨x, hx, hX⟩⟩
                  unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
                · obtain ⟨x, hx, hX⟩ := ih (sizeOf e) (by simp +arith) e ⟨i0, hi0, hI0⟩ rfl
                  refine ⟨.ifElse (rlRewriteInstructionsBatch plan t) (rlRewriteInstructionsBatch plan e), ?_,
                    by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨x, hx, hX⟩⟩
                  unfold rlRewriteInstructionBatch; exact List.mem_append_left _ List.mem_cons_self
            | _ => simp [HasRuntimeOpInstr] at hJ
          · obtain ⟨x, hx, hX⟩ := ih (sizeOf tl) (by simp +arith) tl ⟨j, hInTl, hJ⟩ rfl
            exact ⟨x, List.mem_append_right _ hx, hX⟩

/-- Master persistent-planning soundness theorem: given a validated closed module `m`
with `ProbePlanOutcome steps m planned`, `applyPersistentPlan steps m` succeeds and
produces a validated closed module `materialized` preserving `CacheGlobalsBacked`
and all structural invariants. -/
theorem applyPersistentPlan_ok_of_probe_steps
    (steps : Array ResidentLinker.Step) (m planned : Fir.Wasm.Module)
    (hNonEmpty : steps.isEmpty = false)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hCacheBacked : CacheGlobalsBacked m)
    (hNoProbe : m.functions.any (·.name == rlRewriteProbeName) = false)
    (hCountGetTag : steps.toList.count .getTag ≤ 1)
    (hLocalDisjoint : ∀ fn ∈ m.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false))
    (hOut : ProbePlanOutcome steps m planned) :
    ∃ materialized : Fir.Wasm.Module,
      rlApplyPersistentPlan steps m = .ok materialized ∧
      validateModule materialized = .ok () ∧
      CacheGlobalsBacked materialized ∧
      materialized.imports = materialized.runtimeOperations.mapIdx runtimeImport ∧
      materialized.imports.filter (·.operation?.isNone) = #[] ∧
      materialized.functions.size = m.functions.size + (planned.functions.size - (m.functions.size + 1)) ∧
      (∀ (i : Nat) (_h1 : i < m.functions.size) (_h2 : i < materialized.functions.size),
        materialized.functions[i].name = m.functions[i].name ∧
        materialized.functions[i].params = m.functions[i].params ∧
        materialized.functions[i].results = m.functions[i].results ∧
        (materialized.functions[i].locals = m.functions[i].locals ∨
         materialized.functions[i].locals = m.functions[i].locals ++
           #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)])) ∧
      materialized.functions.extract m.functions.size materialized.functions.size =
        planned.functions.extract (m.functions.size + 1) planned.functions.size ∧
      materialized.exports = planned.exports ∧
      materialized.initializers = m.initializers ∧
      materialized.globals = planned.globals ∧
      materialized.memory = planned.memory ∧
      materialized.dataSegments = m.dataSegments ∧
      materialized.closureDispatch = m.closureDispatch ∧
      materialized.closureDescriptors = m.closureDescriptors ∧
      (∀ op ∈ materialized.runtimeOperations.toList,
        (∃ nf ∈ (planned.functions.extract (m.functions.size + 1) planned.functions.size).toList,
          ∃ i ∈ nf.body, HasRuntimeOpInstr op i) ∨
        (∃ (idx : Nat) (_h1 : idx < m.runtimeOperations.size)
            (hP : m.functions.size < planned.functions.size)
            (_h2 : idx < planned.functions[m.functions.size].body.length)
            (body : List Instruction),
            planned.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
            ∃ k ∈ body, HasRuntimeOpInstr op k)) := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hFnNd : (m.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
  -- Show `m.imports = m.runtimeOperations.mapIdx runtimeImport` and `m.imports.filterMap (·.declaration?) = #[]`
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  have hNoExtDecl : m.imports.filterMap (·.declaration?) = #[] := by
    rw [hMImps]; exact runtimeImports_filterMap_decl _
  have ⟨hMIdxRt, hMIdxDecl, hMCall⟩ := checkIndex_eq_of_runtimeImports m hMImps hFnNd
  have hRtNodup : m.runtimeOperations.toList.Nodup := by
    have hK := firstDuplicateIndexed?_none_nodup _ hFacts.importKeysNodup
    rw [hMImps] at hK
    have hEq : ((m.runtimeOperations.mapIdx runtimeImport).map (·.key)) =
        m.runtimeOperations.map ImportKey.runtime := by
      apply Array.ext (by simp); intro i _h1 _h2; simp [runtimeImport]
    rw [hEq, Array.toList_map] at hK
    exact list_nodup_of_map ImportKey.runtime hK
  -- Build exact bindings matching `rlApplyPersistentPlan`
  let targets := m.runtimeOperations.map CallTarget.runtime
  let skeletons := m.functions.map fun f => { f with body := [] }
  let prefixSize := skeletons.size + 1
  obtain ⟨hProbeLt, hProbeNm, hProbeLen, hProbeIdx⟩ := hOut.probeKept
  have hPrefLe : prefixSize ≤ planned.functions.size := by simpa [prefixSize, skeletons] using hOut.prefixSizeLe
  -- Skeleton loop succeeds
  have hSkelLoop : (ForIn.forIn (m := Except Source.CompileError) [:skeletons.size]
      PUnit.unit fun index _ => do
        let before := skeletons[index]!
        let after := planned.functions[index]!
        if (before.name == after.name && before.params == after.params &&
            before.results == after.results && before.locals == after.locals &&
            after.body.isEmpty) = true then
          pure (ForInStep.yield PUnit.unit)
        else throw (Source.CompileError.manifest s!"resident plan {repr steps} changed a function declaration shape")) =
      .ok PUnit.unit := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hGo : ∀ (xs : List Nat), (∀ i ∈ xs, i < skeletons.size) →
        ForIn.forIn (m := Except Source.CompileError) xs PUnit.unit
          (fun index _ => do
            let before := skeletons[index]!
            let after := planned.functions[index]!
            if (before.name == after.name && before.params == after.params &&
                before.results == after.results && before.locals == after.locals &&
                after.body.isEmpty) = true then
              pure (ForInStep.yield PUnit.unit)
            else throw (Source.CompileError.manifest s!"resident plan {repr steps} changed a function declaration shape")) =
          .ok PUnit.unit := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons idx rest ih =>
          intro hIn
          have hS1 : idx < skeletons.size := hIn idx List.mem_cons_self
          have h1 : idx < m.functions.size := by simpa [skeletons] using hS1
          have h2 : idx < planned.functions.size := by omega
          have hSk := hOut.skeletonsKept idx h1 h2
          have hB : skeletons[idx]! = { m.functions[idx] with body := [] } := by
            rw [getElem!_pos skeletons idx hS1]; simp [skeletons]
          have hA : planned.functions[idx]! = planned.functions[idx] := by
            rw [getElem!_pos planned.functions idx h2]
          have hStep : (do
              let before := skeletons[idx]!
              let after := planned.functions[idx]!
              if (before.name == after.name && before.params == after.params &&
                  before.results == after.results && before.locals == after.locals &&
                  after.body.isEmpty) = true then
                pure (ForInStep.yield PUnit.unit)
              else throw (Source.CompileError.manifest s!"resident plan {repr steps} changed a function declaration shape") :
              Except Source.CompileError (ForInStep PUnit)) = .ok (.yield PUnit.unit) := by
            dsimp only
            rw [hB, hA]
            have hArrRefl : ∀ {α : Type} [BEq α] (hP : ∀ x : α, (x == x) = true) (xs : Array α), (xs == xs) = true := by
              intro α _ hP ys
              cases ys with
              | mk l =>
                  change Array.isEqv (Array.mk l) (Array.mk l) (· == ·) = true
                  have go : ∀ (k : Nat) (hk : k ≤ l.length),
                      Array.isEqvAux (Array.mk l) (Array.mk l) rfl (fun a b => a == b) k hk = true := by
                    intro k; induction k with
                    | zero => intro _; rfl
                    | succ k' ihk =>
                        intro hk; unfold Array.isEqvAux
                        have hAt : (Array.mk l)[k'] = l[k'] := rfl
                        simp only [hAt, hP l[k']]
                        exact ihk (by omega)
                  unfold Array.isEqv; simp only [↓reduceDIte]; exact go l.length (Nat.le_refl _)
            have hPairRefl : ∀ xs : Array (FVarId × AbiKind), (xs == xs) = true :=
              hArrRefl fun ⟨a, b⟩ => by change (a == a && b == b) = true; simp
            have hKindRefl : ∀ xs : Array AbiKind, (xs == xs) = true :=
              hArrRefl fun k => beq_self_eq_true k
            have hCond : (m.functions[idx].name == planned.functions[idx].name &&
                m.functions[idx].params == planned.functions[idx].params &&
                m.functions[idx].results == planned.functions[idx].results &&
                m.functions[idx].locals == planned.functions[idx].locals &&
                planned.functions[idx].body.isEmpty) = true := by
              rw [hSk.1, hSk.2.1, hSk.2.2.1, hSk.2.2.2.1, hSk.2.2.2.2]
              simp
            simp only [hCond, ↓reduceIte, pure, Except.pure]
          rw [List.forIn_cons, hStep]
          exact ih (fun y hy => hIn y (List.mem_cons_of_mem _ hy))
    apply hGo
    intro i hi
    simp only [List.mem_range', Std.Legacy.Range.size] at hi
    omega
  -- Probe body extraction loop succeeds and builds `callRewrites`
  let probeFn := planned.functions[m.functions.size]
  let pairs := (targets.zip probeFn.body.toArray).zipIdx
  have hPairsLen : pairs.size = m.runtimeOperations.size := by
    simp [pairs, targets, probeFn, hProbeLen]
  have hProbeLoop : ∃ (callRewrites : Std.HashMap CallTarget (List Instruction)),
      (ForIn.forIn (m := Except Source.CompileError) pairs (∅ : Std.HashMap CallTarget (List Instruction))
        fun ((target, instruction), index) callRewrites => do
          let .block label body := instruction |
            throw (Source.CompileError.manifest s!"resident plan {repr steps} removed a rewrite probe boundary")
          unless label == rlRewriteProbeLabel index do
            throw (Source.CompileError.manifest s!"resident plan {repr steps} changed a rewrite probe label")
          let unchanged := match body with
            | [.call callee] => callee == target
            | _ => false
          let callRewrites := if unchanged then callRewrites else callRewrites.insert target body
          pure (ForInStep.yield callRewrites)) = .ok callRewrites ∧
      (∀ c, callRewrites.get? (.declaration c) = none) ∧
      (∀ op, callRewrites.get? (.runtime op) =
        match m.runtimeOperations.toList.findIdx? (· == op) with
        | none => none
        | some idx =>
            if h1 : idx < m.runtimeOperations.size then
              if h2 : idx < probeFn.body.length then
                match probeFn.body[idx] with
                | .block _ body => if body == [.call (.runtime op)] then none else some body
                | _ => none
              else none
            else none) := by
    -- Compute directly by induction over the list of `(idx, target, instr)` triples
    have hGo : ∀ (xs : List ((CallTarget × Instruction) × Nat))
        (acc : Std.HashMap CallTarget (List Instruction)),
        (∀ p ∈ xs, p.2 < m.runtimeOperations.size ∧
          p.1.1 = .runtime m.runtimeOperations[p.2]! ∧
          ∃ (h2 : p.2 < probeFn.body.length), p.1.2 = probeFn.body[p.2]) →
        (xs.map (·.2)).Nodup →
        (∀ p ∈ xs, acc.get? p.1.1 = none) →
        (∀ c, acc.get? (.declaration c) = none) →
        ∃ res,
          ForIn.forIn (m := Except Source.CompileError) xs acc
            (fun ((target, instruction), index) callRewrites => do
              let .block label body := instruction |
                throw (Source.CompileError.manifest s!"resident plan {repr steps} removed a rewrite probe boundary")
              unless label == rlRewriteProbeLabel index do
                throw (Source.CompileError.manifest s!"resident plan {repr steps} changed a rewrite probe label")
              let unchanged := match body with
                | [.call callee] => callee == target
                | _ => false
              let callRewrites := if unchanged then callRewrites else callRewrites.insert target body
              pure (ForInStep.yield callRewrites)) = .ok res ∧
          (∀ c, res.get? (.declaration c) = none) ∧
          (∀ op, res.get? (.runtime op) =
            match xs.find? (fun p => p.1.1 == .runtime op) with
            | none => acc.get? (.runtime op)
            | some ((_, .block _ body), _) =>
                if body == [.call (.runtime op)] then acc.get? (.runtime op) else some body
            | some _ => acc.get? (.runtime op)) := by
      intro xs
      induction xs with
      | nil =>
          intro acc _ _ _ hD
          exact ⟨acc, rfl, hD, fun op => rfl⟩
      | cons hd tl ih =>
          intro acc hAll hIdxNd hFresh hD
          rcases hd with ⟨⟨target, instr⟩, idx⟩
          obtain ⟨hIdxLt, hTargEq, h2, hInstrEq⟩ := hAll ((target, instr), idx) List.mem_cons_self
          have hAllTl : ∀ p ∈ tl, p.2 < m.runtimeOperations.size ∧
              p.1.1 = .runtime m.runtimeOperations[p.2]! ∧
              ∃ (h2 : p.2 < probeFn.body.length), p.1.2 = probeFn.body[p.2] :=
            fun p hp => hAll p (List.mem_cons_of_mem _ hp)
          have hFreshTl : ∀ p ∈ tl, acc.get? p.1.1 = none :=
            fun p hp => hFresh p (List.mem_cons_of_mem _ hp)
          have hTarg : target = .runtime m.runtimeOperations[idx] := by
            rw [getElem!_pos m.runtimeOperations idx hIdxLt] at hTargEq; exact hTargEq
          obtain ⟨body, hBlk, _, _, _⟩ := hProbeIdx idx hIdxLt h2
          have hInstrBlk : instr = .block (rlRewriteProbeLabel idx) body := hInstrEq.trans hBlk
          rw [hTarg, hInstrBlk]
          simp only [List.map_cons, List.nodup_cons] at hIdxNd
          let acc' := if (body == [.call (.runtime m.runtimeOperations[idx])]) then acc
            else acc.insert (.runtime m.runtimeOperations[idx]) body
          have hTlDisj : ∀ p ∈ tl, p.1.1 ≠ .runtime m.runtimeOperations[idx] := by
            intro p hp hEqP
            obtain ⟨hPLt, hPTarg, _, _⟩ := hAllTl p hp
            have hPT : p.1.1 = .runtime m.runtimeOperations[p.2] := by
              rw [getElem!_pos m.runtimeOperations p.2 hPLt] at hPTarg; exact hPTarg
            rw [hPT] at hEqP
            injection hEqP with hOpEq
            have hIdxEq : p.2 = idx := by
              have hInj := (list_nodup_iff_getElem_inj _).mp hRtNodup
              exact hInj p.2 idx (by simpa using hPLt) (by simpa using hIdxLt) (by simpa using hOpEq)
            exact hIdxNd.1 (List.mem_map.mpr ⟨p, hp, hIdxEq⟩)
          have hFresh' : ∀ p ∈ tl, acc'.get? p.1.1 = none := by
            intro p hp
            dsimp only [acc']
            split
            · exact hFreshTl p hp
            · rw [Std.HashMap.get?_insert]
              have hNe : ((.runtime m.runtimeOperations[idx] : CallTarget) == p.1.1) = false := by
                cases hb : ((.runtime m.runtimeOperations[idx] : CallTarget) == p.1.1)
                · rfl
                · exact absurd (beq_iff_eq.mp hb).symm (hTlDisj p hp)
              simp only [hNe, Bool.false_eq_true, ↓reduceIte]
              exact hFreshTl p hp
          have hD' : ∀ c, acc'.get? (.declaration c) = none := by
            intro c; dsimp only [acc']; split
            · exact hD c
            · rw [Std.HashMap.get?_insert]
              have hNeC : ((.runtime m.runtimeOperations[idx] : CallTarget) == .declaration c) = false := rfl
              simp only [hNeC, Bool.false_eq_true, ↓reduceIte]
              exact hD c
          obtain ⟨res, hResLoop, hResD, hResGet⟩ := ih acc' hAllTl hIdxNd.2 hFresh' hD'
          refine ⟨res, ?_, hResD, ?_⟩
          · rw [List.forIn_cons]
            have hLblRefl : (rlRewriteProbeLabel idx == rlRewriteProbeLabel idx) = true := beq_self_eq_true _
            conv => lhs; arg 1; simp only [hLblRefl, ↓reduceIte, match_single_call_eq_beq, Bind.bind, Except.bind, pure, Except.pure]
            exact hResLoop
          · intro op
            rw [hResGet op, List.find?_cons]
            by_cases hEqOp : (CallTarget.runtime m.runtimeOperations[idx] == CallTarget.runtime op) = true
            · have hOpEq : m.runtimeOperations[idx] = op := by
                have := beq_iff_eq.mp hEqOp; injection this
              subst hOpEq
              have hTlNone : tl.find? (fun p => p.1.1 == CallTarget.runtime m.runtimeOperations[idx]) = none := by
                rw [List.find?_eq_none]
                intro p hp
                cases hb : (p.1.1 == CallTarget.runtime m.runtimeOperations[idx])
                · simp
                · exact absurd (beq_iff_eq.mp hb) (hTlDisj p hp)
              rw [hTlNone, hEqOp]
              dsimp only [acc']
              split
              · rfl
              · rw [Std.HashMap.get?_insert]; simp
            · have hEqOpF : (CallTarget.runtime m.runtimeOperations[idx] == CallTarget.runtime op) = false := by
                cases hb : (CallTarget.runtime m.runtimeOperations[idx] == CallTarget.runtime op)
                · rfl
                · exact absurd hb hEqOp
              have hAcc'Op : acc'.get? (.runtime op) = acc.get? (.runtime op) := by
                dsimp only [acc']
                split
                · rfl
                · rw [Std.HashMap.get?_insert]
                  simp only [hEqOpF, Bool.false_eq_true, ↓reduceIte]
              simp only [hEqOpF]
              cases hF : tl.find? (fun p => p.1.1 == CallTarget.runtime op) with
              | some p =>
                  rcases p with ⟨⟨p1, p2⟩, p3⟩
                  cases p2 with
                  | block _ _ => simp only [hAcc'Op]
                  | _ => exact hAcc'Op
              | none => exact hAcc'Op
    have hProbeLen' : probeFn.body.length = m.runtimeOperations.size := hProbeLen
    have hAllPairs : ∀ p ∈ pairs.toList, p.2 < m.runtimeOperations.size ∧
        p.1.1 = .runtime m.runtimeOperations[p.2]! ∧
        ∃ (h2 : p.2 < probeFn.body.length), p.1.2 = probeFn.body[p.2] := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi' : i < m.runtimeOperations.size := by simpa [hPairsLen] using hi
      have h2 : i < probeFn.body.length := by omega
      have hGet : pairs.toList[i] = ((.runtime m.runtimeOperations[i], probeFn.body[i]), i) := by
        simp [pairs, targets]
      rw [hGet]
      exact ⟨hi', by rw [getElem!_pos m.runtimeOperations i hi'], h2, rfl⟩
    have hPairsIdxNd : (pairs.toList.map (·.2)).Nodup := by
      rw [list_nodup_iff_getElem_inj]
      intro i j hi hj hEq
      have hi' : i < pairs.size := by simpa using hi
      have hj' : j < pairs.size := by simpa using hj
      have h1 : pairs[i].2 = i := by simp [pairs, Array.getElem_zipIdx]
      have h2 : pairs[j].2 = j := by simp [pairs, Array.getElem_zipIdx]
      simpa [h1, h2] using hEq
    obtain ⟨res, hResLoop, hResD, hResGet⟩ := hGo pairs.toList ∅ hAllPairs hPairsIdxNd
      (fun _ _ => by simp) (fun _ => by simp)
    refine ⟨res, ?_, hResD, ?_⟩
    · rw [← Array.forIn_toList]; exact hResLoop
    · intro op
      rw [hResGet op]
      cases hFind : m.runtimeOperations.toList.findIdx? (· == op) with
      | none =>
          have hNone : pairs.toList.find? (fun p => p.1.1 == CallTarget.runtime op) = none := by
            rw [List.find?_eq_none]
            intro p hp
            obtain ⟨hPLt, hPT, _, _⟩ := hAllPairs p hp
            have hNe : (m.runtimeOperations[p.2] == op) = false := by
              have hNotMem : ∀ x ∈ m.runtimeOperations.toList, (x == op) = false := by
                intro x hx
                cases hb : (x == op)
                · rfl
                · have hSome : (m.runtimeOperations.toList.findIdx? (· == op)).isSome = true := by
                    rw [List.findIdx?_isSome, List.any_eq_true]
                    exact ⟨x, hx, hb⟩
                  rw [hFind] at hSome; cases hSome
              exact hNotMem _ (Array.getElem_mem_toList hPLt)
            have hT : p.1.1 = .runtime m.runtimeOperations[p.2] := by
              rw [getElem!_pos m.runtimeOperations p.2 hPLt] at hPT; exact hPT
            rw [hT]
            change (CallTarget.runtime m.runtimeOperations[p.2] == CallTarget.runtime op) ≠ true
            have hEqF : (CallTarget.runtime m.runtimeOperations[p.2] == CallTarget.runtime op) = false := by
              change (m.runtimeOperations[p.2] == op) = false; exact hNe
            rw [hEqF]; decide
          rw [hNone]; simp
      | some idx =>
          have hIdxLt : idx < m.runtimeOperations.size := by
            have := List.findIdx?_eq_some_iff_getElem.mp hFind
            simpa using this.1
          have hOpEq : m.runtimeOperations[idx] = op := by
            have := List.findIdx?_eq_some_iff_getElem.mp hFind
            exact beq_iff_eq.mp (by simpa using this.2.1)
          have h2 : idx < probeFn.body.length := by omega
          obtain ⟨body, hBlk, _, _, _⟩ := hProbeIdx idx hIdxLt h2
          have hBlk' : probeFn.body[idx] = .block (rlRewriteProbeLabel idx) body := hBlk
          have hSome : pairs.toList.find? (fun p => p.1.1 == CallTarget.runtime op) =
              some ((.runtime op, .block (rlRewriteProbeLabel idx) body), idx) := by
            rw [List.find?_eq_some_iff_getElem]
            refine ⟨by simp, idx, by simpa [hPairsLen] using hIdxLt, ?_, ?_⟩
            · simp [pairs, targets, hOpEq, hBlk']
            · intro j hj
              have hj' : j < m.runtimeOperations.size := by omega
              have hNe : (m.runtimeOperations[j] == op) = false := by
                have := List.findIdx?_eq_some_iff_getElem.mp hFind
                have hF := this.2.2 j hj
                simpa using hF
              have hjP : j < pairs.toList.length := by simpa [hPairsLen] using hj'
              have hJ : (pairs.toList[j]'hjP).1.1 = .runtime m.runtimeOperations[j] := by
                simp [pairs, targets]
              rw [hJ]
              have hEqF : (CallTarget.runtime m.runtimeOperations[j] == CallTarget.runtime op) = false := by
                change (m.runtimeOperations[j] == op) = false; exact hNe
              simp [hEqF]
          rw [hSome]
          simp only [hIdxLt, h2, ↓reduceDIte]
          rw [hBlk']
          dsimp only
          split
          · simp
          · rfl
  obtain ⟨callRewrites, hProbeLoopEq, hCRDecl, hCRRt⟩ := hProbeLoop
  -- Build `plan`, validate `callSiteRewrites`, and rewrite every source function
  let callSiteRewrites := rlAvailableCallSiteRewrites steps m
  have hCSVal : ResidentCallSite.validateRewrites callSiteRewrites m = .ok () :=
    validateRewrites_closed_ok steps m hMImps hCountGetTag
  have hCSNoRef : ∀ rw ∈ callSiteRewrites, rw.conditionalResultRefinement? = none := by
    intro rw hrw
    dsimp only [callSiteRewrites] at hrw
    rw [availableCallSiteRewrites_of_no_externals steps m hNoExtDecl hCountGetTag] at hrw
    split at hrw
    · have hMemL : rw ∈ [rrGetTagCallSiteRewrite] := Array.mem_toList_iff.mpr hrw
      simp only [List.mem_singleton] at hMemL
      subst hMemL; rfl
    · simp at hrw
  let plan : rlRewritePlan := rlRewritePlanMk callRewrites callSiteRewrites
  have hRewriteEach : ∀ fn ∈ m.functions.toList, ∃ fn',
      rlRewriteFunctionBatch plan fn = .ok fn' ∧
      fn'.name = fn.name ∧ fn'.params = fn.params ∧ fn'.results = fn.results ∧
      (fn'.locals = fn.locals ∨
        (fn.body.any (rcsInstructionCalls (.runtime .getTag)) = true ∧
         fn'.locals = fn.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)])) ∧
      ((.getTag ∈ steps.toList ∧ .getTag ∈ m.runtimeOperations.toList ∧
        fn.body.any (rcsInstructionCalls (.runtime .getTag)) = true) →
        fn'.locals = fn.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)]) ∧
      fn'.body = rlRewriteInstructionsBatch plan fn.body := by
    intro fn hFn
    obtain ⟨fn1, hRes, hNm, hP, hR, hB, hLocs, hLocsGt⟩ :=
      reserveLocals_closed_ok steps m fn hNoExtDecl hCountGetTag (hLocalDisjoint fn hFn)
    refine ⟨{ fn1 with body := rlRewriteInstructionsBatch plan fn.body }, ?_, hNm, hP, hR, hLocs, hLocsGt, rfl⟩
    unfold rlRewriteFunctionBatch
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [refineFunctionLocals_eq_self_of_no_refinement callSiteRewrites fn hCSNoRef, hRes]
    dsimp only
    by_cases hEmp : (rlPlanCallRewrites plan).isEmpty = true
    · simp only [hEmp, ↓reduceIte]
      have hNoBody : ∀ (l : List Instruction), rlRewriteInstructionsBatch plan l = l := by
        have hNone : ∀ t, (rlPlanCallRewrites plan).get? t = none := by
          intro t
          cases hG : (rlPlanCallRewrites plan).get? t with
          | none => rfl
          | some v =>
              have hMem : t ∈ (rlPlanCallRewrites plan) :=
                Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.HashMap.get?_eq_getElem?, hG]; rfl)
              have hC : (rlPlanCallRewrites plan).contains t = true :=
                Std.HashMap.contains_iff_mem.mpr hMem
              have hEmpty := Std.HashMap.isEmpty_iff_forall_contains.mp hEmp t
              rw [hC] at hEmpty; cases hEmpty
        intro l
        induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
        | _ sz ih =>
            subst hSz; cases l with
            | nil => unfold rlRewriteInstructionsBatch; rfl
            | cons i rest =>
                have hSplit : rlRewriteInstructionsBatch plan (i :: rest) =
                    rlRewriteInstructionBatch plan i ++ rlRewriteInstructionsBatch plan rest := by
                  conv => lhs; unfold rlRewriteInstructionsBatch
                  rw [List.flatMap_cons]
                  conv => rhs; arg 2; unfold rlRewriteInstructionsBatch
                rw [hSplit, ih (sizeOf rest) (by simp +arith) rest rfl]
                cases i with
                | call t =>
                    unfold rlRewriteInstructionBatch
                    rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hNone t]
                    rfl
                | block lbl b =>
                    unfold rlRewriteInstructionBatch
                    rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
                | loop lbl b =>
                    unfold rlRewriteInstructionBatch
                    rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
                | ifElse t e =>
                    unfold rlRewriteInstructionBatch
                    rw [ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]; rfl
                | _ => unfold rlRewriteInstructionBatch; rfl
      rw [hNoBody]
      cases fn1; dsimp only at hB; subst hB; rfl
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, hB]
  -- Map across `m.functions`
  have hMapFns : ∃ rewrittenFunctions : Array Function,
      m.functions.mapM (rlRewriteFunctionBatch plan) = .ok rewrittenFunctions ∧
      rewrittenFunctions.size = m.functions.size ∧
      ∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < rewrittenFunctions.size),
        let orig := m.functions[i]
        let rwFn := rewrittenFunctions[i]
        rwFn.name = orig.name ∧ rwFn.params = orig.params ∧ rwFn.results = orig.results ∧
        (rwFn.locals = orig.locals ∨
          (orig.body.any (rcsInstructionCalls (.runtime .getTag)) = true ∧
           rwFn.locals = orig.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)])) ∧
        ((.getTag ∈ steps.toList ∧ .getTag ∈ m.runtimeOperations.toList ∧
          orig.body.any (rcsInstructionCalls (.runtime .getTag)) = true) →
          rwFn.locals = orig.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)]) ∧
        rwFn.body = rlRewriteInstructionsBatch plan orig.body := by
    have go : ∀ (ls : List Function), (∀ fn ∈ ls, fn ∈ m.functions.toList) →
        ∃ ys, ls.mapM (rlRewriteFunctionBatch plan) = .ok ys ∧ ys.length = ls.length ∧
          ∀ (i : Nat) (h1 : i < ls.length) (h2 : i < ys.length),
            let orig := ls[i]; let rwFn := ys[i]
            rwFn.name = orig.name ∧ rwFn.params = orig.params ∧ rwFn.results = orig.results ∧
            (rwFn.locals = orig.locals ∨
              (orig.body.any (rcsInstructionCalls (.runtime .getTag)) = true ∧
               rwFn.locals = orig.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)])) ∧
            ((.getTag ∈ steps.toList ∧ .getTag ∈ m.runtimeOperations.toList ∧
              orig.body.any (rcsInstructionCalls (.runtime .getTag)) = true) →
              rwFn.locals = orig.locals ++ #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)]) ∧
            rwFn.body = rlRewriteInstructionsBatch plan orig.body := by
      intro ls
      induction ls with
      | nil => intro _; exact ⟨[], rfl, rfl, fun i h1 _ => by simp at h1⟩
      | cons fn rest ih =>
          intro hSub
          obtain ⟨fn', hOk', hProps⟩ := hRewriteEach fn (hSub fn List.mem_cons_self)
          obtain ⟨ys, hYs, hLen, hIdx⟩ := ih (fun g hg => hSub g (List.mem_cons_of_mem _ hg))
          refine ⟨fn' :: ys, ?_, by simp [hLen], ?_⟩
          · simp [List.mapM_cons, hOk', hYs, Bind.bind, Except.bind, pure, Except.pure]
          · intro i h1 h2
            cases i with
            | zero => exact hProps
            | succ k => exact hIdx k (by simpa using h1) (by simpa using h2)
    obtain ⟨ys, hYs, hLen, hIdx⟩ := go m.functions.toList (fun _ h => h)
    refine ⟨ys.toArray, ?_, by simp [hLen], hIdx⟩
    rw [Array.mapM_eq_mapM_toList, hYs]; rfl
  obtain ⟨rewrittenFunctions, hMapFnsOk, hRwSz, hRwIdx⟩ := hMapFns
  let newFunctions := planned.functions.extract prefixSize planned.functions.size
  let functions := rewrittenFunctions ++ newFunctions
  let runtimeOperations := collectRuntimeOps functions
  let materialized : Fir.Wasm.Module := {
    planned with
    functions
    imports := runtimeOperations.mapIdx runtimeImport ++ planned.imports.filter (·.operation?.isNone)
    runtimeOperations }
  -- Prove `rlApplyPersistentPlan steps m = .ok materialized`
  have hPlanEq : rlApplyPersistentPlan steps m = .ok materialized := by
    unfold rlApplyPersistentPlan
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hNoProbe, hNoExtDecl,
      Array.filter_empty, Array.map_empty, Array.append_empty, Bind.bind, Except.bind,
      pure, Except.pure]
    rw [hOut.probeStepsOk]
    dsimp only
    have hPrefLe' : (m.functions.map fun f => { f with body := [] }).size + 1 ≤ planned.functions.size :=
      hPrefLe
    simp only [hPrefLe', ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
    have hSkelLoop' : (ForIn.forIn (m := Except Source.CompileError)
        [:(m.functions.map fun (function : Function) => { function with body := [] }).size]
        PUnit.unit fun index _ =>
          if (((m.functions.map fun (function : Function) => { function with body := [] })[index]!.name ==
                planned.functions[index]!.name &&
              (m.functions.map fun (function : Function) => { function with body := [] })[index]!.params ==
                planned.functions[index]!.params &&
              (m.functions.map fun (function : Function) => { function with body := [] })[index]!.results ==
                planned.functions[index]!.results &&
              (m.functions.map fun (function : Function) => { function with body := [] })[index]!.locals ==
                planned.functions[index]!.locals &&
              planned.functions[index]!.body.isEmpty) = true) then
            Except.ok (ForInStep.yield PUnit.unit)
          else Except.error (Source.CompileError.manifest s!"resident plan {repr steps} changed a function declaration shape")) =
        Except.ok PUnit.unit := by
      simpa [skeletons, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hSkelLoop
    rw [hSkelLoop']; dsimp only
    have hProbeBang : planned.functions[(m.functions.map fun (function : Function) => { function with body := [] }).size]! = probeFn := by
      have hSz : (m.functions.map fun (function : Function) => { function with body := [] }).size = m.functions.size := by simp
      rw [hSz, getElem!_pos planned.functions m.functions.size hProbeLt]
    rw [hProbeBang]
    have hProbeCond : (probeFn.name == rlRewriteProbeName && probeFn.body.length == (m.runtimeOperations.map CallTarget.runtime).size) = true := by
      simp [probeFn, hProbeNm, hProbeLen]
    simp only [hProbeCond, ↓reduceIte]
    have hTrans : ∀ {α : Type} (x : Except Source.CompileError α) (y : α)
        (k : α → Except Source.CompileError Fir.Wasm.Module) (z : Fir.Wasm.Module),
        x = Except.ok y → k y = Except.ok z →
        Except.bind x k = Except.ok z := by
      intro _ x y k z hx hk; rw [hx]; exact hk
    refine hTrans _ callRewrites _ materialized ?_ ?_
    · rw [← hProbeLoopEq]
      congr 1; funext x callRewrites
      rcases x with ⟨⟨target, instruction⟩, index⟩
      cases instruction with
      | block label body =>
          dsimp only
          cases (label == rlRewriteProbeLabel index) with
          | false => rfl
          | true =>
              cases body with
              | nil => rfl
              | cons a bs =>
                  cases bs with
                  | nil =>
                      cases a with
                      | call c => by_cases hEq : (c == target) = true <;> simp [hEq, pure, Except.pure]
                      | _ => rfl
                  | cons _ _ => simp [pure, Except.pure]
      | _ => rfl
    · have hCSVal' : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites steps m) m = .ok () := hCSVal
      have hMapFnsOk' : m.functions.mapM (rlRewriteFunctionBatch
          (rlRewritePlanMk callRewrites (rlAvailableCallSiteRewrites steps m))) = .ok rewrittenFunctions := hMapFnsOk
      simp only [hCSVal', Except.mapError, hMapFnsOk']
      rfl
  -- Now prove `validateModule materialized = .ok ()` and all structural postconditions!
  have hMatImps : materialized.imports = materialized.runtimeOperations.mapIdx runtimeImport := by
    simp [materialized, hOut.noExtImports]
  have hMatNoExt : materialized.imports.filter (·.operation?.isNone) = #[] := by
    rw [hMatImps]; exact runtimeImports_filter_none _
  have hRwNames : rewrittenFunctions.map (·.name) = m.functions.map (·.name) := by
    apply Array.ext (by simp [hRwSz])
    intro i h1 h2
    simp only [Array.getElem_map]
    exact (hRwIdx i (by simpa using h2) (by simpa using h1)).1
  have hMatFnNames : materialized.functions.map (·.name) =
      m.functions.map (·.name) ++ newFunctions.map (·.name) := by
    simp [materialized, functions, Array.map_append, hRwNames]
  have hNewFnsEq : newFunctions = planned.functions.extract (m.functions.size + 1) planned.functions.size := by
    simp [newFunctions, prefixSize, skeletons]
  have hMatFnNd : (materialized.functions.map (·.name)).toList.Nodup := by
    rw [hMatFnNames, Array.toList_append, List.nodup_append]
    refine ⟨hFnNd, by rw [hNewFnsEq]; exact hOut.newFnsNodup, fun a ha b hb hEq => ?_⟩
    subst hEq
    rw [hNewFnsEq, Array.toList_map, List.mem_map] at hb
    obtain ⟨nf, hNf, hNm⟩ := hb
    rw [← hNm] at ha
    exact hOut.newFnsDisjoint nf hNf ha
  have ⟨hMatIdxRt, hMatIdxDecl, hMatCall⟩ := checkIndex_eq_of_runtimeImports materialized hMatImps hMatFnNd
  have hMatRtNdMem := collectRuntimeOps_nodup_and_mem materialized.functions
  have hMatFnSigOrig : ∀ fn ∈ m.functions.toList,
      materialized.checkIndex.callSignature? (.declaration fn.name) = some fn.signature := by
    intro fn hFn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hFn
    have hi' : i < m.functions.size := hi
    have hiRw : i < rewrittenFunctions.size := by omega
    have hiMat : i < materialized.functions.size := by simp [materialized, functions]; omega
    have hElem : materialized.functions[i] = rewrittenFunctions[i] := by
      simp [materialized, functions, Array.getElem_append_left hiRw]
    have hSigEq : rewrittenFunctions[i].signature = m.functions[i].signature := by
      have hI := hRwIdx i hi' hiRw
      simp [Function.signature, hI.2.1, hI.2.2.1]
    have hNmEq : rewrittenFunctions[i].name = m.functions[i].name := (hRwIdx i hi' hiRw).1
    rw [hMatIdxDecl, ← Array.find?_toList]
    simp only [Array.getElem_toList]
    cases hF : materialized.functions.toList.find? (·.name == m.functions[i].name) with
    | none =>
        have hFalse := List.find?_eq_none.mp hF materialized.functions[i] (Array.getElem_mem_toList hiMat)
        simp [hElem, hNmEq] at hFalse
    | some g =>
        have hGMem := List.mem_of_find?_eq_some hF
        have hGNm : g.name = m.functions[i].name :=
          beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == m.functions[i].name) hF)
        have hGEq := fn_eq_of_name_eq_of_nodup hMatFnNd
          (Array.mem_toList_iff.mp hGMem) (Array.getElem_mem hiMat) (hGNm.trans (by rw [hElem, hNmEq]))
        rw [Option.map_some, hGEq, hElem, hSigEq]
  have hMatFnSigNew : ∀ nf ∈ newFunctions.toList,
      materialized.checkIndex.callSignature? (.declaration nf.name) = some nf.signature := by
    intro nf hNf
    have hNfMat : nf ∈ materialized.functions.toList := by
      simp [materialized, functions]; exact Or.inr (Array.mem_toList_iff.mp hNf)
    rw [hMatIdxDecl, ← Array.find?_toList]
    cases hF : materialized.functions.toList.find? (·.name == nf.name) with
    | none =>
        have hFalse := List.find?_eq_none.mp hF nf hNfMat
        simp at hFalse
    | some g =>
        have hGMem := List.mem_of_find?_eq_some hF
        have hGNm : g.name = nf.name :=
          beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == nf.name) hF)
        have hGEq := fn_eq_of_name_eq_of_nodup hMatFnNd
          (Array.mem_toList_iff.mp hGMem) (Array.mem_toList_iff.mp hNfMat) hGNm
        rw [hGEq]; rfl
  have hMatDeclSameAsM : ∀ c s, m.checkIndex.callSignature? (.declaration c) = some s →
      materialized.checkIndex.callSignature? (.declaration c) = some s := by
    intro c s hS
    rw [hMIdxDecl] at hS
    rw [← Array.find?_toList] at hS
    cases hF : m.functions.toList.find? (·.name == c) with
    | none => simp [hF] at hS
    | some g =>
        simp only [hF, Option.map_some, Option.some.injEq] at hS
        have hGNm : g.name = c := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == c) hF)
        subst hGNm; rw [← hS]
        exact hMatFnSigOrig g (List.mem_of_find?_eq_some hF)
  -- Cache global kinds preserved (since `initializers` and all original function signatures are preserved)
  have hMatInitValid : materialized.lazyCacheInitializersValid = true := by
    have hV := lazyCacheInitializersValid_of_validateModule hVal
    unfold Module.lazyCacheInitializersValid at hV ⊢
    rw [hOut.initializersSame]
    simp only [Bool.and_eq_true] at hV ⊢
    refine ⟨hV.1, ?_⟩
    rw [Array.all_eq_true']
    intro initNm hIn
    have hA := (Array.all_eq_true'.mp hV.2) initNm hIn
    cases hS : m.callSignature? (.declaration initNm) with
    | none => simp [hS] at hA
    | some sig =>
        have hS0 := hS
        rw [hMCall] at hS
        have hS2 := hMatDeclSameAsM initNm sig hS
        rw [hMatCall, hS2]
        simpa [hS0] using hA
  have hMatCacheKinds : materialized.cacheGlobalKinds = m.cacheGlobalKinds := by
    rw [cacheGlobalKinds_eq_foldl materialized, cacheGlobalKinds_eq_foldl m]
    have hInitEq : materialized.initializers = m.initializers := hOut.initializersSame
    rw [hInitEq]
    have hStep : ∀ (ls : List Name) (acc : Array AbiKind),
        (∀ nm ∈ ls, ∃ sig, m.callSignature? (.declaration nm) = some sig ∧
          materialized.callSignature? (.declaration nm) = some sig) →
        ls.foldl (fun kinds name =>
          match materialized.callSignature? (.declaration name) with
          | some signature => match signature.results[0]? with
            | some result => (kinds.push .uint32).push result
            | none => kinds
          | none => kinds) acc =
        ls.foldl (fun kinds name =>
          match m.callSignature? (.declaration name) with
          | some signature => match signature.results[0]? with
            | some result => (kinds.push .uint32).push result
            | none => kinds
          | none => kinds) acc := by
      intro ls
      induction ls with
      | nil => intro acc _; rfl
      | cons hd tl ih =>
          intro acc hAll
          obtain ⟨sig, h1, h2⟩ := hAll hd List.mem_cons_self
          rw [List.foldl_cons, List.foldl_cons, h1, h2]
          exact ih _ (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
    apply hStep
    intro nm hNm
    have hV := lazyCacheInitializersValid_of_validateModule hVal
    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hV
    have hA := (Array.all_eq_true'.mp hV.2) nm (Array.mem_toList_iff.mp hNm)
    cases hS : m.callSignature? (.declaration nm) with
    | none => simp [hS] at hA
    | some sig =>
        have hS' := hMatDeclSameAsM nm sig (by rw [← hMCall]; exact hS)
        exact ⟨sig, rfl, by rw [hMatCall]; exact hS'⟩
  have hMatGlobKinds : ∀ (gIdx : Nat) (k : AbiKind), planned.globalKinds[gIdx]? = some k →
      materialized.globalKinds[gIdx]? = some k := by
    -- Wait: `planned.cacheGlobalKinds` also equals `m.cacheGlobalKinds`? Let's compare via `m.globalKinds`!
    -- Actually `materialized.globalKinds = m.cacheGlobalKinds ++ planned.globals.map (·.kind)`,
    -- and what is `planned.cacheGlobalKinds`? `planned.functions` starts with `skeletons` (same names/sigs!),
    -- so `planned.callSignature? (.declaration init) = m.callSignature? (.declaration init)`!
    have hPlCacheKinds : planned.cacheGlobalKinds = m.cacheGlobalKinds := by
      rw [cacheGlobalKinds_eq_foldl planned, cacheGlobalKinds_eq_foldl m, hOut.initializersSame]
      have hStep : ∀ (ls : List Name) (acc : Array AbiKind),
          (∀ nm ∈ ls, ∃ sig, m.callSignature? (.declaration nm) = some sig ∧
            planned.callSignature? (.declaration nm) = some sig) →
          ls.foldl (fun kinds name =>
            match planned.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with
              | some result => (kinds.push .uint32).push result
              | none => kinds
            | none => kinds) acc =
          ls.foldl (fun kinds name =>
            match m.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with
              | some result => (kinds.push .uint32).push result
              | none => kinds
            | none => kinds) acc := by
        intro ls
        induction ls with
        | nil => intro acc _; rfl
        | cons hd tl ih =>
            intro acc hAll
            obtain ⟨sig, h1, h2⟩ := hAll hd List.mem_cons_self
            rw [List.foldl_cons, List.foldl_cons, h1, h2]
            exact ih _ (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
      apply hStep
      intro nm hNm
      have hV := lazyCacheInitializersValid_of_validateModule hVal
      simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hV
      have hA := (Array.all_eq_true'.mp hV.2) nm (Array.mem_toList_iff.mp hNm)
      cases hS : m.callSignature? (.declaration nm) with
      | none => simp [hS] at hA
      | some sig =>
          rw [hMCall, hMIdxDecl, ← Array.find?_toList] at hS
          cases hF : m.functions.toList.find? (·.name == nm) with
          | none => simp [hF] at hS
          | some g =>
              simp only [hF, Option.map_some, Option.some.injEq] at hS
              have hGNm : g.name = nm := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == nm) hF)
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hF)
              have hGNm' : m.functions[i].name = nm := by simpa [Array.getElem_toList] using hGNm
              have hi' : i < m.functions.size := hi
              have hiPl : i < planned.functions.size := by omega
              have hSk := hOut.skeletonsKept i hi' hiPl
              have hPlImpNone : planned.imports.find? (·.declaration? == some nm) = none := by
                rw [← Array.find?_toList, List.find?_eq_none]
                intro imp himp
                have hEmp : planned.imports.toList.filter (·.operation?.isNone) = [] := by
                  rw [← Array.toList_filter, hOut.noExtImports]
                have hNe := List.filter_eq_nil_iff.mp hEmp imp himp
                cases hk : imp.key with
                | runtime _ => simp [Import.declaration?, hk]
                | external _ => simp [Import.operation?, hk] at hNe
              have hPlFind : planned.functions.toList.find? (·.name == nm) = some planned.functions[i] := by
                rw [List.find?_eq_some_iff_getElem]
                refine ⟨by simp [hSk.1, hGNm'], i, hiPl, rfl, ?_⟩
                intro j hj
                have hj' : j < m.functions.size := by omega
                have hSkJ := hOut.skeletonsKept j hj' (by omega)
                rw [Array.getElem_toList, hSkJ.1]
                have hNe : m.functions[j].name ≠ nm := by
                  intro hEq
                  have hInj := (list_nodup_iff_getElem_inj _).mp hFnNd
                  have := hInj j i (by simpa using hj') (by simpa using hi') (by simpa [hGNm'] using hEq)
                  omega
                simp [hNe]
              refine ⟨sig, rfl, ?_⟩
              · simp only [Module.callSignature?, hPlImpNone, ← Array.find?_toList, hPlFind, Option.map_some]
                congr 1
                rw [← hS]; simp [Function.signature, hSk.2.1, hSk.2.2.1]
    intro gIdx k hG
    simpa [Module.globalKinds, hMatCacheKinds, hPlCacheKinds, materialized] using hG
  have hMatGlobFromM : ∀ (gIdx : Nat) (k : AbiKind), m.globalKinds[gIdx]? = some k →
      materialized.globalKinds[gIdx]? = some k := by
    intro gIdx k hG
    simp only [Module.globalKinds, hMatCacheKinds, materialized] at hG ⊢
    by_cases hLt : gIdx < m.cacheGlobalKinds.size
    · rw [Array.getElem?_append_left hLt] at hG ⊢; exact hG
    · have hGe : m.cacheGlobalKinds.size ≤ gIdx := Nat.le_of_not_lt hLt
      rw [Array.getElem?_append_right hGe] at hG ⊢
      have hSubLt : gIdx - m.cacheGlobalKinds.size < m.globals.size := by
        cases h0 : (m.globals.map (·.kind))[gIdx - m.cacheGlobalKinds.size]? with
        | none => rw [h0] at hG; cases hG
        | some _ =>
            have := Array.getElem?_eq_some_iff.mp h0
            simpa using this.1
      have hPlG := hOut.globalsExtend.2.1 (gIdx - m.cacheGlobalKinds.size) hSubLt
      simp only [Array.getElem?_map] at hG ⊢
      rw [hPlG]; exact hG
  -- Characterize every runtime op surviving in `materialized.functions`
  have hSurvRtOrigin : ∀ op ∈ materialized.runtimeOperations.toList,
      (∃ nf ∈ newFunctions.toList, ∃ i ∈ nf.body, HasRuntimeOpInstr op i) ∨
      (∃ (idx : Nat) (h1 : idx < m.runtimeOperations.size)
          (h2 : idx < probeFn.body.length) (body : List Instruction),
          probeFn.body[idx] = .block (rlRewriteProbeLabel idx) body ∧
          ∃ k ∈ body, HasRuntimeOpInstr op k) := by
    intro op hOp
    obtain ⟨fn, hFn, i, hi, hHas⟩ := (hMatRtNdMem.2 op).mp hOp
    simp only [materialized, functions, Array.toList_append, List.mem_append] at hFn
    rcases hFn with hRw | hNew
    · -- `fn ∈ rewrittenFunctions`
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hRw
      have hj' : j < m.functions.size := by simpa [hRwSz] using hj
      have hI := hRwIdx j hj' hj
      have hBodyEq : rewrittenFunctions[j].body = rlRewriteInstructionsBatch plan m.functions[j].body := hI.2.2.2.2.2
      simp only [Array.getElem_toList] at hi
      rw [hBodyEq] at hi
      -- Trace `HasRuntimeOpInstr op i` back through `rlRewriteInstructionsBatch`!
      have hTrace : ∀ (xs : List Instruction) (x : Instruction),
          x ∈ rlRewriteInstructionsBatch plan xs → HasRuntimeOpInstr op x →
          (∃ y ∈ xs, HasRuntimeOpInstr op y ∧ (rlPlanCallRewrites plan).get? (.runtime op) = none) ∨
          (∃ op0 body, (∃ y ∈ xs, HasRuntimeOpInstr op0 y) ∧
            (rlPlanCallRewrites plan).get? (.runtime op0) = some body ∧
            ∃ k ∈ body, HasRuntimeOpInstr op k) := by
        intro xs
        induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
        | _ sz ih =>
            subst hSz; intro x hx hX
            cases xs with
            | nil => unfold rlRewriteInstructionsBatch at hx; simp at hx
            | cons a tl =>
                have hSp : rlRewriteInstructionsBatch plan (a :: tl) =
                    rlRewriteInstructionBatch plan a ++ rlRewriteInstructionsBatch plan tl := by
                  unfold rlRewriteInstructionsBatch; rw [List.flatMap_cons]
                rw [hSp] at hx
                rcases List.mem_append.mp hx with hL | hR
                · cases a with
                  | call t =>
                      cases t with
                      | declaration c =>
                          unfold rlRewriteInstructionBatch at hL
                          rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hCRDecl c] at hL
                          simp only [Option.getD, List.mem_singleton] at hL
                          subst hL; simp [HasRuntimeOpInstr] at hX
                      | runtime op0 =>
                          unfold rlRewriteInstructionBatch at hL
                          cases hG : (rlPlanCallRewrites plan).get? (.runtime op0) with
                          | none =>
                              rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hG] at hL
                              simp only [Option.getD, List.mem_singleton] at hL
                              subst hL; simp only [HasRuntimeOpInstr] at hX; subst hX
                              exact Or.inl ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr], hG⟩
                          | some bd =>
                              rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hG] at hL
                              dsimp only [Option.getD] at hL
                              exact Or.inr ⟨op0, bd, ⟨.call (.runtime op0), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩, hG, x, hL, hX⟩
                  | block lbl b =>
                      unfold rlRewriteInstructionBatch at hL
                      simp only [List.mem_singleton] at hL; subst hL
                      simp only [HasRuntimeOpInstr] at hX
                      obtain ⟨y, hy, hY⟩ := hX
                      rcases ih (sizeOf b) (by simp +arith) b rfl y hy hY with ⟨z, hz, hZ, hN⟩ | ⟨op0, bd, ⟨z, hz, hZ⟩, hG, k, hk, hK⟩
                      · exact Or.inl ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨z, hz, hZ⟩, hN⟩
                      · exact Or.inr ⟨op0, bd, ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨z, hz, hZ⟩⟩, hG, k, hk, hK⟩
                  | loop lbl b =>
                      unfold rlRewriteInstructionBatch at hL
                      simp only [List.mem_singleton] at hL; subst hL
                      simp only [HasRuntimeOpInstr] at hX
                      obtain ⟨y, hy, hY⟩ := hX
                      rcases ih (sizeOf b) (by simp +arith) b rfl y hy hY with ⟨z, hz, hZ, hN⟩ | ⟨op0, bd, ⟨z, hz, hZ⟩, hG, k, hk, hK⟩
                      · exact Or.inl ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨z, hz, hZ⟩, hN⟩
                      · exact Or.inr ⟨op0, bd, ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨z, hz, hZ⟩⟩, hG, k, hk, hK⟩
                  | ifElse t e =>
                      unfold rlRewriteInstructionBatch at hL
                      simp only [List.mem_singleton] at hL; subst hL
                      simp only [HasRuntimeOpInstr] at hX
                      rcases hX with ⟨y, hy, hY⟩ | ⟨y, hy, hY⟩
                      · rcases ih (sizeOf t) (by simp +arith) t rfl y hy hY with ⟨z, hz, hZ, hN⟩ | ⟨op0, bd, ⟨z, hz, hZ⟩, hG, k, hk, hK⟩
                        · exact Or.inl ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨z, hz, hZ⟩, hN⟩
                        · exact Or.inr ⟨op0, bd, ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨z, hz, hZ⟩⟩, hG, k, hk, hK⟩
                      · rcases ih (sizeOf e) (by simp +arith) e rfl y hy hY with ⟨z, hz, hZ, hN⟩ | ⟨op0, bd, ⟨z, hz, hZ⟩, hG, k, hk, hK⟩
                        · exact Or.inl ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨z, hz, hZ⟩, hN⟩
                        · exact Or.inr ⟨op0, bd, ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨z, hz, hZ⟩⟩, hG, k, hk, hK⟩
                  | _ =>
                      unfold rlRewriteInstructionBatch at hL
                      simp only [List.mem_singleton] at hL; subst hL; simp [HasRuntimeOpInstr] at hX
                · rcases ih (sizeOf tl) (by simp +arith) tl rfl x hR hX with ⟨z, hz, hZ, hN⟩ | ⟨op0, bd, ⟨z, hz, hZ⟩, hG, k, hk, hK⟩
                  · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hZ, hN⟩
                  · exact Or.inr ⟨op0, bd, ⟨z, List.mem_cons_of_mem _ hz, hZ⟩, hG, k, hk, hK⟩
      have hMCover := (runtimeOperationsValid_iff m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions)).mp hFacts.rtOpsCover
      have hMRt := collectRuntimeOps_nodup_and_mem m.functions
      rcases hTrace m.functions[j].body i hi hHas with ⟨y, hy, hY, hNone⟩ | ⟨op0, bd, ⟨y, hy, hY⟩, hSome, k, hk, hK⟩
      · right
        have hInM : op ∈ m.runtimeOperations.toList :=
          Array.mem_toList_iff.mpr (hMCover.1 op (Array.mem_toList_iff.mp ((hMRt.2 op).mpr ⟨m.functions[j], Array.getElem_mem_toList hj', y, hy, hY⟩)))
        obtain ⟨idx, h1, hOpEq⟩ := List.mem_iff_getElem.mp hInM
        have h1' : idx < m.runtimeOperations.size := h1
        have h2 : idx < probeFn.body.length := by simp only [probeFn, hProbeLen]; exact h1'
        obtain ⟨bd, hBlk, _, _, _⟩ := hProbeIdx idx h1' h2
        have hBlkP : probeFn.body[idx] = .block (rlRewriteProbeLabel idx) bd := hBlk
        have hFindIdx : m.runtimeOperations.toList.findIdx? (· == op) = some idx := by
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨h1, by simp [hOpEq], fun j0 hj0 => ?_⟩
          have hNe : m.runtimeOperations[j0] ≠ op := by
            intro hEq
            have hInj := (list_nodup_iff_getElem_inj _).mp hRtNodup
            have := hInj j0 idx (by omega) h1 (by simpa [hOpEq] using hEq)
            omega
          simp [beq_iff_eq, hNe]
        have hEqG := hCRRt op
        rw [hFindIdx] at hEqG
        simp only [h1', h2, ↓reduceDIte, hBlkP] at hEqG
        have hUnch : bd = [.call (.runtime op)] := by
          change callRewrites.get? (.runtime op) = none at hNone
          rw [hNone] at hEqG
          split at hEqG
          · rename_i hB; exact beq_iff_eq.mp hB
          · cases hEqG
        refine ⟨idx, h1', h2, bd, hBlk, .call (.runtime op), by rw [hUnch]; exact List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
      · right
        have hInM : op0 ∈ m.runtimeOperations.toList :=
          Array.mem_toList_iff.mpr (hMCover.1 op0 (Array.mem_toList_iff.mp ((hMRt.2 op0).mpr ⟨m.functions[j], Array.getElem_mem_toList hj', y, hy, hY⟩)))
        obtain ⟨idx, h1, hOp0Eq⟩ := List.mem_iff_getElem.mp hInM
        have h1' : idx < m.runtimeOperations.size := h1
        have h2 : idx < probeFn.body.length := by simp only [probeFn, hProbeLen]; exact h1'
        obtain ⟨bd', hBlk, _, _, _⟩ := hProbeIdx idx h1' h2
        have hBlkP : probeFn.body[idx] = .block (rlRewriteProbeLabel idx) bd' := hBlk
        have hFindIdx : m.runtimeOperations.toList.findIdx? (· == op0) = some idx := by
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨h1, by simp [hOp0Eq], fun j0 hj0 => ?_⟩
          have hNe : m.runtimeOperations[j0] ≠ op0 := by
            intro hEq
            have hInj := (list_nodup_iff_getElem_inj _).mp hRtNodup
            have := hInj j0 idx (by omega) h1 (by simpa [hOp0Eq] using hEq)
            omega
          simp [beq_iff_eq, hNe]
        have hEqG := hCRRt op0
        rw [hFindIdx] at hEqG
        simp only [h1', h2, ↓reduceDIte, hBlkP] at hEqG
        change callRewrites.get? (.runtime op0) = some bd at hSome
        rw [hSome] at hEqG
        split at hEqG
        · cases hEqG
        · injection hEqG with hBdEq
          subst hBdEq
          exact ⟨idx, h1', h2, bd, hBlk, k, hk, hK⟩
    · left; exact ⟨fn, hNew, i, hi, hHas⟩
  -- Shape valid on `materialized`
  have hMatShape : validateModuleShapeWithIndex materialized.checkIndex materialized = .ok () := by
    apply (moduleShapeFacts_iff materialized).mpr
    have hFnNamesNoDup : firstDuplicateIndexed? (materialized.functions.map (·.name)) = none :=
      firstDuplicateIndexed?_none_of_nodup_poly _ hMatFnNd
    refine ⟨hFnNamesNoDup,
      by rw [show materialized.closureDispatch = m.closureDispatch from hOut.closureDispatchSame]; exact hFacts.closureDispatchNodup,
      by rw [show materialized.closureDescriptors = m.closureDescriptors from hOut.closureDescriptorsSame]; exact hFacts.closureDescriptorsNodup,
      ?_, runtimeOperationsValid_of_cover _ _ _ _ (by simp [materialized, runtimeOperations, runtimeOperationsCover]), ?_,
      by rw [hMatImps]; exact validateImportPrefix_runtime_refl _,
      by rw [hMatImps]; exact runtimeImports_keys_nodup _ hMatRtNdMem.1,
      by rw [hMatImps]; exact runtimeImports_names_nodup _,
      by rw [hMatImps, runtimeImports_filterMap_decl, Array.empty_append]; exact hFnNamesNoDup,
      hOut.exportsOk.1, ?_,
      by simpa [materialized, hOut.dataSegmentsSame] using hOut.memoryOk.2.1,
      by simpa [materialized, hOut.dataSegmentsSame] using hOut.memoryOk.2.2,
      by rw [show materialized.initializers = m.initializers from hOut.initializersSame]; exact hFacts.initializersNodup,
      ?_,
      hOut.globalsExtend.2.2⟩
    · intro op hOp
      have hOrig := hSurvRtOrigin op hOp
      have hAll := hOut.allSurvivingRtValid op (by
        rcases hOrig with hNew | ⟨idx, h1, h2, bd, hBlk, k, hk, hK⟩
        · exact Or.inl (by rw [← hNewFnsEq]; exact hNew)
        · exact Or.inr ⟨idx, h1, hProbeLt, h2, bd, hBlk, k, hk, hK⟩)
      exact ⟨hAll.2.2.1, hAll.2.2.2⟩
    · rw [validateOperations_iff]
      intro op hOp
      have hOrig := hSurvRtOrigin op hOp
      have hAll := hOut.allSurvivingRtValid op (by
        rcases hOrig with hNew | ⟨idx, h1, h2, bd, hBlk, k, hk, hK⟩
        · exact Or.inl (by rw [← hNewFnsEq]; exact hNew)
        · exact Or.inr ⟨idx, h1, hProbeLt, h2, bd, hBlk, k, hk, hK⟩)
      exact ⟨hAll.1, hAll.2.1⟩
    · intro e he
      rw [hMatFnNames, Array.toList_append, List.mem_append]
      rcases hOut.exportsOk.2 e he with hInM | hInNew
      · exact Or.inl hInM
      · exact Or.inr (by rw [hNewFnsEq]; exact hInNew)
    · intro init hInit
      rw [show materialized.initializers = m.initializers from hOut.initializersSame] at hInit
      obtain ⟨sig, hS, hP, hR⟩ := hFacts.initializersValid init hInit
      exact ⟨sig, hMatDeclSameAsM init sig hS, hP, hR⟩
  -- Validate every function in `materialized.functions` (`rewrittenFunctions` ++ `newFunctions`)
  have hNewFnsVal : ∀ nf ∈ newFunctions.toList,
      validateFunctionWithIndex materialized.checkIndex materialized nf = .ok () := by
    have hNewVal := hOut.newFnsValid materialized
      (by simp [materialized, functions, hRwSz, newFunctions, prefixSize, skeletons])
      (fun nf hNf => hMatFnSigNew nf (by rw [hNewFnsEq]; exact hNf))
      hMatFnSigOrig
      (fun op ⟨nf, hNf, i, hi, hHas⟩ => by
        rw [hMatIdxRt]
        have hIn : op ∈ materialized.runtimeOperations.toList :=
          (hMatRtNdMem.2 op).mpr ⟨nf, by simp [materialized, functions]; exact Or.inr (Array.mem_toList_iff.mp (by rw [hNewFnsEq]; exact hNf)), i, hi, hHas⟩
        simp [hIn])
      rfl rfl rfl hMatCacheKinds
    intro nf hNf
    exact hNewVal nf (by rw [← hNewFnsEq]; exact hNf)
  have hRwFnsVal : ∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < rewrittenFunctions.size),
      validateFunctionWithIndex materialized.checkIndex materialized rewrittenFunctions[i] = .ok () ∧
      CacheGlobalIndicesBackedInInstrs materialized rewrittenFunctions[i].name
        (functionCalls rewrittenFunctions[i] []) rewrittenFunctions[i].body := by
    intro i h1 h2
    let orig := m.functions[i]
    let rwFn := rewrittenFunctions[i]
    have hI := hRwIdx i h1 h2
    have hOrigVal : validateFunctionWithIndex m.checkIndex m orig = .ok () :=
      validateFunction_ok_of_validateModule m orig hVal (Array.getElem_mem_toList h1)
    unfold validateFunctionWithIndex at hOrigVal
    simp only [Bind.bind, Except.bind] at hOrigVal
    cases hLD : firstDuplicateIndexed? ((orig.params ++ orig.locals).map (·.fst)) with
    | some _ => rw [hLD] at hOrigVal; simp [throw, throwThe, MonadExceptOf.throw] at hOrigVal
    | none =>
        rw [hLD] at hOrigVal; dsimp only at hOrigVal
        cases hLab : firstDuplicateIndexed? (collectLabels orig.body).toArray with
        | some _ => rw [hLab] at hOrigVal; simp [throw, throwThe, MonadExceptOf.throw] at hOrigVal
        | none =>
            rw [hLab] at hOrigVal; dsimp only at hOrigVal
            cases hC : checkInstructions (validationContext m.checkIndex m orig) (some []) orig.body with
            | error _ => rw [hC] at hOrigVal; cases hOrigVal
            | ok flow =>
                rw [hC] at hOrigVal
                -- Local nodup + local preservation on `rwFn`
                have hOrigLocNd : ((orig.params ++ orig.locals).map (·.fst)).toList.Nodup :=
                  firstDuplicateIndexed?_none_nodup _ hLD
                have hDisj := hLocalDisjoint orig (Array.getElem_mem_toList h1)
                have hRwLocNd : ((rwFn.params ++ rwFn.locals).map (·.fst)).toList.Nodup := by
                  rw [hI.2.1]
                  rcases hI.2.2.2.1 with hEqL | ⟨_, hAppL⟩
                  · rw [hEqL]; exact hOrigLocNd
                  · rw [hAppL, ← Array.append_assoc, Array.map_append, Array.toList_append, List.nodup_append]
                    refine ⟨hOrigLocNd, by simp; intro h; exact absurd (congrArg FVarId.name h) (by decide), fun a ha b hb hEq => ?_⟩
                    subst hEq
                    have hNotIn : ∀ (v : FVarId),
                        orig.params.any (·.1 == v) = false → orig.locals.any (·.1 == v) = false →
                        v ∉ ((orig.params ++ orig.locals).map (·.fst)).toList := by
                      intro v hP hL hM
                      rw [Array.map_append, Array.toList_append, List.mem_append] at hM
                      rcases hM with hMP | hML
                      · rw [Array.toList_map, List.mem_map] at hMP
                        obtain ⟨x, hx, rfl⟩ := hMP
                        have : orig.params.any (·.1 == x.1) = true := by
                          rw [← Array.any_toList, List.any_eq_true]; exact ⟨x, hx, beq_self_eq_true _⟩
                        rw [this] at hP; cases hP
                      · rw [Array.toList_map, List.mem_map] at hML
                        obtain ⟨x, hx, rfl⟩ := hML
                        have : orig.locals.any (·.1 == x.1) = true := by
                          rw [← Array.any_toList, List.any_eq_true]; exact ⟨x, hx, beq_self_eq_true _⟩
                        rw [this] at hL; cases hL
                    simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                      or_false] at hb
                    rcases hb with rfl | rfl
                    · exact hNotIn rrInlineGetTagObjectLocal hDisj.1.1 hDisj.1.2 ha
                    · exact hNotIn rrInlineGetTagResultLocal hDisj.2.1 hDisj.2.2 ha
                have hRwLD : firstDuplicateIndexed? ((rwFn.params ++ rwFn.locals).map (·.fst)) = none :=
                  firstDuplicateIndexed?_none_of_nodup_poly _ hRwLocNd
                have hFindLocalApp : ∀ (l1 l2 : List (FVarId × AbiKind)) (v : FVarId) (k : AbiKind),
                    findLocalKind? l1 v = some k → findLocalKind? (l1 ++ l2) v = some k := by
                  intro l1 l2 v k hF
                  induction l1 with
                  | nil => cases hF
                  | cons hd tl ih =>
                      rcases hd with ⟨cand, kd⟩
                      simp only [List.cons_append, findLocalKind?] at hF ⊢
                      by_cases hE : (cand.name == v.name) = true
                      · simp [hE] at hF ⊢; exact hF
                      · simp [hE] at hF ⊢; exact ih hF
                have hFindLocalRight : ∀ (l1 l2 : List (FVarId × AbiKind)) (v : FVarId),
                    v ∉ l1.map (·.1) → findLocalKind? (l1 ++ l2) v = findLocalKind? l2 v := by
                  intro l1 l2 v hNot
                  induction l1 with
                  | nil => rfl
                  | cons hd tl ih =>
                      rcases hd with ⟨cand, kd⟩
                      simp only [List.cons_append, findLocalKind?]
                      have hNe : (cand.name == v.name) = false := by
                        cases hb : (cand.name == v.name)
                        · rfl
                        · have hFVEq : cand = v := by
                            cases cand; cases v; simp [beq_iff_eq] at hb; congr
                          exact absurd (hFVEq ▸ List.mem_cons_self) hNot
                      simp only [hNe]
                      exact ih (fun hm => hNot (List.mem_cons_of_mem _ hm))
                have hLocMono : ∀ v k, (validationContext m.checkIndex m orig).localKind? v = some k →
                    (validationContext materialized.checkIndex materialized rwFn).localKind? v = some k := by
                  intro v k hK
                  rw [validationContext_localKind?_of_nodup m.checkIndex m orig hLD v] at hK
                  rw [validationContext_localKind?_of_nodup materialized.checkIndex materialized rwFn hRwLD v]
                  simp only [validationContext, Array.toList_append] at hK ⊢
                  rw [hI.2.1]
                  rcases hI.2.2.2.1 with hEqL | ⟨_, hAppL⟩
                  · rw [hEqL]; exact hK
                  · rw [hAppL, Array.toList_append, ← List.append_assoc]
                    exact hFindLocalApp _ _ v k hK
                -- Helper: lookup in `(rlPlanCallRewrites plan)` gives a valid probe index
                have hCRLookup : ∀ op body, (∃ j ∈ orig.body, HasRuntimeOpInstr op j) →
                    (rlPlanCallRewrites plan).get? (.runtime op) = some body →
                    ∃ (idx : Nat) (h1' : idx < m.runtimeOperations.size) (h2' : idx < probeFn.body.length),
                      m.runtimeOperations[idx] = op ∧
                      probeFn.body[idx] = .block (rlRewriteProbeLabel idx) body ∧
                      body ≠ [.call (.runtime op)] := by
                  intro op body ⟨j, hj, hJ⟩ hGet
                  have hMCover := (runtimeOperationsValid_iff m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions)).mp hFacts.rtOpsCover
                  have hMRt := collectRuntimeOps_nodup_and_mem m.functions
                  have hInM : op ∈ m.runtimeOperations.toList :=
                    Array.mem_toList_iff.mpr (hMCover.1 op (Array.mem_toList_iff.mp ((hMRt.2 op).mpr ⟨orig, Array.getElem_mem_toList h1, j, hj, hJ⟩)))
                  obtain ⟨idx, hIdx, hOpEq⟩ := List.mem_iff_getElem.mp hInM
                  have hIdx' : idx < m.runtimeOperations.size := hIdx
                  have h2' : idx < probeFn.body.length := by simp only [probeFn, hProbeLen]; exact hIdx'
                  obtain ⟨bd, hBlk, _, _, _⟩ := hProbeIdx idx hIdx' h2'
                  have hBlkP : probeFn.body[idx] = .block (rlRewriteProbeLabel idx) bd := hBlk
                  have hFindIdx : m.runtimeOperations.toList.findIdx? (· == op) = some idx := by
                    rw [List.findIdx?_eq_some_iff_getElem]
                    refine ⟨hIdx, by simp [hOpEq], fun j0 hj0 => ?_⟩
                    have hNe : m.runtimeOperations[j0] ≠ op := by
                      intro hEq
                      have hInj := (list_nodup_iff_getElem_inj _).mp hRtNodup
                      have := hInj j0 idx (by omega) hIdx (by simpa [hOpEq] using hEq)
                      omega
                    simp [beq_iff_eq, hNe]
                  have hEqG := hCRRt op
                  rw [hFindIdx] at hEqG
                  simp only [hIdx', h2', ↓reduceDIte, hBlkP] at hEqG
                  change callRewrites.get? (.runtime op) = some body at hGet
                  rw [hGet] at hEqG
                  split at hEqG
                  · cases hEqG
                  · rename_i hNeB
                    injection hEqG with hBdEq; subst hBdEq
                    exact ⟨idx, hIdx', h2', hOpEq, hBlk, fun hEq => hNeB (beq_iff_eq.mpr hEq)⟩
                have hRwProps := rewriteInstructionsBatch_props plan hCRDecl
                  (origCtx := validationContext m.checkIndex m orig)
                  (newCtx := validationContext materialized.checkIndex materialized rwFn)
                  hI.1.symm hI.2.2.1.symm hLocMono rfl hOut.memoryOk.1 hMatGlobFromM hMatDeclSameAsM
                  orig.body
                  (fun op bd sig hUsed hGet hSig => by
                    obtain ⟨idx, hIdx', h2', hOpEq, hBlk, hNeSelf⟩ := hCRLookup op bd hUsed hGet
                    obtain ⟨bd', hBlk', _, _, hChoice⟩ := hProbeIdx idx hIdx' h2'
                    rw [hBlk] at hBlk'; injection hBlk' with _ hBdEq; subst hBdEq
                    have hSigEq : sig = op.signature := by
                      change m.checkIndex.callSignature? (.runtime op) = some sig at hSig
                      rw [hMIdxRt] at hSig
                      split at hSig
                      · injection hSig with h; exact h.symm
                      · cases hSig
                    subst hSigEq
                    rcases hChoice with hEqSelf | hPolyFn
                    · rw [hOpEq] at hEqSelf; exact absurd hEqSelf hNeSelf
                    · rw [← hOpEq]
                      apply hPolyFn rwFn materialized
                      · intro c hc; exact hMatFnSigNew c (by rw [hNewFnsEq]; exact hc)
                      · intro op' ⟨k, hk, hK⟩
                        rw [hMatIdxRt]
                        -- `op'` is in `materialized.runtimeOperations` because `op` was rewritten to `bd` in `rwFn`!
                        have hInBody : ∃ x ∈ rwFn.body, HasRuntimeOpInstr op' x := by
                          rw [hI.2.2.2.2.2]
                          exact hasRuntimeOp_of_rewriteInstructionsBatch_some plan op op' bd k hGet hk hK orig.body hUsed
                        have hInMat : op' ∈ materialized.runtimeOperations.toList :=
                          (hMatRtNdMem.2 op').mpr ⟨rwFn, by simp [materialized, functions]; exact Or.inl (Array.getElem_mem h2), hInBody⟩
                        simp [hInMat]
                      · intro h; exact h
                      · exact hMatGlobKinds
                      · intro hGt
                        have hGtSteps : .getTag ∈ steps.toList :=
                          hOut.getTagInStepsIfRewritten idx hIdx' hProbeLt h2' bd hGt hBlk (by rw [← hGt, hOpEq]; exact hNeSelf)
                        have hGtInM : .getTag ∈ m.runtimeOperations.toList :=
                          hGt ▸ Array.getElem_mem_toList hIdx'
                        have hOrigCallsGt : orig.body.any (rcsInstructionCalls (.runtime .getTag)) = true := by
                          obtain ⟨j, hj, hJ⟩ := hUsed
                          rw [← hOpEq, hGt] at hJ
                          rw [List.any_eq_true]
                          exact ⟨j, hj, rcsInstructionCalls_of_hasRuntimeOp .getTag j hJ⟩
                        have hAppL := hI.2.2.2.2.1 ⟨hGtSteps, hGtInM, hOrigCallsGt⟩
                        have hNotIn : ∀ (v : FVarId),
                            orig.params.any (·.1 == v) = false → orig.locals.any (·.1 == v) = false →
                            v ∉ (orig.params.toList ++ orig.locals.toList).map (·.1) := by
                          intro v hP hL hM
                          rw [List.map_append, List.mem_append] at hM
                          rcases hM with hMP | hML
                          · rw [List.mem_map] at hMP; obtain ⟨x, hx, rfl⟩ := hMP
                            have : orig.params.any (·.1 == x.1) = true := by
                              rw [← Array.any_toList, List.any_eq_true]; exact ⟨x, hx, beq_self_eq_true _⟩
                            rw [this] at hP; cases hP
                          · rw [List.mem_map] at hML; obtain ⟨x, hx, rfl⟩ := hML
                            have : orig.locals.any (·.1 == x.1) = true := by
                              rw [← Array.any_toList, List.any_eq_true]; exact ⟨x, hx, beq_self_eq_true _⟩
                            rw [this] at hL; cases hL
                        rw [validationContext_localKind?_of_nodup materialized.checkIndex materialized rwFn hRwLD rrInlineGetTagObjectLocal,
                            validationContext_localKind?_of_nodup materialized.checkIndex materialized rwFn hRwLD rrInlineGetTagResultLocal]
                        simp only [validationContext, Array.toList_append]
                        rw [hI.2.1, hAppL, Array.toList_append, ← List.append_assoc]
                        rw [hFindLocalRight _ _ rrInlineGetTagObjectLocal (hNotIn _ hDisj.1.1 hDisj.1.2)]
                        rw [hFindLocalRight _ _ rrInlineGetTagResultLocal (hNotIn _ hDisj.2.1 hDisj.2.2)]
                        exact ⟨by simp [findLocalKind?, rrInlineGetTagObjectLocal],
                          by simp [findLocalKind?, rrInlineGetTagObjectLocal, rrInlineGetTagResultLocal]⟩)
                  (fun op sig hUsed hNone hSig => by
                    change m.checkIndex.callSignature? (.runtime op) = some sig at hSig
                    change materialized.checkIndex.callSignature? (.runtime op) = some sig
                    rw [hMIdxRt] at hSig; rw [hMatIdxRt]
                    have hSigEq : sig = op.signature := by
                      split at hSig
                      · injection hSig with h; exact h.symm
                      · cases hSig
                    subst hSigEq
                    have hInBody : ∃ x ∈ rwFn.body, HasRuntimeOpInstr op x := by
                      rw [hI.2.2.2.2.2]
                      exact hasRuntimeOp_of_rewriteInstructionsBatch_none plan op hNone orig.body hUsed
                    have hInMat : op ∈ materialized.runtimeOperations.toList :=
                      (hMatRtNdMem.2 op).mpr ⟨rwFn, by simp [materialized, functions]; exact Or.inl (Array.getElem_mem h2), hInBody⟩
                    simp [hInMat])
                  (fun op bd hUsed hGet => by
                    obtain ⟨idx, hIdx', h2', _, hBlk, _⟩ := hCRLookup op bd hUsed hGet
                    obtain ⟨bd', hBlk', hNoLab, _, _⟩ := hProbeIdx idx hIdx' h2'
                    rw [hBlk] at hBlk'; injection hBlk' with _ hEq; subst hEq; exact hNoLab)
                  (fun op bd hUsed hGet => by
                    obtain ⟨idx, hIdx', h2', _, hBlk, _⟩ := hCRLookup op bd hUsed hGet
                    obtain ⟨bd', hBlk', _, hNoC, _⟩ := hProbeIdx idx hIdx' h2'
                    rw [hBlk] at hBlk'; injection hBlk' with _ hEq; subst hEq
                    simpa [Module.cacheGlobalCount, validationContext, materialized, hOut.initializersSame] using hNoC)
                constructor
                · unfold validateFunctionWithIndex
                  simp only [Bind.bind, Except.bind]
                  rw [hRwLD]; dsimp only
                  rw [hI.2.2.2.2.2, hRwProps.2.1, hLab]; dsimp only
                  rw [hRwProps.1 (some []) flow hC]
                  dsimp only; rw [hI.1, hI.2.2.1]; exact hOrigVal
                · rw [hI.1, hI.2.2.2.2.2]
                  have hCallsMono : ∀ c ∈ functionCalls orig [], c ∈ functionCalls rwFn [] := by
                    intro c hc
                    change c ∈ rwFn.body.foldl instructionCalls []
                    rw [hI.2.2.2.2.2]
                    exact hRwProps.2.2.1 c [] hc
                  exact cacheGlobalBacked_mono_calls hCallsMono
                    (hRwProps.2.2.2.1 orig.name (functionCalls orig [])
                      (by simp [Module.cacheGlobalCount, validationContext, materialized, hOut.initializersSame])
                      (by simp [validationContext, materialized, hOut.initializersSame])
                      (hCacheBacked orig (Array.getElem_mem h1)))
  have hMatVal : validateModule materialized = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hMatShape]
    have hInitOk : validateLazyCacheInitializers materialized = .ok () := by
      unfold validateLazyCacheInitializers; simp [hMatInitValid, pure, Except.pure]
    rw [hInitOk]; dsimp only
    have hAllVal : ∀ fn ∈ materialized.functions.toList,
        validateFunctionWithIndex materialized.checkIndex materialized fn = .ok () := by
      intro fn hFn
      simp only [materialized, functions, Array.toList_append, List.mem_append] at hFn
      rcases hFn with hRw | hNew
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hRw
        exact (hRwFnsVal i (by simpa [hRwSz] using hi) hi).1
      · exact hNewFnsVal fn hNew
    have hGo : ∀ (xs : List Function),
        (∀ fn ∈ xs, validateFunctionWithIndex materialized.checkIndex materialized fn = .ok ()) →
        xs.foldlM (fun _ fn => validateFunctionWithIndex materialized.checkIndex materialized fn) PUnit.unit = .ok PUnit.unit := by
      intro xs hX
      induction xs with
      | nil => rfl
      | cons a tl ih =>
          rw [List.foldlM_cons, hX a List.mem_cons_self]
          exact ih (fun g hg => hX g (List.mem_cons_of_mem _ hg))
    simpa [Array.forM, Array.foldlM_toList] using hGo materialized.functions.toList hAllVal
  have hMatCacheBacked : CacheGlobalsBacked materialized := by
    intro fn hFn
    have hFn' : fn ∈ materialized.functions.toList := Array.mem_toList_iff.mpr hFn
    simp only [materialized, functions, Array.toList_append, List.mem_append] at hFn'
    rcases hFn' with hRw | hNew
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hRw
      exact (hRwFnsVal i (by simpa [hRwSz] using hi) hi).2
    · apply cacheGlobalBacked_of_noCacheAccess
      have hNoC := hOut.newFnsNoCache fn (by rw [← hNewFnsEq]; exact hNew)
      simpa [Module.cacheGlobalCount, materialized, hOut.initializersSame] using hNoC
  refine ⟨materialized, hPlanEq, hMatVal, hMatCacheBacked, hMatImps, hMatNoExt,
    by simp [materialized, functions, hRwSz, newFunctions, prefixSize, skeletons], ?_, ?_,
    rfl, hOut.initializersSame, rfl, rfl, hOut.dataSegmentsSame, hOut.closureDispatchSame,
    hOut.closureDescriptorsSame, ?_⟩
  · intro i h1 h2
    have h2' : i < rewrittenFunctions.size := by omega
    have hElem : materialized.functions[i] = rewrittenFunctions[i] := by
      simp [materialized, functions, Array.getElem_append_left h2']
    have hI := hRwIdx i h1 h2'
    rw [hElem]
    exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1.imp_right (·.2)⟩
  · apply Array.ext (by simp [materialized, functions, hRwSz, newFunctions, prefixSize, skeletons]; omega)
    intro i h1 h2
    simp [materialized, functions, Array.getElem_extract, Array.getElem_append_right, hRwSz,
      newFunctions, prefixSize, skeletons]
  · intro op hOp
    rcases hSurvRtOrigin op hOp with hNew | ⟨idx, h1, h2, body, hBlk, hHas⟩
    · exact Or.inl (by simpa [newFunctions, prefixSize, skeletons] using hNew)
    · exact Or.inr ⟨idx, h1, hProbeLt, h2, body, hBlk, hHas⟩


end Fir.Compiler.LinkCoverageGeneral
