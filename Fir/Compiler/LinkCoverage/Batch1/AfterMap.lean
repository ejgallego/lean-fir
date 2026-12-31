import Fir.Compiler.LinkCoverage.Batch1.State
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! Runtime operations that remain after a rewrite. -/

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

/-- Helper: `collectRuntimeOps` of a `Plan1State` module rewritten by an `IsRuntimeCallMap` + `added`
(handles both standard stages and Stages 6..10 where `takeClosureApplicationFunction` may hold `.inc 1 true`). -/
theorem collectRuntimeOps_plan1_after_map
    {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (added : Array Function)
    (hAddNoRt : ∀ af ∈ added.toList, ∀ i ∈ af.body, NoRuntimeOpInstr i) :
    let fns' := (pm.functions.map fun fn => { fn with body := fn.body.map f }) ++ added
    Fir.Wasm.collectRuntimeOps fns' = pm.runtimeOperations.filter (fun op => (lookup op).isNone) := by
  intro fns'
  let keep : RuntimeOp → Bool := fun op => plan1Keep stage op && (lookup op).isNone
  have hBaseEq : m.runtimeOperations.filter keep =
      (m.runtimeOperations.filter (plan1Keep stage)).filter (fun op => (lookup op).isNone) :=
    (array_filter_filter_eq m.runtimeOperations (plan1Keep stage) (fun op => (lookup op).isNone) keep
      (fun _ _ => rfl)).symm
  have hSz : m.functions.size + 1 ≤ fns'.size := by simp [fns']; have := hSt.prefixSizeLe; omega
  have hSk : ∀ (i : Nat) (_h1 : i < m.functions.size) (h2 : i < fns'.size), fns'[i].body = [] := by
    intro i h1 h2
    have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
    dsimp only [fns']
    rw [Array.getElem_append_left (by simp; exact hiPm), Array.getElem_map]
    simp [(hSt.skeletonsKept i h1 hiPm).2.2.2.2]
  have hProbeLen : fns'[m.functions.size].body.length = m.runtimeOperations.size := by
    obtain ⟨hP, _, hPLen, _⟩ := hSt.probeKept
    have hAt : fns'[m.functions.size]'hSz =
        { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
      dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
    rw [hAt]; simp [hPLen]
  have hProbeIdx : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (h2 : idx < fns'[m.functions.size].body.length),
      ∃ body, fns'[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        (keep m.runtimeOperations[idx] = true → body = [.call (.runtime m.runtimeOperations[idx])]) ∧
        (keep m.runtimeOperations[idx] = false → ∀ i ∈ body, NoRuntimeOpInstr i) := by
    intro idx h1 h2
    obtain ⟨hP, _, hPLen, hPIdx⟩ := hSt.probeKept
    have hProbeAt : fns'[m.functions.size]'hSz =
        { pm.functions[m.functions.size] with body := pm.functions[m.functions.size].body.map f } := by
      dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hP), Array.getElem_map]
    have hBodyAt : (fns'[m.functions.size]'hSz).body =
        pm.functions[m.functions.size].body.map f := congrArg Function.body hProbeAt
    have h2Old : idx < pm.functions[m.functions.size].body.length := by rw [hBodyAt] at h2; simpa using h2
    obtain ⟨bd, hBlk, _, _, hOpIn, hDisj⟩ := hPIdx idx h1 h2Old
    refine ⟨bd.map f, ?_, fun hK => ?_, fun hK => ?_⟩
    · simp only [hBodyAt, List.getElem_map, hBlk]; exact hf (.block (rlRewriteProbeLabel idx) bd)
    · have hK1 : plan1Keep stage m.runtimeOperations[idx] = true := (Bool.and_eq_true _ _).mp hK |>.1
      have hK2 : lookup m.runtimeOperations[idx] = none := Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp hK).2
      have hInPm : m.runtimeOperations[idx] ∈ pm.runtimeOperations.toList := by
        rw [hSt.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨Array.getElem_mem_toList h1, hK1⟩
      rcases hDisj with rfl | ⟨hNotIn, _⟩
      · rw [List.map_cons, List.map_nil]
        have hC := hf (.call (.runtime m.runtimeOperations[idx]))
        simp only [hK2] at hC; rw [hC]
      · exact absurd hInPm hNotIn
    · intro x hx
      have hNoOp : ∀ op', ¬ HasRuntimeOpInstr op' x := by
        intro op' hHas
        obtain ⟨hN, k, hk, hK'⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op' bd).mp ⟨x, hx, hHas⟩
        have ⟨hEqOp, hInPm⟩ := hOpIn op' ⟨k, hk, hK'⟩
        subst hEqOp
        rw [hSt.rtOpsEq, mem_plan1RtOps_iff] at hInPm
        rcases hInPm with ⟨_, hK1⟩ | ⟨hE, hEqI⟩
        · have hKT : keep m.runtimeOperations[idx] = true := by simp [keep, hK1, hN]
          rw [hKT] at hK; cases hK
        · exact plan1ExtraInc_not_mem_m m hE (hEqI ▸ Array.getElem_mem_toList h1)
      clear hx
      induction hSzX : sizeOf x using Nat.strongRecOn generalizing x with
      | _ _ ihX =>
          subst hSzX; unfold NoRuntimeOpInstr
          cases x with
          | call t => cases t with | declaration _ => trivial | runtime op0 => exact absurd (by simp [HasRuntimeOpInstr]) (hNoOp op0)
          | block _ b =>
              intro y hy
              exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
                y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
          | loop _ b =>
              intro y hy
              exact ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
                y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact ⟨y, hy, hY⟩)) rfl
          | ifElse t e =>
              exact ⟨fun y hy => ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                  y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inl ⟨y, hy, hY⟩)) rfl,
                fun y hy => ihX (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
                  y (fun op' hY => hNoOp op' (by unfold HasRuntimeOpInstr; exact Or.inr ⟨y, hy, hY⟩)) rfl⟩
          | _ => trivial
  by_cases hPushInc : plan1ExtraInc m stage = true ∧ lookup (.inc 1 true) = none
  · obtain ⟨hE, hLNone⟩ := hPushInc
    have hTarget : pm.runtimeOperations.filter (fun op => (lookup op).isNone) =
        (m.runtimeOperations.filter keep).push (.inc 1 true) := by
      rw [hSt.rtOpsEq]; unfold plan1RtOps; simp only [hE, ↓reduceIte]
      apply Array.toList_inj.mp
      rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil, hLNone]
      simp only [Option.isNone_none, ↓reduceIte, Array.toList_push]
      rw [← Array.toList_filter, ← hBaseEq]
    rw [hTarget]
    have hNoIncInBase : RuntimeOp.inc 1 true ∉ (m.runtimeOperations.filter keep).toList := by
      rw [Array.toList_filter, List.mem_filter]; intro hIn; exact plan1ExtraInc_not_mem_m m hE hIn.1
    have hTailOnly : ∀ fn ∈ fns'.toList.drop (m.functions.size + 1), ∀ op,
        (∃ x ∈ fn.body, HasRuntimeOpInstr op x) → op = .inc 1 true := by
      intro fn hfn op ⟨x, hx, hX⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfn
      have hj' : m.functions.size + 1 + j < fns'.size := by simp at hj; omega
      rw [List.getElem_drop, Array.getElem_toList] at hx
      by_cases hLt : m.functions.size + 1 + j < pm.functions.size
      · have hAt : fns'[m.functions.size + 1 + j] = { pm.functions[m.functions.size + 1 + j] with body := pm.functions[m.functions.size + 1 + j].body.map f } := by
          dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hLt), Array.getElem_map]
        rw [hAt] at hx; dsimp only at hx
        obtain ⟨_, y, hy, hY⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op pm.functions[m.functions.size + 1 + j].body).mp ⟨x, hx, hX⟩
        have hInExt : pm.functions[m.functions.size + 1 + j] ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList := by
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          exact ⟨j, by simp; omega, by simp [Array.getElem_extract]⟩
        exact ((hSt.newFnsMeta _ hInExt).2.2.2 op ⟨y, hy, hY⟩).1
      · have hGePm : (pm.functions.map fun fn => { fn with body := fn.body.map f }).size ≤ m.functions.size + 1 + j := by simp; omega
        have hAt : fns'[m.functions.size + 1 + j] = added[m.functions.size + 1 + j - (pm.functions.map fun fn => { fn with body := fn.body.map f }).size]'(by
            simp only [fns', Array.size_append] at hj'; omega) := by
          dsimp only [fns']; rw [Array.getElem_append_right hGePm]
        rw [hAt] at hx
        exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hAddNoRt _ (Array.getElem_mem_toList _) x hx) op)
    have hTailHas : ∃ fn ∈ fns'.toList.drop (m.functions.size + 1), ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x := by
      obtain ⟨nf, hnf, i, hi, hHas⟩ := hSt.hasIncInNewFns hE
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hnf
      have hPre := hSt.prefixSizeLe
      have hkLt : k < pm.functions.size - (m.functions.size + 1) := by simpa [Array.size_extract] using hk
      have hInDrop : fns'[m.functions.size + 1 + k]'(by simp [fns']; omega) ∈ fns'.toList.drop (m.functions.size + 1) := by
        have hG := List.getElem_mem (l := fns'.toList.drop (m.functions.size + 1)) (n := k) (by simp [fns']; omega)
        simpa [List.getElem_drop, Array.getElem_toList] using hG
      have hAt : fns'[m.functions.size + 1 + k]'(by simp [fns']; omega) =
          { pm.functions[m.functions.size + 1 + k] with body := pm.functions[m.functions.size + 1 + k].body.map f } := by
        dsimp only [fns']; rw [Array.getElem_append_left (by simp; omega), Array.getElem_map]
      obtain ⟨j, hj, hJ⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf (.inc 1 true) pm.functions[m.functions.size + 1 + k].body).mpr
        ⟨hLNone, i, by simpa [Array.getElem_extract] using hi, hHas⟩
      exact ⟨_, hInDrop, j, by rw [hAt]; exact hj, hJ⟩
    have hPreEq : Fir.Wasm.collectRuntimeOps (fns'.extract 0 (m.functions.size + 1)) = m.runtimeOperations.filter keep := by
      refine collectRuntimeOps_plan1_eq m (fns'.extract 0 (m.functions.size + 1)) keep
        (by simp [Array.size_extract]; omega)
        (fun i h1 h2 => by simpa [Array.getElem_extract] using hSk i h1 (by omega))
        (by simpa [Array.getElem_extract] using hProbeLen)
        (fun idx h1 h2 => by simpa [Array.getElem_extract] using hProbeIdx idx h1 (by simpa [Array.getElem_extract] using h2))
        (fun i hi hGe => by simp [Array.size_extract] at hi; omega)
        hSt.mRtNodup
    have hSplitFns : fns'.toList = (fns'.extract 0 (m.functions.size + 1)).toList ++ fns'.toList.drop (m.functions.size + 1) := by
      have hE1 : (fns'.extract 0 (m.functions.size + 1)).toList = fns'.toList.take (m.functions.size + 1) := by
        apply List.ext_getElem (by simp [Array.size_extract])
        intro i h1 h2; simp [Array.getElem_extract]
      rw [hE1, List.take_append_drop]
    have hCollectPrefix : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
        (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
        (∀ fn ∈ fs, ∀ op, (∃ x ∈ fn.body, HasRuntimeOpInstr op x) → op = .inc 1 true) →
        let res := fs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st
        ((∃ fn ∈ fs, ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x) →
          res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
        (¬ (∃ fn ∈ fs, ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
        (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
      have hInstrOnly : ∀ (ins : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
          (∀ op, HasRuntimeOpInstr op ins → op = .inc 1 true) →
          let res := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st ins
          (HasRuntimeOpInstr (.inc 1 true) ins →
            res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
          (¬ HasRuntimeOpInstr (.inc 1 true) ins → res.1 = st.1) ∧
          (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
        intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
        | _ _ ihI =>
            subst hSzI
            have hListOnly : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
                sizeOf xs < sizeOf ins →
                (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
                (∀ x ∈ xs, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
                let res := xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
                ((∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) →
                  res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
                (¬ (∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
                (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
              intro xs; induction xs with
              | nil => intro st _ hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
              | cons hd tl ihL =>
                  intro st hLt hStI hOnly
                  have hHd := ihI (sizeOf hd) (by simp only [List.cons.sizeOf_spec] at hLt; omega) hd rfl st hStI
                    (fun op hO => hOnly hd List.mem_cons_self op hO)
                  have hTl := ihL (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd)
                    (by simp only [List.cons.sizeOf_spec] at hLt; omega) hHd.2.2
                    (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
                  dsimp only at hHd hTl ⊢; rw [List.foldl_cons]
                  refine ⟨fun hEx => ?_, fun hNo => ?_, hTl.2.2⟩
                  · by_cases hH : HasRuntimeOpInstr (.inc 1 true) hd
                    · have hSt1 := hHd.1 hH
                      have hCont1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                        rw [hHd.2.2, hSt1]; split
                        · exact (hStI _).mp ‹_›
                        · simp
                      by_cases hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                      · rw [hTl.1 hT, hCont1]; simp [hSt1]
                      · rw [hTl.2.1 hT, hSt1]
                    · have hSt1 := hHd.2.1 hH
                      have hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                        rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                        rcases hx with rfl | hInT; exact absurd hX hH; exact ⟨x, hInT, hX⟩
                      have hContEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                        rw [Bool.eq_iff_iff, hHd.2.2, hSt1, hStI]
                      rw [hTl.1 hT, hContEq, hSt1]
                  · have hNH : ¬ HasRuntimeOpInstr (.inc 1 true) hd := fun h => hNo ⟨hd, List.mem_cons_self, h⟩
                    have hNT : ¬ (∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩
                    rw [hTl.2.1 hNT, hHd.2.1 hNH]
            intro st hStI hOnly; cases ins with
            | call t => cases t with
                | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
                | runtime op =>
                    unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                    have hEqI : op = .inc 1 true := hOnly op (by simp [HasRuntimeOpInstr]); subst hEqI
                    refine ⟨fun _ => by split <;> rfl, fun h => absurd (by simp [HasRuntimeOpInstr]) h, fun o => ?_⟩
                    split
                    · exact hStI o
                    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push,
                        List.mem_append, List.mem_singleton, hStI o]
                      exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
            | block l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                have hB := hListOnly b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                  fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
            | loop l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                have hB := hListOnly b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                  fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
            | ifElse t e =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                have hT := hListOnly t st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩))
                have hE := hListOnly e (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st) (by simp +arith) hT.2.2
                  (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩))
                refine ⟨fun h => ?_, fun h => ?_, hE.2.2⟩
                · by_cases hHT : ∃ x ∈ t, HasRuntimeOpInstr (.inc 1 true) x
                  · have h1 := hT.1 hHT
                    have hC1 : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = true := by
                      rw [hT.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                    by_cases hHE : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x
                    · rw [hE.1 hHE, hC1]; simp [h1]
                    · rw [hE.2.1 hHE, h1]
                  · have h1 := hT.2.1 hHT
                    have hHE : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x := by
                      unfold HasRuntimeOpInstr at h
                      rcases h with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                      · exact absurd ⟨x, hx, hX⟩ hHT
                      · exact ⟨x, hx, hX⟩
                    have hCEq : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                      rw [Bool.eq_iff_iff, hT.2.2, h1, hStI]
                    rw [hE.1 hHE, hCEq, h1]
                · have hNT : ¬ (∃ x ∈ t, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩)
                  have hNE : ¬ (∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩)
                  rw [hE.2.1 hNE, hT.2.1 hNT]
            | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
      have hBodyOnly : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
          (∀ x ∈ xs, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
          let res := xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
          ((∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) →
            res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
          (¬ (∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
          (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
        intro xs; induction xs with
        | nil => intro st hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
        | cons hd tl ihL =>
            intro st hStI hOnly
            have hHd := hInstrOnly hd st hStI (fun op hO => hOnly hd List.mem_cons_self op hO)
            have hTl := ihL (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd) hHd.2.2
              (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
            dsimp only at hHd hTl ⊢; rw [List.foldl_cons]
            refine ⟨fun hEx => ?_, fun hNo => ?_, hTl.2.2⟩
            · by_cases hH : HasRuntimeOpInstr (.inc 1 true) hd
              · have h1 := hHd.1 hH
                have hC1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                  rw [hHd.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                by_cases hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                · rw [hTl.1 hT, hC1]; simp [h1]
                · rw [hTl.2.1 hT, h1]
              · have h1 := hHd.2.1 hH
                have hT : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                  rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                  rcases hx with rfl | hInT; exact absurd hX hH; exact ⟨x, hInT, hX⟩
                have hCEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                  rw [Bool.eq_iff_iff, hHd.2.2, h1, hStI]
                rw [hTl.1 hT, hCEq, h1]
            · have hNH : ¬ HasRuntimeOpInstr (.inc 1 true) hd := fun h => hNo ⟨hd, List.mem_cons_self, h⟩
              have hNT : ¬ (∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩
              rw [hTl.2.1 hNT, hHd.2.1 hNH]
      intro fs; induction fs with
      | nil => intro st hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
      | cons fn tl ihF =>
          intro st hStI hOnly
          have hHd := hBodyOnly fn.body st hStI (fun x hx op hO => hOnly fn List.mem_cons_self op ⟨x, hx, hO⟩)
          have hTl := ihF (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st) hHd.2.2
            (fun g hg => hOnly g (List.mem_cons_of_mem _ hg))
          dsimp only at hHd hTl ⊢; rw [List.foldl_cons]
          refine ⟨fun hEx => ?_, fun hNo => ?_, hTl.2.2⟩
          · by_cases hH : ∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x
            · have h1 := hHd.1 hH
              have hC1 : (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = true := by
                rw [hHd.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
              by_cases hT : ∃ g ∈ tl, ∃ x ∈ g.body, HasRuntimeOpInstr (.inc 1 true) x
              · rw [hTl.1 hT, hC1]; simp [h1]
              · rw [hTl.2.1 hT, h1]
            · have h1 := hHd.2.1 hH
              have hT : ∃ g ∈ tl, ∃ x ∈ g.body, HasRuntimeOpInstr (.inc 1 true) x := by
                rcases hEx with ⟨g, hg, hG⟩; simp only [List.mem_cons] at hg
                rcases hg with rfl | hInT; exact absurd hG hH; exact ⟨g, hInT, hG⟩
              have hCEq : (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                rw [Bool.eq_iff_iff, hHd.2.2, h1, hStI]
              rw [hTl.1 hT, hCEq, h1]
          · have hNH : ¬ (∃ x ∈ fn.body, HasRuntimeOpInstr (.inc 1 true) x) := fun h => hNo ⟨fn, List.mem_cons_self, h⟩
            have hNT : ¬ (∃ g ∈ tl, ∃ x ∈ g.body, HasRuntimeOpInstr (.inc 1 true) x) := fun ⟨g, hg, hG⟩ => hNo ⟨g, List.mem_cons_of_mem _ hg, hG⟩
            rw [hTl.2.1 hNT, hHd.2.1 hNH]
    unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
    dsimp only; simp only [Array.size_empty]; rw [← Array.foldl_toList, hSplitFns, List.foldl_append]
    let stPre := (fns'.extract 0 (m.functions.size + 1)).toList.foldl
      (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state)
      (#[], Std.HashSet.emptyWithCapacity (0 + fns'.size))
    have hPreCap : stPre.1 = m.runtimeOperations.filter keep ∧ ∀ op, stPre.2.contains op = true ↔ op ∈ stPre.1.toList := by
      have hCapEq : ∀ (xs : List Function) (n1 n2 : Nat),
          let r1 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state)
            (#[], Std.HashSet.emptyWithCapacity n1)
          let r2 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state)
            (#[], Std.HashSet.emptyWithCapacity n2)
          r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) := by
        have hGen : ∀ (xs : List Function) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
            s1.1 = s2.1 →
            (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
            (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
            let r1 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) s1
            let r2 := xs.foldl (fun state fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) s2
            r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
            (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
          have hStepI : ∀ (ins : Instruction) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
              s1.1 = s2.1 →
              (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
              (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
              let r1 := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s1 ins
              let r2 := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s2 ins
              r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
              (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
            intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
            | _ _ ihI =>
                subst hSzI
                have hStepL : ∀ (l : List Instruction) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
                    sizeOf l < sizeOf ins → s1.1 = s2.1 →
                    (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
                    (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
                    let r1 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s1
                    let r2 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s2
                    r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
                    (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
                  intro l; induction l with
                  | nil => intro s1 s2 _ hE h1 h2; exact ⟨hE, h1, h2⟩
                  | cons hd tl ihL =>
                      intro s1 s2 hLt hE h1 h2; rw [List.foldl_cons, List.foldl_cons]
                      have hH := ihI (sizeOf hd) (by simp only [List.cons.sizeOf_spec] at hLt; omega) hd rfl s1 s2 hE h1 h2
                      exact ihL _ _ (by simp only [List.cons.sizeOf_spec] at hLt; omega) hH.1 hH.2.1 hH.2.2
                intro s1 s2 hE h1 h2; cases ins with
                | call t => cases t with
                    | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨hE, h1, h2⟩
                    | runtime op =>
                        unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                        have hCEq : s1.2.contains op = s2.2.contains op := by rw [Bool.eq_iff_iff, h1, h2, hE]
                        rw [hCEq]; cases hC : s2.2.contains op with
                        | true => exact ⟨hE, h1, h2⟩
                        | false =>
                            refine ⟨by simp [hE], fun o => ?_, fun o => ?_⟩
                            · simp only [Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.mem_append, List.mem_singleton, h1 o]
                              exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
                            · simp only [Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.mem_append, List.mem_singleton, h2 o]
                              exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
                | block _ b => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact hStepL b s1 s2 (by simp +arith) hE h1 h2
                | loop _ b => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact hStepL b s1 s2 (by simp +arith) hE h1 h2
                | ifElse t e =>
                    unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                    have hT := hStepL t s1 s2 (by simp +arith) hE h1 h2
                    exact hStepL e _ _ (by simp +arith) hT.1 hT.2.1 hT.2.2
                | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨hE, h1, h2⟩
          have hStepB : ∀ (l : List Instruction) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
              s1.1 = s2.1 → (∀ op, s1.2.contains op = true ↔ op ∈ s1.1.toList) →
              (∀ op, s2.2.contains op = true ↔ op ∈ s2.1.toList) →
              let r1 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s1
              let r2 := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s2
              r1.1 = r2.1 ∧ (∀ op, r1.2.contains op = true ↔ op ∈ r1.1.toList) ∧
              (∀ op, r2.2.contains op = true ↔ op ∈ r2.1.toList) := by
            intro l; induction l with
            | nil => intro s1 s2 hE h1 h2; exact ⟨hE, h1, h2⟩
            | cons hd tl ihL =>
                intro s1 s2 hE h1 h2; rw [List.foldl_cons, List.foldl_cons]
                have hH := hStepI hd s1 s2 hE h1 h2; exact ihL _ _ hH.1 hH.2.1 hH.2.2
          intro xs; induction xs with
          | nil => intro s1 s2 hE h1 h2; exact ⟨hE, h1, h2⟩
          | cons fn tl ih =>
              intro s1 s2 hE h1 h2; rw [List.foldl_cons, List.foldl_cons]
              have hH := hStepB fn.body s1 s2 hE h1 h2; exact ih _ _ hH.1 hH.2.1 hH.2.2
        intro xs n1 n2
        have h := hGen xs (#[], Std.HashSet.emptyWithCapacity n1) (#[], Std.HashSet.emptyWithCapacity n2) rfl
          (fun _ => by simp [Std.HashSet.contains_emptyWithCapacity]) (fun _ => by simp [Std.HashSet.contains_emptyWithCapacity])
        exact ⟨h.1, h.2.1⟩
      have hC := hCapEq (fns'.extract 0 (m.functions.size + 1)).toList (0 + fns'.size) (0 + (fns'.extract 0 (m.functions.size + 1)).size)
      refine ⟨?_, hC.2⟩
      rw [hC.1]
      unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom at hPreEq
      dsimp only at hPreEq; simp only [Array.size_empty] at hPreEq
      rw [← Array.foldl_toList] at hPreEq
      exact hPreEq
    have hRes := hCollectPrefix (fns'.toList.drop (m.functions.size + 1)) stPre hPreCap.2 hTailOnly
    have hNotC : stPre.2.contains (.inc 1 true) = false := by
      cases hC : stPre.2.contains (.inc 1 true)
      · rfl
      · exact absurd ((hPreCap.2 _).mp hC) (by rw [hPreCap.1]; exact hNoIncInBase)
    have hFin := hRes.1 hTailHas
    rw [hNotC] at hFin; simp only [Bool.false_eq_true, ↓reduceIte, hPreCap.1] at hFin
    exact hFin
  · have hTarget : pm.runtimeOperations.filter (fun op => (lookup op).isNone) = m.runtimeOperations.filter keep := by
      rw [hSt.rtOpsEq]; unfold plan1RtOps
      cases hE : plan1ExtraInc m stage with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hBaseEq.symm
      | true =>
          simp only [↓reduceIte]
          have hLSome : (lookup (.inc 1 true)).isNone = false := by
            cases hL : lookup (.inc 1 true) with
            | none => exact absurd ⟨hE, hL⟩ hPushInc
            | some _ => rfl
          apply Array.toList_inj.mp
          rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil, hLSome]
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          rw [← Array.toList_filter, ← hBaseEq]
    rw [hTarget]
    refine collectRuntimeOps_plan1_eq m fns' keep hSz hSk hProbeLen hProbeIdx ?_ hSt.mRtNodup
    intro i hi hGe op ⟨x, hx, hX⟩
    by_cases hLt : i < pm.functions.size
    · have hAt : fns'[i] = { pm.functions[i] with body := pm.functions[i].body.map f } := by
        dsimp only [fns']; rw [Array.getElem_append_left (by simp; exact hLt), Array.getElem_map]
      rw [hAt] at hx; dsimp only at hx
      obtain ⟨hN, y, hy, hY⟩ := (hasRuntimeOp_map_runtimeCallMap_iff lookup f hf op pm.functions[i].body).mp ⟨x, hx, hX⟩
      have hInExt : pm.functions[i] ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList := by
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        exact ⟨i - (m.functions.size + 1), by simp; omega, by simp [Array.getElem_extract]; congr 1; omega⟩
      have ⟨hEqI, _, hInPm⟩ := (hSt.newFnsMeta _ hInExt).2.2.2 op ⟨y, hy, hY⟩
      subst hEqI
      rw [hSt.rtOpsEq, mem_plan1RtOps_iff] at hInPm
      rcases hInPm with ⟨hInM, hK1⟩ | ⟨hE, _⟩
      · rw [Array.toList_filter, List.mem_filter]; exact ⟨hInM, by simp [keep, hK1, hN]⟩
      · exact absurd ⟨hE, hN⟩ hPushInc
    · have hGePm : (pm.functions.map fun fn => { fn with body := fn.body.map f }).size ≤ i := by simp; omega
      have hAt : fns'[i] = added[i - (pm.functions.map fun fn => { fn with body := fn.body.map f }).size]'(by
          simp only [fns', Array.size_append] at hi; omega) := by
        dsimp only [fns']; rw [Array.getElem_append_right hGePm]
      rw [hAt] at hx
      exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hAddNoRt _ (Array.getElem_mem_toList _) x hx) op)

end Fir.Compiler.LinkCoverageGeneral
