import Fir.Compiler.LinkCoverage.Batch1.RuntimeCalls

/-! Boolean checks for runtime operations and global accesses. -/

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

/-! ### Decidable `NoRuntimeOp` / `NoGlobalAccess` Checkers, `collectRuntimeOps` Exact Order & `batch1` Steps 1–5 -/

def noRuntimeOpBool : Instruction → Bool
  | .call (.runtime _) => false
  | .block _ b | .loop _ b => b.all noRuntimeOpBool
  | .ifElse t e => t.all noRuntimeOpBool && e.all noRuntimeOpBool
  | _ => true
termination_by i => sizeOf i
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_›
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at *
    omega

theorem noRuntimeOp_of_bool (i : Instruction) (h : noRuntimeOpBool i = true) :
    NoRuntimeOpInstr i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i with
  | _ _ ih =>
      subst hSz; unfold NoRuntimeOpInstr
      cases i with
      | call t => cases t with | declaration _ => trivial | runtime _ => unfold noRuntimeOpBool at h; cases h
      | block _ b =>
          unfold noRuntimeOpBool at h; intro y hy
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
            y (List.all_eq_true.mp h y hy) rfl
      | loop _ b =>
          unfold noRuntimeOpBool at h; intro y hy
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
            y (List.all_eq_true.mp h y hy) rfl
      | ifElse t e =>
          unfold noRuntimeOpBool at h; rw [Bool.and_eq_true] at h
          exact ⟨fun y hy => ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (List.all_eq_true.mp h.1 y hy) rfl,
            fun y hy => ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (List.all_eq_true.mp h.2 y hy) rfl⟩
      | _ => trivial

theorem noRuntimeOp_not_hasRuntimeOp (x : Instruction) (hN : NoRuntimeOpInstr x) (op : RuntimeOp) :
    ¬ HasRuntimeOpInstr op x := by
  intro hX
  induction hSz : sizeOf x using Nat.strongRecOn generalizing x with
  | _ _ ih =>
      subst hSz; unfold NoRuntimeOpInstr at hN
      cases x with
      | call t => cases t with | declaration _ => simp [HasRuntimeOpInstr] at hX | runtime _ => cases hN
      | block _ b =>
          unfold HasRuntimeOpInstr at hX; obtain ⟨y, hy, hY⟩ := hX
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.block.sizeOf_spec]; omega)
            y (hN y hy) hY rfl
      | loop _ b =>
          unfold HasRuntimeOpInstr at hX; obtain ⟨y, hy, hY⟩ := hX
          exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.loop.sizeOf_spec]; omega)
            y (hN y hy) hY rfl
      | ifElse t e =>
          unfold HasRuntimeOpInstr at hX; rcases hX with ⟨y, hy, hY⟩ | ⟨y, hy, hY⟩
          · exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (hN.1 y hy) hY rfl
          · exact ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp only [Instruction.ifElse.sizeOf_spec]; omega)
              y (hN.2 y hy) hY rfl
      | _ => simp [HasRuntimeOpInstr] at hX

def noGlobalAccessBool : Instruction → Bool
  | .globalGet _ _ | .globalSet _ _ => false
  | .block _ b | .loop _ b => b.all noGlobalAccessBool
  | .ifElse t e => t.all noGlobalAccessBool && e.all noGlobalAccessBool
  | _ => true
termination_by i => sizeOf i
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_›
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at *
    omega

theorem noCacheGlobal_of_noGlobalAccess (c : Nat) (xs : List Instruction)
    (h : xs.all noGlobalAccessBool = true) : NoCacheGlobalAccessInInstrs c xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold NoCacheGlobalAccessInInstrs; trivial
      | cons i rest =>
          rw [List.all_cons, Bool.and_eq_true] at h
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest h.2 rfl⟩
          have h1 := h.1
          cases i with
          | globalGet _ _ | globalSet _ _ => unfold noGlobalAccessBool at h1; cases h1
          | block _ b => unfold noGlobalAccessBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | loop _ b => unfold noGlobalAccessBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | ifElse t e =>
              unfold noGlobalAccessBool at h1; rw [Bool.and_eq_true] at h1
              exact ⟨ih (sizeOf t) (by simp +arith) t h1.1 rfl, ih (sizeOf e) (by simp +arith) e h1.2 rfl⟩
          | _ => trivial

def globalIndicesGeBool (c : Nat) : Instruction → Bool
  | .globalGet idx _ | .globalSet idx _ => decide (c ≤ idx)
  | .block _ b | .loop _ b => b.all (globalIndicesGeBool c)
  | .ifElse t e => t.all (globalIndicesGeBool c) && e.all (globalIndicesGeBool c)
  | _ => true
termination_by i => sizeOf i
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_›
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at *
    omega

theorem noCacheGlobal_of_globalIndicesGeBool (c : Nat) (xs : List Instruction)
    (h : xs.all (globalIndicesGeBool c) = true) : NoCacheGlobalAccessInInstrs c xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold NoCacheGlobalAccessInInstrs; trivial
      | cons i rest =>
          rw [List.all_cons, Bool.and_eq_true] at h
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest h.2 rfl⟩
          have h1 := h.1
          cases i with
          | globalGet idx _ | globalSet idx _ =>
              unfold globalIndicesGeBool at h1; exact of_decide_eq_true h1
          | block _ b => unfold globalIndicesGeBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | loop _ b => unfold globalIndicesGeBool at h1; exact ih (sizeOf b) (by simp +arith) b h1 rfl
          | ifElse t e =>
              unfold globalIndicesGeBool at h1; rw [Bool.and_eq_true] at h1
              exact ⟨ih (sizeOf t) (by simp +arith) t h1.1 rfl, ih (sizeOf e) (by simp +arith) e h1.2 rfl⟩
          | _ => trivial

theorem normRemapInstrs_cons (gMap : Nat → Nat) (i : Instruction) (rest : List Instruction) :
    normRemapInstrs gMap (i :: rest) = normRemapInstr gMap i :: normRemapInstrs gMap rest := rfl

theorem noCacheGlobal_of_normRemap (gMap : Nat → Nat) (c : Nat) (xs : List Instruction)
    (hMap : ∀ idx, c ≤ gMap idx) :
    NoCacheGlobalAccessInInstrs c (normRemapInstrs gMap xs) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold normRemapInstrs NoCacheGlobalAccessInInstrs; trivial
      | cons i rest =>
          rw [normRemapInstrs_cons]
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl⟩
          cases i with
          | globalGet idx _ | globalSet idx _ => exact hMap idx
          | block _ b => exact ih (sizeOf b) (by simp +arith) b rfl
          | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl
          | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl⟩
          | _ => trivial

theorem noRuntimeOp_of_normRemap (gMap : Nat → Nat) (xs : List Instruction)
    (h : ∀ i ∈ xs, NoRuntimeOpInstr i) :
    ∀ i ∈ normRemapInstrs gMap xs, NoRuntimeOpInstr i := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => intro _ hi; unfold normRemapInstrs at hi; cases hi
      | cons a rest =>
          intro x hx; rw [normRemapInstrs_cons, List.mem_cons] at hx
          rcases hx with rfl | hInR
          · have ha := h a List.mem_cons_self
            unfold NoRuntimeOpInstr at ha
            cases a with
            | call t => cases t with | declaration _ => unfold NoRuntimeOpInstr; trivial | runtime _ => cases ha
            | block _ b => unfold NoRuntimeOpInstr; exact ih (sizeOf b) (by simp +arith) b ha rfl
            | loop _ b => unfold NoRuntimeOpInstr; exact ih (sizeOf b) (by simp +arith) b ha rfl
            | ifElse t e =>
                unfold NoRuntimeOpInstr
                exact ⟨ih (sizeOf t) (by simp +arith) t ha.1 rfl, ih (sizeOf e) (by simp +arith) e ha.2 rfl⟩
            | _ => unfold NoRuntimeOpInstr; trivial
          · exact ih (sizeOf rest) (by simp +arith) rest (fun y hy => h y (List.mem_cons_of_mem _ hy)) rfl x hInR

theorem collectInstruction_eq_of_all_seen
    (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hSeen : ∀ op, (∃ i ∈ xs, HasRuntimeOpInstr op i) → st.2.contains op = true) :
    xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st = st := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          rw [List.foldl_cons]
          have h1 : Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st i = st := by
            cases i with
            | call t =>
                cases t with
                | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
                | runtime op =>
                    unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                    have hC := hSeen op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                    simp [hC]
            | block l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                exact ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl
            | loop l b =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                exact ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl
            | ifElse t e =>
                unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                rw [ih (sizeOf t) (by simp +arith) t
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩) rfl]
                exact ih (sizeOf e) (by simp +arith) e
                  (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩) rfl
            | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
          rw [h1]
          exact ih (sizeOf rest) (by simp +arith) rest
            (fun op ⟨j, hj, hJ⟩ => hSeen op ⟨j, List.mem_cons_of_mem _ hj, hJ⟩) rfl

theorem collectRuntimeOps_plan1_eq
    (m : Fir.Wasm.Module) (fns : Array Function) (keep : RuntimeOp → Bool)
    (hSz : m.functions.size + 1 ≤ fns.size)
    (hSk : ∀ (i : Nat) (_h1 : i < m.functions.size) (h2 : i < fns.size), fns[i].body = [])
    (hProbeLen : fns[m.functions.size].body.length = m.runtimeOperations.size)
    (hProbeIdx : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (h2 : idx < fns[m.functions.size].body.length),
      ∃ body, fns[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        (keep m.runtimeOperations[idx] = true → body = [.call (.runtime m.runtimeOperations[idx])]) ∧
        (keep m.runtimeOperations[idx] = false → ∀ i ∈ body, NoRuntimeOpInstr i))
    (hTail : ∀ (i : Nat) (hi : i < fns.size), m.functions.size + 1 ≤ i →
      ∀ op, (∃ x ∈ fns[i].body, HasRuntimeOpInstr op x) → op ∈ (m.runtimeOperations.filter keep).toList)
    (hMRtNd : m.runtimeOperations.toList.Nodup) :
    Fir.Wasm.collectRuntimeOps fns = m.runtimeOperations.filter keep := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  simp only [Array.size_empty]
  rw [← Array.foldl_toList (xs := fns)]
  have hSplit : fns.toList = (fns.toList.take m.functions.size) ++
      [fns[m.functions.size]] ++ (fns.toList.drop (m.functions.size + 1)) := by
    have hP : m.functions.size < fns.toList.length := by simp; omega
    have h1 := (List.take_append_drop m.functions.size fns.toList).symm
    have h2 : fns.toList.drop m.functions.size = fns[m.functions.size] :: fns.toList.drop (m.functions.size + 1) := by
      rw [List.drop_eq_getElem_cons hP]; rfl
    rw [h2] at h1; simpa [List.append_assoc] using h1
  rw [hSplit, List.foldl_append, List.foldl_append]
  -- 1. Skeleton prefix has empty bodies
  have hSkFold : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, f.body = []) →
      fs.foldl (fun state function => function.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro _ _; rfl
    | cons f rest ih => intro st hB; rw [List.foldl_cons, hB f List.mem_cons_self]; exact ih st (fun g hg => hB g (List.mem_cons_of_mem _ hg))
  have hSkEmpty : ∀ f ∈ fns.toList.take m.functions.size, f.body = [] := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    have hi1 : i < m.functions.size := by simp at hi; omega
    have hi2 : i < fns.size := by omega
    rw [List.getElem_take, Array.getElem_toList]; exact hSk i hi1 hi2
  rw [hSkFold _ _ hSkEmpty, List.foldl_cons, List.foldl_nil]
  -- 2. Probe body collects exact `m.runtimeOperations.filter keep`
  have hProbeFold : ∀ (k : Nat) (hk : k ≤ m.runtimeOperations.size),
      let st := (fns[m.functions.size].body.take k).foldl
        Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
        (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))
      st.1 = ((m.runtimeOperations.toList.take k).filter keep).toArray ∧
      ∀ op, st.2.contains op = true ↔ op ∈ st.1.toList := by
    intro k; induction k with
    | zero =>
        intro _; dsimp only; refine ⟨rfl, fun op => ?_⟩
        simp [Std.HashSet.contains_emptyWithCapacity]
    | succ k ih =>
        intro hk
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hkLt : k < m.runtimeOperations.size := by omega
        have hkLen : k < fns[m.functions.size].body.length := by omega
        have hTakeBody : fns[m.functions.size].body.take (k + 1) =
            fns[m.functions.size].body.take k ++ [fns[m.functions.size].body[k]] := by
          rw [List.take_succ_eq_append_getElem hkLen]
        have hTakeOps : m.runtimeOperations.toList.take (k + 1) =
            m.runtimeOperations.toList.take k ++ [m.runtimeOperations[k]] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hkLt)]; rfl
        obtain ⟨bd, hBlk, hKeepT, hKeepF⟩ := hProbeIdx k hkLt hkLen
        dsimp only at h1 h2 ⊢
        rw [hTakeBody, List.foldl_append, List.foldl_cons, List.foldl_nil, hBlk, hTakeOps, List.filter_append]
        unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
        cases hK : keep m.runtimeOperations[k] with
        | false =>
            have hNo := hKeepF hK
            have hId : bd.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                ((fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))) =
                (fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  (#[], Std.HashSet.emptyWithCapacity (0 + fns.size)) := by
              apply collectInstruction_eq_of_all_seen
              intro op ⟨x, hx, hX⟩
              exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNo x hx) op)
            rw [hId]; exact ⟨by rw [h1]; simp [hK], h2⟩
        | true =>
            rw [hKeepT hK, List.foldl_cons, List.foldl_nil]
            unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
            have hNotSeen : ((fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))).2.contains m.runtimeOperations[k] = false := by
              cases hC : ((fns[m.functions.size].body.take k).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))).2.contains m.runtimeOperations[k] with
              | false => rfl
              | true =>
                  have hIn := (h2 m.runtimeOperations[k]).mp hC
                  rw [h1, List.toList_toArray, List.mem_filter] at hIn
                  obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hIn.1
                  have hjLt : j < k := by simp at hj; omega
                  rw [List.getElem_take] at hJEq
                  have hInj := (list_nodup_iff_getElem_inj _).mp hMRtNd
                  have := hInj j k (by simp; omega) (by simp; omega) (by simpa using hJEq)
                  omega
            simp only [hNotSeen, Bool.false_eq_true, ↓reduceIte, hK, List.filter_cons, List.filter_nil]
            refine ⟨by rw [h1]; simp, fun op => ?_⟩
            rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h2 op, Array.toList_push,
              List.mem_append, List.mem_singleton]
            exact ⟨fun h => h.elim (fun hEq => Or.inr hEq.symm) Or.inl,
              fun h => h.elim Or.inr (fun hEq => Or.inl hEq.symm)⟩
  obtain ⟨hP1, hP2⟩ := hProbeFold m.runtimeOperations.size (Nat.le_refl _)
  have hTakeB : fns[m.functions.size].body.take m.runtimeOperations.size = fns[m.functions.size].body := by
    rw [← hProbeLen, List.take_length]
  rw [hTakeB] at hP1 hP2
  have hP1' : (fns[m.functions.size].body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      (#[], Std.HashSet.emptyWithCapacity (0 + fns.size))).1 = m.runtimeOperations.filter keep := by
    rw [hP1]
    have hT : m.runtimeOperations.toList.take m.runtimeOperations.size = m.runtimeOperations.toList := by
      rw [← Array.length_toList, List.take_length]
    rw [hT]; apply Array.toList_inj.mp; simp
  -- 3. Tail functions only contain ops already seen
  have hTailFold : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ fn ∈ fs, ∀ op, (∃ x ∈ fn.body, HasRuntimeOpInstr op x) → st.2.contains op = true) →
      fs.foldl (fun state function => function.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro _ _; rfl
    | cons f rest ih =>
        intro st hAll
        rw [List.foldl_cons, collectInstruction_eq_of_all_seen f.body st (hAll f List.mem_cons_self)]
        exact ih st (fun g hg => hAll g (List.mem_cons_of_mem _ hg))
  rw [hTailFold _ _ (by
    intro fn hfn op hHas
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfn
    have hj' : m.functions.size + 1 + j < fns.size := by simp at hj; omega
    rw [List.getElem_drop, Array.getElem_toList] at hHas
    have hIn := hTail (m.functions.size + 1 + j) hj' (by omega) op hHas
    exact (hP2 op).mpr (by rw [hP1']; exact hIn))]
  exact hP1'

/-- `Nat.repr` digits never contain `'_'`, and `Nat.repr` is injective on `Nat`. -/
theorem nat_toDigitsCore_digits (fuel n : Nat) (acc : List Char)
    (hAcc : ∀ c ∈ acc, '0' ≤ c ∧ c ≤ '9') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, '0' ≤ c ∧ c ≤ '9' := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ f ih =>
      unfold Nat.toDigitsCore
      have hDig : '0' ≤ Nat.digitChar (n % 10) ∧ Nat.digitChar (n % 10) ≤ '9' := by
        have hLt : n % 10 < 10 := Nat.mod_lt n (by omega)
        have hCases : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
            n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
        rcases hCases with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      by_cases h0 : n / 10 = 0
      · simp only [h0, ↓reduceIte, List.mem_cons]
        rintro c (rfl | hIn)
        · exact hDig
        · exact hAcc c hIn
      · simp only [h0, ↓reduceIte]
        exact ih (n / 10) (Nat.digitChar (n % 10) :: acc) (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hIn
          · exact hDig
          · exact hAcc c hIn)

theorem nat_repr_no_underscore (n : Nat) : '_' ∉ (Nat.repr n).toList := by
  intro hMem
  have hEq : (Nat.repr n).toList = Nat.toDigits 10 n := by
    unfold Nat.repr; exact String.toList_ofList
  rw [hEq] at hMem
  have hRng := nat_toDigitsCore_digits (n + 1) n [] (fun _ h => by cases h) '_' hMem
  exact absurd hRng (by decide)

theorem list_append_split_sep {α : Type} [DecidableEq α] (sep : α)
    (a1 a2 b1 b2 : List α) (h1 : sep ∉ a1) (h2 : sep ∉ a2)
    (hEq : a1 ++ sep :: b1 = a2 ++ sep :: b2) : a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
      cases a2 with
      | nil => simp only [List.nil_append, List.cons.injEq] at hEq; exact ⟨rfl, hEq.2⟩
      | cons x xs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
          exact absurd (hEq.1 ▸ List.mem_cons_self) h2
  | cons x xs ih =>
      cases a2 with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
          exact absurd (hEq.1.symm ▸ List.mem_cons_self) h1
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have ⟨hXs, hBs⟩ := ih ys (fun h => h1 (List.mem_cons_of_mem _ h))
            (fun h => h2 (List.mem_cons_of_mem _ h)) hEq.2
          exact ⟨by rw [hEq.1, hXs], hBs⟩

theorem nat_repr_inj (a b : Nat) (h : Nat.repr a = Nat.repr b) : a = b := by
  have hParse : ∀ (fuel n : Nat) (acc : List Char), n < fuel →
      (Nat.toDigitsCore 10 fuel n acc).foldl (fun v c => v * 10 + (c.toNat - '0'.toNat)) 0 =
        acc.foldl (fun v c => v * 10 + (c.toNat - '0'.toNat)) n := by
    intro fuel; induction fuel with
    | zero => intro _ _ hLt; omega
    | succ f ih =>
        intro n acc hLt
        unfold Nat.toDigitsCore
        have hDigVal : (Nat.digitChar (n % 10)).toNat - '0'.toNat = n % 10 := by
          have hM : n % 10 < 10 := Nat.mod_lt n (by omega)
          have hC : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
              n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
          rcases hC with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
        by_cases h0 : n / 10 = 0
        · simp only [h0, ↓reduceIte, List.foldl_cons, Nat.zero_mul, Nat.zero_add, hDigVal]
          have hEqN : n % 10 = n := Nat.mod_eq_of_lt (by omega)
          rw [hEqN]
        · simp only [h0, ↓reduceIte]
          rw [ih (n / 10) (Nat.digitChar (n % 10) :: acc) (by omega), List.foldl_cons, hDigVal]
          have hDivMod : n / 10 * 10 + n % 10 = n := by omega
          rw [hDivMod]
  have h1 := hParse (a + 1) a [] (Nat.lt_succ_self a)
  have h2 := hParse (b + 1) b [] (Nat.lt_succ_self b)
  have hL : (Nat.repr a).toList = (Nat.repr b).toList := congrArg String.toList h
  have hEqA : (Nat.repr a).toList = Nat.toDigits 10 a := by unfold Nat.repr; exact String.toList_ofList
  have hEqB : (Nat.repr b).toList = Nat.toDigits 10 b := by unfold Nat.repr; exact String.toList_ofList
  rw [hEqA, hEqB] at hL
  unfold Nat.toDigits at hL
  have hF := congrArg (List.foldl (fun v c => v * 10 + (c.toNat - '0'.toNat)) 0) hL
  rw [h1, h2] at hF
  exact hF

theorem noGlobalAccessBool_normRemap (gMap : Nat → Nat) (i : Instruction) :
    noGlobalAccessBool (normRemapInstr gMap i) = noGlobalAccessBool i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i with
  | _ _ ih =>
      subst hSz
      cases i with
      | block _ b =>
          unfold normRemapInstr noGlobalAccessBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noGlobalAccessBool (normRemapInstr gMap x) = noGlobalAccessBool x) →
              (normRemapInstrs gMap l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.block.sizeOf_spec]; omega) x rfl)
      | loop _ b =>
          unfold normRemapInstr noGlobalAccessBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noGlobalAccessBool (normRemapInstr gMap x) = noGlobalAccessBool x) →
              (normRemapInstrs gMap l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.loop.sizeOf_spec]; omega) x rfl)
      | ifElse t e =>
          unfold normRemapInstr noGlobalAccessBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noGlobalAccessBool (normRemapInstr gMap x) = noGlobalAccessBool x) →
              (normRemapInstrs gMap l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          rw [hGo t (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl),
            hGo e (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl)]
      | _ => unfold normRemapInstr noGlobalAccessBool; rfl

theorem noRuntimeOpBool_normRemap (gMap : Nat → Nat) (i : Instruction) :
    noRuntimeOpBool (normRemapInstr gMap i) = noRuntimeOpBool i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i with
  | _ _ ih =>
      subst hSz
      cases i with
      | call t => cases t <;> (unfold normRemapInstr noRuntimeOpBool; rfl)
      | block _ b =>
          unfold normRemapInstr noRuntimeOpBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noRuntimeOpBool (normRemapInstr gMap x) = noRuntimeOpBool x) →
              (normRemapInstrs gMap l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.block.sizeOf_spec]; omega) x rfl)
      | loop _ b =>
          unfold normRemapInstr noRuntimeOpBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noRuntimeOpBool (normRemapInstr gMap x) = noRuntimeOpBool x) →
              (normRemapInstrs gMap l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          exact hGo b (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.loop.sizeOf_spec]; omega) x rfl)
      | ifElse t e =>
          unfold normRemapInstr noRuntimeOpBool
          have hGo : ∀ (l : List Instruction), (∀ x ∈ l, noRuntimeOpBool (normRemapInstr gMap x) = noRuntimeOpBool x) →
              (normRemapInstrs gMap l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ihl =>
                intro ha; rw [normRemapInstrs_cons, List.all_cons, List.all_cons, ha a List.mem_cons_self,
                  ihl (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          rw [hGo t (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl),
            hGo e (fun x hx => ih (sizeOf x) (by have := List.sizeOf_lt_of_mem hx; simp only [Instruction.ifElse.sizeOf_spec]; omega) x rfl)]
      | _ => unfold normRemapInstr noRuntimeOpBool; rfl

theorem noGlobalAccess_of_normRemap_eq (gMap : Nat → Nat) (xs ys : List Instruction)
    (hEq : normRemapInstrs id xs = normRemapInstrs gMap ys) (hY : ys.all noGlobalAccessBool = true) :
    xs.all noGlobalAccessBool = true := by
  have hAll : ∀ (g : Nat → Nat) (l : List Instruction),
      (normRemapInstrs g l).all noGlobalAccessBool = l.all noGlobalAccessBool := by
    intro g l; induction l with
    | nil => rfl
    | cons a tl ih => rw [normRemapInstrs_cons, List.all_cons, List.all_cons, noGlobalAccessBool_normRemap, ih]
  rw [← hAll id xs, hEq, hAll gMap ys]; exact hY

theorem noRuntimeOp_of_normRemap_eq (gMap : Nat → Nat) (xs ys : List Instruction)
    (hEq : normRemapInstrs id xs = normRemapInstrs gMap ys) (hY : ys.all noRuntimeOpBool = true) :
    xs.all noRuntimeOpBool = true := by
  have hAll : ∀ (g : Nat → Nat) (l : List Instruction),
      (normRemapInstrs g l).all noRuntimeOpBool = l.all noRuntimeOpBool := by
    intro g l; induction l with
    | nil => rfl
    | cons a tl ih => rw [normRemapInstrs_cons, List.all_cons, List.all_cons, noRuntimeOpBool_normRemap, ih]
  rw [← hAll id xs, hEq, hAll gMap ys]; exact hY

theorem noCacheGlobal_of_normRemap_eq (gMap : Nat → Nat) (c : Nat) (xs ys : List Instruction)
    (hEq : normRemapInstrs id xs = normRemapInstrs gMap ys) (hMap : ∀ idx, c ≤ gMap idx) :
    NoCacheGlobalAccessInInstrs c xs := by
  have hId : ∀ (l : List Instruction),
      NoCacheGlobalAccessInInstrs c (normRemapInstrs id l) → NoCacheGlobalAccessInInstrs c l := by
    intro l
    induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ _ ih =>
        subst hSz; cases l with
        | nil => intro _; unfold NoCacheGlobalAccessInInstrs; trivial
        | cons a rest =>
            rw [normRemapInstrs_cons]; intro hN
            unfold NoCacheGlobalAccessInInstrs at hN ⊢
            refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hN.2⟩
            cases a with
            | globalGet _ _ | globalSet _ _ => exact hN.1
            | block _ b => exact ih (sizeOf b) (by simp +arith) b rfl hN.1
            | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hN.1
            | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hN.1.1, ih (sizeOf e) (by simp +arith) e rfl hN.1.2⟩
            | _ => trivial
  exact hId xs (hEq ▸ noCacheGlobal_of_normRemap gMap c ys hMap)

theorem readProjectionName?_inj (op1 op2 : RuntimeOp) (nm : Name)
    (h1 : ResidentRuntime.readProjectionName? op1 = some nm)
    (h2 : ResidentRuntime.readProjectionName? op2 = some nm) :
    op1 = op2 := by
  cases op1 with
  | objectProj i1 r1 =>
      unfold ResidentRuntime.readProjectionName? at h1
      dsimp only [RuntimeOp.constructorAccess] at h1
      cases hs1 : rrObjProjSuffix? r1 with
      | none => simp [hs1] at h1
      | some s1 =>
          simp only [hs1, Option.map_some, Option.some.injEq] at h1
          cases op2 with
          | objectProj i2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrObjProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hEq := h1.trans h2.symm
                  unfold Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg String.toList hStr
                  simp only [toString, id_eq, String.toList_append] at hL
                  have hDrop := congrArg (List.drop 10) hL
                  have hSp : (Nat.repr i1).toList ++ '_' :: s1.toList = (Nat.repr i2).toList ++ '_' :: s2.toList := by
                    simpa [List.append_assoc, Nat.repr] using hDrop
                  have ⟨hI, hS⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore i1) (nat_repr_no_underscore i2) hSp
                  have hIEq : i1 = i2 := nat_repr_inj i1 i2 (by rw [← String.ofList_toList (s := Nat.repr i1), ← String.ofList_toList (s := Nat.repr i2), hI])
                  have hSEq : s1 = s2 := by rw [← String.ofList_toList (s := s1), ← String.ofList_toList (s := s2), hS]
                  subst hIEq; subst hSEq
                  cases r1 <;> cases r2 <;> simp [rrObjProjSuffix?] at hs1 hs2 <;> try rfl
                  all_goals (rw [← hs1] at hs2; contradiction)
          | usizeProj i2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
          | scalarProj w2 b2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrScalarProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hEq := h1.trans h2.symm
                  unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg (fun s => (s.toList)[4]?) hStr
                  simp [toString, id_eq, String.toList_append] at hL
          | _ => simp [ResidentRuntime.readProjectionName?] at h2
  | usizeProj i1 =>
      unfold ResidentRuntime.readProjectionName? at h1
      simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h1
      cases op2 with
      | objectProj i2 r2 =>
          unfold ResidentRuntime.readProjectionName? at h2
          dsimp only [RuntimeOp.constructorAccess] at h2
          cases hs2 : rrObjProjSuffix? r2 with
          | none => simp [hs2] at h2
          | some s2 =>
              simp only [hs2, Option.map_some, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
      | usizeProj i2 =>
          unfold ResidentRuntime.readProjectionName? at h2
          simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h2
          have hEq := h1.trans h2.symm
          unfold Name.mkSimple at hEq; injection hEq with _ hStr
          have hL := congrArg String.toList hStr
          simp only [toString, id_eq, String.toList_append] at hL
          have hDrop := congrArg (List.drop 10) hL
          have hR : (Nat.repr i1).toList = (Nat.repr i2).toList := by simpa [Nat.repr] using hDrop
          have hIEq : i1 = i2 := nat_repr_inj i1 i2 (by rw [← String.ofList_toList (s := Nat.repr i1), ← String.ofList_toList (s := Nat.repr i2), hR])
          subst hIEq; rfl
      | scalarProj w2 b2 r2 =>
          unfold ResidentRuntime.readProjectionName? at h2
          dsimp only [RuntimeOp.constructorAccess] at h2
          cases hs2 : rrScalarProjSuffix? r2 with
          | none => simp [hs2] at h2
          | some s2 =>
              simp only [hs2, Option.map_some, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
      | _ => simp [ResidentRuntime.readProjectionName?] at h2
  | scalarProj w1 b1 r1 =>
      unfold ResidentRuntime.readProjectionName? at h1
      dsimp only [RuntimeOp.constructorAccess] at h1
      cases hs1 : rrScalarProjSuffix? r1 with
      | none => simp [hs1] at h1
      | some s1 =>
          simp only [hs1, Option.map_some, Option.some.injEq] at h1
          cases op2 with
          | objectProj i2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrObjProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hEq := h1.trans h2.symm
                  unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg (fun s => (s.toList)[4]?) hStr
                  simp [toString, id_eq, String.toList_append] at hL
          | usizeProj i2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              simp only [RuntimeOp.constructorAccess, Option.some.injEq] at h2
              have hEq := h1.trans h2.symm
              unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
              have hL := congrArg (fun s => (s.toList)[4]?) hStr
              simp [toString, id_eq, String.toList_append] at hL
          | scalarProj w2 b2 r2 =>
              unfold ResidentRuntime.readProjectionName? at h2
              dsimp only [RuntimeOp.constructorAccess] at h2
              cases hs2 : rrScalarProjSuffix? r2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs2, Option.map_some, Option.some.injEq] at h2
                  have hNoU1 : '_' ∉ s1.toList := by cases r1 <;> simp [rrScalarProjSuffix?] at hs1 <;> subst hs1 <;> decide
                  have hNoU2 : '_' ∉ s2.toList := by cases r2 <;> simp [rrScalarProjSuffix?] at hs2 <;> subst hs2 <;> decide
                  have hEq := h1.trans h2.symm
                  unfold ResidentRuntime.scalarReadName Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg String.toList hStr
                  simp only [toString, id_eq, String.toList_append] at hL
                  have hDrop := congrArg (List.drop 10) hL
                  have hSp1 : s1.toList ++ '_' :: ((Nat.repr w1).toList ++ '_' :: (Nat.repr b1).toList) =
                      s2.toList ++ '_' :: ((Nat.repr w2).toList ++ '_' :: (Nat.repr b2).toList) := by
                    simpa [List.append_assoc, Nat.repr] using hDrop
                  have ⟨hS, hRest⟩ := list_append_split_sep '_' _ _ _ _ hNoU1 hNoU2 hSp1
                  have ⟨hW, hB⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore w1) (nat_repr_no_underscore w2) hRest
                  have hSEq : s1 = s2 := by rw [← String.ofList_toList (s := s1), ← String.ofList_toList (s := s2), hS]
                  have hWEq : w1 = w2 := nat_repr_inj w1 w2 (by rw [← String.ofList_toList (s := Nat.repr w1), ← String.ofList_toList (s := Nat.repr w2), hW])
                  have hBEq : b1 = b2 := nat_repr_inj b1 b2 (by rw [← String.ofList_toList (s := Nat.repr b1), ← String.ofList_toList (s := Nat.repr b2), hB])
                  subst hSEq; subst hWEq; subst hBEq
                  cases r1 <;> cases r2 <;> simp [rrScalarProjSuffix?] at hs1 hs2 <;> try rfl
                  all_goals (rw [← hs1] at hs2; contradiction)
          | _ => simp [ResidentRuntime.readProjectionName?] at h2
  | _ => simp [ResidentRuntime.readProjectionName?] at h1

theorem list_mapM_ok_of_forall {α β ε : Type} (f : α → Except ε β)
    (P : α → β → Prop) (xs : List α)
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y ∧ P x y) :
    ∃ ys, xs.mapM f = .ok ys ∧ ys.length = xs.length ∧
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), P xs[i] ys[i] := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, fun i h1 _ => by simp at h1⟩
  | cons a tl ih =>
      obtain ⟨b, hb, hP⟩ := h a List.mem_cons_self
      obtain ⟨bs, hbs, hLen, hIdx⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨b :: bs, ?_, by simp [hLen], fun i h1 h2 => ?_⟩
      · rw [List.mapM_cons, hb]; simp only [Bind.bind, Except.bind, hbs, pure, Except.pure]
      · cases i with
        | zero => exact hP
        | succ k => exact hIdx k (by simpa using h1) (by simpa using h2)

theorem array_mapM_eq_ok_of_forall {ε α β : Type} (xs : Array α) (ys : Array β)
    (f : α → Except ε β)
    (hSz : xs.size = ys.size)
    (hElem : ∀ (i : Nat) (h1 : i < xs.size) (h2 : i < ys.size), f xs[i] = .ok ys[i]) :
    xs.mapM f = .ok ys := by
  rw [Array.mapM_eq_mapM_toList]
  have hGo : ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), f l1[i] = .ok l2[i]) →
      l1.mapM f = .ok l2 := by
    intro l1; induction l1 with
    | nil => intro l2 hL _; cases l2 with | nil => rfl | cons _ _ => simp at hL
    | cons a t1 ih =>
        intro l2 hL hE; cases l2 with
        | nil => simp at hL
        | cons b t2 =>
            have h0 : f a = .ok b := hE 0 (by simp) (by simp)
            rw [List.mapM_cons, h0]
            simp only [Bind.bind, Except.bind, ih t2 (by simpa using hL) (fun i h1 h2 => hE (i + 1) (by simpa using h1) (by simpa using h2)), pure, Except.pure]
  rw [hGo xs.toList ys.toList (by simpa using hSz) (fun i h1 h2 => by simpa using hElem i h1 h2)]
  simp [Functor.map, Except.map]

/-! ### Part 5.3c (continued): Shared Step Helpers & Steps 6–14 (`batch1`) -/

theorem abiWellFormed_of_validateOperations (ops : List RuntimeOp) (idx : Nat)
    (h : validateOperations ops idx = .ok ()) :
    ∀ op ∈ ops, op.abiWellFormed = true := by
  induction ops generalizing idx with
  | nil => intro _ hIn; cases hIn
  | cons op tl ih =>
      unfold validateOperations at h
      cases hWf : op.abiWellFormed with
      | false => simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
          simp only [hWf, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at h
          cases hCl : op.isClosure with
          | true => simp [hCl, throw, throwThe, MonadExceptOf.throw] at h
          | false =>
              simp only [hCl, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
              intro x hx; rcases List.mem_cons.mp hx with rfl | hTl
              · exact hWf
              · exact ih (idx + 1) h x hTl

theorem mkSimple_prefix_ord_inj (p : String) (a b : Nat)
    (h : Name.mkSimple (p ++ toString a) = Name.mkSimple (p ++ toString b)) : a = b := by
  unfold Name.mkSimple at h; injection h with _ hStr
  have hL := congrArg String.toList hStr
  simp only [String.toList_append] at hL
  have hR := List.append_cancel_left hL
  exact nat_repr_inj a b (by
    change Nat.repr a = Nat.repr b
    rw [← String.ofList_toList (s := Nat.repr a), ← String.ofList_toList (s := Nat.repr b)]
    simpa [toString] using congrArg String.ofList hR)

theorem foldl_addUnique_props (ns : List Name) (exps : Array Name)
    (hNd : firstDuplicateIndexed? exps = none) :
    firstDuplicateIndexed? (ns.foldl Fir.Wasm.addUnique exps) = none ∧
    ∀ e, e ∈ (ns.foldl Fir.Wasm.addUnique exps).toList ↔ e ∈ exps.toList ∨ e ∈ ns := by
  induction ns generalizing exps with
  | nil => exact ⟨hNd, fun e => by simp⟩
  | cons nm tl ih =>
      rw [List.foldl_cons]
      have hNd1 : firstDuplicateIndexed? (Fir.Wasm.addUnique exps nm) = none :=
        firstDuplicateIndexed?_none_of_nodup_poly _
          (addUnique_nodup exps nm (firstDuplicateIndexed?_none_nodup _ hNd))
      obtain ⟨hR, hMem⟩ := ih (Fir.Wasm.addUnique exps nm) hNd1
      refine ⟨hR, fun e => ?_⟩
      rw [hMem e, addUnique_mem_iff, List.mem_cons]
      constructor
      · rintro ((hE | rfl) | hT)
        · exact Or.inl hE
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hT)
      · rintro (hE | (rfl | hT))
        · exact Or.inl (Or.inl hE)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hT

theorem foldlM_push_distinct_ok {α ε : Type}
    (bs : List α) (getNm : α → Name) (getFn : α → Function)
    (install : Array Function → α → Except ε (Array Function))
    (hInst : ∀ (fns : Array Function) (b : α),
      fns.any (·.name == getNm b) = false → install fns b = .ok (fns.push (getFn b)))
    (baseFns : Array Function)
    (hFnNm : ∀ b ∈ bs, (getFn b).name = getNm b)
    (hNd : (bs.map getNm).Nodup)
    (hFresh : ∀ b ∈ bs, baseFns.any (·.name == getNm b) = false) :
    bs.foldlM install baseFns = .ok (baseFns ++ (bs.map getFn).toArray) := by
  induction bs generalizing baseFns with
  | nil => simp [pure, Except.pure]
  | cons b tl ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rw [List.foldlM_cons, hInst baseFns b (hFresh b List.mem_cons_self)]
      simp only [Bind.bind, Except.bind]
      have hFresh' : ∀ x ∈ tl, (baseFns.push (getFn b)).any (·.name == getNm x) = false := by
        intro x hx
        rw [← Array.any_toList, Array.toList_push, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false, Array.any_toList, hFresh x (List.mem_cons_of_mem _ hx), Bool.false_or,
          hFnNm b List.mem_cons_self]
        cases hEq : (getNm b == getNm x) with
        | false => rfl
        | true =>
            have hE := beq_iff_eq.mp hEq
            exact absurd (hE ▸ List.mem_map.mpr ⟨x, hx, rfl⟩) hNd.1
      rw [ih (baseFns.push (getFn b)) (fun x hx => hFnNm x (List.mem_cons_of_mem _ hx)) hNd.2 hFresh']
      congr 1; apply Array.toList_inj.mp; simp [Array.toList_push]

theorem closureProjectionName?_inj (op1 op2 : RuntimeOp) (nm : Name)
    (h1 : ResidentRuntime.closureProjectionName? op1 = some nm)
    (h2 : ResidentRuntime.closureProjectionName? op2 = some nm) :
    ResidentRuntime.closureProjectionCoordinate? op1 =
    ResidentRuntime.closureProjectionCoordinate? op2 := by
  unfold ResidentRuntime.closureProjectionName? at h1 h2
  cases hc1 : ResidentRuntime.closureProjectionCoordinate? op1 with
  | none => simp [hc1] at h1
  | some p1 =>
      rcases p1 with ⟨i1, k1⟩
      cases hc2 : ResidentRuntime.closureProjectionCoordinate? op2 with
      | none => simp [hc2] at h2
      | some p2 =>
          rcases p2 with ⟨i2, k2⟩
          simp only [hc1, hc2] at h1 h2
          cases hs1 : rrClosureProjSuffix? k1 with
          | none => simp [hs1] at h1
          | some s1 =>
              cases hs2 : rrClosureProjSuffix? k2 with
              | none => simp [hs2] at h2
              | some s2 =>
                  simp only [hs1, hs2, Bind.bind, Option.bind, pure, Pure.pure, Option.some.injEq] at h1 h2
                  have hEq := h1.trans h2.symm
                  unfold Name.mkSimple at hEq; injection hEq with _ hStr
                  have hL := congrArg String.toList hStr
                  simp only [toString, id_eq, String.toList_append] at hL
                  have hDrop := congrArg (List.drop 10) hL
                  have hSp : (Nat.repr i1).toList ++ '_' :: s1.toList = (Nat.repr i2).toList ++ '_' :: s2.toList := by
                    simpa [List.append_assoc, Nat.repr] using hDrop
                  have ⟨hI, hS⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore i1) (nat_repr_no_underscore i2) hSp
                  have hIEq : i1 = i2 := nat_repr_inj i1 i2 (by rw [← String.ofList_toList (s := Nat.repr i1), ← String.ofList_toList (s := Nat.repr i2), hI])
                  have hSEq : s1 = s2 := by rw [← String.ofList_toList (s := s1), ← String.ofList_toList (s := s2), hS]
                  subst hIEq; subst hSEq
                  have hKEq : k1 = k2 := by
                    cases k1 <;> cases k2 <;> unfold rrClosureProjSuffix? at hs1 hs2 <;> simp at hs1 hs2 <;> try rfl
                    all_goals (rw [← hs1] at hs2; exact absurd hs2 (by decide))
                  subst hKEq; rfl

theorem closureMatchName?_inj (dispatch : Array Name) (op1 op2 : RuntimeOp) (nm : Name)
    (h1 : ResidentRuntime.closureMatchName? dispatch op1 = some nm)
    (h2 : ResidentRuntime.closureMatchName? dispatch op2 = some nm) :
    ResidentRuntime.closureMatchCoordinate? dispatch op1 =
    ResidentRuntime.closureMatchCoordinate? dispatch op2 := by
  unfold ResidentRuntime.closureMatchName? at h1 h2
  cases hc1 : ResidentRuntime.closureMatchCoordinate? dispatch op1 with
  | none => simp [hc1] at h1
  | some p1 =>
      rcases p1 with ⟨t1, a1, f1⟩
      cases hc2 : ResidentRuntime.closureMatchCoordinate? dispatch op2 with
      | none => simp [hc2] at h2
      | some p2 =>
          rcases p2 with ⟨t2, a2, f2⟩
          simp only [hc1, hc2, Option.map_some, Option.some.injEq] at h1 h2
          have hEq := h1.trans h2.symm
          unfold Name.mkSimple at hEq; injection hEq with _ hStr
          have hL := congrArg String.toList hStr
          simp only [toString, id_eq, String.toList_append] at hL
          have hDrop := congrArg (List.drop 11) hL
          have hSp : (Nat.repr t1).toList ++ '_' :: ((Nat.repr a1).toList ++ '_' :: (Nat.repr f1).toList) =
              (Nat.repr t2).toList ++ '_' :: ((Nat.repr a2).toList ++ '_' :: (Nat.repr f2).toList) := by
            simpa [List.append_assoc, Nat.repr] using hDrop
          have ⟨hT, hRest⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore t1) (nat_repr_no_underscore t2) hSp
          have ⟨hA, hF⟩ := list_append_split_sep '_' _ _ _ _ (nat_repr_no_underscore a1) (nat_repr_no_underscore a2) hRest
          have hTEq : t1 = t2 := nat_repr_inj t1 t2 (by rw [← String.ofList_toList (s := Nat.repr t1), ← String.ofList_toList (s := Nat.repr t2), hT])
          have hAEq : a1 = a2 := nat_repr_inj a1 a2 (by rw [← String.ofList_toList (s := Nat.repr a1), ← String.ofList_toList (s := Nat.repr a2), hA])
          have hFEq : f1 = f2 := nat_repr_inj f1 f2 (by rw [← String.ofList_toList (s := Nat.repr f1), ← String.ofList_toList (s := Nat.repr f2), hF])
          subst hTEq; subst hAEq; subst hFEq; rfl

theorem noCacheGlobal_append (c : Nat) (xs ys : List Instruction)
    (hx : NoCacheGlobalAccessInInstrs c xs) (hy : NoCacheGlobalAccessInInstrs c ys) :
    NoCacheGlobalAccessInInstrs c (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
      unfold NoCacheGlobalAccessInInstrs at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

theorem noCacheGlobal_flatMap {α : Type} (c : Nat) (f : α → List Instruction) (xs : List α)
    (h : ∀ x ∈ xs, NoCacheGlobalAccessInInstrs c (f x)) :
    NoCacheGlobalAccessInInstrs c (xs.flatMap f) := by
  induction xs with
  | nil => unfold NoCacheGlobalAccessInInstrs; trivial
  | cons a tl ih =>
      rw [List.flatMap_cons]
      exact noCacheGlobal_append c _ _ (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem noRuntimeOp_append (xs ys : List Instruction)
    (hx : ∀ i ∈ xs, NoRuntimeOpInstr i) (hy : ∀ i ∈ ys, NoRuntimeOpInstr i) :
    ∀ i ∈ xs ++ ys, NoRuntimeOpInstr i := by
  intro i hi; rcases List.mem_append.mp hi with h1 | h2
  · exact hx i h1
  · exact hy i h2

theorem noRuntimeOp_flatMap {α : Type} (f : α → List Instruction) (xs : List α)
    (h : ∀ x ∈ xs, ∀ i ∈ f x, NoRuntimeOpInstr i) :
    ∀ i ∈ xs.flatMap f, NoRuntimeOpInstr i := by
  intro i hi; obtain ⟨x, hx, hI⟩ := List.mem_flatMap.mp hi; exact h x hx i hI

/-! ### Part 5.3c (continued): Steps 8–14 (`constructors`..`tagSetters`) & `plan1_ok_of_core_linkable` -/

theorem noCacheGlobal_and_noRt_rctor (c ord : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : ResidentConstructor.constructorFunction ord op = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  cases op with
  | allocCtor info fields res =>
      unfold ResidentConstructor.constructorFunction at hFn
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
      split at hFn
      · split at hFn
        · split at hFn
          · cases hW : rctorCheckedWord _ _ with
            | error _ => rw [hW] at hFn; cases hFn
            | ok enc =>
                rw [hW] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                exact ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                  fun i hi => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                    rcases hi with rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
          · cases hFn
        · cases hW1 : rctorCheckedWord _ _ with
          | error _ => rw [hW1] at hFn; cases hFn
          | ok ab =>
              rw [hW1] at hFn; dsimp only at hFn
              cases hW2 : rctorCheckedWord _ info.cidx with
              | error _ => rw [hW2] at hFn; cases hFn
              | ok _ =>
                  rw [hW2] at hFn; dsimp only at hFn
                  cases hW3 : rctorCheckedWord _ info.size with
                  | error _ => rw [hW3] at hFn; cases hFn
                  | ok _ =>
                      rw [hW3] at hFn; dsimp only at hFn
                      cases hW4 : rctorCheckedWord _ info.usize with
                      | error _ => rw [hW4] at hFn; cases hFn
                      | ok _ =>
                          rw [hW4] at hFn; dsimp only at hFn
                          cases hW5 : rctorCheckedWord _ info.ssize with
                          | error _ => rw [hW5] at hFn; cases hFn
                          | ok _ =>
                              rw [hW5] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                              have hPre : NoCacheGlobalAccessInInstrs c
                                  [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rctorAddressLocal] ∧
                                  ∀ i ∈ [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rctorAddressLocal], NoRuntimeOpInstr i :=
                                ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                                  fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
                              have hZero : NoCacheGlobalAccessInInstrs c (rctorZeroUnwritten (Concrete.ConstructorLayout.ofInfo info)) ∧
                                  ∀ i ∈ rctorZeroUnwritten (Concrete.ConstructorLayout.ofInfo info), NoRuntimeOpInstr i :=
                                ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [rctorStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                                  noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                                    unfold rctorStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                              have hHdr : NoCacheGlobalAccessInInstrs c (rctorHeaderStores info ab) ∧
                                  ∀ i ∈ rctorHeaderStores info ab, NoRuntimeOpInstr i :=
                                ⟨by unfold rctorHeaderStores rctorStore32; repeat (first | apply noCacheGlobal_append | (unfold NoCacheGlobalAccessInInstrs; constructor <;> try trivial)),
                                  fun i hi => by
                                    unfold rctorHeaderStores rctorStore32 at hi
                                    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                                      (unfold NoRuntimeOpInstr; trivial)⟩
                              have hFlds : NoCacheGlobalAccessInInstrs c (rctorFieldStores fields) ∧
                                  ∀ i ∈ rctorFieldStores fields, NoRuntimeOpInstr i :=
                                ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [rctorStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                                  noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                                    unfold rctorStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                              have hRes : NoCacheGlobalAccessInInstrs c (rctorTypedAddrRes res) ∧
                                  ∀ i ∈ rctorTypedAddrRes res, NoRuntimeOpInstr i :=
                                ⟨by simp only [rctorTypedAddrRes, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                                  fun i hi => by
                                    unfold rctorTypedAddrRes at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                                    rcases hi with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
                              exact ⟨noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hPre.1 hZero.1) hHdr.1) hFlds.1) hRes.1,
                                noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ hPre.2 hZero.2) hHdr.2) hFlds.2) hRes.2⟩
      · cases hFn
  | _ => unfold ResidentConstructor.constructorFunction at hFn; cases hFn

/-- Reusable step driver for `zipIdx`-indexed ordinal families (`.constructors`, `.immediateNaturals`,
`.setters`, `.tagSetters`). -/
theorem plan1_step_zipIdx_names_spec
    {α : Type} (ops : Array RuntimeOp) (bs : Array α)
    (getOp : α → RuntimeOp) (getNm : α → Name)
    (hLen : bs.size = ops.size)
    (hIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bs.size), getOp bs[i] = ops[i])
    (hOpsNd : ops.toList.Nodup) :
    let names := bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size) fun m b => m.insert (getOp b) (getNm b)
    (∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bs.size), names.get? ops[i] = some (getNm bs[i])) ∧
    (∀ op, op ∉ ops.toList → names.get? op = none) := by
  intro names
  let pairs := bs.toList.map fun b => (getOp b, getNm b)
  have hFoldEq : names = pairs.foldl (fun acc p => acc.insert p.1 p.2) (Std.HashMap.emptyWithCapacity bs.size) := by
    dsimp only [names, pairs]; rw [← Array.foldl_toList, List.foldl_map]
  rw [hFoldEq]
  have hCons : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2 := by
    intro p hp q hq hEq
    obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hq
    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hb1
    obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hb2
    have h1 : i1 < ops.size := by simp at hi1; omega
    have h2 : i2 < ops.size := by simp at hi2; omega
    simp only [Array.getElem_toList] at hEq ⊢
    rw [hIdx i1 h1 hi1, hIdx i2 h2 hi2] at hEq
    have hIEq : i1 = i2 := (list_nodup_iff_getElem_inj ops.toList).mp hOpsNd i1 i2 (by simpa using h1) (by simpa using h2) (by simpa using hEq)
    subst hIEq; rfl
  have hC := hashMap_get?_foldl_insert_consistent pairs (Std.HashMap.emptyWithCapacity bs.size) hCons
  constructor
  · intro i h1 h2
    rw [← hIdx i h1 h2]
    exact hC.1 (getOp bs[i], getNm bs[i]) (List.mem_map.mpr ⟨bs[i], Array.getElem_mem_toList h2, rfl⟩)
  · intro op hNot
    rw [hC.2 op (by
      intro p hp; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have h1 : i < ops.size := by simp at hi; omega
      simp only [Array.getElem_toList, hIdx i h1 hi]
      intro hEq; subst hEq; exact hNot (Array.getElem_mem_toList h1))]
    simp

end Fir.Compiler.LinkCoverageGeneral
