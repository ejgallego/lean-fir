import Batteries.Tactic.OpenPrivate
import FirTalos.HostedClosureRows

/-!
# The rows of the apply functions

`apply_n` has a row for every closure target and every number of captures that
leaves a parameter open.

- `applyCandidateAt_eq`: the code of the row. It loads the captures, passes the
  arguments that the target takes, makes one call and stores the result.
- `apply_row`: a row that tests for a function of the program is the row of
  this function.
- `apply_row_mem`: every boxed closure target has its rows.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Lean.Compiler Fir.LeanIR
open Fir.Wasm FirTalos.Correctness

variable {program : ImpureProgram} {targets : Array Spec.Decl} {d : Spec.Decl} {n fixed taken : Nat}
  {params : Array AbiKind} {k : AbiKind}

/-- The kinds of the parameters and the result of a closure target. -/
def Passable (k : AbiKind) : Prop := k = .erased ∨ k.isObjectLike = true

/-- Argument `i` of the apply function at a parameter of kind `k`. -/
def passed (k : AbiKind) (i : Nat) : Instruction :=
  if k == .erased then .i32Const .erased 0 else .localGet (applyArgId i)

/-- Store the result of the call in a row. An erased result becomes the object word 0. -/
def storeResult (k : AbiKind) : List Instruction :=
  if k == .erased then [.localSet applyErasedId, .i32Const .tobject 0, .localSet applyResultId]
  else [.localSet applyResultId]

/-- The end of a row: one call, and with too many arguments a second one. -/
def rowCall (n : Nat) (d : Spec.Decl) (params : Array AbiKind) (fixed : Nat) (k : AbiKind) : List Instruction :=
  if fixed + n < params.size then
    [.call (.runtime (.partialApply d.name params.size (fixed + n) (params.extract 0 (fixed + n)) .tobject)),
      .localSet applyResultId]
  else .call (.declaration d.name) :: storeResult k ++
    (if params.size - fixed < n then applyExcess n (params.size - fixed) else [])

theorem applyArguments_eq {expected : Array AbiKind} (pass : ∀ k ∈ expected, Passable k) :
    ∃ kinds, applyArguments expected = some (expected.toList.zipIdx.map fun p => passed p.1 p.2, kinds) ∧
      kinds.size = expected.size ∧ kindsLeanCompatible kinds expected = true := by
  let kindOf (k : AbiKind) : AbiKind := if k == .erased then .erased else .tobject
  have one : ∀ k i, Passable k → applyArgument k i = some (passed k i, kindOf k) := by
    intro k i pass
    unfold applyArgument passed
    by_cases e : (k == .erased) = true
    · simp [beq_iff_eq.mp e, kindOf]
    · have : k.isObjectLike = true := pass.resolve_left (by simpa using e)
      simp only [e, this, kindOf, Bool.false_eq_true, ↓reduceIte]
  have all : ∀ (l : List (AbiKind × Nat)), (∀ p ∈ l, Passable p.1) →
      l.mapM (fun (kind, i) => applyArgument kind i) = some (l.map fun p => (passed p.1 p.2, kindOf p.1)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro pass
      obtain ⟨k, i⟩ := p
      rw [List.mapM_cons, ih fun q mem => pass q (by simp [mem])]
      simp only [one k i (pass (k, i) (by simp))]
      rfl
  refine ⟨(expected.toList.map kindOf).toArray, ?_, by simp, ?_⟩
  · unfold applyArguments
    rw [all _ fun p mem => pass _ (Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx mem))]
    have snd : expected.toList.zipIdx.map (fun p => kindOf p.1) = expected.toList.map kindOf := by
      conv => rhs; rw [← List.zipIdx_map_fst 0 expected.toList, List.map_map]
      rfl
    simp only [bind, Option.bind, pure, List.map_map, Function.comp_def, snd]
  · unfold kindsLeanCompatible
    simp only [Bool.and_eq_true, beq_iff_eq, List.size_toArray, List.length_map, Array.length_toList, true_and]
    rw [Array.all_eq_true']
    intro p mem
    obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp mem
    simp only [Array.size_zip, List.size_toArray, List.length_map, Array.length_toList, Nat.min_self] at inside
    simp only [Array.getElem_zip, List.getElem_toArray, List.getElem_map, Array.getElem_toList]
    rcases pass _ (Array.getElem_mem inside) with e | o
    · simp [e, kindOf, AbiKind.leanCompatible, AbiKind.refines]
    · generalize expected[i] = k at o
      cases k <;> first | (cases o; done) | rfl

/-- The row of a site for a closure that needs more arguments. -/
theorem candidate_under {x y : FVarId} {rk : AbiKind} {code : List Instruction} {kinds : Array AbiKind}
    (under : fixed + kinds.size < params.size)
    (fits : kindsLeanCompatible kinds (params.extract fixed (fixed + kinds.size)) = true) (rkOk : rk.isObjectLike = true) :
    compileClosureCandidateAt y x rk code kinds d params fixed = some (rowTest x d.name params.size fixed,
      compileFixedClosureFields x d params.size fixed params ++ code ++
        [.call (.runtime (.partialApply d.name params.size (fixed + kinds.size)
          (params.extract 0 (fixed + kinds.size)) rk)), .localSet y]) := by
  have small : (decide (fixed ≥ params.size) || decide (fixed + kinds.size > params.size)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold compileClosureCandidateAt
  rw [small]
  simp only [fits, under, rkOk, Bool.false_eq_true, ↓reduceIte, Bool.not_true, rowTest]

/-- The row of a site for a closure that needs just these arguments. -/
theorem candidate_full {x y : FVarId} {rk : AbiKind} {code : List Instruction} {kinds : Array AbiKind}
    (lt : fixed < params.size) (full : fixed + kinds.size = params.size)
    (fits : kindsLeanCompatible kinds (params.extract fixed (fixed + kinds.size)) = true)
    (result : effectiveDeclarationResultKind? d = some k) (ok : k.leanCompatible rk = true) :
    compileClosureCandidateAt y x rk code kinds d params fixed = some (rowTest x d.name params.size fixed,
      compileFixedClosureFields x d params.size fixed params ++ code ++ [.call (.declaration d.name), .localSet y]) := by
  have small : (decide (fixed ≥ params.size) || decide (fixed + kinds.size > params.size)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have no : ¬ (fixed + kinds.size < params.size) := by omega
  unfold compileClosureCandidateAt
  rw [small]
  simp only [fits, no, result, ok, Bool.false_eq_true, ↓reduceIte, Bool.not_true, rowTest, bind, Option.bind]

/-- **The row of `apply_n` for `fixed` captures of `d`.** -/
theorem applyCandidateAt_eq (pass : ∀ k ∈ params, Passable k) (lt : fixed < params.size)
    (result : effectiveDeclarationResultKind? d = some k) (passes : Passable k) :
    applyCandidateAt n d params fixed = some (rowTest applyClosureId d.name params.size fixed,
      compileFixedClosureFields applyClosureId d params.size fixed params ++
        ((params.extract fixed (fixed + min n (params.size - fixed))).toList.zipIdx.map fun p => passed p.1 p.2) ++
        rowCall n d params fixed k) := by
  obtain ⟨kinds, args, count, fits⟩ := applyArguments_eq
    (expected := params.extract fixed (fixed + min n (params.size - fixed)))
    fun k mem => pass k (by
      obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp mem
      rw [Array.getElem_extract]; exact Array.getElem_mem _)
  have count : kinds.size = min n (params.size - fixed) := by
    rw [count, Array.size_extract]; omega
  rw [← count] at args fits ⊢
  unfold applyCandidateAt
  dsimp only
  rw [← count, args]
  simp only [bind, Option.bind, pure]
  by_cases under : fixed + n < params.size
  · have all : kinds.size = n := by omega
    have no : (fixed + kinds.size == params.size) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [no, Bool.false_and, ite_eq_right Bool.false_ne_true, candidate_under (by omega) fits rfl]
    simp only [↓reduceIte, rowCall, under, all, Nat.lt_irrefl]
  · have yes : (fixed + kinds.size == params.size) = true := by simp only [beq_iff_eq]; omega
    have full : fixed + kinds.size = params.size := beq_iff_eq.mp yes
    have rest : params.size - fixed = kinds.size := by omega
    rw [yes, Bool.true_and, result]
    by_cases e : k = .erased
    · subst k
      rw [ite_eq_left BEq.rfl, candidate_full (rk := .erased) lt full fits result rfl]
      simp only [rowCall, storeResult, under, rest, ↓reduceIte, BEq.rfl]
      split <;> simp [List.append_assoc]
    · have no : ¬ ((some k == some AbiKind.erased) = true) := by simpa using e
      have no' : (k == AbiKind.erased) = false := by simpa using e
      have ok : k.leanCompatible .tobject = true := by
        have o := passes.resolve_left e
        cases k <;> first | (cases o; done) | rfl
      rw [ite_eq_right no, candidate_full (rk := .tobject) lt full fits result ok]
      simp only [rowCall, storeResult, under, rest, ↓reduceIte, no', Bool.false_eq_true]
      split <;> simp [List.append_assoc]

theorem applyCandidates_mem {r : List Instruction × List Instruction} (mem : r ∈ applyCandidates program targets n) :
    ∃ d ∈ targets, ∃ params fixed, declarationParameterKinds? program d = some params ∧ fixed < params.size ∧
      applyCandidateAt n d params fixed = some r := by
  obtain ⟨d, inList, mem⟩ := List.mem_flatMap.mp mem
  split at mem
  · cases mem
  next params found =>
  obtain ⟨fixed, inside, made⟩ := List.mem_filterMap.mp mem
  exact ⟨d, Array.mem_toList_iff.mp inList, params, fixed, found, List.mem_range.mp inside, made⟩

/-- Every row tests for one function. -/
theorem applyCandidateAt_test {r : List Instruction × List Instruction}
    (made : applyCandidateAt n d params fixed = some r) : r.1 = rowTest applyClosureId d.name params.size fixed := by
  unfold applyCandidateAt at made
  dsimp only at made
  obtain ⟨args, _, made⟩ := Option.bind_eq_some_iff.mp made
  have test : ∀ {x : FVarId} {k : AbiKind} {row : List Instruction × List Instruction},
      compileClosureCandidateAt x applyClosureId k args.1 args.2 d params fixed = some row →
      row.1 = rowTest applyClosureId d.name params.size fixed := by
    intro x k row one
    exact (candidate_shape (d := ⟨x, .anonymous, default, .erased⟩) one).1
  split at made
  all_goals
    obtain ⟨row, one, made⟩ := Option.bind_eq_some_iff.mp made
    split at made <;> cases made <;> exact (have t := test one; t)

/-- **A row that tests for a function of the program is the row of this function.** -/
theorem apply_row {r : List Instruction × List Instruction} {arity : Nat}
    (mem : r ∈ applyCandidates program targets n) (test : r.1 = rowTest applyClosureId d.name arity fixed)
    (unique : ∀ d' ∈ targets, d'.name = d.name → d' = d)
    (kinds : declarationParameterKinds? program d = some params) (pass : ∀ k ∈ params, Passable k)
    (result : effectiveDeclarationResultKind? d = some k) (passes : Passable k) :
    params.size = arity ∧ fixed < arity ∧
      r.2 = compileFixedClosureFields applyClosureId d params.size fixed params ++
        ((params.extract fixed (fixed + min n (params.size - fixed))).toList.zipIdx.map fun p => passed p.1 p.2) ++
        rowCall n d params fixed k := by
  obtain ⟨d', inTargets, params', fixed', kinds', lt, made⟩ := applyCandidates_mem mem
  have same := (applyCandidateAt_test made).symm.trans test
  simp only [rowTest, List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
    RuntimeOp.closureMatches.injEq, true_and, and_true] at same
  obtain ⟨name, count, rfl⟩ := same
  cases unique d' inTargets name
  cases Option.some.inj (kinds'.symm.trans kinds)
  subst count
  rw [applyCandidateAt_eq pass lt result passes] at made
  cases made
  exact ⟨rfl, lt, rfl⟩

/-- **A closure target has a row for every number of captures.** -/
theorem apply_row_mem (inTargets : d ∈ targets) (kinds : declarationParameterKinds? program d = some params)
    (pass : ∀ k ∈ params, Passable k) (lt : fixed < params.size)
    (result : effectiveDeclarationResultKind? d = some k) (passes : Passable k) :
    ∃ r ∈ applyCandidates program targets n, r.1 = rowTest applyClosureId d.name params.size fixed := by
  have made := applyCandidateAt_eq (n := n) pass lt result passes
  refine ⟨_, List.mem_flatMap.mpr ⟨d, Array.mem_toList_iff.mpr inTargets, ?_⟩, applyCandidateAt_test made⟩
  simp only [kinds]
  exact List.mem_filterMap.mpr ⟨fixed, List.mem_range.mpr lt, made⟩

end FirTalos.HostedSteps
