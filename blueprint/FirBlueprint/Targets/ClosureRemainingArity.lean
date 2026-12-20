import Fir.Wasm.WellFormed

/-!
# Remaining-arity factorization of static closure flow

Separate the pure remaining-arity predicate that governs `closureFlowSafeCode`
from the exact callee name, arity, capture count, and runtime payload.

`closureFlowSafeCode` inspects only whether a local has a tracked shape and
its remaining arity `shape.arity - shape.fixed`. It does not read
`shape.function`, capture kinds, remaining parameter kinds, result kinds, or
ownership state. Two distinct bounded shapes with equal remaining arity
therefore yield identical `closureFlowSafeCode` outcomes on every LCNF body,
while exact callee and capture evidence must be transported separately.
-/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Static remaining arity of a closure shape. -/
def remainingArity (shape : ClosureShape) : Nat :=
  shape.arity - shape.fixed

/-- A closure shape whose fixed count does not exceed its total arity.
All shapes produced by `.pap` and strict `.fvar` calls are strictly bounded. -/
def BoundedShape (shape : ClosureShape) : Prop :=
  shape.fixed ≤ shape.arity

/-- Static remaining-arity lookup in a `ClosureShapes` table. -/
def findRemainingArity? (shapes : ClosureShapes) (fvarId : FVarId) : Option Nat :=
  (findClosureShape? shapes fvarId).map remainingArity

/-- Pure remaining-arity transition for a `.fvar` application. -/
def remainingAfterApply (rem? : Option Nat) (args : Array (LCNF.Arg .impure)) : Option Nat :=
  match rem? with
  | none => none
  | some rem =>
      if args.isEmpty then some rem
      else if args.size < rem then some (rem - args.size)
      else none

/-- Two `ClosureShapes` tables agree pointwise on domain and remaining arity. -/
def RemainingArityAgree (left right : ClosureShapes) : Prop :=
  ∀ x : FVarId, findRemainingArity? left x = findRemainingArity? right x

/-- Two optional closure shapes are either both absent or both bounded with
equal remaining arity. -/
def SameBoundedRemaining : Option ClosureShape → Option ClosureShape → Prop
  | none, none => True
  | some a, some b => BoundedShape a ∧ BoundedShape b ∧ remainingArity a = remainingArity b
  | _, _ => False

/-- Inclusion of tracked closure shapes. -/
def ClosureShapesSub (left right : ClosureShapes) : Prop :=
  ∀ x shape, findClosureShape? left x = some shape → findClosureShape? right x = some shape

/-- Extract the static closure shape of an actual call operand. Erased
operands never carry a closure shape. -/
def argClosureShape? (shapes : ClosureShapes) : LCNF.Arg .impure → Option ClosureShape
  | .fvar id => findClosureShape? shapes id
  | .erased => none
  | .type _ h => nomatch h

/-- Seed a callee's `ClosureShapes` table from a caller's table along the
actual named-call argument row. -/
def seedClosureShapes (callerShapes : ClosureShapes)
    (params : Array (LCNF.Param .impure)) (args : Array (LCNF.Arg .impure)) : ClosureShapes :=
  (params.zip args).foldl (init := []) fun acc pair =>
    insertClosureShape acc pair.1.fvarId (argClosureShape? callerShapes pair.2)

/-! ## Lookup and shadowing laws -/

theorem findClosureShape?_filter_self (shapes : ClosureShapes) (fvarId : FVarId) :
    findClosureShape? (shapes.filter fun entry => entry.fst.name != fvarId.name) fvarId = none := by
  induction shapes with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨candidate, _⟩
    by_cases same : candidate.name = fvarId.name
    · simp only [List.filter_cons, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih]
    · have bne : (candidate.name != fvarId.name) = true := bne_iff_ne.mpr same
      have beq : (candidate.name == fvarId.name) = false := beq_eq_false_iff_ne.mpr same
      simp only [List.filter_cons, bne, ↓reduceIte, findClosureShape?, beq, Bool.false_eq_true, ih]

theorem findClosureShape?_filter_ne (shapes : ClosureShapes) {fvarId other : FVarId}
    (ne : fvarId.name ≠ other.name) :
    findClosureShape? (shapes.filter fun entry => entry.fst.name != fvarId.name) other =
      findClosureShape? shapes other := by
  induction shapes with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨candidate, shape⟩
    by_cases eqF : candidate.name = fvarId.name
    · have neO : (fvarId.name == other.name) = false := beq_eq_false_iff_ne.mpr ne
      simp only [List.filter_cons, eqF, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        findClosureShape?, neO, ih]
    · have bneF : (candidate.name != fvarId.name) = true := bne_iff_ne.mpr eqF
      simp only [List.filter_cons, bneF, ↓reduceIte, findClosureShape?]
      by_cases eqO : candidate.name = other.name
      · simp only [eqO, beq_self_eq_true, ↓reduceIte]
      · have beqO : (candidate.name == other.name) = false := beq_eq_false_iff_ne.mpr eqO
        simp only [beqO, Bool.false_eq_true, ↓reduceIte, ih]

theorem findClosureShape?_insertClosureShape
    (shapes : ClosureShapes) (fvarId other : FVarId) (shape? : Option ClosureShape) :
    findClosureShape? (insertClosureShape shapes fvarId shape?) other =
      if fvarId.name == other.name then shape? else findClosureShape? shapes other := by
  by_cases same : fvarId.name = other.name
  · have hEq : fvarId = other := by
      cases fvarId; cases other; cases same; rfl
    subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    cases shape? with
    | none => exact findClosureShape?_filter_self shapes fvarId
    | some _ => simp only [insertClosureShape, findClosureShape?, beq_self_eq_true, ↓reduceIte]
  · have beq : (fvarId.name == other.name) = false := beq_eq_false_iff_ne.mpr same
    simp only [beq, Bool.false_eq_true, ↓reduceIte]
    cases shape? with
    | none => exact findClosureShape?_filter_ne shapes same
    | some _ =>
      simp only [insertClosureShape, findClosureShape?, beq, Bool.false_eq_true, ↓reduceIte]
      exact findClosureShape?_filter_ne shapes same

theorem findClosureShape?_insertClosureShape_self
    (shapes : ClosureShapes) (fvarId : FVarId) (shape? : Option ClosureShape) :
    findClosureShape? (insertClosureShape shapes fvarId shape?) fvarId = shape? := by
  simp [findClosureShape?_insertClosureShape]

theorem findClosureShape?_insertClosureShape_ne
    (shapes : ClosureShapes) {fvarId other : FVarId} (shape? : Option ClosureShape)
    (ne : fvarId ≠ other) :
    findClosureShape? (insertClosureShape shapes fvarId shape?) other =
      findClosureShape? shapes other := by
  have neName : fvarId.name ≠ other.name := fun h => ne (by cases fvarId; cases other; cases h; rfl)
  simp [findClosureShape?_insertClosureShape, beq_eq_false_iff_ne.mpr neName]

/-! ## Pure arithmetic and single-step characterizations -/

theorem fixed_add_le_arity_iff_le_remaining_of_bounded {shape : ClosureShape} {n : Nat}
    (bounded : BoundedShape shape) :
    shape.fixed + n ≤ shape.arity ↔ n ≤ remainingArity shape := by
  unfold BoundedShape remainingArity at *
  omega

theorem fixed_add_le_arity_iff_le_remaining_of_pos {shape : ClosureShape} {n : Nat}
    (pos : 0 < n) :
    shape.fixed + n ≤ shape.arity ↔ n ≤ remainingArity shape := by
  unfold remainingArity
  omega

theorem fixed_add_lt_arity_iff_lt_remaining (shape : ClosureShape) (n : Nat) :
    shape.fixed + n < shape.arity ↔ n < remainingArity shape := by
  unfold remainingArity
  omega

theorem fixed_add_eq_arity_iff_eq_remaining_of_pos {shape : ClosureShape} {n : Nat}
    (pos : 0 < n) :
    shape.fixed + n = shape.arity ↔ n = remainingArity shape := by
  unfold remainingArity
  omega

theorem bounded_of_pos_le_remaining {shape : ClosureShape} {n : Nat}
    (pos : 0 < n) (le : n ≤ remainingArity shape) :
    BoundedShape shape := by
  unfold BoundedShape remainingArity at *
  omega

theorem closureApplicationSafe_fvar_of_none {shapes : ClosureShapes} {x : FVarId}
    (args : Array (LCNF.Arg .impure)) (missing : findClosureShape? shapes x = none) :
    closureApplicationSafe shapes (.fvar x args) = false := by
  simp [closureApplicationSafe, missing]

theorem closureResultShape?_fvar_of_none (program : Fir.LeanIR.ImpureProgram)
    {shapes : ClosureShapes} {x : FVarId} (args : Array (LCNF.Arg .impure))
    (missing : findClosureShape? shapes x = none) :
    closureResultShape? program shapes (.fvar x args) = none := by
  simp [closureResultShape?, missing]

theorem closureApplicationSafe_fvar_empty {shapes : ClosureShapes} {x : FVarId}
    {args : Array (LCNF.Arg .impure)} (empty : args.isEmpty = true) :
    closureApplicationSafe shapes (.fvar x args) = (findClosureShape? shapes x).isSome := by
  simp [closureApplicationSafe, empty]

theorem closureResultShape?_fvar_empty (program : Fir.LeanIR.ImpureProgram)
    {shapes : ClosureShapes} {x : FVarId} {args : Array (LCNF.Arg .impure)}
    (empty : args.isEmpty = true) :
    closureResultShape? program shapes (.fvar x args) = findClosureShape? shapes x := by
  cases h : findClosureShape? shapes x <;>
    simp [closureResultShape?, h, empty, Bind.bind, Option.bind]

theorem closureApplicationSafe_fvar_eq_remainingArity (shapes : ClosureShapes)
    (x : FVarId) (args : Array (LCNF.Arg .impure)) :
    closureApplicationSafe shapes (.fvar x args) =
      (findRemainingArity? shapes x).any (fun rem => decide (args.size ≤ rem)) := by
  cases hEmpty : args.isEmpty with
  | true =>
    have hZero : args.size = 0 := by simpa [Array.isEmpty] using hEmpty
    simp only [closureApplicationSafe, findRemainingArity?, hEmpty, ↓reduceIte]
    cases findClosureShape? shapes x <;> simp [hZero]
  | false =>
    have hPos : 0 < args.size := by
      cases hSize : args.size with
      | zero => simp [Array.isEmpty, hSize] at hEmpty
      | succ k => exact Nat.succ_pos k
    simp only [closureApplicationSafe, findRemainingArity?, hEmpty, Bool.false_eq_true, ↓reduceIte]
    cases hFound : findClosureShape? shapes x with
    | none => simp
    | some shape =>
      simp [fixed_add_le_arity_iff_le_remaining_of_pos hPos]

theorem closureApplicationSafe_fvar_iff_remainingArity (shapes : ClosureShapes)
    (x : FVarId) (args : Array (LCNF.Arg .impure)) :
    closureApplicationSafe shapes (.fvar x args) = true ↔
      ∃ rem, findRemainingArity? shapes x = some rem ∧ args.size ≤ rem := by
  rw [closureApplicationSafe_fvar_eq_remainingArity]
  cases h : findRemainingArity? shapes x with
  | none => simp
  | some rem => simp

theorem closureApplicationSafe_fvar_oversaturated {shapes : ClosureShapes} {x : FVarId}
    {shape : ClosureShape} {args : Array (LCNF.Arg .impure)}
    (found : findClosureShape? shapes x = some shape)
    (over : remainingArity shape < args.size) :
    closureApplicationSafe shapes (.fvar x args) = false := by
  rw [closureApplicationSafe_fvar_eq_remainingArity]
  have hRem : findRemainingArity? shapes x = some (remainingArity shape) := by
    simp [findRemainingArity?, found]
  rw [hRem]
  simp [Nat.not_le.mpr over]

theorem closureResultShape?_fvar_oversaturated (program : Fir.LeanIR.ImpureProgram)
    {shapes : ClosureShapes} {x : FVarId} {shape : ClosureShape}
    {args : Array (LCNF.Arg .impure)}
    (found : findClosureShape? shapes x = some shape)
    (over : remainingArity shape < args.size) :
    closureResultShape? program shapes (.fvar x args) = none := by
  have hNonempty : args.isEmpty = false := by
    cases hSize : args.size with
    | zero => omega
    | succ _ => simp [Array.isEmpty, hSize]
  have hNotLt : ¬(shape.fixed + args.size < shape.arity) := by
    rw [fixed_add_lt_arity_iff_lt_remaining]
    omega
  simp [closureResultShape?, found, hNonempty, hNotLt, Bind.bind, Option.bind]

theorem closureResultShape?_fvar_nonempty (program : Fir.LeanIR.ImpureProgram)
    {shapes : ClosureShapes} {x : FVarId} {shape : ClosureShape}
    {args : Array (LCNF.Arg .impure)}
    (found : findClosureShape? shapes x = some shape)
    (nonempty : args.isEmpty = false) :
    closureResultShape? program shapes (.fvar x args) =
      if args.size < remainingArity shape then
        some { shape with fixed := shape.fixed + args.size }
      else
        none := by
  simp only [closureResultShape?, found, nonempty, Bind.bind, Option.bind,
    Bool.false_eq_true, ↓reduceIte, fixed_add_lt_arity_iff_lt_remaining]

theorem closureResultShape?_fvar_remainingArity (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (x : FVarId) (args : Array (LCNF.Arg .impure)) :
    (closureResultShape? program shapes (.fvar x args)).map remainingArity =
      remainingAfterApply (findRemainingArity? shapes x) args := by
  unfold findRemainingArity? remainingAfterApply
  cases hFound : findClosureShape? shapes x with
  | none =>
    simp [closureResultShape?, hFound]
  | some shape =>
    cases hEmpty : args.isEmpty with
    | true =>
      simp [closureResultShape?, hFound, hEmpty, Bind.bind, Option.bind]
    | false =>
      rw [closureResultShape?_fvar_nonempty program hFound hEmpty]
      by_cases hLt : args.size < remainingArity shape
      · simp only [hLt, ↓reduceIte, Option.map_some]
        congr 1
        dsimp only [remainingArity]
        omega
      · simp [hLt]

/-! ## Arity-only invariance of `closureFlowSafeCode` -/

theorem SameBoundedRemaining.map_remainingArity {a b : Option ClosureShape}
    (same : SameBoundedRemaining a b) :
    a.map remainingArity = b.map remainingArity := by
  cases a <;> cases b <;> simp [SameBoundedRemaining] at same ⊢
  exact same.2.2

theorem RemainingArityAgree.insert {left right : ClosureShapes} {x : FVarId}
    {a b : Option ClosureShape}
    (agree : RemainingArityAgree left right)
    (same : a.map remainingArity = b.map remainingArity) :
    RemainingArityAgree (insertClosureShape left x a) (insertClosureShape right x b) := by
  intro y
  unfold findRemainingArity?
  rw [findClosureShape?_insertClosureShape, findClosureShape?_insertClosureShape]
  split
  · exact same
  · exact agree y

theorem RemainingArityAgree.eraseParams {left right : ClosureShapes}
    (params : Array (LCNF.Param .impure))
    (agree : RemainingArityAgree left right) :
    RemainingArityAgree
      (params.foldl (init := left) fun shapes param => insertClosureShape shapes param.fvarId none)
      (params.foldl (init := right) fun shapes param => insertClosureShape shapes param.fvarId none) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize params.toList = ps
  induction ps generalizing left right with
  | nil => exact agree
  | cons p rest ih =>
    exact ih (agree.insert rfl)

theorem closureApplicationSafe_congr_remainingArity {left right : ClosureShapes}
    (agree : RemainingArityAgree left right) (value : LCNF.LetValue .impure) :
    closureApplicationSafe left value = closureApplicationSafe right value := by
  cases value with
  | fvar x args =>
    rw [closureApplicationSafe_fvar_eq_remainingArity,
      closureApplicationSafe_fvar_eq_remainingArity, agree x]
  | _ => rfl

theorem closureResultShape?_congr_remainingArity (program : Fir.LeanIR.ImpureProgram)
    {left right : ClosureShapes} (agree : RemainingArityAgree left right)
    (value : LCNF.LetValue .impure) :
    (closureResultShape? program left value).map remainingArity =
      (closureResultShape? program right value).map remainingArity := by
  cases value with
  | fvar x args =>
    rw [closureResultShape?_fvar_remainingArity, closureResultShape?_fvar_remainingArity, agree x]
  | pap name args => rfl
  | _ => rfl

private theorem closureFlow_alt_sizeOf_lt
    (cases : LCNF.Cases .impure) (alternative : LCNF.Alt .impure)
    (member : alternative ∈ cases.alts) :
    sizeOf alternative < sizeOf (LCNF.Code.cases cases) := by
  have smaller := Array.sizeOf_lt_of_mem member
  cases cases
  simp [LCNF.Cases.alts] at *
  omega

private theorem closureFlow_funDeclValue_sizeOf_lt
    (declaration : LCNF.FunDecl .impure) (continuation : LCNF.Code .impure) :
    sizeOf declaration.value < sizeOf (LCNF.Code.jp declaration continuation) := by
  cases declaration
  simp_wf
  simp only [LCNF.FunDecl.value]
  omega

mutual

/-- Whole-body invariance of `closureFlowSafeCode` under remaining-arity
agreement. Covers all LCNF constructs, shadowing, join points, cases, erased
arguments, and ownership/RC instructions. -/
theorem closureFlowSafeCode_congr_remainingArity
    (program : Fir.LeanIR.ImpureProgram) {left right : ClosureShapes}
    (agree : RemainingArityAgree left right) (code : LCNF.Code .impure) :
    closureFlowSafeCode program left code = closureFlowSafeCode program right code := by
  cases code with
  | «let» decl k =>
    rw [closureFlowSafeCode_let, closureFlowSafeCode_let,
      closureApplicationSafe_congr_remainingArity agree decl.value,
      closureFlowSafeCode_congr_remainingArity program
        (agree.insert (closureResultShape?_congr_remainingArity program agree decl.value)) k]
  | «fun» _ _ h => nomatch h
  | jp decl k =>
    rw [closureFlowSafeCode_jp, closureFlowSafeCode_jp,
      closureFlowSafeCode_congr_remainingArity program (agree.eraseParams decl.params) decl.value,
      closureFlowSafeCode_congr_remainingArity program agree k]
  | jmp _ _ => simp
  | cases cs =>
    rw [closureFlowSafeCode_cases, closureFlowSafeCode_cases]
    have hEq :
        ∀ (alt : LCNF.Alt .impure), alt ∈ cs.alts →
          closureFlowSafeAlt program left alt = closureFlowSafeAlt program right alt := fun alt mem =>
      closureFlowSafeAlt_congr_remainingArity program agree alt
    cases hAll : cs.alts.all (closureFlowSafeAlt program right) with
    | true =>
      rw [Array.all_eq_true'] at hAll ⊢
      intro alt mem
      rw [hEq alt mem]
      exact hAll alt mem
    | false =>
      cases hL : cs.alts.all (closureFlowSafeAlt program left) with
      | false => rfl
      | true =>
        rw [Array.all_eq_true'] at hL
        have hR : cs.alts.all (closureFlowSafeAlt program right) = true := by
          rw [Array.all_eq_true']
          intro alt mem
          rw [← hEq alt mem]
          exact hL alt mem
        simp [hR] at hAll
  | oset _ _ _ k | uset _ _ _ k | sset _ _ _ _ _ k | setTag _ _ k
  | inc _ _ _ _ k | dec _ _ _ _ _ k | del _ k =>
    rw [closureFlowSafeCode, closureFlowSafeCode]
    exact closureFlowSafeCode_congr_remainingArity program agree k
  | «return» _ | unreach _ => simp

termination_by sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply closureFlow_funDeclValue_sizeOf_lt
    | apply closureFlow_alt_sizeOf_lt; assumption

theorem closureFlowSafeAlt_congr_remainingArity
    (program : Fir.LeanIR.ImpureProgram) {left right : ClosureShapes}
    (agree : RemainingArityAgree left right) (alt : LCNF.Alt .impure) :
    closureFlowSafeAlt program left alt = closureFlowSafeAlt program right alt := by
  cases alt with
  | ctorAlt _ code | default code =>
    simp only [closureFlowSafeAlt_ctorAlt, closureFlowSafeAlt_default]
    exact closureFlowSafeCode_congr_remainingArity program agree code
  | alt _ _ _ h => nomatch h

termination_by sizeOf alt
decreasing_by all_goals simp_all <;> omega

end

/-- Arity-only consumer for a shared helper body: seeding one parameter with
any two descriptors of equal remaining arity (for example `1/3` and `3/5`)
produces the exact same `closureFlowSafeCode` outcome. -/
theorem closureFlowSafeCode_seed_congr_remainingArity
    (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes) (param : FVarId)
    {a b : ClosureShape} (same : remainingArity a = remainingArity b)
    (code : LCNF.Code .impure) :
    closureFlowSafeCode program (insertClosureShape shapes param (some a)) code =
      closureFlowSafeCode program (insertClosureShape shapes param (some b)) code := by
  refine closureFlowSafeCode_congr_remainingArity program ?_ code
  refine RemainingArityAgree.insert (fun _ => rfl) ?_
  simp [same]

/-! ## Monotonicity and call-edge seeding -/

theorem ClosureShapesSub.insert {left right : ClosureShapes} {x : FVarId}
    {a b : Option ClosureShape}
    (sub : ClosureShapesSub left right)
    (opt : ∀ s, a = some s → b = some s) :
    ClosureShapesSub (insertClosureShape left x a) (insertClosureShape right x b) := by
  intro y s found
  rw [findClosureShape?_insertClosureShape] at found ⊢
  by_cases h : (x.name == y.name) = true
  · simp only [h, ↓reduceIte] at found ⊢
    exact opt s found
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at found ⊢
    exact sub y s found

theorem ClosureShapesSub.eraseParams {left right : ClosureShapes}
    (params : Array (LCNF.Param .impure)) (sub : ClosureShapesSub left right) :
    ClosureShapesSub
      (params.foldl (init := left) fun shapes param => insertClosureShape shapes param.fvarId none)
      (params.foldl (init := right) fun shapes param => insertClosureShape shapes param.fvarId none) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize params.toList = ps
  induction ps generalizing left right with
  | nil => exact sub
  | cons p rest ih =>
    exact ih (sub.insert fun _ h => by cases h)

mutual

/-- Adding unrelated tracked shapes preserves `closureFlowSafeCode`. -/
theorem closureFlowSafeCode_mono
    (program : Fir.LeanIR.ImpureProgram) {left right : ClosureShapes}
    (sub : ClosureShapesSub left right) (code : LCNF.Code .impure)
    (safe : closureFlowSafeCode program left code = true) :
    closureFlowSafeCode program right code = true := by
  cases code with
  | «let» decl k =>
    rw [closureFlowSafeCode_let, Bool.and_eq_true] at safe ⊢
    obtain ⟨appSafe, contSafe⟩ := safe
    have appRight : closureApplicationSafe right decl.value = true := by
      cases hVal : decl.value with
      | fvar x args =>
        rw [hVal] at appSafe
        cases hEmpty : args.isEmpty with
        | true =>
          rw [closureApplicationSafe_fvar_empty hEmpty] at appSafe ⊢
          cases hFound : findClosureShape? left x with
          | none => simp [hFound] at appSafe
          | some shape => simp [sub x shape hFound]
        | false =>
          rw [closureApplicationSafe, hEmpty] at appSafe ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at appSafe ⊢
          cases hFound : findClosureShape? left x with
          | none => simp [hFound] at appSafe
          | some shape =>
            rw [hFound] at appSafe
            rw [sub x shape hFound]
            exact appSafe
      | _ => rfl
    refine ⟨appRight, closureFlowSafeCode_mono program (sub.insert ?_) k contSafe⟩
    intro s hs
    cases hVal : decl.value with
    | fvar x args =>
      rw [hVal] at hs
      cases hFound : findClosureShape? left x with
      | none => simp [closureResultShape?, hFound] at hs
      | some shape =>
        rw [closureResultShape?, hFound] at hs
        rw [closureResultShape?, sub x shape hFound]
        exact hs
    | pap name args =>
      simpa [hVal, closureResultShape?] using hs
    | _ =>
      simp [hVal, closureResultShape?] at hs
  | «fun» _ _ h => nomatch h
  | jp decl k =>
    rw [closureFlowSafeCode_jp, Bool.and_eq_true] at safe ⊢
    exact ⟨closureFlowSafeCode_mono program (sub.eraseParams decl.params) decl.value safe.1,
      closureFlowSafeCode_mono program sub k safe.2⟩
  | jmp _ _ => simp
  | cases cs =>
    rw [closureFlowSafeCode_cases, Array.all_eq_true'] at safe ⊢
    intro alt mem
    exact closureFlowSafeAlt_mono program sub alt (safe alt mem)
  | oset _ _ _ k | uset _ _ _ k | sset _ _ _ _ _ k | setTag _ _ k
  | inc _ _ _ _ k | dec _ _ _ _ _ k | del _ k =>
    rw [closureFlowSafeCode] at safe ⊢
    exact closureFlowSafeCode_mono program sub k safe
  | «return» _ | unreach _ => simp

termination_by sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply closureFlow_funDeclValue_sizeOf_lt
    | apply closureFlow_alt_sizeOf_lt; assumption

theorem closureFlowSafeAlt_mono
    (program : Fir.LeanIR.ImpureProgram) {left right : ClosureShapes}
    (sub : ClosureShapesSub left right) (alt : LCNF.Alt .impure)
    (safe : closureFlowSafeAlt program left alt = true) :
    closureFlowSafeAlt program right alt = true := by
  cases alt with
  | ctorAlt _ code | default code =>
    simp only [closureFlowSafeAlt_ctorAlt, closureFlowSafeAlt_default] at safe ⊢
    exact closureFlowSafeCode_mono program sub code safe
  | alt _ _ _ h => nomatch h

termination_by sizeOf alt
decreasing_by all_goals simp_all <;> omega

end

private theorem foldl_insertClosureShape_not_mem (acc : ClosureShapes)
    (pairs : List (LCNF.Param .impure × LCNF.Arg .impure))
    (callerShapes : ClosureShapes) {x : FVarId}
    (notMem : x ∉ pairs.map (fun pair => pair.1.fvarId)) :
    findClosureShape?
        (pairs.foldl (init := acc) fun s pair =>
          insertClosureShape s pair.1.fvarId (argClosureShape? callerShapes pair.2))
        x =
      findClosureShape? acc x := by
  induction pairs generalizing acc with
  | nil => rfl
  | cons pair rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at notMem
    rw [List.foldl_cons, ih _ notMem.2,
      findClosureShape?_insertClosureShape_ne acc _ (Ne.symm notMem.1)]

private theorem foldl_seedClosureShapes_getElem
    (acc : ClosureShapes) (callerShapes : ClosureShapes)
    (params : List (LCNF.Param .impure)) (args : List (LCNF.Arg .impure))
    (distinct : (params.map (·.fvarId)).Nodup)
    (sameLen : params.length = args.length)
    (i : Nat) (hi : i < params.length) :
    findClosureShape?
        ((params.zip args).foldl (init := acc) fun s pair =>
          insertClosureShape s pair.1.fvarId (argClosureShape? callerShapes pair.2))
        (params[i]'hi).fvarId =
      argClosureShape? callerShapes (args[i]'(sameLen ▸ hi)) := by
  induction params generalizing acc args i with
  | nil => simp at hi
  | cons p ps ih =>
    cases args with
    | nil => simp at sameLen
    | cons arg rest =>
      simp only [List.map_cons, List.nodup_cons] at distinct
      have tailLen : ps.length = rest.length := Nat.succ.inj sameLen
      cases i with
      | zero =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.getElem_cons_zero]
        have notMem : p.fvarId ∉ (ps.zip rest).map (fun pair => pair.1.fvarId) := by
          intro hMem
          obtain ⟨pair, memZip, eq⟩ := List.mem_map.mp hMem
          have memPs : pair.1 ∈ ps := (List.of_mem_zip memZip).1
          exact distinct.1 (List.mem_map.mpr ⟨pair.1, memPs, eq⟩)
        rw [foldl_insertClosureShape_not_mem _ _ _ notMem, findClosureShape?_insertClosureShape_self]
      | succ i =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.getElem_cons_succ]
        exact ih _ rest distinct.2 tailLen i (Nat.lt_of_succ_lt_succ hi)

/-- Under distinct callee parameter identifiers, seeding along the actual
named-call argument row places the exact static shape of `args[i]` at
`params[i]`. Duplicate arguments are permitted; erased arguments map to `none`. -/
theorem findClosureShape?_seedClosureShapes_getElem
    (callerShapes : ClosureShapes)
    {params : Array (LCNF.Param .impure)} {args : Array (LCNF.Arg .impure)}
    (distinct : (params.map (·.fvarId)).toList.Nodup)
    (sameSize : params.size = args.size)
    (i : Nat) (hi : i < params.size) :
    findClosureShape? (seedClosureShapes callerShapes params args) (params[i]'hi).fvarId =
      argClosureShape? callerShapes (args[i]'(sameSize ▸ hi)) := by
  unfold seedClosureShapes
  rw [← Array.foldl_toList, Array.toList_zip]
  have distinctList : (params.toList.map (·.fvarId)).Nodup := by
    simpa [Array.toList_map] using distinct
  have sameLen : params.toList.length = args.toList.length := by
    simpa using sameSize
  simpa using foldl_seedClosureShapes_getElem [] callerShapes params.toList args.toList
    distinctList sameLen i hi

/-- A single seeded parameter embeds into the full call-edge seed whenever
that parameter receives `some shape`. -/
theorem closureShapesSub_single_seed {callerShapes : ClosureShapes}
    {params : Array (LCNF.Param .impure)} {args : Array (LCNF.Arg .impure)}
    {i : Nat} {hi : i < params.size} {shape : ClosureShape}
    (distinct : (params.map (·.fvarId)).toList.Nodup)
    (sameSize : params.size = args.size)
    (atArg : argClosureShape? callerShapes (args[i]'(sameSize ▸ hi)) = some shape) :
    ClosureShapesSub
      (insertClosureShape [] (params[i]'hi).fvarId (some shape))
      (seedClosureShapes callerShapes params args) := by
  intro x s found
  rw [findClosureShape?_insertClosureShape] at found
  split at found
  · rename_i same
    have hEq : (params[i]'hi).fvarId = x := by
      cases hP : (params[i]'hi).fvarId
      cases x
      simp only [hP, beq_iff_eq] at same
      cases same
      rfl
    subst hEq
    cases Option.some.inj found
    rw [findClosureShape?_seedClosureShapes_getElem callerShapes distinct sameSize i hi, atArg]
  · simp [findClosureShape?] at found

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
