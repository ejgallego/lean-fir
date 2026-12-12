import FirBlueprint.Targets.UnifiedScalarFlowPayload

/-! A terminating fragment of the scalar scan. Follow a single payload
from a parameter to the returned scalar through arbitrarily many boxes,
increments and unboxes. The successful result counts box operations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private sameType_eq from FirBlueprint.Targets.UnifiedKnownBox
open private type_injective from FirBlueprint.Targets.UnifiedScalarFlow

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

open UnboxFrame.Entry (bytes boxed prepare)

def chain (f : Fact) : LCNF.Code .impure → Option Nat
  | .return id =>
    match f with
    | .scalar x _ => if id == x then some 0 else none
    | _ => none
  | .let decl tail =>
    match decl.value with
    | .box .. => (chain (afterLet f decl) tail).map Nat.succ
    | .unbox .. => if checkLet f decl then chain (afterLet f decl) tail else none
    | _ => none
  | .inc id n true false tail =>
    if checkInc id n f then chain (afterInc n f) tail else none
  | _ => none

def Carries (rt : RuntimeState) (env : Env) (x : BoxedScalar) : Fact → Prop
  | .unknown => False
  | .scalar id k => x.kind = k ∧ lookup env id = some x.semanticValue
  | .boxed id k count =>
    x.kind = k ∧ ∃ v, lookup env id = some v ∧ Payload rt x count v

variable {rt : RuntimeState} {env : Env} {x : BoxedScalar} {f : Fact}
  {code : LCNF.Code .impure} {count : Nat}

theorem unknown (code : LCNF.Code .impure) : chain .unknown code = none := by
  cases code <;> try rfl
  case «let» decl tail =>
    rw [chain]
    cases eq : decl.value <;>
      simp [checkLet, afterLet, eq, boxFact, unboxOK, unknown tail]
  case inc id n check persist tail _ =>
    cases check <;> cases persist <;> rfl

theorem checked {f : Fact} {code : LCNF.Code .impure} {count : Nat}
    (ok : chain f code = some count) :
    straight code = true ∧ checkBody f code = true := by
  cases code <;> try contradiction
  case «return» => simp [straight, checkBody]
  case «let» decl tail =>
    rw [chain] at ok
    split at ok
    · rename_i ty id eq
      obtain ⟨_, pass, _⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨line, valid⟩ := checked pass
      simp [straight, direct, checkBody, checkLet, Static.checkValue, eq, valid, line]
    · rename_i id eq
      split at ok <;> try contradiction
      obtain ⟨line, valid⟩ := checked ok
      simp [straight, direct, checkBody, *]
    · contradiction
  case inc id n check persist tail _ =>
    cases check <;> cases persist <;> try contradiction
    rw [chain] at ok
    split at ok <;> try contradiction
    obtain ⟨line, valid⟩ := checked ok
    simp [straight, checkBody, *]

private theorem letBox {decl : LCNF.LetDecl .impure} {ty id}
    (p : ImpureProgram) (held : Carries rt env x f) (eq : decl.value = .box ty id)
    (pass : chain (afterLet f decl) code = some count) :
    UnifiedLetExecution p rt env decl (boxed rt x).1 (boxed rt x).2 (bytes x) ∧
      Carries (boxed rt x).1 (bind env decl.fvarId (boxed rt x).2) x (afterLet f decl) := by
  simp only [afterLet, eq] at pass ⊢
  cases f <;> simp only [boxFact, unknown, reduceCtorEq] at pass ⊢
  rename_i src k
  obtain ⟨rfl, found⟩ := held
  split at pass
  case isFalse => rw [unknown] at pass; contradiction
  rename_i test
  rw [ite_eq_left test]
  rw [Bool.and_eq_true, beq_iff_eq] at test
  obtain ⟨rfl, type⟩ := test
  have same := sameType_eq type
  subst ty
  obtain ⟨fresh, cost⟩ := Payload.fresh rt x
  rw [← cost]
  exact ⟨.box eq found (prepare rt x).1, rfl, _, lookup_bind_self .., fresh⟩

private theorem letUnbox {decl : LCNF.LetDecl .impure} {id}
    (p : ImpureProgram) (held : Carries rt env x f) (eq : decl.value = .unbox id)
    (pass : checkLet f decl = true) :
    UnifiedLetExecution p rt env decl rt x.semanticValue 0 ∧
      Carries rt (bind env decl.fvarId x.semanticValue) x (afterLet f decl) := by
  cases f <;> simp only [checkLet, eq, unboxOK, Bool.and_eq_true] at pass <;> try contradiction
  obtain ⟨rfl, v, found, payload⟩ := held
  obtain ⟨rfl, type⟩ := pass.imp_left eq_of_beq
  have same := sameType_eq type
  refine ⟨.unbox eq found (by rw [same]; exact payload.read) ?_, ?_⟩
  · intro k h
    cases type_injective (same.symm.trans h)
    exact payload.bound.compatible
  · simp only [afterLet, eq]
    exact ⟨rfl, lookup_bind_self ..⟩

/-- The scan constructs the entire charged return, starting from the actual
represented argument. No heap invariant or termination premise is needed. -/
theorem chain_budget (p : ImpureProgram) (x : BoxedScalar)
    {f : Fact} {rt : RuntimeState} {env : Env} {code : LCNF.Code .impure} {count : Nat}
    (held : Carries rt env x f) (pass : chain f code = some count) :
    ∃ final, UnifiedExecutionBudget p [] rt env code final (.returned x.semanticValue)
      (count * bytes x) := by
  cases code <;> try contradiction
  case «return» id =>
    cases f <;> try contradiction
    rw [chain] at pass
    split at pass <;> try contradiction
    rename_i same
    cases eq_of_beq same
    cases pass
    rw [Nat.zero_mul]
    exact ⟨rt, .ret held.2⟩
  case «let» decl tail =>
    rw [chain] at pass
    split at pass
    · rename_i ty id eq
      obtain ⟨n, ok, rfl⟩ := Option.map_eq_some_iff.mp pass
      obtain ⟨step, next⟩ := letBox p held eq ok
      obtain ⟨last, rest⟩ := chain_budget p x next ok
      rw [Nat.succ_mul, Nat.add_comm]
      exact ⟨last, .letBind step rest⟩
    · rename_i id eq
      split at pass <;> try contradiction
      obtain ⟨step, next⟩ := letUnbox p held eq (by assumption)
      obtain ⟨last, rest⟩ := chain_budget p x next pass
      exact ⟨last, by simpa using UnifiedExecutionBudget.letBind step rest⟩
    · contradiction
  case inc id n check persist tail _ =>
    cases check <;> cases persist <;> try contradiction
    rw [chain] at pass
    split at pass <;> try contradiction
    rename_i ok
    cases f <;> simp only [checkInc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok <;>
      try contradiction
    obtain ⟨rfl, v, found, payload⟩ := held
    obtain ⟨rfl, fits⟩ := ok
    obtain ⟨next, increased, kept⟩ := payload.inc n
    obtain ⟨last, rest⟩ := chain_budget p x (rt := next) (env := env)
      (by exact ⟨rfl, v, found, kept⟩) pass
    refine ⟨last, .inc found increased ?_ rest⟩
    intro loc cell eq read
    subst v
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (payload.bound.bounded read) _) fits


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
