module

public import FirTalos.Binary.ExternalEmbeddingRuns
public import FirTalos.Binary.ExternalEmbeddingCode
public import FirTalos.Binary.ExternalEmbeddingDec
public import FirTalos.Binary.ExternalEmbeddingInvoke

/-! # Simulation of calls and local code steps -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

variable {m : Spec.Module} {src other : ExternalOracle .bits32}
  {ρ : Renaming} {s t : St} {a b : Sc}

/-- A continuing or invalid source transition. Defined host failures and
ordinary returns finish the source budget obligation immediately. -/
def Continue (op : Exec St) (st : St) : Spec.Transition .bits32 :=
  match op with
  | .ok next => .inr next
  | .error .invalid => .inl (.goesWrong st.rt.trace)
  | .error (.failure why) => .inl (.definedFail st.rt.trace st.rt.world why)

theorem Both.advance {x y : Exec St} (rel : Both Next x y)
    (lhs : step m (stickyRcPolicy .bits32) src s = Continue x s)
    (rhs : step m (stickyRcPolicy .bits32) other t = Continue y t) :
    Advances m src other s t := by
  constructor
  · intro next more
    rw [lhs] at more
    rw [rhs]
    cases rel with
    | ok matched => cases more; exact ⟨_, rfl, matched⟩
    | error e => cases e <;> contradiction
  · intro _ tr bad
    rw [lhs] at bad
    rw [rhs]
    cases rel with
    | ok => contradiction
    | error e =>
      cases e with
      | invalid => exact ⟨_, rfl⟩
      | failure => cases bad

theorem Both.next {x y : Exec St} (rel : Both (States ρ) x y) : Both Next x y := by
  cases rel with
  | ok states => exact .ok ⟨ρ, states⟩
  | error e => exact .error e

theorem Both.left_ok {α β : Type} {R : α → β → Prop} {x : Exec α} {y : Exec β}
    {v : α} (rel : Both R x y) (ok : x = .ok v) : ∃ w, y = .ok w ∧ R v w := by
  cases rel with
  | ok same => cases ok; exact ⟨_, rfl, same⟩
  | error => contradiction

theorem call_step {f : Name} {xs ys : Array Val}
    (st : States ρ s t) (vals : Vs ρ xs ys)
    (left : s.control = .call f xs) (right : t.control = .call f ys)
    (answers : ∀ q, Dispatched m f ys q → Answer src other q t.rt.heap t.rt.world) :
    Advances m src other s t := by
  apply (invoke_both st vals answers).next.advance
  · simp only [step, advance, left]
    cases invoke m src s f xs with
    | ok => rfl
    | error e => cases e <;> rfl
  · simp only [step, advance, right]
    cases invoke m other t f ys with
    | ok => rfl
    | error e => cases e <;> rfl

theorem code_step {body : Spec.Code} (ctrl : s.control = .code a body) :
    step m (stickyRcPolicy .bits32) src s =
      Continue (runCode m (stickyRcPolicy .bits32) s a body) s := by
  simp only [step, advance, ctrl]
  cases runCode m (stickyRcPolicy .bits32) s a body with
  | ok => rfl
  | error e => cases e <;> rfl

theorem wrong_dec {x : FVarId} {n : Nat} {check persistent : Bool}
    {count : Option Nat} {body : Spec.Code} (st : States ρ s t) (sc : Scopes ρ a b)
    (left : s.control = .code a (.dec x n check persistent count body))
    (guard : ShapeGuard m s) :
    runCode m (stickyRcPolicy .bits32) t b (.dec x n check persistent count body) =
      .error .invalid := by
  cases guard <;> cases left
  rename_i _ get bad
  obtain ⟨w, read, vals⟩ := (sc.get _).left_ok get
  have failure := sized_right st.rt.heap vals bad
  simp [runCode, read, failure, ensure, Bind.bind, Except.bind]

end FirTalos.Binary.ExternalEmbedding
