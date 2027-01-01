module

public import Fir.LeanIR.Spec.Behavior

/-!
# Runs

A run iterates `step`. It ends, or it continues forever, silently from some point
on or with infinitely many external calls. There is no fuel and no fairness
assumption. `executes_unique`, in `Spec/Proofs/Execution.lean`, shows that each
start has exactly one behavior.
-/

@[expose] public section
namespace Fir.LeanIR.Spec

open Lean Lean.Compiler
variable {a : WordSize}

/-- The state after `n` steps, or the outcome if the run ended before. -/
def atTime (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) : Nat → Transition a
  | 0 => .inr st
  | n+1 => match atTime m policy oracle st n with
    | .inl b => .inl b
    | .inr s => step m policy oracle s

/-- An infinite run. -/
structure Path (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) (states : Nat → State a) : Prop where
  start : states 0 = st
  follows : ∀ n, step m policy oracle (states n) = .inr (states (n+1))

/-- The run makes infinitely many external calls, namely `events`. -/
def Emits (states : Nat → State a) (events : Nat → Event a) : Prop :=
  (∀ n i, i < (states n).rt.trace.size → (states n).rt.trace[i]? = some (events i)) ∧
  (∀ i, ∃ n, i < (states n).rt.trace.size)

/-- From some point on, the run makes no external call. -/
def Settles (states : Nat → State a) (tr : Array (Event a)) (w : Nat) : Prop :=
  ∃ cut, ∀ n, cut ≤ n → (states n).rt.trace = tr ∧ (states n).rt.world = w

/-- The outcome of a state, with all external calls in the trace. -/
inductive Runs (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) : Outcome a → Prop where
  | finite {n b} : atTime m policy oracle st n = .inl b → Runs m policy oracle st b
  | silent {states tr w} : Path m policy oracle st states → Settles states tr w →
      Runs m policy oracle st (.silentDiverges tr w)
  | reactive {states events} : Path m policy oracle st states → Emits states events →
      Runs m policy oracle st (.reacts events)

/-- `b` is the behavior of a call of `entry`, with only the public events. The caller
supplies the heap and the world in `rt`. Initialization is part of the run. -/
def Executes (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (entry : Name) (args : Array (Value a)) (rt : Runtime a) (b : Outcome a) : Prop :=
  rt.trace = #[] ∧ ∃ raw, Runs m policy oracle (start m entry args rt) raw ∧
    publicBehavior m rt.world raw = b

end Fir.LeanIR.Spec
