import FirBlueprint.Targets.ScalarRouting.Image
import FirTalos.ConcreteDeclarationCorrectness

/-!
# Agreement of the two runners

The semantic starting point is FIR's interpreter of captured impure LCNF.
The target is the Talos runner on the adapted Wasm module. Both start
fresh. Their resource budgets are independent.

A successful answer preserves the physical bits from the same input
position as the source value. An uncovered byte case has a dedicated
diagnostic on each side. Only exhaustion at *all* budgets belongs to the
infinite alternative. The simulation will supply a single infinite
execution through the corresponding states.
-/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace Fir.Scalar

/-- The two finite pairs of observations for scalar routing. For a return,
one argument position witnesses type, source value and physical bits. -/
def Answer (a : Image) (xs : Array Value) (host : ConcreteExternalImpl)
    (obs : Observation) (result : _root_.Wasm.Result Host) : Prop :=
  (∃ v raw inputs, ∃ i : Nat, obs = ReturnedObservation {} v ∧
    result = .Success [raw] (a.initial host) ∧
    RefinedReturnPost {} v a.result [] (a.initial host) [raw] ∧
    a.params[i]? = some a.result ∧ xs[i]? = some v ∧
    a.encode xs = some inputs ∧ inputs.reverse[i]? = some raw) ∨
  (obs = ⟨.fault .invalidCases, [], 0, #[]⟩ ∧ result = .Trap (a.initial host) "unreachable")

/-- At small budgets, the only alternative to the answer is exhaustion.
From some budget onwards the runner always produces that answer. -/
def Settles {α : Type} (f : Nat → α) (pending : α → Prop) (answer : α) : Prop :=
  (∃ n, ∀ m ≥ n, f m = answer) ∧ ∀ m, pending (f m) ∨ f m = answer

def Agreement (p : ImpureProgram) (e : Name) (a : Image) (xs : Array Value) (host : ConcreteExternalImpl) : Prop :=
  let source := fun n => runProgram n rejectExternals p e xs
  let target := a.run? host xs
  ((∀ n, ∃ s, source n = .outOfFuel s) ∧ (∀ gas, target gas = some .OutOfFuel)) ∨
    ∃ obs result, Answer a xs host obs result ∧
      Settles source (fun r => ∃ s, r = .outOfFuel s) (.done obs) ∧
      Settles target (· = some .OutOfFuel) (some result)

end Fir.Scalar
