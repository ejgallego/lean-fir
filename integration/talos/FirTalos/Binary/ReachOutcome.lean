module

public import FirTalos.Binary.SourceQuiet

/-!
# Reachable calls in the two strict runs

Changing an external oracle to fail on reports can shorten the run. Every
request it dispatches was already reached by the original run. This transports
both the selection of names and the private-call property.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {entry : Name} {src : Spec.ExternalOracle .bits32}
    {input : SourceInput} {π : Spec.ExclusivityPolicy .bits32}

/-- Every unfinished strict run is at the same state as the original run. -/
theorem reached_of_strict {n : Nat} {s : Spec.State .bits32} {reason : String}
    (empty : m.initOrder = [])
    (at_ : Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n =
      .inr s) :
    Spec.atTime m π src (Spec.start m entry input.args input.rt) n = .inr s := by
  have same := follows_atTime (m := m) (π := π) (entry := entry) (input := input)
    (I := fun _ _ => True) (strict_follows (src := src) reason)
    (by intro _ _ _ _ _ _ _ _ _ _; trivial) empty trivial n
  rw [at_] at same
  exact same.1

/-- A strict oracle only truncates the original run. -/
theorem AtDispatch.strict_run {P : Spec.Request .bits32 → Prop}
    (visible : AtDispatch m π src entry input P)
    (empty : m.initOrder = []) (reason : String) :
    AtDispatch m π (strict reason src) entry input P := by
  intro n f xs frames now q at_ sent
  exact visible (reached_of_strict empty at_) sent

end FirTalos.Linking.SourceFailure
