import FirTalos.Binary.SourceQuiet

/-!
# Reachable calls in the two strict runs

Changing an external oracle to fail on reports can shorten the run. Every
request it dispatches was already reached by the original run. This transports
both the selection of names and the private-call property.
-/

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {entry : Name} {src : Spec.ExternalOracle .bits32}
    {input : SourceInput} {π : Spec.ExclusivityPolicy .bits32}

/-- A strict oracle only truncates the original run. -/
theorem AtDispatch.strict_run {P : Spec.Request .bits32 → Prop}
    (visible : AtDispatch m π src entry input P)
    (empty : m.initOrder = []) (reason : String) :
    AtDispatch m π (strict reason src) entry input P := by
  intro n f xs frames now q at_ sent
  have same := follows_atTime (m := m) (π := π) (entry := entry) (input := input)
    (I := fun _ _ => True) (strict_follows (src := src) reason)
    (by intro _ _ _ _ _ _ _ _ _ _; trivial) empty trivial n
  rw [at_] at same
  exact visible same.1 sent

/-- Split source outcomes using only privacy on the calls actually reached.
The ownership checker need not rule out a declaration named panicCore. -/
theorem outcome_of_private_run (empty : m.initOrder = [])
    (calls : PrivateRun m π src entry input)
    {u : SourceBehavior} (behavior : SourceBehaves m π src entry input u)
    (reason : String) :
    KeepsWorld input.rt.world u ∧
    ((ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∨
      ∃ n tr w why, Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n =
        .inl (.definedFail tr w why)) := by
  exact ⟨outcome_world_at calls empty behavior,
    outcome_or_strict_fails_at empty reason (AtDispatch.strict_run calls empty reason) behavior⟩

end FirTalos.Linking.SourceFailure
