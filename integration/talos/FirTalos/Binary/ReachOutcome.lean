import FirTalos.Binary.SourceQuiet
import Fir.Compiler.WideCheck
import FirTalos.Binary.BinaryModel

/-!
# Privacy from acceptance and closed binary imports

The wide check rules out a reached panic primitive. A reached ordinary
public call would require an import, and the compiled module has none.
Together these facts give privacy along each admissible run.
-/

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.WideCheck Fir.Wasm
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {entry : Name} {entries : Array Name}
  {src : Spec.ExternalOracle .bits32} {input : SourceInput}
  {π : Spec.ExclusivityPolicy .bits32}

/-- Every bound call on the source run is ordinary and private. -/
theorem privateRun_of_accepted
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (visible : PublicImported m (binaryModel.imports art.artifact))
    (ok : Accepted m entry)
    (args : Spec.EntryArgs m entry input.args input.base)
    (owned : Spec.Owned m (Spec.start m entry input.args input.rt) [] Spec.noSlots input.base)
    (adm : Spec.ExternalOracle.Admissible m src) :
    PrivateRun m π src entry input := by
  intro time f xs fr now q at_ dispatch
  obtain ⟨name, d, found, external, _, _, pub, _, env, bound, _⟩ := dispatch
  subst f
  have regular := (wide_import ok.1 args owned adm at_ found external bound).1
  have eq := Array.find?_some found
  change (d.name == q.name) = true at eq
  rw [beq_iff_eq] at eq
  have included := visible d (Array.mem_of_find?_eq_some found) q.attr external
  change Spec.isPanicCore d.name q.attr = false →
    (m.metaOf d.name).publicIO = true → d.name ∈ binaryImports art.artifact at included
  rw [eq, pub, (binaryArtifact_selfContained_invariants art).2.2.2.2.1] at included
  exact ⟨regular, Bool.eq_false_iff.mpr (fun h => by simpa using included regular h)⟩

/-- No declaration-wide privacy or family coverage assumption is needed
for the source-side outcome split. -/
theorem outcome_of_accepted
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (visible : PublicImported m (binaryModel.imports art.artifact))
    (ok : Accepted m entry)
    (args : Spec.EntryArgs m entry input.args input.base)
    (owned : Spec.Owned m (Spec.start m entry input.args input.rt) [] Spec.noSlots input.base)
    (adm : Spec.ExternalOracle.Admissible m src)
    {u : SourceBehavior} (behavior : SourceBehaves m π src entry input u)
    (reason : String) :
    KeepsWorld input.rt.world u ∧
    ((ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∨
      ∃ n tr w why, Spec.atTime m π (strict reason src) (Spec.start m entry input.args input.rt) n =
        .inl (.definedFail tr w why)) := by
  exact ⟨outcome_world_at (privateRun_of_accepted (input := input) art visible ok args owned adm)
           ok.start.2 behavior,
    outcome_or_strict_fails_at ok.start.2 reason
      (privateRun_of_accepted (input := input) art visible ok args owned (strict_admissible adm)) behavior⟩

end FirTalos.Linking.SourceFailure
