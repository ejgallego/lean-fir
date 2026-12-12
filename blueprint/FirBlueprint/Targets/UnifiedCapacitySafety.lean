import FirBlueprint.Targets.SourceFuel
import FirBlueprint.Targets.ArrayFragmentPreservation

/-! Source validation checks each requested Array capacity separately.
The cumulative target byte budget is irrelevant to this check. -/

open Lean Fir.LeanIR.Impure
open private validationExternals arrayEmptyWithCapacityExternal from Fir.Validation.LCNF
open private FirBlueprint.Targets.ArrayFragment.readNat from FirBlueprint.Targets.ArrayFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment

/-- At every reachable creation request, any decoded capacity is within
the source handler's domain. This condition makes no assertion about
termination, target memory or the number of earlier requests. -/
def CapacitiesFit (start : MachineState) : Prop :=
  ∀ {count current waiting types type value n},
    ExecSteps validationExternals count start current →
    coreStep current = .external
      ⟨``Array.emptyWithCapacity, types, type, #[.erased, value]⟩ waiting →
    NatArgument waiting.runtime value n → n < UInt32.size

namespace CapacitiesFit

variable {start next : MachineState} {count fuel : Nat} {obs : Observation}

theorem after (h : CapacitiesFit start) (path : ExecSteps validationExternals count start next) :
    CapacitiesFit next :=
  fun suffix call nat => h (FirTalos.Concrete.execSteps_trans_exact path suffix) call nat

theorem advance (h : CapacitiesFit start) (first : executeStep validationExternals start = .next next) :
    CapacitiesFit next := h.after (.step first (.refl _))

/-- The handler would have faulted instead of returning successfully
if a reachable creation request had decoded an oversized capacity. -/
theorem of_return {result : Value}
    (done : run fuel validationExternals start = .done obs)
    (returned : obs.outcome = .returned result) :
    CapacitiesFit start := by
  intro count current waiting types type value n path call natural
  by_contra tooBig
  have large : 4294967295 < n := by unfold UInt32.size at *; omega
  let fault := RuntimeFault.externalFailure ``Array.emptyWithCapacity
    "Array.emptyWithCapacity exceeds the Wasm32 capacity range"
  have fails : executeStep validationExternals current = .done (observe waiting (.fault fault)) := by
    rw [executeStep, call]
    have rejected : validationExternals.call
        ⟨``Array.emptyWithCapacity, types, type, #[.erased, value]⟩ waiting.runtime = .error fault := by
      simp (config := {decide := true}) only [validationExternals, ↓reduceIte]
      simp [arrayEmptyWithCapacityExternal, FirBlueprint.Targets.ArrayFragment.readNat natural, large,
        Bind.bind, Except.bind, pure, Except.pure, fault]
      rfl
    simp only [rejected]
  obtain ⟨_, _, steps, last⟩ := run_done_sound _ _ _ _ done
  have same := FirTalos.Correctness.ExecSteps.final_eq_of_done steps last path fails
  subst current
  rw [last] at fails
  cases fails
  contradiction

end CapacitiesFit

/-- Either a small overall budget or the local capacity check suffices
for replay. Only the latter is needed to invert a successful source run. -/
def CanReplay (bytes : Nat) (s : MachineState) : Prop :=
  bytes < UInt32.size ∨ CapacitiesFit s

namespace CanReplay

variable {bytes cost count : Nat} {s t : MachineState}

theorem reduce (h : CanReplay bytes s) (le : cost ≤ bytes) : CanReplay cost s :=
  Or.imp_left (Nat.lt_of_le_of_lt le) h

theorem after (h : CanReplay bytes s) (path : ExecSteps validationExternals count s t) :
    CanReplay bytes t :=
  Or.imp_right (fun fit => fit.after path) h

theorem advance (h : CanReplay bytes s) (head : executeStep validationExternals s = .next t) :
    CanReplay bytes t := h.after (.step head (.refl _))

end CanReplay

end FirBlueprint.Targets.UnifiedFragment
