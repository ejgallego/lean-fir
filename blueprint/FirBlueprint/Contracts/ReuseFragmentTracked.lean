import FirBlueprint.Contracts.ReuseFragment
import Fir.Wasm.WellFormed

/-! The object-only reuse fragment at the production retained-capacity boundary. -/

open Lean
open Fir.LeanIR (ImpureProgram)
open Fir.Wasm (reuseCapacitySafeProgram)

namespace FirBlueprint.Contracts.ReuseFragment

/-- Source syntax enforces separate lexical scopes for objects and tokens.
The production pass starts with empty facts in each declaration and uses
the constructor's concrete layout to track capacities. A reset of unknown
provenance can execute, but its token cannot be used for reuse. -/
structure TrackedReuseProgram (program : ImpureProgram) (entryName : Name) : Prop where
  source : ReuseProgram program entryName
  capacity : reuseCapacitySafeProgram program = true

def checkTrackedReuseProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  checkReuseProgram program entryName && reuseCapacitySafeProgram program

theorem checkTrackedReuseProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkTrackedReuseProgram program entryName = true ↔ TrackedReuseProgram program entryName := by
  rw [checkTrackedReuseProgram, Bool.and_eq_true, checkReuseProgram_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.source, h.capacity⟩⟩

instance (program : ImpureProgram) (entryName : Name) :
    Decidable (TrackedReuseProgram program entryName) :=
  decidable_of_iff _ (checkTrackedReuseProgram_iff program entryName)

end FirBlueprint.Contracts.ReuseFragment
