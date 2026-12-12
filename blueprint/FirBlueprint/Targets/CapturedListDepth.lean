import FirBlueprint.Targets.CapturedListFuel
import FirBlueprint.Targets.CapturedListReads

/-! Exact nesting depth for the two real generated programs. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

variable {m : Wasm.Module} {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
  {runtime : RuntimeState} {w : RefinementWitness} {summing : Bool}
  {input : Value} {word : Word32} {xs : List Nat}

/-- Depth depends on the spine alone. Even if the caller has no room
for the additions, resource errors during unwinding do not change it. -/
theorem depth (layout : Layout summing m env)
    (related : ConcreteRuntimeRel st.host.runtime w runtime) (clean : st.host.failure? = none)
    (list : EncodedNatList runtime input xs) (operand : ValueRel w .tobject (.word32 word) input)
    (gas : Nat) :
    Wasm.run gas m 6 st [physicalOfLane (.word32 word)] env = .OutOfFuel ↔
      gas < 3 * xs.length + 2 := by
  induction xs generalizing input word gas with
  | nil =>
    cases list
    have read := getTag_read related clean operand (show getTag runtime (.object (.tagged 0)) = .ok 0 by rfl)
    cases gas with
    | zero =>
      rw [Wasm.run_eq layout.localFn, layout.body]
      simp [listFn, branch, Wasm.exec, Wasm.execOne.eq_def]
    | succ k =>
      rw [nil_fuel layout read, List.length_nil]
      omega
  | cons n xs ih =>
    have tag : getTag runtime input = .ok 1 := by cases list with | cons h => exact h
    obtain ⟨_, tailWord, _, headRead, tailRead, rest, represented, _⟩ :=
      cons_read_projections related clean operand list
    have step := cons_fuel layout (getTag_read related clean operand tag) headRead tailRead
    rw [List.length_cons]
    by_cases ge : 3 ≤ gas
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [Nat.add_comm 3 k, step, ih rest represented]
      omega
    · have low := (step 0).mpr ((ih rest represented 0).mpr (by omega))
      refine iff_of_true ?_ (by omega)
      by_contra ran
      exact ran ((Wasm.run_fuel_mono (show gas ≤ 0 + 3 by omega) ran).symm.trans low)

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
