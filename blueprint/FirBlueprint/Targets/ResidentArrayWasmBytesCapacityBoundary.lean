import Fir.Validation.LCNF
import FirBlueprint.Targets.ResidentArrayWasmBytes

/-! A capacity that fits an immediate Nat can exceed the resident Array's
32-bit allocation extent. -/

namespace FirBlueprint.Targets.ResidentArrayWasmBytes

open Fir.LeanIR.Impure Fir.Wasm.Concrete
open private validationExternals from Fir.Validation.LCNF

/-- The first capacity whose Array header and slots occupy 2^32 bytes. -/
def overflowCapacity : Nat := 2^29 - 4

attribute [local cbv_eval] Wasm.execOne.eq_def

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 4000000 in
set_option maxHeartbeats 6000000 in
private theorem sizeTraps :
    Wasm.run 64 decoded 0 (decoded.initialStore (α := Unit))
      [.i32 19, .i32 15, .i32 (UInt32.ofNat (2 * overflowCapacity + 1))] .empty =
      .Trap decoded.initialStore "unreachable" := by
  cbv

/-- The source size export returns two at a representable immediate capacity
whose retained extent overflows wasm32. The decoded production export cannot
terminate successfully, with any postcondition. -/
theorem residentArrayCapacityBoundary :
    overflowCapacity ≤ maxImmediatePayload ∧
    residentArrayAllocationBytes overflowCapacity = UInt32.size ∧
    (∃ observation,
      ExecEvaluates validationExternals
        (initialState program sizeEntry
          #[.object (.tagged (UInt64.ofNat overflowCapacity)), .object (.tagged 7),
            .object (.tagged 9)]) observation ∧
      observation.outcome = .returned (.object (.tagged 2)) ∧
      findCell? observation.heap 0 =
        some (semanticArrayCell #[.object (.tagged 7), .object (.tagged 9)] overflowCapacity)) ∧
    decoded.findExport sizeEntry.toString = some 0 ∧
    ∀ post, ¬ Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded 0
      decoded.initialStore
      [.i32 19, .i32 15, .i32 (UInt32.ofNat (2 * overflowCapacity + 1))] post := by
  refine ⟨by decide, rfl, ?_, exported.1, ?_⟩
  · let initial := initialState program sizeEntry
      #[.object (.tagged (UInt64.ofNat overflowCapacity)), .object (.tagged 7), .object (.tagged 9)]
    let observation := match run 32 validationExternals initial with
      | .done observation => observation
      | .outOfFuel _ => default
    refine ⟨observation, run_done_sound _ _ 32 initial ?_, ?_, ?_⟩ <;>
      dsimp only [observation, initial] <;> cbv
  · intro post terminates
    obtain ⟨threshold, succeeds⟩ := terminates
    obtain ⟨_, _, success, _⟩ := succeeds (max 64 threshold) (Nat.le_max_right _ _)
    have stable := Wasm.run_fuel_mono (Nat.le_max_left 64 threshold) (fun exhausted => by
      have impossible := sizeTraps.symm.trans exhausted
      cases impossible)
    rw [stable, sizeTraps] at success
    cases success

end FirBlueprint.Targets.ResidentArrayWasmBytes
