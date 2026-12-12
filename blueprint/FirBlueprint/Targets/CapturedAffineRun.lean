import FirBlueprint.Targets.CapturedAffineCost

/-! Run the captured affine export on mathematical arguments. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

/-- Marshal the arguments in source order. The last parameter goes on top
of the Wasm stack. Decode the actual i32 result against the returned heap. -/
def run? (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (gas a b : Nat) : Option Nat := do
  let start := initialStore sym target.wasmModule unifiedProvider
  let (middle, l) ← (allocateNatural start.host.runtime.heap a).toOption
  let (heap, r) ← (allocateNatural middle b).toOption
  let idx ← target.wasmModule.findExport (``sourceAffineNat).toString
  let stack := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
  match Wasm.run gas target.wasmModule idx (replaceHeap start heap) stack hosts.env with
  | .Success values last => decodeResult? last values
  | _ => none

variable {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
  {a b gas more n : Nat}

theorem stable (hit : run? sym target hosts gas a b = some n) (le : gas ≤ more) :
    run? sym target hosts more a b = some n := by
  simp only [run?, Bind.bind, Option.bind_eq_some_iff] at hit ⊢
  obtain ⟨mid, first, pair, second, idx, found, result⟩ := hit
  refine ⟨mid, first, pair, second, idx, found, ?_⟩
  split at result <;> try contradiction
  rename_i ran
  rw [Wasm.run_fuel_mono le (fun exhausted => by rw [ran] at exhausted; contradiction), ran]
  exact result

/-- Once a result is obtained, every successful run agrees with it,
including runs with less fuel. -/
theorem unique {other answer : Nat} (hit : run? sym target hosts gas a b = some n)
    (also : run? sym target hosts other a b = some answer) : n = answer :=
  Option.some.inj ((stable hit (Nat.le_max_left gas other)).symm.trans
    (stable also (Nat.le_max_right gas other)))

/-- The runner has a sharp success threshold, even though its interface
collapses traps, missing exports and exhausted gas to the same option. -/
theorem threshold (hit : run? sym target hosts gas a b = some n) :
    ∃ limit ≤ gas, ∀ fuel answer, run? sym target hosts fuel a b = some answer ↔
      limit ≤ fuel ∧ answer = n := by
  induction gas with
  | zero =>
    exact ⟨0, le_rfl, fun fuel answer => by simp [stable hit (Nat.zero_le fuel), eq_comm]⟩
  | succ gas ih =>
    by_cases earlier : run? sym target hosts gas a b = some n
    · obtain ⟨limit, le, spec⟩ := ih earlier
      exact ⟨limit, Nat.le_succ_of_le le, spec⟩
    refine ⟨gas + 1, le_rfl, ?_⟩
    intro fuel answer
    constructor
    · intro success
      have eq := unique success hit
      subst answer
      exact ⟨by
        by_contra short
        exact earlier (stable success (by omega)), rfl⟩
    · rintro ⟨enough, rfl⟩
      exact stable hit enough

end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
