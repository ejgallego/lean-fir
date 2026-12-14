import FirBlueprint.Targets.PairProgram
import FirTalos.ConcreteResolver

open Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

section
attribute [local cbv_opaque] Lean.Name.toString

/-- All 10 runtime imports of the pair symbolic module resolve to concrete W6 hosts. -/
theorem pair_resolved (first : Bool) (valid : validateModule (symbolic first) = .ok ()) :
    ∃ hosts, FirTalos.Concrete.resolveHosts (symbolic first) = .ok hosts := by
  cases h : FirTalos.Concrete.resolveHosts (symbolic first) with
  | ok hosts => exact ⟨hosts, rfl⟩
  | error err =>
    have ok : (FirTalos.Concrete.resolveHosts (symbolic first)).isOk = true := by
      simp only [FirTalos.Concrete.resolveHosts, valid, pure, Except.pure, Bind.bind, Except.bind]
      dsimp only [symbolic]
      cbv
    rw [h] at ok
    contradiction

/-- Concrete host resolution preserves the exact 10 runtime import keys in declaration order. -/
theorem pair_resolved_keys {first : Bool} {hosts : ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts (symbolic first) = .ok hosts) :
    hosts.hosts.map (·.key) = operations.toList.map ImportKey.runtime := by
  rw [resolveHosts_preserves_import_keys resolved]
  dsimp only [symbolic]
  cbv

end

/-- Concrete host resolution produces all 10 runtime hosts for the pair module. -/
theorem pair_resolved_length {first : Bool} {hosts : ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts (symbolic first) = .ok hosts) :
    hosts.hosts.length = 10 := by
  rw [resolveHosts_preserves_import_count resolved]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
