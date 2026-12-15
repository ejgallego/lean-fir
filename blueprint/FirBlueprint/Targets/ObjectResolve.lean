import FirBlueprint.Targets.ObjectBoundaryReached
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)


section
attribute [local cbv_opaque] Lean.Name.toString

/-- Both import tables resolve. No external provider is needed for dispatch. -/
theorem resolved (valid : validateModule s.symbolic = .ok ()) :
    ∃ hosts, resolveHosts s.symbolic = .ok hosts := by
  cases h : resolveHosts s.symbolic with
  | ok hosts => exact ⟨hosts, rfl⟩
  | error err =>
    have ok : (resolveHosts s.symbolic).isOk = true := by
      simp only [resolveHosts, valid, pure, Except.pure, Bind.bind, Except.bind]
      rcases s with ⟨_, tb⟩
      cases tb <;> cbv
    rw [h] at ok
    contradiction

end

/-- The order of resolved hosts is exactly the order of first use. -/
theorem resolved_keys (s : Shape) {hosts : ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts s.symbolic = .ok hosts) :
    hosts.hosts.map (·.key) = s.operations.toList.map ImportKey.runtime := by
  rw [resolveHosts_preserves_import_keys resolved]
  apply List.ext_getElem
  · simp [symbolic]
  · intro i h1 h2
    simp [symbolic, runtimeImport]

/-- Concrete host resolution produces 9 hosts when the result binder is tagged
and 8 hosts when it is general. -/
theorem resolved_length (s : Shape) {hosts : ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts s.symbolic = .ok hosts) :
    hosts.hosts.length = if s.taggedBinder then 9 else 8 := by
  rw [resolveHosts_preserves_import_count resolved]
  simp [symbolic, s.operations_size]


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
