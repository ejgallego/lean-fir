module

public import FirTalos.HostedAdapterCoverage
public import FirTalos.Binary.RoutedValidate

/-!
# Hosted compilation after routing cached exports

The same adapted module serves every requested entry. Reordering the first
uses of runtime calls cannot invalidate the routed module's import table.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.Wasm Fir.Wasm.Emit Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {p : ImpureProgram} {entries : Array Name} {lowered r : Fir.Wasm.Module}

/-- A routed export set, including lazy constants, has no source validation,
name resolution or adapter error other than a possible target rejection. -/
theorem routed_artifacts_or_targetError
    (code : EntriesHaveCode p entries)
    (compiled : lowerWithTailCalls p = .ok lowered)
    (routed : CachedExport.route lowered entries = .ok r) (fits : ClosuresResolve r) :
    (∀ entry ∈ entries, Nonempty (CompiledArtifact FirTalos.hostedBackend p entries entry)) ∨
      (∃ message, adapt r Fir.Wasm.Symbol.spelling = .error (.targetValidation message)) := by
  have valid := RoutedOps.validate_route
    (Coverage.validateModule_of_lowerWithTailCalls_success compiled) routed
  rcases adapt_or_targetError Fir.Wasm.Symbol.spelling valid with ⟨target, ok⟩ | bad
  · exact .inl fun _ member => hostedBackend_compiles_and_resolves_of_code
      code member compiled routed fits ok
  · exact .inr bad

/-- With the guard for the matching cached calls even routing success
follows from the source and the lowered table. -/
theorem guarded_artifacts_or_targetError
    (code : EntriesHaveCode p entries)
    (compiled : lowerWithTailCalls p = .ok lowered)
    (guarded : CachedExport.RouteNamesHaveCacheGuard lowered lowered.initializers entries.toList)
    (fits : ClosuresResolve lowered) :
    (∀ entry ∈ entries, Nonempty (CompiledArtifact FirTalos.hostedBackend p entries entry)) ∨
      (∃ r message, CachedExport.route lowered entries = .ok r ∧
        adapt r Fir.Wasm.Symbol.spelling = .error (.targetValidation message)) := by
  obtain ⟨r, routed⟩ := CachedExport.route_success_of_guard lowered entries
    (hostedRouteNamesHaveRows_of_lower_success code compiled) guarded
  have data := (ExportRoutingRefinement.route_image
    (Coverage.validateModule_of_lowerWithTailCalls_success compiled) routed).1.data
  rcases routed_artifacts_or_targetError code compiled routed
      (fits.of_tables (by rw [data]) (by rw [data]) (by rw [data])) with ok | ⟨message, bad⟩
  · exact .inl ok
  · exact .inr ⟨r, message, routed, bad⟩

end FirTalos.HostedSteps
