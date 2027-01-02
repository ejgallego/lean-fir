module

public import FirTalos.Binary.ClosurePositions
public import FirTalos.Binary.RoutedArtifact
public import FirTalos.Binary.RoutedSuccess
public import FirTalos.Binary.ExternalWarmContract

/-!
# What remains of hosted compilation after successful binary linking

The linker has already checked the prepared names and routed the exports.
The raw route succeeds and keeps symbolic validation. The remaining
failure case records a rejection by the Talos module validator.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit

variable {p : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}

/-- No source support hypothesis is needed once the binary has compiled. -/
theorem validated_route_of_binary (compiled : compileBinaryArtifact p entries = .ok art) :
    ∃ r, CachedExport.route art.source entries = .ok r ∧ validateModule r = .ok () := by
  have lowered := compileBinaryArtifact_source compiled
  have rows := hostedRouteNamesHaveRows_of_lower_success (RoutedOps.code_of_binary compiled) lowered
  obtain ⟨r, ok⟩ := CachedExport.route_success_of_guard art.source entries rows
    (RoutedOps.cacheGuard_of_binary compiled)
  exact ⟨r, ok, RoutedOps.validate_route
    (Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success lowered) ok⟩

/-- A binary gives hosted artifacts for all requested names unless the
target validator rejects their common routed module. -/
theorem artifacts_of_binary_or_targetError (compiled : compileBinaryArtifact p entries = .ok art) :
    (∀ entry ∈ entries, Nonempty (CompiledArtifact FirTalos.hostedBackend p entries entry)) ∨
      (∃ r message, CachedExport.route art.source entries = .ok r ∧
        validateModule r = .ok () ∧ adapt r Fir.Wasm.Symbol.spelling = .error (.targetValidation message)) := by
  obtain ⟨r, routed, valid⟩ := validated_route_of_binary compiled
  have data := (ExportRoutingRefinement.route_image
    (Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success (compileBinaryArtifact_source compiled))
    routed).1.data
  rcases routed_artifacts_or_targetError (RoutedOps.code_of_binary compiled)
      (compileBinaryArtifact_source compiled) routed
      ((FirTalos.Binary.HelperStays.closuresResolve_of_binary compiled).of_tables (by rw [data]) (by rw [data])
        (by rw [data])) with allEntries | ⟨message, bad⟩
  · exact .inl allEntries
  · exact .inr ⟨r, message, routed, valid, bad⟩

end FirTalos.HostedSteps

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract

/-- For core and cache operations the binary contract now depends on
target acceptance alone among the hosted compilation obligations. -/
theorem binaryMeetsContract_constants_or_targetError
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f) :
    MeetsContract binaryModel artifact src tgt ∨
      (∃ r message, CachedExport.route artifact.artifact.source entries = .ok r ∧
        validateModule r = .ok () ∧ adapt r Fir.Wasm.Symbol.spelling = .error (.targetValidation message)) := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  rcases artifacts_of_binary_or_targetError compiled with allEntries | bad
  · obtain ⟨h⟩ := allEntries entry request
    exact .inl (binaryMeetsContract_constants_compiled artifact h accepted ops
      unchanged)
  · exact .inr bad

end FirTalos.Linking
