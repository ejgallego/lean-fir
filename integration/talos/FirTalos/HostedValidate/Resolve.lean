module

public import FirTalos.HostedValidate.Stack
public import FirTalos.Binary.RoutedBinaryContract

@[expose] public section

namespace FirTalos.HostedValidate

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.HostedSteps

/-- Target validation follows from the strict flow of the actual routed
functions. The linker supplies all remaining hosted compilation stages. -/
theorem artifacts_of_binary_strict
    {p : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact p entries = .ok art)
    (strict : ∀ r, CachedExport.route art.source entries = .ok r →
      validateModule r = .ok () → ∀ fn ∈ r.functions.toList, StrictBody r fn) :
    ∀ entry ∈ entries, Nonempty (CompiledArtifact FirTalos.hostedBackend p entries entry) := by
  rcases artifacts_of_binary_or_targetError compiled with all | ⟨r, _, ok, valid, bad⟩
  · exact all
  · have lowered := (FirTalos.Routed.compiled_inv compiled).2.2
    have image := (ExportRoutingRefinement.route_image lowered.valid ok).1
    have noMemory : r.memory = none := by rw [image.data]; exact lowered.memory
    obtain ⟨target, adapted⟩ := adapt_ok_of_validateModule_noMemory
      (spell := Fir.Wasm.Symbol.spelling) valid noMemory (fun _ _ h => Fir.Wasm.Symbol.spelling_inj h) (strict r ok valid)
    rw [adapted] at bad
    contradiction

end FirTalos.HostedValidate
