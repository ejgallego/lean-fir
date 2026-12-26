import FirTalos.HostedValidate.Lower
import FirTalos.HostedValidate.Route
import FirTalos.HostedValidate.Tail
import FirTalos.HostedValidate.Fallthrough
import FirTalos.HostedValidate.Resolve

namespace FirTalos.HostedValidate

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.HostedSteps
open private strictFlow_empty_of_lower from FirTalos.HostedValidate.Lower

/-- Lowering and the first direct self-tail transformation preserve an
empty output stack. This is also the balance fact needed before the
linker's checked-decrement pass. -/
theorem strictFlow_of_checked_binary
    {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (checked : Spec.checkModule .bits32 mod = true) :
    ∀ fn ∈ art.source.functions.toList, StrictFlow art.source fn [] [] fn.body [] := by
  have low := compileBinaryArtifact_source compiled
  obtain ⟨raw, lower, _⟩ := Coverage.lowerWithTailCalls_preserves_module_tables low
  simp only [lowerWithTailCalls, lower, Except.mapError, Bind.bind, Except.bind] at low
  cases eq : TailCall.eliminateDirectSelfCalls raw true with
  | error e => rw [eq] at low; cases low
  | ok result =>
    rw [eq] at low
    simp only [pure, Except.pure, Except.ok.injEq] at low
    have rawValid := TailCall.validateInput_of_eliminateDirectSelfCalls eq
    rw [← low]
    exact strictFlow_of_tailCall rawValid eq (strictFlow_empty_of_lower checked lower rawValid)
      (functionBodyFallsThrough_false_of_lower lower)

/-- Every requested entry in a successfully compiled binary of a checked
module has a hosted artifact, even when the linker routed lazy constants. -/
theorem artifacts_of_checked_binary
    {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (checked : Spec.checkModule .bits32 mod = true) :
    ∀ entry ∈ entries, Nonempty (CompiledArtifact FirTalos.hostedBackend mod.program entries entry) := by
  apply artifacts_of_binary_strict compiled
  intro r route valid
  have source := (FirTalos.Routed.compiled_inv compiled).2.2
  apply strictBody_of_route source.valid route valid
  exact fun fn mem => ⟨[], strictFlow_of_checked_binary compiled checked fn mem⟩

end FirTalos.HostedValidate

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract

theorem binaryMeetsContract_constants_of_binary
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround) :
    MeetsContract binaryModel artifact src tgt := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨hosted⟩ := HostedValidate.artifacts_of_checked_binary compiled
    (accepted_start accepted).1 entry request
  exact binaryMeetsContract_constants_compiled artifact hosted accepted ops unchanged
    noGround

end FirTalos.Linking
