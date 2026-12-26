import FirTalos.Binary.ContractConstantsWarm
import FirTalos.Binary.ExternalWarmCompiled

/-!
# A binary contract with routed import agreement derived from compilation
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Symbol (binaryName)
open FirTalos.Routed (RoutedLink)

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- All entry classes with core and cache imports. Both compilations
determine the same import slots and closure references, including on warm starts. -/
theorem binaryMeetsContract_constants_compiled
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround) :
    MeetsContract binaryModel artifact src tgt := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  exact binaryMeetsContract_constants artifact h accepted request ops unchanged noGround
    (fun _ _ link => WarmImports.compiled compiled h.compiled link)

end FirTalos.Linking
