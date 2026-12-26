import FirTalos.Binary.ExternalArgumentSound
import FirTalos.Binary.ExternalImportContract

/-!
# Scalar helper bounds from declaration types

An emitted helper that reads a narrow argument as an i32 may rely on the
declared range. This theorem derives that range for every related request
and keeps both the binary behavior and the public headroom condition on
the original scalar oracle.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

theorem binaryMeetsContract_words_of_bounds
    {F : Name → Fir.Wasm.Function → Prop} {limit : Name → Option Nat}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (typed : WordDeclarations mod)
    (bounds : DeclaredBounds mod limit)
    (ops : WordRuntimeImports artifact.artifact.source)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (guardedTarget (boundedArgs limit) (scalarExternalTarget mod)))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  exact binaryMeetsContract_constants_guarded_words artifact h accepted request noGround
    privateImports (scalarPrimitives.admissible mod) (fun _ _ _ _ _ => rfl) typed
    (fun i mem op key => (ops i mem op key).1) (boundedArgs_valid bounds) facts steps
    (ops.absent.warm compiled)

end FirTalos.Linking
