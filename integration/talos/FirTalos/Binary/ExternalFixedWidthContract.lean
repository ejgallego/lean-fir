import FirTalos.HostedValidate.Artifact
import FirTalos.Binary.ExternalFixedWidth
import FirTalos.Binary.ExternalByteControl

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps FirTalos.Binary.CompiledDecode
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalWords

/-- A checked binary of a private fixed-width scalar program on the
supported runtime imports. The linker supplies the hosted artifacts,
emitted helpers and their installation for the selected declarations. -/
theorem binaryMeetsContract_fixedWidth_of_binary
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (typed : TypedWords mod)
    (ops : WordRuntimeImports artifact.artifact.source) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨h⟩ := HostedValidate.artifacts_of_checked_binary compiled
    (accepted_start accepted).1 entry (Binary.CompiledAbi.requested_of_resolved bytes artifact.exported)
  exact binaryMeetsContract_fixedWidth_of_imports artifact h accepted noGround privateImports typed ops

end FirTalos.Linking


namespace FirTalos.Binary.ExternalByteControl
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Linking FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalSlots
open private mod program checks priv from FirTalos.Binary.ExternalByteControl

private theorem typed_byte : TypedWords mod := by
  intro n d found attr ext
  have mem : d ∈ program.decls := Array.mem_of_find?_eq_some found
  have name : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
  subst n
  simp [program, Fir.Compiler.ContractProbes.externCall, Array.mem_def] at mem
  rcases mem with rfl | rfl
  · cases ext
  · have eq : attr = ⟨[]⟩ := (LCNF.DeclValue.extern.inj ext).symm
    subst attr
    have row : SupportedWidth `UInt8.toUInt32 := by
      unfold SupportedWidth
      decide +kernel
    refine ⟨row, rfl, ?_⟩
    intro f made
    have same : some ResidentFixedWidth.uint8ToUInt32Function = some f := made
    cases same
    exact ⟨rfl, rfl⟩

/-- Widen a byte through the checked binary contract. Tags: `program-instance`, `retain-control`. -/
theorem widen_from_binary
    (checked : checks = true)
    (artifact : CompiledArtifact typedBinaryBackend mod.program #[`zero] `zero) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  unfold checks at checked
  rw [artifact.compiled] at checked
  simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at checked
  refine binaryMeetsContract_fixedWidth_of_binary artifact ?_ (fun _ _ eq => by cases eq)
    priv typed_byte ?_
  · unfold Accepted
    cases run : Spec.checkTier1Ownership .bits32 mod `zero with
    | ok _ => rfl
    | error err => rw [run] at checked; cases checked.1
  · intro i mem op key
    have ext := eq_of_beq (checked.2 i mem)
    rw [key] at ext
    cases ext

end FirTalos.Binary.ExternalByteControl
