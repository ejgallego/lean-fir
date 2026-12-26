import FirTalos.Binary.ExternalImportContract
import FirTalos.Binary.ExternalProbe

/-!
# Runnable premises for mixed runtime and scalar imports

Both exports of the mixed probe pass ownership and the ordinary import
test. No refinement, installation or specialization is run by the test.
The final theorem still takes the backend's implementation and installation
laws for the primitive. The guards exercise the concrete premises separately.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalProbe

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit FirTalos.Linking
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open private addProgram addModule mixedProgram from FirTalos.Binary.ExternalProbe
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

private def exports : Array Name := #[`zero, `box_probe]

private def boxOrExternal (i : Fir.Wasm.Import) : Bool :=
  match i.key with
  | .runtime (.box _ _) | .external _ => true
  | _ => false

def importCheck : Bool :=
  exports.toList.all (fun e => (Spec.checkTier1Ownership .bits32 addModule e).isOk) &&
  match typedBinaryBackend.compile addModule.program exports with
  | .ok art => art.source.imports.toList.all boxOrExternal
  | .error _ => false

#guard importCheck
#guard !boxOrExternal (runtimeImport 0 (.dec 1 true none))

private theorem private_add : PrivateScalarImports addModule := by
  intro n d found attr ext
  have mem : d ∈ mixedProgram.decls := Array.mem_of_find?_eq_some found
  have eq : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
  subst n
  simp only [mixedProgram, addProgram, Fir.Compiler.ContractProbes.externCall, Array.mem_push] at mem
  simp [Array.mem_def] at mem
  rcases mem with (rfl | rfl) | rfl
  · cases ext
  · rfl
  · cases ext

/-- The executable conditions imply acceptance and the entire condition
on runtime imports. Blueprint tags are `program-instance` and `retain-control`. -/
theorem importCheck_sound {e : Name} (checked : importCheck = true)
    (artifact : CompiledArtifact typedBinaryBackend addModule.program exports e) :
    Accepted addModule e ∧ WordRuntimeImports artifact.artifact.source := by
  obtain ⟨_, bytes⟩ := CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled
  have request := CompiledAbi.requested_of_resolved bytes artifact.exported
  unfold importCheck at checked
  rw [artifact.compiled] at checked
  simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at checked
  refine ⟨?_, ?_⟩
  · have ok := checked.1 e request
    unfold Accepted
    cases run : Spec.checkTier1Ownership .bits32 addModule e with
    | ok _ => rfl
    | error err => rw [run] at ok; cases ok
  · intro i mem op key
    have ok := checked.2 i mem
    unfold boxOrExternal at ok
    rw [key] at ok
    cases op <;> try contradiction
    exact ⟨.inl (.inr (.inl (.inr (.inr ⟨_, _, rfl⟩)))), fun _ _ eq => by cases eq⟩

/-- The remaining parameters describe the emitted helpers. Both entries
use the same private primitive. Blueprint tags are `program-instance` and
`retain-control`. -/
theorem mixed_contract_of_importCheck {F : Name → Fir.Wasm.Function → Prop} {e : Name}
    (checked : importCheck = true)
    (artifact : CompiledArtifact typedBinaryBackend addModule.program exports e)
    (h : CompiledArtifact FirTalos.hostedBackend addModule.program exports e)
    (facts : HelperFacts F (ExternalDecl addModule) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (scalarExternalTarget addModule))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false →
      ∀ n, ExternalDecl addModule n → Installs F n s) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget addModule) := by
  obtain ⟨accepted, ops⟩ := importCheck_sound checked artifact
  exact binaryMeetsContract_words_of_imports artifact h accepted (fun _ _ eq => by cases eq)
    (fun eq => by cases eq) private_add uint32Add_declarations ops facts steps

end FirTalos.Binary.ExternalProbe
