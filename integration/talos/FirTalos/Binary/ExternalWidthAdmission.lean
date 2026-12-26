import FirTalos.Binary.ExternalFixedWidthCheck
import FirTalos.Binary.ExternalRuntimeCheck

/-!
# Checked compilation of a fixed-width scalar entry

The compiler resolves a concrete export on its emitted bytes. Successful
results pair that binary artifact with the contract for every legal input.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ExternalWords
open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Linking FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

abbrev CheckedWidth (m : Spec.Module) (entries : Array Name) (entry : Name) :=
  { a : CompiledArtifact typedBinaryBackend m.program entries entry //
    MeetsContract binaryModel a scalarPrimitives.meaning (scalarExternalTarget m) }

theorem checkedWidth_sound {m : Spec.Module} {entries : Array Name} {entry : Name}
    (a : CompiledArtifact typedBinaryBackend m.program entries entry)
    (source : checkSource m entry = true)
    (imports : wordRuntimeImports a.artifact.source = true) :
    MeetsContract binaryModel a scalarPrimitives.meaning (scalarExternalTarget m) := by
  obtain ⟨ok, cache, priv, typed⟩ := checkSource_sound source
  exact binaryMeetsContract_fixedWidth_of_binary a ok cache priv typed
    ((wordRuntimeImports_iff _).mp imports)

/-- Compile once and use the selected entry's decoded symbol and ABI. -/
def compileWidth (m : Spec.Module) (entries : Array Name) (entry : Name) :
    Option (CheckedWidth m entries entry) := do
  if ok : checkSource m entry = true then
    match compiled : typedBinaryBackend.compile m.program entries with
    | .error _ => none
    | .ok b =>
      match exported : typedBinaryBackend.lookupExport b entry with
      | none => none
      | some (idx, abi) =>
        if imports : wordRuntimeImports b.source = true then
          let a := CompiledArtifact.mk b idx abi compiled exported
          some ⟨a, checkedWidth_sound a ok imports⟩
        else none
  else none

end FirTalos.Binary.ExternalWords
