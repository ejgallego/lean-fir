import FirTalos.Binary.BinaryModel
import FirTalos.Binary.CompiledDecode
import FirTalos.Binary.HelperStays
import FirTalos.Binary.SlotsKept

/-!
# Kept warm constants are source functions

If a compiled binary keeps a lazy constant whose name comes from an external
declaration, its closed linked module would need a function under that name.
The linker absence premise rules that out, so each kept slot is a source
function.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.Wasm Fir.Compiler.Contract
open Fir.Wasm.Emit.BinaryNames (reference)
open FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (valid_declarations)

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}

/-- Every kept slot of a compiled binary is a function of its source when no
external initializer name is present in the linked function table. -/
theorem slots_defined_of_initializer_absent
    (success : compileBinaryArtifact program entries = .ok art)
    (absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → n ∈ art.source.initializers →
      ∀ f ∈ art.linked.functions, f.name ≠ n) :
    ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n := by
  intro n slot
  by_cases sourceFunctionName : n ∈ art.source.functions.toList.map Function.name
  · obtain ⟨f, hf, named⟩ := List.mem_map.mp sourceFunctionName
    exact ⟨f, Array.mem_toList_iff.mp hf, named⟩
  · have sourceValid : validateModule art.source = .ok () :=
      Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
        (Fir.Compiler.Contract.compileBinaryArtifact_source success)
    have declared := binarySlots_declared slot
    rw [valid_declarations sourceValid] at declared
    obtain ⟨sourceSig, sourceSignature⟩ :=
      FirTalos.Renaming.initializers_known sourceValid n declared
    simp only [Module.callSignature?] at sourceSignature
    have sourceFunctionFound : art.source.functions.find? (·.name == n) = none := by
      cases found : art.source.functions.find? (·.name == n) with
      | none => rfl
      | some f =>
        have named : f.name = n := by simpa using Array.find?_some found
        apply False.elim
        apply sourceFunctionName
        exact List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr
          (Array.mem_of_find?_eq_some found), named⟩
    have referenceIdentity : reference art.source n = n := by
      unfold reference
      have notNamed : n ∉ art.source.functions.toList.map Function.name := sourceFunctionName
      simp [notNamed]
    have linkedInitializer : n ∈ art.linked.initializers := by
      rw [← referenceIdentity]
      exact binarySlots_linked slot
    obtain ⟨rows, decoded, linkedValid⟩ := compileBinaryArtifact_decodes success
    obtain ⟨linkedSig, linkedSignature⟩ :=
      FirTalos.Renaming.initializers_known linkedValid.valid n
        (Array.mem_toList_iff.mpr linkedInitializer)
    simp only [Module.callSignature?, linkedValid.closed] at linkedSignature
    cases imported : art.source.imports.find? (·.declaration? == some n) with
    | some imp =>
      have impMem : imp ∈ art.source.imports := Array.mem_of_find?_eq_some imported
      have impDecl : imp.declaration? = some n := by simpa using Array.find?_some imported
      have impKey : imp.key = .external n := by
        cases key : imp.key with
        | runtime op => simp [Import.declaration?, key] at impDecl
        | external name =>
          have same : name = n := by simpa [Import.declaration?, key] using impDecl
          subst name
          rfl
      cases linkedFunction : art.linked.functions.find? (·.name == n) with
      | none => simp [linkedFunction] at linkedSignature
      | some f =>
        have fMem : f ∈ art.linked.functions := Array.mem_of_find?_eq_some linkedFunction
        have fName : f.name = n := by simpa using Array.find?_some linkedFunction
        exact False.elim (absent imp impMem n impKey (Array.mem_toList_iff.mp declared) f fMem fName)
    | none =>
      rw [imported] at sourceSignature
      rw [sourceFunctionFound] at sourceSignature
      simp at sourceSignature

theorem external_slots_defined
    (success : compileBinaryArtifact program entries = .ok art)
    (absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n →
      ∀ f ∈ art.linked.functions, f.name ≠ n) :
    ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n :=
  slots_defined_of_initializer_absent success fun i mem n key _ => absent i mem n key

end FirTalos.Linking
