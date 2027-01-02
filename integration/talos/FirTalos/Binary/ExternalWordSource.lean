module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.Coverage
public import Fir.Wasm.Emit.ResidentPanicReport
public import FirTalos.Binary.ExternalWordFresh
public import FirTalos.HostedCacheABI
public import FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedCacheABI
import all FirTalos.HostedBackend
import all Fir.Wasm.Emit.ResidentPanicReport

/-!
# Source origin of external import keys

Successful compilation preserves the imports of the original module.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete

open private lowerExternalImport lower_success_externalImports from FirTalos.HostedCacheABI
open private filterMapM_source_of_mem findDecl_of_nameUnique_mem from FirTalos.HostedBackend

/-- Each external row in a successfully compiled accepted artifact is emitted
from a source external declaration with the same key. -/
theorem sourceExternal_of_key {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    {imp : Fir.Wasm.Import} {n : Name}
    (mem : imp ∈ art.source.imports) (key : imp.key = .external n) :
    ∃ d attr, mod.program.findDecl? n = some d ∧ d.value = .extern attr ∧
      Fir.Wasm.externalImport d = .ok imp := by
  have lower := compileBinaryArtifact_source compiled
  obtain ⟨raw, rawLower, importsEq, _, _, _, _⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lower
  obtain ⟨externalImports, externalMap, importShape⟩ :=
    lower_success_externalImports rawLower
  have externalMapList :
      mod.program.decls.toList.filterMapM lowerExternalImport = .ok externalImports.toList := by
    rw [← Array.toList_filterMapM, externalMap]
    rfl
  have namesUnique := Fir.Compiler.Coverage.accepted_program_names_unique accepted
  rw [importsEq, importShape] at mem
  rcases Array.mem_append.mp mem with runtimeMem | externalMem
  · obtain ⟨i, hIdx, at_⟩ := Array.mem_iff_getElem.mp runtimeMem
    rw [Array.getElem_mapIdx hIdx] at at_
    have keyEq := key
    rw [← at_] at keyEq
    simp [Fir.Wasm.runtimeImport] at keyEq
  · obtain ⟨d, dMem, loweredImport⟩ :=
      filterMapM_source_of_mem externalMapList (by simpa using externalMem)
    cases value : d.value with
    | code body =>
        simp [lowerExternalImport, value] at loweredImport
    | extern attr =>
        have emitted : Fir.Wasm.externalImport d = .ok imp := by
          simp only [value, lowerExternalImport] at loweredImport
          cases result : Fir.Wasm.externalImport d with
          | error error => simp [result] at loweredImport
          | ok out => simpa [result] using loweredImport
        have dName : d.name = n := by
          have names := (Fir.Wasm.externalImport_names emitted).1
          rw [names] at key
          injection key with same
        exact ⟨d, attr,
          findDecl_of_nameUnique_mem namesUnique (Array.mem_toList_iff.mp dMem) dName,
          value, emitted⟩

/-- An external import lowered from a non-panic declaration satisfies
`ResidentPanicReport.isPanicImport imp = false`. -/
theorem isPanicImport_false_of_externalImport {d : Spec.Decl} {attr : Lean.ExternAttrData}
    {imp : Fir.Wasm.Import}
    (ext : d.value = .extern attr) (emitted : Fir.Wasm.externalImport d = .ok imp)
    (notPanic : Spec.isPanicCore d.name attr = false) :
    ResidentPanicReport.isPanicImport imp = false := by
  unfold Fir.Wasm.externalImport at emitted
  dsimp only at emitted
  cases hSig : ({ params := d.params.map (·.type), result := d.type } : Fir.Wasm.ExternalTypes).signature with
  | error _ => simp [hSig, bind, Except.bind] at emitted
  | ok sig =>
    simp only [hSig, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
    cases emitted
    apply ResidentPanicReport.isPanicImport_of_nonPanic
    · intro hEq
      simp only [Fir.Wasm.Import.declaration?, Option.some.injEq] at hEq
      rw [hEq] at notPanic
      simp [Spec.isPanicCore] at notPanic
      exact notPanic.1 rfl
    · intro types hT
      simp only [Option.some.injEq] at hT
      cases hT
      simp [ext, notPanic]

end FirTalos.Binary.ExternalWords
