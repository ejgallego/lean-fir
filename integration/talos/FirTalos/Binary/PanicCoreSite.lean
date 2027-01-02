module

public import FirTalos.Binary.PanicCoreInstalled
public import FirTalos.Binary.PanicCorePlacement
public import FirTalos.Binary.ExternalImport
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.PanicCorePlacement

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.Wasm.Emit Fir.Compiler.Contract Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.PanicCorePlacement
open FirTalos.Linking
open FirTalos.HostedSteps (boundOk)
open private installed_panic from FirTalos.Binary.PanicCorePlacement

/-- Name lookup in the prepared module selects the same import record,
including its argument and result kinds. -/
theorem compiled_prepared_external_lookup
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {imp : Fir.Wasm.Import} {name : Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (mem : imp ∈ art.source.imports) (key : imp.key = .external name) :
    (BinaryNames.prepare art.source).imports.find? (·.declaration? == some name) = some imp := by
  obtain ⟨i, lt, eq⟩ := Array.getElem_of_mem mem
  have found : art.source.imports[i]? = some imp := by rw [Array.getElem?_eq_getElem lt, eq]
  have target := compiled_prepared_external_import_index compiled found key
  unfold FirTalos.findImportTarget? at target
  obtain ⟨bound, _, first⟩ := Array.findIdx?_eq_some_iff_getElem.mp target
  refine Array.find?_eq_some_iff_getElem.mpr ⟨by simp [Fir.Wasm.Import.declaration?, key],
    i, bound, ?_, fun j lt' => ?_⟩
  · have prepared : (BinaryNames.prepare art.source).imports[i]? = some imp := by
      rw [FirTalos.Renaming.prepare_eq, FirTalos.Renaming.renMod_eq]
      simp [found, FirTalos.Renaming.renImport, key]
    exact (Array.getElem?_eq_some_iff.mp prepared).2
  · simpa using first j lt'

/-- The successful linker check determines the actual import signature. -/
theorem signature_of_compiled
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {imp : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (mem : imp ∈ art.source.imports) (key : imp.key = .external panicFunction.name) :
    imp.signature = panicFunction.signature := by
  obtain ⟨_, link⟩ := FirTalos.Linker.compiled_link compiled
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨_, _⟩, installed, _⟩ := boundOk link
  exact (installed_panic (compiled_prepared_external_lookup compiled mem key) installed).2.1

/-- For any compiled program, only the actual import key and the retained
call are needed to identify the reporting code in the decoded artifact. -/
theorem installation_of_compiled
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} {idx g : Nat} {tables : ClosureTables}
    {imp : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (bytes : Decoded art.linked art.bytes rs decoded)
    (heap : FirTalos.Linker.HeapStart art.linked g)
    (descriptors : tables.descriptors = art.source.closureDescriptors)
    (mem : imp ∈ art.source.imports) (key : imp.key = .external panicFunction.name)
    (call : FirTalos.callIndex? art.linked (.declaration panicFunction.name) = some idx) :
    Nonempty (Installation art.linked (translated art.linked rs) tables idx g) := by
  have retained : HasLinkedPanicCore art.linked := by
    obtain ⟨_, lt, name, _⟩ := FirTalos.Linker.defined_target call (by simp [bytes.closed])
    injection name with name
    exact ⟨_, Array.getElem_mem lt, name.symm⟩
  obtain ⟨_, _, _, _, _, here, name, shape, incs, decs, inc, _, dec⟩ :=
    linkedPanicShape_of_compiled compiled ⟨imp, compiled_prepared_external_lookup compiled mem key⟩ retained
  exact installation_of_resolved compiled bytes heap descriptors call here name shape incs decs inc dec

end FirTalos.Binary.PanicCoreService
