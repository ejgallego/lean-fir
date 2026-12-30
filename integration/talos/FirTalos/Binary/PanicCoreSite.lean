import FirTalos.Binary.PanicCoreInstalled
import FirTalos.Binary.PanicCorePlacement

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.Wasm.Emit Fir.Compiler.Contract Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.PanicCorePlacement
open private rewrite from Fir.Wasm.Emit.BinaryNames

private theorem panic_prepared {m : Fir.Wasm.Module} {imp : Fir.Wasm.Import}
    (mem : imp ∈ m.imports) (key : imp.key = .external panicFunction.name) :
    HasPanicCoreImport (BinaryNames.prepare m) := by
  have kept : imp ∈ (BinaryNames.prepare m).imports := by
    unfold BinaryNames.prepare
    dsimp only
    split
    · exact mem
    · refine Array.mem_map.mpr ⟨imp, mem, ?_⟩
      simp [key]
  unfold HasPanicCoreImport
  cases h : (BinaryNames.prepare m).imports.find? (·.declaration? == some panicFunction.name) with
  | none =>
    have absent := Array.find?_eq_none.mp h imp kept
    simp [Fir.Wasm.Import.declaration?, key] at absent
  | some i => exact ⟨i, rfl⟩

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
  obtain ⟨_, link⟩ := FirTalos.Linker.compiled_link compiled
  have retained : HasLinkedPanicCore art.linked := by
    obtain ⟨_, lt, name, _⟩ := FirTalos.Linker.defined_target call (by simp [bytes.closed])
    injection name with name
    exact ⟨_, Array.getElem_mem lt, name.symm⟩
  obtain ⟨_, _, _, _, _, here, name, shape, incs, decs, inc, _, dec⟩ :=
    linkedPanicShape_of_residentLink rfl rfl (panic_prepared mem key) link retained
  exact installation_of_resolved compiled bytes heap descriptors call here name shape incs decs inc dec

end FirTalos.Binary.PanicCoreService
