module

public import FirTalos.Binary.SlotsKept
public import FirTalos.Binary.LinkerStart
import all FirTalos.Binary.BinaryPureBridge

/-!
# The cache slots at the start of a compiled binary

A call starts from the module's own store, with the memory of the caller. The exported frontier setter runs, and then
the filled caches of the caller go to their slots. The setter writes at most the frontier global, for every argument:
it either sets that global or traps, and a trap leaves the store as it was. So before the installation every slot of a
compiled binary has flag 0, and after it slot `j` has flag 1 and the caller's value exactly when the caches have its
name. Reading back right after the start therefore gives the caches of the caller.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Concrete (ConcreteValue heapBase target)
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact TargetInit)
open FirTalos.Binary.CompiledTransport (translated)
open FirTalos.Linker (HeapStart compiled_frontierSetter)
open FirTalos.Concrete (physicalOfLane LazyCacheTableLayout)
open FirTalos.Binary.CompiledDecode (Decoded)
open FirTalos.Binary.BinaryPureBridge
open FirTalos.Binary.BinaryModel
open private setFrontierWasmBody adapted_setFrontierFunction from FirTalos.Binary.BinaryPureBridge

/-! ## The frontier setter at the start -/

/-- The cache globals of a module start at the zero of their kinds. -/
theorem initial_cache_global (source : Fir.Wasm.Module) (rows : List Wasm.Function) {i : Nat} {kind : AbiKind}
    (at_ : source.cacheGlobalKinds[i]? = some kind) :
    ((translated source rows).initialStore : Wasm.Store Unit).globals.globals[i]? = some (FirTalos.zeroValue kind) := by
  have lt : i < source.cacheGlobalKinds.size := (Array.getElem?_eq_some_iff.mp at_).1
  simp only [Wasm.Module.initialStore, translated, FirTalos.globalDecls, List.map_append, List.map_map]
  rw [List.getElem?_append_left (by simpa [Array.length_toList] using lt)]
  simp [at_]

/-! ## The slots at the start of a compiled binary -/

/-- Slot `j` of a compiled binary is constant `j` of the linked module, with the prepared name. -/
theorem compiled_slot_constant {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) {j : Nat} {name : Name}
    (at_ : (binarySlots art)[j]? = some name) :
    art.linked.initializers[j]? = some (BinaryNames.reference art.source name) := by
  rw [← Array.getElem?_toList, binarySlots_kept success, List.getElem?_map, at_]
  rfl

/-- The slots of a compiled binary are distinct. -/
theorem compiled_slots_nodup {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) : (binarySlots art).Nodup := by
  rw [binarySlots_eq success]
  exact (valid_initializers (compiled_valid success).1).filter _

end FirTalos.Binary.HelperStays
