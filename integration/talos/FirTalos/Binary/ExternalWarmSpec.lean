module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.RuntimeOperations
public import FirTalos.Binary.DecrementHeadroomOperations
import all FirTalos.Binary.DecrementHeadroomOperations
import all FirTalos.Binary.RuntimeOperations

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open private validateImportPrefix_runtime_key_mem from FirTalos.Binary.RuntimeOperations
open private preparedDescriptors_eq from FirTalos.Binary.DecrementHeadroomOperations

private theorem routedPartialApplyTargetMem
    {source : Fir.Wasm.Module} {l arity fixed : Nat} {fn : Name}
    {fields : Array AbiKind} {result : AbiKind} {srcImp : Fir.Wasm.Import}
    (valid : Fir.Wasm.validateModule source = .ok ())
    (srcAt : source.imports[l]? = some srcImp)
    (key : srcImp.key = .runtime (.partialApply fn arity fixed fields result)) :
    fn ∈ source.closureDispatch := by
  have opMem : RuntimeOp.partialApply fn arity fixed fields result ∈ source.runtimeOperations := by
    have shape := Renaming.valid_shape valid
    obtain ⟨_, _, hPrefix, _⟩ := (Renaming.imports_iff source).mp shape.2.1
    obtain ⟨entry, entryMem, entryKey⟩ := validateImportPrefix_runtime_key_mem _ _ 0 hPrefix srcImp
      (by simpa using Array.mem_of_getElem? srcAt) _ key
    have entryArrayMem : entry ∈ source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport := by
      simpa using entryMem
    obtain ⟨i, iLt, entryEq⟩ := Array.mem_iff_getElem.mp entryArrayMem
    have opLt : i < source.runtimeOperations.size := by simpa using iLt
    have entryAt : (source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport)[i] =
        Fir.Wasm.runtimeImport i source.runtimeOperations[i] := by simp
    rw [entryAt] at entryEq
    have opEq : source.runtimeOperations[i] =
        .partialApply fn arity fixed fields result := by
      have keyEq := congrArg Fir.Wasm.Import.key entryEq
      rw [entryKey] at keyEq
      simpa [Fir.Wasm.runtimeImport] using keyEq
    rw [← opEq]
    exact Array.getElem_mem opLt
  have names := (Renaming.names_iff source).mp (Renaming.valid_shape valid).1
  exact Array.mem_def.mpr ((names.2.2.2 _ (by simpa using opMem)).1 fn rfl)

private theorem preparedDispatchEq_of_agree
    {art : BinaryArtifact} {source : Fir.Wasm.Module}
    (dispatch : source.closureDispatch = art.source.closureDispatch)
    (agree : ∀ n ∈ art.source.closureDispatch, reference source n = reference art.source n) :
    (prepare source).closureDispatch = (prepare art.source).closureDispatch := by
  apply Array.toList_inj.mp
  rw [Fir.Wasm.Emit.BinaryNames.prepare_closureDispatch,
    Fir.Wasm.Emit.BinaryNames.prepare_closureDispatch, dispatch]
  exact List.map_congr_left (fun n member => agree n (Array.mem_toList_iff.mp member))

/-- Transfer a core operation installation from the artifact source to
the routed hosted source. Only partial application depends on source tables. Valid
runtime imports ensure its target name is in the shared dispatch table. -/
theorem coreOpSpec_routed
    {art : BinaryArtifact} {source : Fir.Wasm.Module} {l : Nat}
    {srcImp : Fir.Wasm.Import} {op : RuntimeOp} {z : Shape} {q : Wasm.Program}
    (valid : Fir.Wasm.validateModule source = .ok ())
    (srcAt : source.imports[l]? = some srcImp)
    (key : srcImp.key = .runtime op)
    (dispatch : source.closureDispatch = art.source.closureDispatch)
    (descriptors : source.closureDescriptors = art.source.closureDescriptors)
    (agree : ∀ n ∈ art.source.closureDispatch,
      reference source n = reference art.source n)
    (spec : CoreOpSpec art z op q) :
    CoreOpSpec { art with source := source } z op q := by
  refine spec.changeSource (preparedDispatchEq_of_agree dispatch agree)
    (preparedDescriptors_eq descriptors) ?_
  intro fn arity fixed fields result shape
  apply agree
  rw [← dispatch]
  apply routedPartialApplyTargetMem valid srcAt (arity := arity) (fixed := fixed)
    (fields := fields) (result := result)
  rw [key, shape]

end FirTalos.Linking
