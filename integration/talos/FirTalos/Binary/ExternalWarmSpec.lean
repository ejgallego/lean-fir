import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.RuntimeOperations
import FirTalos.Binary.DecrementHeadroomOperations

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
  cases spec with
  | isShared helperAt => exact .isShared helperAt
  | objectProj generated helperAt => exact .objectProj generated helperAt
  | getTagCall helperAt => exact .getTagCall helperAt
  | getTagInline helperAt objGe objLt resGe resLt =>
      exact .getTagInline helperAt objGe objLt resGe resLt
  | unbox helperAt => exact .unbox helperAt
  | scalarProj generated helperAt => exact .scalarProj generated helperAt
  | floatScalarProj generated helperAt => exact .floatScalarProj generated helperAt
  | objectSet generated helperAt => exact .objectSet generated helperAt
  | scalarSet generated helperAt => exact .scalarSet generated helperAt
  | setTag generated helperAt => exact .setTag generated helperAt
  | inc generated helperAt => exact .inc generated helperAt
  | delete helperAt => exact .delete helperAt
  | dec generated helperAt => exact .dec generated helperAt
  | allocCtor generated helperAt => exact .allocCtor generated helperAt
  | @partialApply i ordinal arity fixed targetId descriptorId fn fields result
      descriptorIndices function target targetFit descriptor descriptorIndex generated helperAt =>
      have fnSource : fn ∈ source.closureDispatch := by
        apply routedPartialApplyTargetMem valid srcAt
        simpa using key
      have fnArtifact : fn ∈ art.source.closureDispatch := by
        rw [← dispatch]
        exact fnSource
      have targetSource :
          ClosureDispatchTable.resolve? (prepare source).closureDispatch (reference source fn) =
            some targetId := by
        rw [preparedDispatchEq_of_agree dispatch agree, agree fn fnArtifact]
        exact target
      have descriptorSource :
          ClosureDescriptorTable.resolve? (prepare source).closureDescriptors fields =
            some descriptorId := by
        rw [preparedDescriptors_eq descriptors]
        exact descriptor
      exact .partialApply targetSource targetFit descriptorSource descriptorIndex generated helperAt
  | box functionSpec helperAt => exact .box functionSpec helperAt
  | literal generated helperAt => exact .literal generated helperAt

end FirTalos.Linking
