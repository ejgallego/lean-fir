module

public import Fir.Wasm.Emit.CachedExport
public import FirTalos.Binary.BinaryNamesAdapt
import all Fir.Wasm.Validate

/-!
# Validation of routed lazy-load functions

The generated load body checks one flag, evaluates the initializer on a miss,
stores the typed value, and returns it. Validation follows from the original
function and cache-set signatures plus the two physical slot kinds.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Renaming

theorem load_valid {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {name evaluator : Lean.Name} {slot : Nat} {kind : Fir.Wasm.AbiKind}
    (params : f.params = #[])
    (results : f.results = #[kind])
    (eval : m.callSignature? (.declaration evaluator) = some ⟨#[], #[kind]⟩)
    (setter : m.callSignature? (.runtime (.cacheSet name kind)) =
      some (RuntimeOp.cacheSet name kind).signature)
    (flag : m.globalKinds[2 * slot]? = some .uint32)
    (value : m.globalKinds[2 * slot + 1]? = some kind) :
    validateFunction m {f with locals := #[], body := CachedExport.loadBody name slot kind evaluator} = .ok () := by
  let loaded : Fir.Wasm.Function :=
    { f with locals := #[], body := CachedExport.loadBody name slot kind evaluator }
  have evalIndex : m.checkIndex.callSignature? (.declaration evaluator) =
      some ⟨#[], #[kind]⟩ := by
    rw [checkIndex_signature, eval]
  have setterIndex : m.checkIndex.callSignature? (.runtime (.cacheSet name kind)) =
      some (RuntimeOp.cacheSet name kind).signature := by
    rw [checkIndex_signature, setter]
  have flagIndex : m.checkIndex.globalKinds[2 * slot]? = some .uint32 := by
    simpa [Module.checkIndex] using flag
  have valueIndex : m.checkIndex.globalKinds[2 * slot + 1]? = some kind := by
    simpa [Module.checkIndex] using value
  have kindCompatible : kind.leanCompatible kind = true := by
    simp [AbiKind.leanCompatible, AbiKind.refines]
  have flagCompatible : AbiKind.uint32.leanCompatible .uint32 = true := by
    simp [AbiKind.leanCompatible, AbiKind.refines]
  have i32Eq : (ValueType.i32 == ValueType.i32) = true := rfl
  have localsUnique : ((loaded.params ++ loaded.locals).map (·.fst)).toList.Nodup := by
    simp [loaded, params]
  have labelsUnique : (collectLabels loaded.body).Nodup := by
    simp [loaded, CachedExport.loadBody, collectLabels_eq_flatMap, collectLabelsInstruction]
  have checked : checkInstructions (validationContext m.checkIndex m loaded) (some []) loaded.body =
      .ok ⟨none, []⟩ := by
    simp [loaded, CachedExport.loadBody, checkInstructions, checkInstruction,
      validationContext, CheckContext.callSignature?, CheckContext.globalKinds,
      RuntimeOp.signature, popKinds, mergeFallthrough, stackEquivalent, stackMatches,
      AbiKind.valueType, List.zip, kindCompatible, flagCompatible, i32Eq, evalIndex, setterIndex,
      flagIndex, valueIndex, params, results]
    rfl
  apply validateFunction_ok_of_nodup m loaded localsUnique labelsUnique ⟨none, []⟩ checked rfl
  intro actual fallthrough
  cases fallthrough

end FirTalos.RoutedOps
