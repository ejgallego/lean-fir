module

public import FirTalos.Binary.BinaryNamesValid
public import FirTalos.ExportRoutingRefinementRoute

/-!
# Call signatures for a cache wrapper and its evaluator
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit.CachedExport
open FirTalos.ExportRoutingRefinement FirTalos.Renaming
open Fir.Wasm.Emit.CachedExport (freshEvaluator)

variable {m : Fir.Wasm.Module} {i : Nat} {s : Slot}

theorem original_signature (valid : validateModule m = .ok ())
    (found : m.functions.findIdx? (·.name == s.name) = some i)
    (params : m.functions[i]!.params = #[]) (results : m.functions[i]!.results = #[s.kind]) :
    m.callSignature? (.declaration s.name) = some ⟨#[], #[s.kind]⟩ := by
  obtain ⟨hi, name, _⟩ := selected found
  have mem : m.functions[i]! ∈ m.functions.toList := by
    rw [atBang hi]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  have sig := checkIndex_self_of_validateModule _ _ valid mem
  rwa [checkIndex_signature, eq_of_beq name, Fir.Wasm.Function.signature, params, results,
    Array.map_empty] at sig

theorem evaluator_signature (m : Fir.Wasm.Module) (i : Nat) (s : Slot)
    (params : m.functions[i]!.params = #[]) (results : m.functions[i]!.results = #[s.kind]) :
    (replace m i s).callSignature? (.declaration (freshEvaluator m s.name)) =
      some ⟨#[], #[s.kind]⟩ := by
  rw [signature_declaration (replace_call m i s), signatureAt, (replace_extends m i s).imports,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
  have lt : m.functions.size < (replace m i s).functions.size := by simp
  rw [Array.getElem?_eq_some_getElem! _ _ lt, replace_last]
  simp [Fir.Wasm.Function.signature, params, results]

theorem setter_signature (valid : validateModule m = .ok ())
    (has : RuntimeOp.cacheSet s.name s.kind ∈ m.runtimeOperations) :
    (replace m i s).callSignature? (.runtime (.cacheSet s.name s.kind)) =
      some (RuntimeOp.cacheSet s.name s.kind).signature := by
  obtain ⟨k, hit⟩ := valid_runtime valid has
  exact signature_runtime (((replace_extends m i s).call _ k hit).1)

end FirTalos.RoutedOps
