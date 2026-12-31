import FirTalos.Binary.RoutedOperationSet
import FirTalos.Binary.BinaryNamesValid

/-!
# Imports after routing an exported initializer

An exact import prefix with distinct keys makes the operation table
duplicate-free. Export routing keeps that prefix even if an evaluator
moves the first call to an operation later in the code.
-/

set_option autoImplicit false
namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit.CachedExport
open FirTalos.ExportRoutingRefinement FirTalos.Renaming
open private freshEvaluator freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (routeOne)

variable {m n : Fir.Wasm.Module} {i : Nat} {s : Slot} {name : Name}

/-- Successful validation gives an exact, unique table. -/
theorem valid_table (valid : validateModule m = .ok ()) :
    m.runtimeOperations.toList.Nodup ∧
    ∀ op, op ∈ collectRuntimeOps m.functions ↔ op ∈ m.runtimeOperations := by
  obtain ⟨covers, _, ordered, keys, _⟩ := (imports_iff m).mp (valid_shape valid).2.1
  have unique := keys.sublist (prefix_keys _ _ _ ordered).sublist
  have eq : ((m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key)) =
      m.runtimeOperations.toList.map ImportKey.runtime := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp [runtimeImport]
  rw [eq] at unique
  exact ⟨List.Pairwise.of_map (S := (· ≠ ·)) ImportKey.runtime (fun _ _ => mt (congrArg _)) unique, covers⟩

theorem route_table {ns : Array Name} (valid : validateModule m = .ok ())
    (ok : route m ns = .ok n) :
    n.runtimeOperations.toList.Nodup ∧
    ∀ op, op ∈ collectRuntimeOps n.functions ↔ op ∈ n.runtimeOperations :=
  ⟨route_nodup ok (valid_table valid).1, route_covers_table ok (valid_table valid).2⟩

theorem replace_imports (valid : validateModule m = .ok ())
    (ok : routeOne m name = .ok (replace m i s)) :
    shapeImports (replace m i s) = .ok () := by
  have routed : route m #[name] = .ok (replace m i s) := by
    rw [route, ← Array.foldlM_toList]
    simp [ok]
  obtain ⟨_, validOps, ordered, keys, wires, names⟩ := (imports_iff m).mp (valid_shape valid).2.1
  refine (imports_iff _).mpr ⟨(route_table valid routed).2, validOps, ordered, keys, wires, ?_⟩
  have more : defined (replace m i s) = defined m ++ [freshEvaluator m s.name] := by
    unfold defined
    rw [← Array.toList_map, replace_names, Array.toList_push, Array.toList_map]
  rw [more, ← List.append_assoc]
  change (externals m ++ defined m ++ [freshEvaluator m s.name]).Nodup
  have fresh := freshEvaluator_not_used m s.name
  simp only [← Array.mem_toList_iff, Array.toList_append, Array.toList_map, Array.toList_filterMap,
    List.mem_append, not_or] at fresh
  refine List.nodup_append.mpr ⟨names, by simp, ?_⟩
  intro n member other hit same
  subst other
  rw [List.mem_singleton] at hit
  subst n
  exact (List.mem_append.mp member).elim fresh.2 fresh.1

end FirTalos.RoutedOps
