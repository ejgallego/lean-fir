module

public import FirTalos.Binary.RoutedOperationSet
public import FirTalos.Binary.BinaryNamesValid
import all Fir.Wasm.Emit.CachedExport

/-!
# Imports after routing an exported initializer

An exact import prefix with distinct keys makes the operation table
duplicate-free. Export routing keeps that prefix even if an evaluator
moves the first call to an operation later in the code.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit.CachedExport
open FirTalos.ExportRoutingRefinement FirTalos.Renaming
open private freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (freshEvaluator)
open Fir.Wasm.Emit.CachedExport (routeOne)

variable {m n : Fir.Wasm.Module} {i : Nat} {s : Slot} {name : Name}

/-- Successful validation gives a duplicate-free table covering all collected operations. -/
theorem valid_table (valid : validateModule m = .ok ()) :
    m.runtimeOperations.toList.Nodup ∧
    ∀ op, op ∈ collectRuntimeOps m.functions → op ∈ m.runtimeOperations := by
  obtain ⟨covers, _, ordered, keys, _⟩ := (imports_iff m).mp (valid_shape valid).2.1
  have unique := keys.sublist (prefix_keys _ _ _ ordered).sublist
  have eq : ((m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key)) =
      m.runtimeOperations.toList.map ImportKey.runtime := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp [runtimeImport]
  rw [eq] at unique
  exact ⟨List.Pairwise.of_map (S := (· ≠ ·)) ImportKey.runtime (fun _ _ => mt (congrArg _)) unique, covers.1⟩

theorem route_table {ns : Array Name} (valid : validateModule m = .ok ())
    (ok : route m ns = .ok n) :
    n.runtimeOperations.toList.Nodup ∧
    ∀ op, op ∈ collectRuntimeOps n.functions → op ∈ n.runtimeOperations :=
  ⟨route_nodup ok (valid_table valid).1, route_covers_table_sub ok (valid_table valid).2⟩

theorem replace_imports (valid : validateModule m = .ok ())
    (ok : routeOne m name = .ok (replace m i s)) :
    shapeImports (replace m i s) = .ok () := by
  have routed : route m #[name] = .ok (replace m i s) := by
    rw [route, ← Array.foldlM_toList]
    simp [ok]
  obtain ⟨covers, validOps, ordered, keys, wires, names⟩ := (imports_iff m).mp (valid_shape valid).2.1
  refine (imports_iff _).mpr ⟨⟨(route_table valid routed).2, ?_⟩, validOps, ordered, keys, wires, ?_⟩
  · intro op hop
    rcases covers.2 op hop with hCol | hDC
    · left
      rcases routeOne_table ok with eq | ⟨j, t, hj, _, eq⟩
      · rw [eq]; exact hCol
      · rw [eq, mem_collectRuntimeOps, replace_calls t hj, ← mem_collectRuntimeOps]
        exact .inl hCol
    · right
      cases op with
      | cacheSet nm k =>
          simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true] at hDC ⊢
          refine ⟨hDC.1, ?_⟩
          cases hSig : m.checkIndex.callSignature? (.declaration nm) with
          | none => simp [hSig] at hDC
          | some sig =>
              rw [hSig] at hDC
              have hPubSig : m.callSignature? (.declaration nm) = some sig := by
                rw [← checkIndex_signature]; exact hSig
              have hPubSig' : (replace m i s).callSignature? (.declaration nm) = some sig := by
                rcases routeOne_table ok with eq | ⟨j, t, hj, _, eq⟩
                · rw [eq]; exact hPubSig
                · rw [eq]
                  unfold Module.callSignature? at hPubSig ⊢
                  dsimp only at hPubSig
                  change (match m.imports.find? (·.declaration? == some nm) with
                    | some imp => some imp.signature
                    | none => ((replace m j t).functions.find? (·.name == nm)).map Function.signature) = some sig
                  cases hI : m.imports.find? (·.declaration? == some nm) with
                  | some imp => simpa [hI] using hPubSig
                  | none =>
                      rw [hI] at hPubSig
                      dsimp only at hPubSig
                      have hMapSig : (replace m j t).functions.toList.map (fun f => (f.name, f.signature)) =
                          m.functions.toList.map (fun f => (f.name, f.signature)) ++
                          [(freshEvaluator m t.name, (m.functions[j]'hj).signature)] := by
                        simp only [replace, Array.toList_push, List.map_append, List.map_singleton,
                          Array.set!_eq_setIfInBounds, Array.setIfInBounds, hj, ↓reduceDIte]
                        have hBang : m.functions[j]! = m.functions[j]'hj := by
                          simp [getElem!_pos, hj]
                        rw [hBang]
                        congr 1
                        apply List.ext_getElem (by simp)
                        intro a ha1 ha2
                        simp only [List.getElem_map, Array.getElem_toList, Array.getElem_set]
                        split
                        · rename_i hA; subst hA; rfl
                        · rfl
                      have hFindEq : ((replace m j t).functions.find? (·.name == nm)).map Function.signature =
                          (m.functions.find? (·.name == nm)).map Function.signature := by
                        rw [← Array.find?_toList, ← Array.find?_toList]
                        have hGo : ∀ (xs : List Fir.Wasm.Function),
                            ((xs.find? (·.name == nm)).map Function.signature) =
                            ((xs.map (fun f => (f.name, f.signature))).find? (·.1 == nm)).map Prod.snd := by
                          intro xs; induction xs with
                          | nil => rfl
                          | cons x xs ih =>
                              simp only [List.map_cons, List.find?_cons]
                              cases (x.name == nm) <;> simp [ih]
                        rw [hGo, hGo, hMapSig, List.find?_append]
                        cases hOld : (m.functions.toList.map (fun f => (f.name, f.signature))).find? (·.1 == nm) with
                        | some _ => rfl
                        | none =>
                            exfalso
                            rw [← Array.find?_toList, hGo] at hPubSig
                            simp [hOld] at hPubSig
                      rw [hFindEq]
                      exact hPubSig
              rw [checkIndex_signature, hPubSig']
              exact hDC.2
      | _ => simp [isDeclaredInitializerCacheSet] at hDC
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
