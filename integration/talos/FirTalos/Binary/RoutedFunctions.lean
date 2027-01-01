module

public import FirTalos.Binary.RoutedOriginal
public import FirTalos.Binary.RoutedSignatures
public import FirTalos.Binary.RoutedLoad
public import FirTalos.Binary.RoutedSlotKinds

/-!
# Function checking for one cached export

Replacing an initializer changes the body in its public row and appends
an evaluator under a fresh name. Its implementation and all other old
bodies still resolve their original calls. The new body reads and writes
the two globals assigned to the initializer.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit.CachedExport
open FirTalos.ExportRoutingRefinement
open Fir.Wasm.Emit.CachedExport (freshEvaluator)

variable {m : Fir.Wasm.Module} {i : Nat} {s : Slot}

theorem replace_functions (valid : validateModule m = .ok ())
    (init : m.initializers.findIdx? (· == s.name) = some s.slot)
    (found : m.functions.findIdx? (·.name == s.name) = some i)
    (results : m.functions[i]!.results = #[s.kind])
    (has : RuntimeOp.cacheSet s.name s.kind ∈ m.runtimeOperations) :
    ∀ f ∈ (replace m i s).functions.toList, validateFunction (replace m i s) f = .ok () := by
  have hi := (selected found).1
  have ext := replace_extends m i s
  have globals : (replace m i s).globalKinds = m.globalKinds := by
    unfold Module.globalKinds
    rw [← ext.cache valid rfl]
    rfl
  have old (j : Nat) (hj : j < m.functions.size) :
      validateFunction m m.functions[j]! = .ok () := by
    rw [atBang hj]
    exact validateFunction_ok_of_validateModule _ _ valid (Array.mem_toList_iff.mpr (Array.getElem_mem hj))
  intro f mem
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
  rw [← atBang hj]
  rw [replace_size] at hj
  by_cases early : j < m.functions.size
  · by_cases same : j = i
    · subst j
      rw [replace_new s hi]
      have row : m.initializers[s.slot]? = some s.name := by
        obtain ⟨inside, named, _⟩ := selected init
        rw [Array.getElem?_eq_some_getElem! _ _ inside, eq_of_beq named]
      have params := (valid_initializer valid (Array.mem_of_getElem? row) found).1
      obtain ⟨flag, value⟩ := slot_kinds valid row (original_signature valid found params results)
      rw [← globals] at flag value
      exact load_valid params results (evaluator_signature m i s params results)
        (setter_signature valid has) flag value
    · rw [replace_old s early same]
      exact original_valid ext globals rfl (old j early) m.functions[j]!.name
  · have last : j = m.functions.size := by omega
    rw [last, replace_last]
    exact original_valid ext globals rfl (old i hi) (freshEvaluator m s.name)

end FirTalos.RoutedOps
