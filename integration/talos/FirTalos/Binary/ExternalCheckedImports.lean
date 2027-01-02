module

public import FirTalos.Binary.RoutedImports
public import FirTalos.Binary.RoutedRows
public import FirTalos.Binary.ExternalWarmLayout

/-!
# Checked decrements in the routed code

The ordinary import list suffices to rule out a checked decrement
throughout a binary, even after binary renaming and cached export routing.
The call-site pass changes local kinds and preserves function bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.Renaming FirTalos.RoutedOps
open Fir.Wasm.Emit.BinaryNames (operation)

/-- An import condition on the raw source, before the linker adds helpers. -/
def NoCheckedImports (m : Fir.Wasm.Module) : Prop :=
  ∀ i ∈ m.imports, ∀ a o, i.key ≠ .runtime (.dec a true o)

private theorem absent_table {m : Fir.Wasm.Module} (valid : validateModule m = .ok ())
    (absent : NoCheckedImports m) :
    ∀ a o, RuntimeOp.dec a true o ∉ m.runtimeOperations := by
  intro a o mem
  obtain ⟨_, _, ordered, _⟩ := (imports_iff m).mp (valid_shape valid).2.1
  have initialKeys := prefix_keys _ _ _ ordered
  have keys : ((m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key)) =
      m.runtimeOperations.toList.map ImportKey.runtime := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp [runtimeImport]
  rw [keys] at initialKeys
  have hit := initialKeys.sublist.subset
    (List.mem_map_of_mem (f := ImportKey.runtime) (Array.mem_toList_iff.mpr mem))
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp hit
  exact absent i (Array.mem_toList_iff.mp hi) a o eq

private theorem absent_prepared {m : Fir.Wasm.Module} (valid : validateModule m = .ok ())
    (absent : NoCheckedImports m) :
    ∀ a o, RuntimeOp.dec a true o ∉ (BinaryNames.prepare m).runtimeOperations := by
  intro a o mem
  rw [prepare_eq, renMod_eq] at mem
  obtain ⟨op, found, eq⟩ := Array.mem_map.mp mem
  have same : op = .dec a true o := by
    cases op <;> simp only [renOp, operation] at eq <;> first | exact eq | contradiction
  exact absent_table valid absent a o (same ▸ found)

theorem absent_routed {p : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact p entries = .ok art)
    (absent : NoCheckedImports art.source)
    {r : Fir.Wasm.Module} {names : Array Name}
    (route : CachedExport.route (BinaryNames.prepare art.source) names = .ok r) :
    ∀ a o, RuntimeOp.dec a true o ∉ collectRuntimeOps r.functions := by
  obtain ⟨_, separate, lowered⟩ := FirTalos.Routed.compiled_inv compiled
  have prepared := (prepare_valid_iff lowered.valid).mpr separate
  intro a o used
  exact absent_prepared lowered.valid absent a o
    (route_covers_sub route (valid_table prepared).2 _ used)

end FirTalos.Binary.ExternalSlots
