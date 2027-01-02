module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.Outside.ProbeRename
import all Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentString
import all FirTalos.Binary.HelperStays
import all FirTalos.Binary.LinkerStringRead

/-!
# Resident families that install another family first

The reference-count and float installers leave each direct declaration
call unchanged. A string or byte array installer can also install the
small scalar conversion needed by its implementation.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow
open private ResidentByteArray_rewrites ResidentString_rewrites floatExternal_rewrites
  from FirTalos.Binary.HelperStays

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)

open FirTalos.Binary.LinkerStringRead
open private inc_slots_id floatRt_slots_id from FirTalos.Binary.LinkerStringRead

local macro "extend_blocks" : tactic => `(tactic| repeat' first
  | with_reducible exact Moves.refl _
  | refine Moves.append _ ?_
  | refine Moves.push _ ?_
  | split)

theorem increments : PreservesBlocks (ResidentReferenceCount.internalizeIncrements · false) := by
  intro m out ok
  exact Moves.of_slots (HelperStays.increments (fun _ h => False.elim h) m out ok)
    (fun n => ⟨n, inc_slots_id m out ok⟩)

section
open Fir.Wasm.Emit.ResidentFloat (internalizeRuntime)

private theorem float_runtime (m : FwModule) :
    Post (fun out => Moves m.functions out.functions) (internalizeRuntime m) := by
  intro out ok
  exact Moves.of_slots (HelperStays.float_runtime (fun _ h => False.elim h) m out ok)
    (fun n => ⟨n, floatRt_slots_id m out ok⟩)

theorem float : PreservesBlocks (ResidentFloat.internalizeAvailable · false) := by
  intro m
  unfold ResidentFloat.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals
    exact (float_runtime _ _ (by assumption)).trans
      (Moves.map fun f => .mapCalls (floatExternal_rewrites (absent_filter Float_none _) f))
end

section
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected)

private theorem bytes_selected (m : FwModule) (ds : Array Name)
    (none : (ds.all fun n => !isHelper n) = true) (c : _) :
    Post (fun out => Moves m.functions out.functions) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals exact Moves.map fun f => .mapCalls (ResidentByteArray_rewrites none f)

theorem bytes : PreservesBlocks (ResidentByteArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailableTrusted
  post
  all_goals first
    | with_reducible exact Moves.refl _
    | exact bytes_selected _ _ (absent_filter ByteArray_none _) _
    | exact Post.imp (bytes_selected _ _ (absent_filter ByteArray_none _) _)
        fun h => (Post.mapError (boxes _ #[.unbox .uint8]) _ (by assumption)).trans h
end

section
open Fir.Wasm.Emit.ResidentString (internalizeSelected)

private theorem string_selected (m : FwModule) (ds : Array Name)
    (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Moves m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals
    have direct (a : Array FwFunction) := Moves.map (a := a)
      (fun f => BlockStep.mapCalls (ResidentString_rewrites none f))
    first
    | exact direct _
    | exact ((Post.mapError (increments _) _ (by assumption)).trans
        (Post.mapError (boxes _ #[.unbox .uint32]) _ (by assumption))).trans (direct _)
    | exact (Post.mapError (increments _) _ (by assumption)).trans (direct _)
    | exact (Post.mapError (boxes _ #[.unbox .uint32]) _ (by assumption)).trans (direct _)

theorem strings : PreservesBlocks (ResidentString.internalizeAvailable · false) := by
  intro m
  unfold ResidentString.internalizeAvailable
  post
  all_goals first | exact string_selected _ _ (absent_filter String_available_none _) | extend_blocks
end

end FirTalos.Linking.Joint.ProbeFlow
