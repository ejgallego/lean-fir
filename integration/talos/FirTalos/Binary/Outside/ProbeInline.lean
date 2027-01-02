module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.Outside.ProbeRewrites
public import FirTalos.Binary.Outside.ProbeStep
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentNatShift
import all Fir.Wasm.Emit.ResidentUSize
import all FirTalos.Binary.HelperStays

/-!
# Resident steps with inline replacements

Validation of the whole rewrite registry also covers every subset
selected by the imports of a module. Apply it before the renaming of
the remaining direct calls.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow
open private ResidentNatArithmetic_rewrites ResidentArray_rewrites ResidentUSize_rewrites
  shift_rewrites
  from FirTalos.Binary.HelperStays

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)

abbrev PreservesBlocks {ε : Type} (install : FwModule → Except ε FwModule) : Prop :=
  ∀ m, Post (fun out => Moves m.functions out.functions) (install m)

structure Registry (r : Array ResidentCallSite.Rewrite) : Prop where
  outside : Outside r
  valid : ∀ x ∈ r, ProbeFlow.valid x.body = true

variable {r : Array ResidentCallSite.Rewrite}

theorem Registry.of_all (out : Outside r)
    (bodies : r.toList.all (fun r => ProbeFlow.valid r.body) = true) : Registry r :=
  ⟨out, fun x mem => List.all_eq_true.mp bodies x (Array.mem_toList_iff.mpr mem)⟩

theorem Registry.empty : Registry #[] := ⟨outside_nil, by simp⟩

theorem Registry.filter (good : Registry r) (p : ResidentCallSite.Rewrite → Bool) : Registry (r.filter p) :=
  ⟨good.outside.filter p, fun x mem => good.valid x (Array.mem_filter.mp mem).1⟩

theorem Registry.ite (good : Registry r) (c : Bool) : Registry (if c then r else #[]) := by
  split
  · exact good
  · exact .empty

theorem Registry.run {m : FwModule} (good : Registry r) :
    Post (fun b => Moves m.functions b) (ResidentCallSite.rewriteModuleFunctions r m) :=
  fun _ ok => rewrite_moves good.outside good.valid ok

local macro "extend_blocks" : tactic => `(tactic| repeat' first
  | with_reducible exact Moves.refl _
  | refine Moves.append _ ?_
  | refine Moves.push _ ?_
  | split)

theorem big : PreservesBlocks (ResidentBigNumeric.internalize · false) := by
  have good := Registry.of_all big_outside valid_big
  intro m
  unfold ResidentBigNumeric.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  extend_blocks
  exact (Post.mapError (P := fun b => Moves m.functions b)
      good.run _ (by assumption)).trans (Moves.map fun f => .mapCalls (big_rewrites f))

theorem arith : PreservesBlocks (ResidentNatArithmetic.internalizeAvailable · false) := by
  have good := Registry.of_all arithmetic_outside valid_arith
  intro m
  unfold ResidentNatArithmetic.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals exact (Post.mapError (P := fun b => Moves m.functions b)
      (good.filter _).run _ (by assumption)).trans (Moves.map fun f =>
        .mapCalls (ResidentNatArithmetic_rewrites (absent_filter NatArithmetic_none _) f))

theorem shift : PreservesBlocks (ResidentNatShift.internalizeAvailable · false) := by
  have good := Registry.of_all shift_outside valid_shift
  intro m
  unfold ResidentNatShift.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals exact (Post.mapError (P := fun b => Moves m.functions b)
      (good.ite _).run _ (by assumption)).trans (Moves.map fun f => .mapCalls (shift_rewrites _ _ f))

theorem size : PreservesBlocks (ResidentUSize.internalizeAvailable · false) := by
  have good := Registry.of_all usize_outside valid_usize
  intro m
  unfold ResidentUSize.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals exact (Post.mapError (P := fun b => Moves m.functions b)
      (good.filter _).run _ (by assumption)).trans (Moves.map fun f =>
        .mapCalls (ResidentUSize_rewrites (absent_filter USize_none _) f))

section
open Fir.Wasm.Emit.ResidentArray (internalizeSelected)

private theorem array_selected (m : FwModule) (ds : Array Name)
    (none : (ds.all fun n => !isHelper n) = true) (c : _) :
    Post (fun out => Moves m.functions out.functions) (internalizeSelected m ds c false) := by
  have good := Registry.of_all array_outside valid_array
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals
      refine (Post.mapError (P := fun b => Moves m.functions b)
        (Registry.run ?_) _ (by assumption)).trans (Moves.map fun f => .mapCalls (ResidentArray_rewrites none f))
      split <;> first | exact good.filter _ | exact Registry.empty

theorem array : PreservesBlocks (ResidentArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeAvailableTrusted
  post
  exact array_selected _ _ (absent_filter Array_available_none _) _
end

end FirTalos.Linking.Joint.ProbeFlow
