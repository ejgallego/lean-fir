module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.Outside.ProbeInline
import all Fir.Wasm.Emit.ResidentFallback
import all Fir.Wasm.Emit.ResidentFixedWidth
import all Fir.Wasm.Emit.ResidentHash
import all Fir.Wasm.Emit.ResidentName
import all Fir.Wasm.Emit.ResidentNatMod
import all Fir.Wasm.Emit.ResidentNumeric
import all Fir.Wasm.Emit.ResidentPlatform
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentString
import all FirTalos.Binary.HelperStays

/-!
# Direct calls through the remaining resident families

Only the destination name matters for control flow. This also covers
the scalar, reference-count and floating-point steps that some families
run first, before installing their own functions.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow
open private ResidentNumeric_rewrites ResidentFallback_rewrites ResidentHash_rewrites
  ResidentFixedWidth_rewrites ResidentNatMod_rewrites ResidentPlatform_rewrites
  ResidentName_rewrites box_rewrites
  from FirTalos.Binary.HelperStays

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)


local macro "extend_blocks" : tactic => `(tactic| repeat' first
  | with_reducible exact Moves.refl _
  | refine Moves.append _ ?_
  | refine Moves.push _ ?_
  | split)

theorem Moves.foldlM {ε α : Type} {φ : Array FwFunction → α → Except ε (Array FwFunction)}
    (each : ∀ a x b, φ a x = .ok b → Moves a b) {xs : Array α} {a b : Array FwFunction}
    (ok : xs.foldlM φ a = .ok b) : Moves a b := by
  rw [← Array.foldlM_toList] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _
  | cons x xs ih =>
    intro a ok
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, step, rest⟩ := Linker.bind_ok ok
    exact (each a x mid step).trans (ih rest)

section
open Fir.Wasm.Emit.ResidentScalarBox (installBinding)

private theorem install_box (a : Array FwFunction) (x : _) :
    Post (Moves a) (installBinding a x) := by
  unfold installBinding
  post
  all_goals extend_blocks

theorem boxes (m : FwModule) (ops : Array RuntimeOp) :
    Post (fun out => Moves m.functions out.functions) (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals
    refine .trans (Moves.map fun f => .mapCalls (box_rewrites (fun _ h => False.elim h) f))
      (Moves.foldlM install_box (by assumption))

theorem scalar : PreservesBlocks (ResidentScalarBox.internalizeAvailable · false) :=
  fun _ => boxes _ _
end

theorem numeric : PreservesBlocks (ResidentNumeric.internalizeAvailable · false) := by
  intro m
  unfold ResidentNumeric.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  extend_blocks
  exact Moves.map fun f => .mapCalls (ResidentNumeric_rewrites (absent_filter Numeric_none _) f)

theorem mod : PreservesBlocks (ResidentNatMod.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  exact Moves.map fun f => .mapCalls (ResidentNatMod_rewrites f)

theorem platform : PreservesBlocks (ResidentPlatform.internalizeAvailable · false) := by
  intro m
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  exact Moves.map fun f => .mapCalls (ResidentPlatform_rewrites f)

private theorem strings_added (m : FwModule) (ds : Array Name) :
    Post (fun out => Moves m.functions out.functions) (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers
  post
  all_goals extend_blocks

theorem name : PreservesBlocks (ResidentName.internalizeAvailable · false) := by
  intro m
  unfold ResidentName.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  exact (Post.mapError (strings_added _ _) _ (by assumption)).trans
      (Moves.map fun f => .mapCalls (ResidentName_rewrites f))

theorem hash : PreservesBlocks (ResidentHash.internalizeAvailable · false) := by
  intro m
  unfold ResidentHash.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals first
    | exact Moves.map fun f => .mapCalls (ResidentHash_rewrites (absent_filter Hash_none _) f)
    | exact (Post.mapError (strings_added _ _) _ (by assumption)).trans
        (Moves.map fun f => .mapCalls (ResidentHash_rewrites (absent_filter Hash_none _) f))

section
open Fir.Wasm.Emit.ResidentFallback (internalizeSelected)

private theorem fallback_selected (m : FwModule) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Moves m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  extend_blocks
  exact Moves.map fun f => .mapCalls (ResidentFallback_rewrites none f)

theorem fallbacks : PreservesBlocks (ResidentFallback.internalizeAvailable · false) := by
  intro m
  unfold ResidentFallback.internalizeAvailable
  post
  all_goals first | exact fallback_selected _ _ (absent_filter Fallback_none _) | extend_blocks
end

section
open Fir.Wasm.Emit.ResidentFixedWidth (internalizeSelected)

private theorem fixed_selected (m : FwModule) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Moves m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals extend_blocks
  all_goals exact Moves.map fun f => .mapCalls (ResidentFixedWidth_rewrites none f)

theorem fixed : PreservesBlocks (ResidentFixedWidth.internalizeAvailable · false) := by
  intro m
  unfold ResidentFixedWidth.internalizeAvailable
  post
  all_goals first | exact fixed_selected _ _ (absent_filter FixedWidth_none _) | extend_blocks
end

end FirTalos.Linking.Joint.ProbeFlow
