import Lean
import Batteries.Tactic.OpenPrivate

/-! Kernel reduction rules for the names used by the resident numeric linker.
Clients select the equations they need with a local cbv_eval attribute. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.NameSpelling

open Lean

open private Name.needsNoEscape Name.toStringWithSep.maybeEscape from Init.Data.ToString.Name

private def plainNamePart (s : String) : Bool :=
  decide (0 < s.utf8ByteSize) && isIdFirst s.front && (s.toRawSubstring.drop 1).all isIdRest

private def plainName : Name → Bool
  | .anonymous => true
  | .str parent part => plainName parent && plainNamePart part
  | .num parent _ => plainName parent

private theorem maybeEscape_eq_of_plainPart (s : String) (escape : Bool)
    (plain : plainNamePart s = true) :
    Name.toStringWithSep.maybeEscape escape s false = s := by
  cases escape with
  | false => rfl
  | true =>
    obtain ⟨initial, rest⟩ := Bool.and_eq_true_iff.mp plain
    obtain ⟨size, first⟩ := Bool.and_eq_true_iff.mp initial
    have nonempty : 0 < s.utf8ByteSize := of_decide_eq_true size
    change isIdFirst (s.front?.getD 'A') = true at first
    simp [Name.toStringWithSep.maybeEscape, Name.escapePart, nonempty,
      Name.needsNoEscape, first, rest]

private theorem toStringWithSep_eq_of_plainName (name : Name) (escape : Bool)
    (plain : plainName name = true) :
    Name.toStringWithSep "." escape name (fun _ => false) =
      Name.toStringWithSep "." false name (fun _ => false) := by
  induction name with
  | anonymous => rfl
  | str parent part ih =>
    obtain ⟨parentPlain, partPlain⟩ := Bool.and_eq_true_iff.mp plain
    have noEscape := maybeEscape_eq_of_plainPart part escape partPlain
    have noEscapeOff := maybeEscape_eq_of_plainPart part false partPlain
    cases parent <;> simp only [Name.toStringWithSep, Bool.and_false,
      Bool.false_eq_true, ite_false, noEscape, noEscapeOff, ih parentPlain]
  | num parent index ih =>
    cases parent <;> simp [Name.toStringWithSep, ih plain]

@[local cbv_eval] theorem toString_eval (name : Name) (escape : Bool) :
    name.toString escape =
      if plainName name then Name.toStringWithSep "." false name (fun _ => false)
      else Name.toStringWithToken name escape (fun _ => false) := by
  split
  · exact toStringWithSep_eq_of_plainName _ _ ‹_›
  · rfl

-- Expose each step of the string searcher while preserving index proofs.
local macro "normalizeNumericSpelling" : tactic =>
  `(tactic|
    (rw [String.replace, String.Slice.replace, ← Std.Iter.foldl_toList,
        String.Slice.Pattern.Model.ForwardStringSearcher.toSearcher_eq]
     simp (disch := decide) only [String.Slice.Pattern.ToForwardSearcher.toSearcher,
       String.Slice.Pattern.ForwardSliceSearcher.iter, dite_eq_left, dite_eq_right]
     repeat' (
       rw [Std.Iter.toList_eq_match_step]
       simp (disch := decide) only [Std.Iter.step_eq, Std.Iter.toIterM,
         Id.run_pure, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure_yield,
         Std.IterM.Step.toPure_done, Std.PlausibleIterStep.yield, Std.PlausibleIterStep.done,
         Std.IterM.toIter_mk, String.Slice.posGT_eq_next, String.Slice.pos!_eq_pos,
         dite_eq_left, dite_eq_right, ite_eq_left, ite_eq_right, List.foldl_cons, List.foldl_nil]
       try (conv in (String.Slice.Pos.offset (String.Slice.Pos.next _ _)) => cbv))
     all_goals first | rfl | cbv))

@[local cbv_eval] theorem spellingIntofNat :
    "Int.ofNat".replace "." "_" = "Int_ofNat" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntdecLt :
    "Int.decLt".replace "." "_" = "Int_decLt" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntnatAbs :
    "Int.natAbs".replace "." "_" = "Int_natAbs" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntsub :
    "Int.sub".replace "." "_" = "Int_sub" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingNatadd :
    "Nat.add".replace "." "_" = "Nat_add" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingNatdecEq :
    "Nat.decEq".replace "." "_" = "Nat_decEq" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingNatsub :
    "Nat.sub".replace "." "_" = "Nat_sub" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntadd :
    "Int.add".replace "." "_" = "Int_add" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingNatdecLt :
    "Nat.decLt".replace "." "_" = "Nat_decLt" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingNatdecLe :
    "Nat.decLe".replace "." "_" = "Nat_decLe" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntnegSucc :
    "Int.negSucc".replace "." "_" = "Int_negSucc" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntneg :
    "Int.neg".replace "." "_" = "Int_neg" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntdecEq :
    "Int.decEq".replace "." "_" = "Int_decEq" := by normalizeNumericSpelling

@[local cbv_eval] theorem spellingIntdecLe :
    "Int.decLe".replace "." "_" = "Int_decLe" := by normalizeNumericSpelling

end FirBlueprint.Targets.NameSpelling
