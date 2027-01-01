module

public import Init.Data.ToString.Name
public import Init.Data.String.Search
import all Init.Data.ToString.Name
import all Init.Data.String.Basic
import all Init.Data.String.Substring
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import all Init.Data.String.Lemmas.Pattern.String.Basic
import all Init.Data.String.Lemmas.Pattern.Basic
import all Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import all Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
import all Init.Data.String.Lemmas.Basic
import all Init.Data.String.Lemmas.Splits
import all Init.Data.String.Lemmas.Order
import all Init.Data.String.Lemmas.TakeDrop
import all Init.Data.String.Lemmas.Search
import all Init.Data.String.Lemmas.Slice
import all Init.Data.Iterators.Lemmas.Consumers.Loop
import all Init.Data.Iterators.Lemmas.Consumers.Collect

/-!
# Total Reasoning for `Name.toString` and `String.replace "." "_"`

In Lean 4.37, `Name.toString` and `String.replace` live in `module`s whose
internal helpers (`needsNoEscapeAsciiRest`, `Std.Iter.fold`) do not reduce
under `decide +kernel`. This tiny `module` proves two general, kernel-pure
characterizations using Lean's verified `ForwardStringSearcher` model:

1. `name_toString_twoPart`: for any non-empty identifier parts `a, b` with
   `isIdFirst front` and `all isIdRest`, `(Name.str (.str .anonymous a) b).toString = a ++ "." ++ b`.
2. `string_replace_dot_underscore`: for EVERY string `s : String`,
   `s.replace "." "_" = String.ofList (s.toList.map fun c => if c == '.' then '_' else c)`.
-/

public section

namespace Fir.Compiler.LinkCoverageGeneral.ExtNames

open Lean

private theorem escapePart_false_of_all {s : String} (hne : s ≠ "")
    (h1 : isIdFirst s.front = true)
    (h2 : (s.toRawSubstring.drop 1).all isIdRest = true) :
    Name.escapePart s false = some s := by
  have hSz : s.utf8ByteSize > 0 := by
    have : s.utf8ByteSize ≠ 0 := fun h0 => hne (String.utf8ByteSize_eq_zero_iff.mp h0)
    omega
  unfold Name.escapePart Name.needsNoEscape
  rw [dite_eq_left hSz, h1, h2]
  simp

private theorem slice_copy_mem_toList_of_slice (sl : String.Slice) :
    ∀ c ∈ sl.copy.toList, c ∈ sl.str.toList := by
  cases sl with
  | mk str p₁ p₂ hle =>
    intro c hc
    have hEq : String.Slice.mk str p₁ p₂ hle = str.slice p₁ p₂ hle := by
      unfold String.slice String.Slice.slice; simp only [String.toSlice, String.Pos.toSlice, String.Slice.Pos.str]
      congr 1 <;> simp
    rw [hEq] at hc
    have hMid : (str.slice p₁ p₂ hle).copy = ((str.sliceFrom p₁).sliceTo (p₁.sliceFrom p₂ hle)).copy := by
      simp
    have hTail : ((str.sliceFrom p₁).sliceFrom (p₁.sliceFrom p₂ hle)).copy = (str.sliceFrom p₂).copy := by
      simp
    have h1 : (str.sliceFrom p₁).copy = (str.slice p₁ p₂ hle).copy ++ (str.sliceFrom p₂).copy := by
      have hEq1 := (p₁.sliceFrom p₂ hle).splits.eq_append
      rwa [← hMid, hTail] at hEq1
    have h0 : str = (str.sliceTo p₁).copy ++ (str.sliceFrom p₁).copy := by
      simp
    change c ∈ str.toList
    rw [h0, h1, String.toList_append, String.toList_append]
    exact List.mem_append_right _ (List.mem_append_left _ hc)

private theorem list_map_eq_self {α : Type _} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp [h hd List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem rawSubstr_toSlice_all {sub : Substring.Raw} (hAll : sub.str.toList.all isIdRest = true) :
    sub.all isIdRest = true := by
  unfold Substring.Raw.all
  rw [String.Slice.all_bool_eq]
  cases hSl : sub.toSlice? with
  | none =>
      dsimp only [Option.get!_none]
      have hEmpty : (default : String.Slice).copy.toList = [] := rfl
      rw [hEmpty]; rfl
  | some sl =>
      dsimp only [Option.get!_some]
      have hStr : sl.str = sub.str := by
        unfold Substring.Raw.toSlice? at hSl
        split at hSl
        · cases hSl; rfl
        · cases hSl
      rw [List.all_eq_true]; intro ch hch
      exact List.all_eq_true.mp hAll ch (hStr ▸ slice_copy_mem_toList_of_slice sl ch hch)

/-- Any two-component Lean identifier `a.b` whose parts satisfy `isIdFirst front`
and `all isIdRest` prints as `a ++ "." ++ b`. -/
theorem name_toString_twoPart {a b : String}
    (haNe : a ≠ "") (hbNe : b ≠ "")
    (ha1 : isIdFirst a.front = true) (ha2 : a.toList.all isIdRest = true)
    (hb1 : isIdFirst b.front = true) (hb2 : b.toList.all isIdRest = true) :
    (Name.str (.str .anonymous a) b).toString = a ++ "." ++ b := by
  have hEa := escapePart_false_of_all haNe ha1 (rawSubstr_toSlice_all (sub := a.toRawSubstring.drop 1) ha2)
  have hEb := escapePart_false_of_all hbNe hb1 (rawSubstr_toSlice_all (sub := b.toRawSubstring.drop 1) hb2)
  unfold Name.toString Name.toStringWithToken
  generalize (true && !(Name.str (.str .anonymous a) b).isInaccessibleUserName &&
    !(Name.str (.str .anonymous a) b).hasMacroScopes &&
    !Name.toStringWithToken.maybePseudoSyntax (Name.str (.str .anonymous a) b)) = esc
  cases esc with
  | false =>
      change Name.toStringWithSep "." false (Name.anonymous.str a) ++ "." ++ b = a ++ "." ++ b
      unfold Name.toStringWithSep Name.toStringWithSep.maybeEscape; rfl
  | true =>
      change (if (true && false) then _ else Name.toStringWithSep "." true (Name.anonymous.str a) ++ "." ++ Name.toStringWithSep.maybeEscape true b false) = a ++ "." ++ b
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      unfold Name.toStringWithSep Name.toStringWithSep.maybeEscape
      simp [hEa, hEb]

private theorem string_replace_dot_fold (s : String.Slice) (p : s.Pos)
    (steps : List (String.Slice.Pattern.SearchStep s))
    (hValid : String.Slice.Pattern.Model.IsValidSearchFrom "." p steps) (acc : String) :
    steps.foldl (fun x x_1 => match x, x_1 with
      | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
      | sofar, .rejected start stop => sofar ++ s.slice! start stop) acc =
    acc ++ String.ofList ((s.sliceFrom p).copy.toList.map fun c => if c == '.' then '_' else c) := by
  induction hValid generalizing acc with
  | endPos =>
      simp
  | @matched l startPos endPos hLM hRest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      have hSp := (String.Slice.Pattern.Model.ForwardStringSearcher.isLongestMatchAt_iff_splits (pat := ".") (s := s)).mp hLM
      obtain ⟨t1, t2, hSp1, hSp2⟩ := hSp
      have hSF1 : (s.sliceFrom startPos).copy = "." ++ t2 := (hSp1.eq_right startPos.splits).symm
      have hSF2 : (s.sliceFrom endPos).copy = t2 := (hSp2.eq_right endPos.splits).symm
      rw [hSF1, hSF2, String.toList_append]
      change acc ++ "_" ++ String.ofList (t2.toList.map fun c => if c == '.' then '_' else c) =
        acc ++ String.ofList ((".".toList ++ t2.toList).map fun c => if c == '.' then '_' else c)
      rw [List.map_append, show ".".toList.map (fun c => if c == '.' then '_' else c) = ['_'] from rfl]
      rw [String.ofList_append, show String.ofList ['_'] = "_" from rfl, String.append_assoc]
  | @mismatched l startPos endPos hLt hNoMatch hRest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      have hLe : startPos ≤ endPos := Std.le_of_lt hLt
      have hSliceEq : (s.slice! startPos endPos).copy = (s.slice startPos endPos hLe).copy := by
        simp [String.Slice.slice!, hLe]
      have hMid : (s.slice startPos endPos hLe).copy = ((s.sliceFrom startPos).sliceTo (startPos.sliceFrom endPos hLe)).copy := by
        simp
      have hTail : ((s.sliceFrom startPos).sliceFrom (startPos.sliceFrom endPos hLe)).copy = (s.sliceFrom endPos).copy := by
        simp
      have hSF : (s.sliceFrom startPos).copy = (s.slice startPos endPos hLe).copy ++ (s.sliceFrom endPos).copy := by
        have hEq := (startPos.sliceFrom endPos hLe).splits.eq_append
        rwa [← hMid, hTail] at hEq
      have hNoDot : ∀ c ∈ (s.slice startPos endPos hLe).copy.toList, c ≠ '.' := by
        intro c hc hEq; subst hEq
        obtain ⟨l1, l2, hSplit⟩ := List.mem_iff_append.mp hc
        have hCopyEq : (s.slice startPos endPos hLe).copy = String.ofList l1 ++ "." ++ String.ofList l2 := by
          rw [← String.ofList_toList (s := (s.slice startPos endPos hLe).copy), hSplit,
            show l1 ++ '.' :: l2 = l1 ++ ['.'] ++ l2 by simp,
            String.ofList_append, String.ofList_append]
        have hCopyS : s.copy = (s.sliceTo startPos).copy ++ (String.ofList l1 ++ "." ++ String.ofList l2) ++ (s.sliceFrom endPos).copy := by
          rw [← hCopyEq, String.append_assoc, ← hSF]
          exact startPos.splits.eq_append
        let leftStr := (s.sliceTo startPos).copy ++ String.ofList l1
        let rightStr := "." ++ (String.ofList l2 ++ (s.sliceFrom endPos).copy)
        have hEqS : s.copy = leftStr ++ rightStr := by
          simp only [leftStr, rightStr, String.append_assoc] at hCopyS ⊢; exact hCopyS
        have hValidQ : leftStr.rawEndPos.IsValidForSlice s :=
          String.Pos.Raw.isValidForSlice_iff_exists_append.mpr ⟨leftStr, rightStr, hEqS, rfl⟩
        let q : s.Pos := s.pos leftStr.rawEndPos hValidQ
        have hQSp : q.Splits leftStr rightStr := ⟨hEqS, by simp [q]⟩
        have hMatchQ : String.Slice.Pattern.Model.MatchesAt "." q :=
          String.Slice.Pattern.Model.ForwardStringSearcher.matchesAt_iff_splits.mpr
            ⟨leftStr, String.ofList l2 ++ (s.sliceFrom endPos).copy, hQSp⟩
        have hGe : startPos ≤ q := by
          rw [String.Slice.Pos.le_iff, String.Pos.Raw.le_iff]
          have hOffStart : startPos.offset = (s.sliceTo startPos).copy.rawEndPos := startPos.splits.2
          rw [hOffStart]
          simp only [q, String.Slice.offset_pos, leftStr, String.rawEndPos, String.utf8ByteSize_append]
          omega
        have hLtQ : q < endPos := by
          rw [String.Slice.Pos.lt_iff, String.Pos.Raw.lt_iff]
          have hCat : (s.sliceTo endPos).copy = (s.sliceTo startPos).copy ++ (s.slice startPos endPos hLe).copy := by
            have hEq1 := endPos.splits.eq_append
            have hEq2 : s.copy = (s.sliceTo startPos).copy ++ (s.slice startPos endPos hLe).copy ++ (s.sliceFrom endPos).copy := by
              rw [String.append_assoc, ← hSF]; exact startPos.splits.eq_append
            have hL := congrArg String.toList (hEq1.symm.trans hEq2)
            simp only [String.toList_append] at hL
            exact String.toList_inj.mp (by rw [String.toList_append]; exact List.append_cancel_right hL)
          have hOffEnd : endPos.offset = ((s.sliceTo startPos).copy ++ (s.slice startPos endPos hLe).copy).rawEndPos := by
            rw [← hCat]; exact endPos.splits.2
          rw [hOffEnd]
          simp only [q, String.Slice.offset_pos, leftStr, hCopyEq, String.rawEndPos, String.utf8ByteSize_append]
          have hDotSz : ".".utf8ByteSize = 1 := rfl
          omega
        exact hNoMatch q hGe hLtQ hMatchQ
      have hMapId : (s.slice startPos endPos hLe).copy.toList.map (fun c => if c == '.' then '_' else c) =
          (s.slice startPos endPos hLe).copy.toList :=
        list_map_eq_self fun c hc => by simp [beq_false_of_ne (hNoDot c hc)]
      rw [hSF, String.toList_append, List.map_append, hMapId, String.ofList_append, String.ofList_toList]
      change acc ++ (s.slice! startPos endPos).copy ++ _ = _
      rw [hSliceEq, String.append_assoc]

/-- Replacing `"."` by `"_"` in ANY string equals characterwise replacement on `s.toList`. -/
theorem string_replace_dot_underscore (s : String) :
    s.replace "." "_" = String.ofList (s.toList.map fun c => if c == '.' then '_' else c) := by
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  have hLawful := String.Slice.Pattern.Model.ForwardStringSearcher.lawfulToForwardSearcherModel (pat := ".") (by decide)
  have hValid := hLawful.isValidSearchFrom_toList s.toSlice
  have hRes := string_replace_dot_fold s.toSlice s.toSlice.startPos _ hValid ""
  simp only [String.Slice.sliceFrom_startPos, String.copy_toSlice, String.empty_append] at hRes
  exact hRes

/-- Pure evaluator for `Name.mkSimple s!"fir_ext_{d.toString.replace "." "_"}"` on any
two-part identifier `Name.str (.str .anonymous a) b`. -/
theorem externalName_twoPart {a b : String}
    (haNe : a ≠ "") (hbNe : b ≠ "")
    (ha1 : isIdFirst a.front = true) (ha2 : a.toList.all isIdRest = true)
    (hb1 : isIdFirst b.front = true) (hb2 : b.toList.all isIdRest = true)
    (haNoDot : a.toList.all (· != '.') = true) (hbNoDot : b.toList.all (· != '.') = true) :
    Name.mkSimple s!"fir_ext_{(Name.str (.str .anonymous a) b).toString.replace "." "_"}" =
      Name.mkSimple ("fir_ext_" ++ a ++ "_" ++ b) := by
  rw [name_toString_twoPart haNe hbNe ha1 ha2 hb1 hb2, string_replace_dot_underscore]
  have hMapA : a.toList.map (fun c => if c == '.' then '_' else c) = a.toList :=
    list_map_eq_self fun c hc => by simp [beq_false_of_ne (bne_iff_ne.mp (List.all_eq_true.mp haNoDot c hc))]
  have hMapB : b.toList.map (fun c => if c == '.' then '_' else c) = b.toList :=
    list_map_eq_self fun c hc => by simp [beq_false_of_ne (bne_iff_ne.mp (List.all_eq_true.mp hbNoDot c hc))]
  have hStr : String.ofList ((a ++ "." ++ b).toList.map fun c => if c == '.' then '_' else c) = a ++ "_" ++ b := by
    rw [String.toList_append, String.toList_append, List.map_append, List.map_append, hMapA, hMapB,
      show ".".toList.map (fun c => if c == '.' then '_' else c) = ['_'] from rfl,
      String.ofList_append, String.ofList_append, String.ofList_toList, String.ofList_toList]
  rw [hStr]
  change Name.mkSimple ("fir_ext_" ++ (a ++ "_" ++ b)) = Name.mkSimple ("fir_ext_" ++ a ++ "_" ++ b)
  simp [String.append_assoc]

/-- Kernel-reducible check that a `Name` is a simple two-part ASCII identifier `a.b`. -/
def isTwoPartIdent : Name → Bool
  | .str (.str .anonymous a) b =>
      (a != "") && (b != "") &&
      isIdFirst a.front && a.toList.all isIdRest && a.toList.all (· != '.') &&
      isIdFirst b.front && b.toList.all isIdRest && b.toList.all (· != '.')
  | _ => false

/-- Kernel-reducible helper name for any two-part identifier `a.b`. -/
def plainExtName : Name → Name
  | .str (.str .anonymous a) b => Name.mkSimple ("fir_ext_" ++ a ++ "_" ++ b)
  | d => d

/-- For any two-part identifier `d`, `Name.mkSimple s!"fir_ext_{d.toString.replace "." "_"}"`
equals the kernel-reducible `plainExtName d`. -/
theorem externalName_eq_plain {d : Name} (h : isTwoPartIdent d = true) :
    Name.mkSimple s!"fir_ext_{d.toString.replace "." "_"}" = plainExtName d := by
  cases d with
  | anonymous => cases h
  | num _ _ => cases h
  | str p b =>
      cases p with
      | anonymous => cases h
      | num _ _ => cases h
      | str p' a =>
          cases p' with
          | str _ _ => cases h
          | num _ _ => cases h
          | anonymous =>
              simp only [isTwoPartIdent, Bool.and_eq_true, bne_iff_ne] at h
              exact externalName_twoPart h.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 h.1.1.1.1.2
                h.1.1.2 h.1.2 h.1.1.1.2 h.2

/-- For any simple identifier `Name.str .anonymous s` (such as `fir_ext_...`), `toString` equals `s`. -/
theorem name_toString_simple {s : String} (hne : s ≠ "")
    (h1 : isIdFirst s.front = true) (h2 : s.toList.all isIdRest = true) :
    (Name.str .anonymous s).toString = s := by
  have hEs := escapePart_false_of_all hne h1 (rawSubstr_toSlice_all (sub := s.toRawSubstring.drop 1) h2)
  unfold Name.toString Name.toStringWithToken
  generalize (true && !(Name.str .anonymous s).isInaccessibleUserName &&
    !(Name.str .anonymous s).hasMacroScopes &&
    !Name.toStringWithToken.maybePseudoSyntax (Name.str .anonymous s)) = esc
  cases esc with
  | false => unfold Name.toStringWithSep Name.toStringWithSep.maybeEscape; rfl
  | true => unfold Name.toStringWithSep Name.toStringWithSep.maybeEscape; simp [hEs]

/-- Pure `List Char` criterion for `s.startsWith "fir_" = true`. -/
theorem startsWith_fir_of_take4 {s : String} (h : s.toList.take 4 = ['f', 'i', 'r', '_']) :
    s.startsWith "fir_" = true := by
  have hEq : s = "fir_" ++ String.ofList (s.toList.drop 4) := by
    have hL : s.toList = "fir_".toList ++ s.toList.drop 4 := by
      have h0 := List.take_append_drop 4 s.toList
      rw [h] at h0; exact h0.symm
    have h1 := congrArg String.ofList hL
    rw [String.ofList_toList, String.ofList_append, String.ofList_toList] at h1
    exact h1
  rw [hEq, String.startsWith_eq_startsWith_toSlice, String.Slice.startsWith_eq_forwardPatternStartsWith]
  change String.Slice.Pattern.ForwardSliceSearcher.startsWith "fir_".toSlice ("fir_" ++ String.ofList (s.toList.drop 4)).toSlice = true
  rw [String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff]
  exact ⟨String.ofList (s.toList.drop 4), by simp⟩

end Fir.Compiler.LinkCoverageGeneral.ExtNames
