module

public import Lean.Expr
public import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Search
import Init.Data.String.Lemmas.IsEmpty
import Init.Data.String.Lemmas.Iterate
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Pattern.String.Basic
import all Init.Prelude
import all Init.Data.ToString.Name
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.String
import all Init.Meta.Defs
import all Init.Data.String.Substring
import all Init.Data.String.Legacy
import all Init.Data.String.Basic
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.FindPos
import all Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Lemmas.Basic
import Init.Data.Iterators.Lemmas.Consumers.Loop
import all Init.Data.String.Slice.Pattern
import all Lean.Expr
import all Lean.Data.Name

/-!
# String facts that depend on definition bodies hidden by Lean core

This file continues `Fir.LeanIR.CoreBodies` and follows the same rules:
statements mention only Lean core, and only proofs use hidden bodies.

Hidden: `String.replace`, `String.Slice.slice!`, the string searcher,
`Name.toString`, `Name.toStringWithSep`, `Name.escapePart`, `isIdFirst` and
`isIdRest`.

FIR names a helper after a source declaration: it prints the name and
replaces the dots. The proofs need the exact text. -/

public section

set_option autoImplicit false
namespace Fir.LeanIR.CoreBodies

open Lean

/-! ## Replacing the dots of an ASCII text -/


/-- An ASCII character is encoded as one byte. -/
theorem utf8EncodeChar_ascii (c : Char) (h : c.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  unfold String.utf8EncodeChar
  have hle : c.toNat ≤ 127 := by omega
  change (if c.toNat ≤ 127 then [UInt8.ofNat c.toNat] else _) = [UInt8.ofNat c.toNat]
  exact ite_eq_left hle

private theorem ascii_flatMap_eq (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 128) :
    cs.flatMap String.utf8EncodeChar = cs.map (fun c => UInt8.ofNat c.toNat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.map_cons, utf8EncodeChar_ascii c (h c (by simp)),
      List.singleton_append, ih (fun d hd => h d (by simp [hd]))]

private theorem ascii_bytes (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.toByteArray.data.toList = s.toList.map (fun c => UInt8.ofNat c.toNat) := by
  have h1 : s.toByteArray = s.toList.utf8Encode := by
    have h2 := String.toByteArray_ofList (l := s.toList)
    rwa [String.ofList_toList] at h2
  rw [h1]
  exact ascii_flatMap_eq s.toList h

private theorem ascii_utf8ByteSize (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.utf8ByteSize = s.toList.length := by
  have hb := congrArg List.length (ascii_bytes s h)
  change s.toByteArray.data.size = s.toList.length
  simpa using hb

private theorem ascii_getUTF8Byte (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128)
    (k : Nat) (hk : k < s.toList.length) (hk' : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos) :
    s.getUTF8Byte ⟨k⟩ hk' = UInt8.ofNat s.toList[k].toNat := by
  have hb := congrArg (·[k]?) (ascii_bytes s h)
  have hSz : k < s.toByteArray.data.size := hk'
  have hL : s.toByteArray.data.toList[k]? = some (s.getUTF8Byte ⟨k⟩ hk') := by
    change s.toByteArray.data.toList[k]? = some s.toByteArray.data[k]
    rw [List.getElem?_eq_getElem (by simpa using hSz)]
    rfl
  rw [hL, List.getElem?_map, List.getElem?_eq_getElem hk] at hb
  exact Option.some.inj hb

private theorem ascii_isValid (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128)
    (k : Nat) (hk : k ≤ s.utf8ByteSize) : String.Pos.Raw.IsValid s ⟨k⟩ := by
  rw [← String.Pos.Raw.isValid_eq_true_iff]
  unfold String.Pos.Raw.isValid
  by_cases hlt : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos
  · rw [dite_eq_left hlt]
    have hlen := ascii_utf8ByteSize s h
    have hkl : k < s.toList.length := by
      have : k < s.utf8ByteSize := hlt; omega
    rw [ascii_getUTF8Byte s h k hkl hlt]
    have hlt128 : s.toList[k].toNat < 128 := h _ (List.getElem_mem hkl)
    have hfirst : (UInt8.ofNat s.toList[k].toNat).IsUTF8FirstByte := by
      have : ∀ n : Nat, n < 128 → (UInt8.ofNat n).IsUTF8FirstByte := by decide
      exact this _ hlt128
    simp [hfirst]
  · rw [dite_eq_right hlt]
    have hEq : (⟨k⟩ : String.Pos.Raw) = s.rawEndPos := by
      have h1 : ¬ (k < s.utf8ByteSize) := hlt
      have h2 : k = s.utf8ByteSize := by omega
      cases hEnd : s.rawEndPos with | mk m =>
      have : m = s.utf8ByteSize := by
        have := congrArg String.Pos.Raw.byteIdx hEnd; simpa using this.symm
      congr; omega
    simp [hEq]

private theorem ascii_slice_one_copy (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128)
    (k : Nat) (hk : k < s.toList.length)
    (h1 : (⟨k⟩ : String.Pos.Raw).IsValidForSlice s.toSlice)
    (h2 : (⟨k + 1⟩ : String.Pos.Raw).IsValidForSlice s.toSlice) :
    (s.toSlice.slice! (s.toSlice.pos ⟨k⟩ h1) (s.toSlice.pos ⟨k + 1⟩ h2)).copy =
      String.ofList [s.toList[k]] := by
  have hLe : s.toSlice.pos ⟨k⟩ h1 ≤ s.toSlice.pos ⟨k + 1⟩ h2 := by
    change k ≤ k + 1; omega
  rw [String.Slice.slice!, dite_eq_left hLe]
  apply String.toByteArray_inj.mp
  rw [String.Slice.toByteArray_copy]
  have hLen := ascii_utf8ByteSize s h
  have hS : s.toByteArray.size = s.toList.length := hLen
  have hRhs : (String.ofList [s.toList[k]]).toByteArray = ByteArray.mk #[UInt8.ofNat s.toList[k].toNat] := by
    rw [String.toByteArray_ofList]
    have hf := ascii_flatMap_eq [s.toList[k]] (fun d hd => by simp at hd; subst hd; exact h _ (List.getElem_mem hk))
    apply ByteArray.ext
    apply Array.ext_iff.mpr
    simp [List.utf8Encode, hf]
  rw [hRhs]
  simp only [String.Slice.slice, String.Slice.pos, String.Slice.Pos.str, String.toSlice,
    String.Pos.Raw.offsetBy, String.offset_startPos, String.Pos.Raw.byteIdx_zero, Nat.zero_add]
  apply ByteArray.ext
  apply Array.ext_iff.mpr
  change (s.toByteArray.extract k (k + 1)).size = 1 ∧ _
  refine ⟨by rw [ByteArray.size_extract]; omega, ?_⟩
  intro i hi1 hi2
  have hi0 : i = 0 := by simp at hi2; omega
  subst hi0
  change (s.toByteArray.extract k (k + 1))[0]'(by rw [ByteArray.size_extract]; omega) = UInt8.ofNat s.toList[k].toNat
  rw [ByteArray.getElem_extract]
  have hlt' : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos := by change k < s.utf8ByteSize; omega
  have hgb := ascii_getUTF8Byte s h k hk hlt'
  simpa [String.getUTF8Byte] using hgb

theorem replace_dot_ascii (s : String) (hAscii : ∀ c ∈ s.toList, c.toNat < 128) :
    s.replace "." "_" = String.ofList (s.toList.map fun c => if c == '.' then '_' else c) := by
  have hLen := ascii_utf8ByteSize s hAscii
  simp only [String.replace, String.Slice.replace,
    String.Slice.Pattern.ToForwardSearcher.toSearcher,
    String.Slice.Pattern.ForwardSliceSearcher.iter]
  rw [dite_eq_right (by decide)]
  suffices ∀ rem (acc : String) (k : Nat) (pos p : String.Pos.Raw)
      (hp : p < ".".toSlice.rawEndPos), k ≤ s.utf8ByteSize → rem = s.utf8ByteSize - k →
      pos = ⟨k⟩ → p = 0 →
      Std.Iter.fold
        (fun (x : String) (x_1 : String.Slice.Pattern.SearchStep s.toSlice) =>
          match x, x_1 with
          | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
          | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop)
        acc
        { internalState := String.Slice.Pattern.ForwardSliceSearcher.proper
            ".".toSlice (String.Slice.Pattern.ForwardSliceSearcher.buildTable ".".toSlice) rfl
            pos p hp }
      = acc ++ String.ofList ((s.toList.drop k).map fun c => if c == '.' then '_' else c) by
    have h0 := this s.utf8ByteSize "" 0 s.toSlice.startPos.offset ".".toSlice.startPos.offset
      (by decide) (Nat.zero_le _) (by omega) rfl rfl
    rw [List.drop_zero, String.empty_append] at h0
    refine Eq.trans ?_ h0
    congr 1
    funext x y
    cases y <;> rfl
  intro rem
  induction rem with
  | zero =>
    intro acc k pos p hp hK hk hpos hp0
    subst hpos; subst hp0
    rw [Std.Iter.fold_eq_match_step]
    have hkEq : k = s.utf8ByteSize := by omega
    subst hkEq
    have hDrop : s.toList.drop s.utf8ByteSize = [] := by rw [hLen, List.drop_length]
    rw [hDrop]
    simp only [List.map_nil, String.ofList_nil, String.append_empty]
    have hCond : ¬ ((((String.Pos.Raw.mk s.utf8ByteSize).unoffsetBy 0).increaseBy ".".toSlice.utf8ByteSize) ≤ s.toSlice.rawEndPos) := by
      change ¬ (s.utf8ByteSize + 1 ≤ s.utf8ByteSize); omega
    have hCond2 : ¬ (((String.Pos.Raw.mk s.utf8ByteSize).unoffsetBy 0) < s.toSlice.rawEndPos) := by
      change ¬ (s.utf8ByteSize < s.utf8ByteSize); omega
    simp only [Std.Iter.step, Std.Iter.toIterM, Std.IterM.step, Std.Iterator.step]
    rw [dite_eq_right hCond, ite_eq_right hCond2]
    simp only [pure, Id.run, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure, Std.IterStep.mapIterator]
  | succ rem ih =>
    intro acc k pos p hp hK hk hpos hp0
    subst hpos; subst hp0
    by_cases hLt : k < s.utf8ByteSize
    · rw [Std.Iter.fold_eq_match_step]
      have hkl : k < s.toList.length := by omega
      have hCond : (((String.Pos.Raw.mk k).unoffsetBy 0).increaseBy ".".toSlice.utf8ByteSize) ≤ s.toSlice.rawEndPos := by
        change k + 1 ≤ s.utf8ByteSize; omega
      have hLtRaw : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos := hLt
      have hByte : s.toSlice.getUTF8Byte ⟨k⟩ hLt = UInt8.ofNat s.toList[k].toNat := by
        have hgb := ascii_getUTF8Byte s hAscii k hkl hLtRaw
        simpa [String.Slice.getUTF8Byte, String.getUTF8Byte, String.toSlice] using hgb
      have hPatByte : ".".toSlice.getUTF8Byte 0 (by decide) = UInt8.ofNat '.'.toNat := rfl
      have hCharLt : s.toList[k].toNat < 128 := hAscii _ (List.getElem_mem hkl)
      have hDropCons : s.toList.drop k = s.toList[k] :: s.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons hkl
      simp only [Std.Iter.step, Std.Iter.toIterM, Std.IterM.step, Std.Iterator.step]
      rw [dite_eq_left hCond]
      by_cases hDot : s.toList[k] = '.'
      · have hByteEq : s.toSlice.getUTF8Byte ⟨k⟩ hLt = ".".toSlice.getUTF8Byte 0 (by decide) := by
          rw [hByte, hPatByte, hDot]
        rw [ite_eq_left hByteEq]
        have hEndPat : (0 : String.Pos.Raw).inc = ".".toSlice.rawEndPos := rfl
        rw [dite_eq_left hEndPat]
        simp only [pure, Id.run, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure,
          Std.IterStep.mapIterator, Std.IterM.toIter, String.Pos.Raw.inc]
        have hNext := ih (acc ++ String.ToSlice.toSlice "_") (k + 1) ⟨k + 1⟩ 0 (by decide) (by omega) (by omega) rfl rfl
        rw [hNext, hDropCons, List.map_cons, hDot]
        have hStr : acc ++ String.ToSlice.toSlice "_" = acc ++ "_" := rfl
        rw [hStr, String.append_assoc]
        congr 1
      · have hByteNe : s.toSlice.getUTF8Byte ⟨k⟩ hLt ≠ ".".toSlice.getUTF8Byte 0 (by decide) := by
          rw [hByte, hPatByte]
          intro heq
          apply hDot
          have h1 := congrArg UInt8.toNat heq
          have h2 : (UInt8.ofNat s.toList[k].toNat).toNat = s.toList[k].toNat :=
            UInt8.toNat_ofNat_of_lt (by unfold UInt8.size; omega)
          have h3 : (UInt8.ofNat '.'.toNat).toNat = '.'.toNat := by decide
          rw [h2, h3] at h1
          exact Char.ext (UInt32.toNat_inj.mp h1)
        rw [ite_eq_right hByteNe]
        simp only [↓reduceDIte, pure, Id.run, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure,
          Std.IterStep.mapIterator, Std.IterM.toIter]
        have hv1 : (⟨k⟩ : String.Pos.Raw).IsValidForSlice s.toSlice :=
          (String.Pos.Raw.isValidForSlice_toSlice_iff).mpr (ascii_isValid s hAscii k (by omega))
        have hv2 : (⟨k + 1⟩ : String.Pos.Raw).IsValidForSlice s.toSlice :=
          (String.Pos.Raw.isValidForSlice_toSlice_iff).mpr (ascii_isValid s hAscii (k + 1) (by omega))
        have hPosGT : s.toSlice.posGT ⟨k⟩ hLt = s.toSlice.pos ⟨k + 1⟩ hv2 := by
          unfold String.Slice.posGT
          exact String.Slice.posGE_eq_pos hv2
        have hPosBang : s.toSlice.pos! ⟨k⟩ = s.toSlice.pos ⟨k⟩ hv1 := by
          unfold String.Slice.pos!
          have hv1b : (⟨k⟩ : String.Pos.Raw).isValidForSlice s.toSlice = true := by
            rw [String.Pos.Raw.isValidForSlice_eq_true_iff]; exact hv1
          rw [dite_eq_left hv1b]
        rw [hPosGT, hPosBang]
        have hOff : (s.toSlice.pos ⟨k + 1⟩ hv2).offset = ⟨k + 1⟩ := rfl
        rw [hOff]
        have hNext := ih (acc ++ s.toSlice.slice! (s.toSlice.pos ⟨k⟩ hv1) (s.toSlice.pos ⟨k + 1⟩ hv2))
          (k + 1) ⟨k + 1⟩ 0 (by decide) (by omega) (by omega) rfl rfl
        rw [hNext, hDropCons, List.map_cons]
        have hBeqFalse : (s.toList[k] == '.') = false := beq_false_of_ne hDot
        rw [hBeqFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hApp : acc ++ s.toSlice.slice! (s.toSlice.pos ⟨k⟩ hv1) (s.toSlice.pos ⟨k + 1⟩ hv2) =
            acc ++ (s.toSlice.slice! (s.toSlice.pos ⟨k⟩ hv1) (s.toSlice.pos ⟨k + 1⟩ hv2)).copy := rfl
        rw [hApp, ascii_slice_one_copy s hAscii k hkl hv1 hv2, String.append_assoc]
        congr 1
        rw [← String.ofList_append]; rfl
    · exact ih acc k ⟨k⟩ 0 hp hK (by omega) rfl rfl

/-! ## Printing a name of several parts -/

private theorem slice_all (slice : String.Slice) (p : Char → Bool)
    (all : slice.str.toList.all p = true) : slice.all p = true := by
  rw [String.Slice.all_bool_eq, List.all_eq_true]
  intro c member
  obtain ⟨pos, _, rfl⟩ := String.Slice.mem_toList_copy_iff_exists_get.mp member
  refine List.all_eq_true.mp all _ (String.mem_toList_iff_exists_get.mpr ?_)
  exact ⟨pos.str, _, String.Slice.Pos.get_eq_get_str.symm⟩

/-- A part of letters, digits, underscores and exclamation marks prints as it is written. -/
private theorem maybeEscape_eq_self (escape : Bool) (s : String)
    (nonempty : s.utf8ByteSize > 0)
    (letter : s.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (plain : s.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true) :
    Name.toStringWithSep.maybeEscape escape s false = s := by
  have front : isIdFirst s.front = true := by
    cases chars : s.toList with
    | nil => simp [chars] at letter
    | cons c cs =>
      rw [chars] at letter
      simp only [List.head?_cons, Option.any_some] at letter
      have : isIdFirst c = true := by
        simp only [isIdFirst, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at letter ⊢
        exact .inl letter
      simpa [String.front, String.front?_eq, chars] using this
  have rest : s.toList.all isIdRest = true := by
    rw [List.all_eq_true] at plain ⊢
    intro c member
    have := plain c member
    simp only [isIdRest, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    rcases this with (h | h) | h <;> simp [h]
  have tail : (s.toRawSubstring.drop 1).all isIdRest = true := by
    unfold Substring.Raw.all Substring.Raw.toSlice?
    split
    · exact slice_all _ _ rest
    · exact slice_all _ _ (by rfl)
  have escaped : Name.escapePart s false = some s := by
    unfold Name.escapePart
    rw [dite_eq_left nonempty]
    refine ite_eq_left ?_
    exact (Bool.or_eq_true _ _).mpr (Or.inr ((Bool.and_eq_true _ _).mpr ⟨front, tail⟩))
  cases escape <;> simp [Name.toStringWithSep.maybeEscape, escaped]

private theorem name_toStringWithSep_step (p : Name) (s ps : String) (hp : p ≠ .anonymous)
    (hpt : ∀ esc, Name.toStringWithSep "." esc p (fun _ => false) = ps)
    (hPos : s.utf8ByteSize > 0) (hF : s.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hR : s.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true) :
    ∀ esc, Name.toStringWithSep "." esc (p.str s) (fun _ => false) = ps ++ "." ++ s := by
  intro esc
  rw [Name.toStringWithSep.eq_4 _ _ _ _ _ hp]
  simp only [hpt esc, maybeEscape_eq_self esc s hPos hF hR, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

theorem toString_of_part (a : String)
    (haP : a.utf8ByteSize > 0) (haF : a.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (haR : a.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true) :
    (Name.str .anonymous a).toString = a := by
  unfold Name.toString Name.toStringWithToken
  rw [Name.toStringWithSep.eq_2]
  exact maybeEscape_eq_self _ a haP haF haR

theorem toString_of_parts_2 (a b : String)
    (haP : a.utf8ByteSize > 0) (haF : a.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (haR : a.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hbP : b.utf8ByteSize > 0) (hbF : b.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hbR : b.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true) :
    (Name.str (Name.str .anonymous a) b).toString = a ++ "." ++ b := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self esc a haP haF haR
  exact name_toStringWithSep_step _ b a (by intro h; cases h) h1 hbP hbF hbR _

theorem toString_of_parts_3 (a b c : String)
    (haP : a.utf8ByteSize > 0) (haF : a.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (haR : a.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hbP : b.utf8ByteSize > 0) (hbF : b.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hbR : b.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hcP : c.utf8ByteSize > 0) (hcF : c.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hcR : c.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true) :
    (Name.str (Name.str (Name.str .anonymous a) b) c).toString = a ++ "." ++ b ++ "." ++ c := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self esc a haP haF haR
  have h2 := name_toStringWithSep_step _ b a (by intro h; cases h) h1 hbP hbF hbR
  exact name_toStringWithSep_step _ c (a ++ "." ++ b) (by intro h; cases h) h2 hcP hcF hcR _

theorem toString_of_parts_4 (a b c d : String)
    (haP : a.utf8ByteSize > 0) (haF : a.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (haR : a.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hbP : b.utf8ByteSize > 0) (hbF : b.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hbR : b.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hcP : c.utf8ByteSize > 0) (hcF : c.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hcR : c.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hdP : d.utf8ByteSize > 0) (hdF : d.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hdR : d.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true) :
    (Name.str (Name.str (Name.str (Name.str .anonymous a) b) c) d).toString =
      a ++ "." ++ b ++ "." ++ c ++ "." ++ d := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self esc a haP haF haR
  have h2 := name_toStringWithSep_step _ b a (by intro h; cases h) h1 hbP hbF hbR
  have h3 := name_toStringWithSep_step _ c (a ++ "." ++ b) (by intro h; cases h) h2 hcP hcF hcR
  exact name_toStringWithSep_step _ d (a ++ "." ++ b ++ "." ++ c) (by intro h; cases h) h3 hdP hdF hdR _

/-! ## The start of a printed name -/

/-- A name of two parts starts with its first part and a dot. -/
theorem toString_two_parts (a b : String)
    (hPos : a.utf8ByteSize > 0)
    (letter : a.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (plain : a.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true) :
    ∃ rest : String, (Name.str (.str .anonymous a) b).toString = a ++ "." ++ rest := by
  unfold Name.toString Name.toStringWithToken
  generalize (true && !(Name.str (.str .anonymous a) b).isInaccessibleUserName &&
    !(Name.str (.str .anonymous a) b).hasMacroScopes &&
    !(Name.toStringWithToken.maybePseudoSyntax (Name.str (.str .anonymous a) b))) = esc
  refine ⟨Name.toStringWithSep.maybeEscape esc b false, ?_⟩
  have hUnfold : Name.toStringWithSep "." esc (.str (.str .anonymous a) b) (fun _ => false) =
      Name.toStringWithSep.maybeEscape esc a false ++ "." ++
      Name.toStringWithSep.maybeEscape esc b false := by
    simp only [Name.toStringWithSep, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hUnfold, maybeEscape_eq_self esc a hPos letter plain]

private theorem fold_append_prefix {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    [Std.IteratorLoop α Id Id] [Std.LawfulIteratorLoop α Id Id]
    (f : String → β → String) (hf : ∀ acc x, ∃ ext, f acc x = acc ++ ext)
    (init : String) (it : Std.Iter (α := α) β) :
    ∃ tail, it.fold f init = init ++ tail := by
  induction it using Std.Iter.inductSteps generalizing init with
  | step it ih_yield ih_skip =>
    rw [Std.Iter.fold_eq_match_step]
    split
    · next it' out hplaus _ =>
      obtain ⟨ext, hext⟩ := hf init out
      rw [hext]
      obtain ⟨tail, htail⟩ := ih_yield hplaus (init ++ ext)
      exact ⟨ext ++ tail, by rw [htail, String.append_assoc]⟩
    · next it' hplaus _ =>
      exact ih_skip hplaus init
    · exact ⟨"", by simp⟩

private theorem fold_append_eq {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    [Std.IteratorLoop α Id Id] [Std.LawfulIteratorLoop α Id Id]
    (f : String → β → String) (hf : ∀ acc x, ∃ ext, f acc x = acc ++ ext)
    (init target : String) (it : Std.Iter (α := α) β) (hEq : init = target) :
    ∃ tail, it.fold f init = target ++ tail := by
  subst hEq
  exact fold_append_prefix f hf init it

/-- The same fact for a text given by its first character. -/
theorem replace_dot_first_char (c : Char) (rest : String)
    (hAscii : c.toNat ≤ 127) (hNe : c ≠ '.') :
    ∃ tail, (String.singleton c ++ rest).replace "." "_" = String.singleton c ++ tail := by
  obtain ⟨s, hs⟩ : ∃ s, s = String.singleton c ++ rest := ⟨_, rfl⟩
  rw [← hs]
  unfold String.replace String.Slice.replace
  rw [Std.Iter.fold_eq_match_step]
  have hIter : String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice =
      String.Slice.Pattern.ForwardSliceSearcher.iter ".".toSlice s.toSlice := rfl
  rw [hIter]
  unfold String.Slice.Pattern.ForwardSliceSearcher.iter
  have hPatNe : (".".toSlice).utf8ByteSize ≠ 0 := by decide
  rw [dite_eq_right hPatNe]
  dsimp only [Std.Iter.step, Std.IterM.step, Std.Iterator.step, Std.Iter.toIterM]
  have hcVal : c.val ≤ 127 := hAscii
  have hcSize : c.utf8Size = 1 := by simp [Char.utf8Size, hcVal]
  have hSByte : s.toSlice.utf8ByteSize = 1 + rest.utf8ByteSize := by
    rw [String.utf8ByteSize_toSlice]
    simp [hs, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hcSize]
  have hLe : (s.toSlice.startPos.offset.unoffsetBy ".".toSlice.startPos.offset).increaseBy
      ".".toSlice.utf8ByteSize ≤ s.toSlice.rawEndPos := by
    change (0 : Nat) + 1 ≤ s.toSlice.utf8ByteSize
    omega
  rw [dite_eq_left hLe]
  have hEnc : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
    unfold String.utf8EncodeChar
    simp [hAscii]
  have hByte0 : s.toByteArray[0]'(by change 0 < s.utf8ByteSize; change s.utf8ByteSize = _ at hSByte; omega) = UInt8.ofNat c.toNat := by
    simp only [hs, String.toByteArray_append, String.toByteArray_singleton, List.utf8Encode,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hEnc]
    rw [ByteArray.getElem_append_left (by show 0 < [UInt8.ofNat c.toNat].length; simp)]
    rfl
  have hB0 : s.toSlice.getUTF8Byte s.toSlice.startPos.offset
      (by change (0 : Nat) < s.toSlice.utf8ByteSize; omega) = UInt8.ofNat c.toNat := hByte0
  have hP0 : ".".toSlice.getUTF8Byte ".".toSlice.startPos.offset (by decide) = 0x2e := by decide
  have hNeB : s.toSlice.getUTF8Byte s.toSlice.startPos.offset
      (by change (0 : Nat) < s.toSlice.utf8ByteSize; omega) ≠
      ".".toSlice.getUTF8Byte ".".toSlice.startPos.offset (by decide) := by
    rw [hB0, hP0]
    intro heq
    apply hNe
    apply Char.ext
    have h1 : (UInt8.ofNat c.toNat).toNat = (0x2e : UInt8).toNat := congrArg UInt8.toNat heq
    have h2 : c.toNat < 256 := by omega
    rw [UInt8.toNat_ofNat_of_lt' h2] at h1
    exact UInt32.toNat_inj.mp h1
  rw [ite_eq_right (fun h => hNeB h)]
  have hNp : ".".toSlice.startPos.offset = 0 := rfl
  rw [dite_eq_left hNp]
  rw [Id.run_pure, Std.Shrink.inflate_deflate]
  dsimp only [Std.IterM.Step.toPure, Std.IterStep.mapIterator]
  refine fold_append_eq _ (fun acc x => by cases x <;> exact ⟨_, rfl⟩) _ _ _ ?_
  have hNeEnd : s.toSlice.startPos ≠ s.toSlice.endPos := by
    intro heq
    have := congrArg (fun p => p.offset.byteIdx) heq
    change 0 = s.toSlice.utf8ByteSize at this
    omega
  have hPos0 : s.toSlice.pos! s.toSlice.startPos.offset = s.toSlice.startPos := by
    apply String.Slice.Pos.ext
    simp [String.Slice.pos!]
  have hPos1 : s.toSlice.posGT s.toSlice.startPos.offset
      (by change (0 : Nat) < s.toSlice.utf8ByteSize; omega) =
      s.toSlice.startPos.next hNeEnd := by
    rw [String.Slice.posGT_eq_next s.toSlice.startPos.isValidForSlice]
    rfl
  rw [hPos0, hPos1]
  have hDec0 : s.toByteArray.utf8DecodeChar? 0 = some c := by
    unfold ByteArray.utf8DecodeChar?
    have h0lt : 0 < s.toByteArray.size := by
      change 0 < s.utf8ByteSize
      change s.utf8ByteSize = _ at hSByte
      omega
    rw [dite_eq_left h0lt, hByte0]
    have hPFB : ByteArray.utf8DecodeChar?.parseFirstByte (UInt8.ofNat c.toNat) = .done := by
      unfold ByteArray.utf8DecodeChar?.parseFirstByte
      have hAnd : (UInt8.ofNat c.toNat &&& 0x80) = 0 := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_and, UInt8.toNat_ofNat_of_lt' (show c.toNat < 256 by omega)]
        change c.toNat &&& 128 = 0
        have hSh : (c.toNat >>> 7) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (by omega)
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hi : i = 7
        · subst hi; simp [Nat.testBit, hSh]
        · have h128 : (128 : Nat).testBit i = false := by
            have : (128 : Nat) = 2 ^ 7 := rfl
            rw [this, Nat.testBit_two_pow]
            simp [Ne.symm hi]
          simp [h128]
      simp [hAnd]
    split
    · next h => rw [hPFB] at h; cases h
    · next h =>
      unfold ByteArray.utf8DecodeChar?.assemble₁
      congr 1
      apply Char.ext
      apply UInt32.toNat_inj.mp
      rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat_of_lt' (show c.toNat < 256 by omega)]
      rfl
    · next h => rw [hPFB] at h; cases h
    · next h => rw [hPFB] at h; cases h
    · next h => rw [hPFB] at h; cases h
  have hGet : s.startPos.get (by
      intro heq
      have := congrArg (fun p => p.offset.byteIdx) heq
      change 0 = s.utf8ByteSize at this
      have : s.utf8ByteSize = 1 + rest.utf8ByteSize := by
        simp [hs, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hcSize]
      omega) = c := by
    unfold String.Pos.get String.Slice.Pos.get String.decodeChar ByteArray.utf8DecodeChar
    change (s.toByteArray.utf8DecodeChar? 0).get _ = c
    simp [hDec0]
  simp [String.Slice.slice!, hGet]

/-- Replacing dots keeps the first character of a text when it is no dot. -/
theorem replace_dot_head (s : String) (c : Char)
    (hHead : s.toList[0]? = some c) (hNe : c ≠ '.') :
    (s.replace "." "_").toList[0]? = some c := by
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  have : String.Slice.Pattern.Model.LawfulToForwardSearcherModel ".".toSlice :=
    String.Slice.Pattern.Model.ForwardSliceSearcher.lawfulToForwardSearcherModel
      (by rw [String.Slice.isEmpty_eq]; decide)
  have hValid : String.Slice.Pattern.Model.IsValidSearchFrom ".".toSlice s.toSlice.startPos
      (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList :=
    String.Slice.Pattern.Model.LawfulToForwardSearcherModel.isValidSearchFrom_toList
      (pat := ".".toSlice) s.toSlice
  have hFoldPrefix : ∀ (f : String → String.Slice.Pattern.SearchStep s.toSlice → String),
      (∀ acc st, acc.toList[0]? = some c → (f acc st).toList[0]? = some c) →
      ∀ (steps : List (String.Slice.Pattern.SearchStep s.toSlice)) (acc : String),
        acc.toList[0]? = some c → (steps.foldl f acc).toList[0]? = some c := by
    intro f hf steps
    induction steps with
    | nil => intro acc h; exact h
    | cons st rest ih => intro acc h; exact ih (f acc st) (hf acc st h)
  generalize hStartEq : s.toSlice.startPos = startP at hValid
  generalize (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList = steps at hValid ⊢
  cases hValid with
  | endPos =>
    exfalso
    have hPos : s.toSlice.startPos.offset = s.toSlice.endPos.offset :=
      congrArg String.Slice.Pos.offset hStartEq
    have hSz : s.utf8ByteSize = 0 := by
      have h1 : s.toSlice.utf8ByteSize = 0 := by
        simpa [String.Slice.startPos, String.Slice.endPos] using hPos.symm
      simpa using h1
    have hS : s = "" := String.utf8ByteSize_eq_zero_iff.mp hSz
    simp [hS] at hHead
  | matched hMatch _ =>
    exfalso
    subst hStartEq
    obtain ⟨t₁, t₂, hSp, _⟩ :=
      String.Slice.Pattern.Model.ForwardSliceSearcher.isLongestMatchAt_iff_splits.mp hMatch
    have hT1 : t₁ = "" := by
      have := hSp.offset_eq_rawEndPos
      simpa [String.Slice.startPos] using this.symm
    have hEq : s = "." ++ t₂ := by
      have hC := hSp.eq_append
      simp [hT1] at hC
      exact hC
    rw [hEq, String.toList_append] at hHead
    simp at hHead
    exact hNe hHead.symm
  | @mismatched rest _ endP hLt _ _ =>
    subst hStartEq
    rw [List.foldl_cons]
    refine hFoldPrefix _ ?_ rest _ ?_
    · intro acc st h
      have hLen : 0 < acc.toList.length := (List.getElem?_eq_some_iff.mp h).1
      cases st with
      | matched _ _ =>
        change (acc ++ "_").toList[0]? = some c
        rw [String.toList_append, List.getElem?_append_left hLen, h]
      | rejected start stop =>
        change (acc ++ (s.toSlice.slice! start stop).copy).toList[0]? = some c
        rw [String.toList_append, List.getElem?_append_left hLen, h]
    · have hSp := endP.splits
      have hCopy : (s.toSlice.slice! s.toSlice.startPos endP).copy = (s.toSlice.sliceTo endP).copy := by
        simp [String.Slice.slice!]; rfl
      change ("" ++ (s.toSlice.slice! s.toSlice.startPos endP).copy).toList[0]? = some c
      rw [hCopy, String.empty_append]
      have hT1Ne : (s.toSlice.sliceTo endP).copy ≠ "" := by
        intro hEmpty
        have hOff : endP.offset = s.toSlice.startPos.offset := by
          rw [hSp.offset_eq_rawEndPos, hEmpty]; rfl
        have hLtOff : s.toSlice.startPos.offset < endP.offset := hLt
        rw [hOff] at hLtOff
        exact Nat.lt_irrefl _ hLtOff
      have hT1Len : 0 < (s.toSlice.sliceTo endP).copy.toList.length := by
        cases hL : (s.toSlice.sliceTo endP).copy.toList with
        | nil => exact absurd (String.toList_eq_nil_iff.mp hL) hT1Ne
        | cons _ _ => simp
      have hS : s = (s.toSlice.sliceTo endP).copy ++ (s.toSlice.sliceFrom endP).copy := by simp
      rw [hS, String.toList_append, List.getElem?_append_left hT1Len] at hHead
      exact hHead

private theorem toStringWithSep_head_str {p : Lean.Name} {s : String} {b : Bool} {c : Char}
    (hp : p ≠ .anonymous)
    (hHead : (Name.toStringWithSep "." b p (fun _ => false)).toList[0]? = some c) :
    (Name.toStringWithSep "." b (.str p s) (fun _ => false)).toList[0]? = some c := by
  have hStep : Name.toStringWithSep "." b (.str p s) (fun _ => false) =
      Name.toStringWithSep "." b p (fun _ => false) ++ "." ++
      Name.toStringWithSep.maybeEscape b s false := by
    cases p with
    | anonymous => exact absurd rfl hp
    | str _ _ => simp [Name.toStringWithSep]
    | num _ _ => simp [Name.toStringWithSep]
  rw [hStep, String.toList_append, String.toList_append]
  have hLen : 0 < (Name.toStringWithSep "." b p (fun _ => false)).toList.length :=
    (List.getElem?_eq_some_iff.mp hHead).1
  rw [List.getElem?_append_left (by simp), List.getElem?_append_left hLen, hHead]

/-- A name of two parts starts with the first character of its first part. -/
theorem toString_head_two (s1 s2 : String) (c : Char)
    (hPos : 0 < s1.utf8ByteSize)
    (hFirst : s1.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hRest : s1.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hHead : s1.toList[0]? = some c) :
    (Name.str (Name.str .anonymous s1) s2).toString.toList[0]? = some c := by
  unfold Name.toString Name.toStringWithToken
  apply toStringWithSep_head_str (by simp)
  have hBase : ∀ b, Name.toStringWithSep "." b (.str .anonymous s1) (fun _ => false) = s1 :=
    fun b => by
      rw [Name.toStringWithSep.eq_2]
      exact maybeEscape_eq_self b s1 hPos hFirst hRest
  rw [hBase]
  exact hHead

/-- A name of three parts starts with the first character of its first part. -/
theorem toString_head_three (s1 s2 s3 : String) (c : Char)
    (hPos : 0 < s1.utf8ByteSize)
    (hFirst : s1.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (hRest : s1.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (hHead : s1.toList[0]? = some c) :
    (Name.str (Name.str (Name.str .anonymous s1) s2) s3).toString.toList[0]? = some c := by
  unfold Name.toString Name.toStringWithToken
  apply toStringWithSep_head_str (by simp)
  apply toStringWithSep_head_str (by simp)
  have hBase : ∀ b, Name.toStringWithSep "." b (.str .anonymous s1) (fun _ => false) = s1 :=
    fun b => by
      rw [Name.toStringWithSep.eq_2]
      exact maybeEscape_eq_self b s1 hPos hFirst hRest
  rw [hBase]
  exact hHead

/-- Replacing the dot in the printed form of a name of two plain parts. -/
theorem replace_dot_two_parts (a b : String)
    (aNonempty : 0 < a.utf8ByteSize) (aFirst : a.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (aRest : a.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (bNonempty : 0 < b.utf8ByteSize) (bFirst : b.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (bRest : b.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true)
    (ascii : (a ++ "." ++ b).toList.all (fun c => decide (c.toNat < 128)) = true) :
    (Name.str (Name.str .anonymous a) b).toString.replace "." "_" =
      String.ofList ((a ++ "." ++ b).toList.map fun c => if c == '.' then '_' else c) := by
  rw [toString_of_parts_2 a b aNonempty aFirst aRest bNonempty bFirst bRest]
  exact replace_dot_ascii _ fun c member => of_decide_eq_true (List.all_eq_true.mp ascii c member)

/-! ## The prefix of a name

Hidden: `Name.getPrefix`. -/

theorem getPrefix_str (p : Name) (s : String) : (Name.str p s).getPrefix = p := by rfl

/-! ## Name parts, with the conditions of Lean core

Only `LinkerStringWrite` uses these, through `LinkerStringPosRaw`. Delete them when that file
uses `toString_of_parts_2` and its companions above. -/

private theorem maybeEscape_eq_self_idFirst (escape : Bool) (s : String)
    (hPos : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    Lean.Name.toStringWithSep.maybeEscape escape s false = s := by
  have tail : (s.toRawSubstring.drop 1).all isIdRest = true := by
    unfold Substring.Raw.all
    rw [String.Slice.all_bool_eq]
    exact hRest
  have escaped : Name.escapePart s false = some s := by
    unfold Name.escapePart
    rw [dite_eq_left hPos]
    refine ite_eq_left ?_
    exact (Bool.or_eq_true _ _).mpr (Or.inr ((Bool.and_eq_true _ _).mpr ⟨hFirst, tail⟩))
  cases escape <;> simp [Name.toStringWithSep.maybeEscape, escaped]

private theorem name_toStringWithSep_step_idFirst (p : Name) (s ps : String) (hp : p ≠ .anonymous)
    (hpt : ∀ esc, Name.toStringWithSep "." esc p (fun _ => false) = ps)
    (hPos : s.utf8ByteSize > 0) (hF : Lean.isIdFirst s.front = true)
    (hR : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    ∀ esc, Name.toStringWithSep "." esc (p.str s) (fun _ => false) = ps ++ "." ++ s := by
  intro esc
  rw [Name.toStringWithSep.eq_4 _ _ _ _ _ hp]
  simp only [hpt esc, maybeEscape_eq_self_idFirst esc s hPos hF hR, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem name_toString_2_idFirst (a b : String)
    (haP : a.utf8ByteSize > 0) (haF : Lean.isIdFirst a.front = true)
    (haR : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str .anonymous a) b).toString = a ++ "." ++ b := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self_idFirst esc a haP haF haR
  exact name_toStringWithSep_step_idFirst _ b a (by intro h; cases h) h1 hbP hbF hbR _

private theorem name_toString_3_idFirst (a b c : String)
    (haP : a.utf8ByteSize > 0) (haF : Lean.isIdFirst a.front = true)
    (haR : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hcP : c.utf8ByteSize > 0) (hcF : Lean.isIdFirst c.front = true)
    (hcR : ((c.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str (Name.str .anonymous a) b) c).toString = a ++ "." ++ b ++ "." ++ c := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self_idFirst esc a haP haF haR
  have h2 := name_toStringWithSep_step_idFirst _ b a (by intro h; cases h) h1 hbP hbF hbR
  exact name_toStringWithSep_step_idFirst _ c (a ++ "." ++ b) (by intro h; cases h) h2 hcP hcF hcR _

private theorem name_toString_4_idFirst (a b c d : String)
    (haP : a.utf8ByteSize > 0) (haF : Lean.isIdFirst a.front = true)
    (haR : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hcP : c.utf8ByteSize > 0) (hcF : Lean.isIdFirst c.front = true)
    (hcR : ((c.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hdP : d.utf8ByteSize > 0) (hdF : Lean.isIdFirst d.front = true)
    (hdR : ((d.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str (Name.str (Name.str .anonymous a) b) c) d).toString =
      a ++ "." ++ b ++ "." ++ c ++ "." ++ d := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self_idFirst esc a haP haF haR
  have h2 := name_toStringWithSep_step_idFirst _ b a (by intro h; cases h) h1 hbP hbF hbR
  have h3 := name_toStringWithSep_step_idFirst _ c (a ++ "." ++ b) (by intro h; cases h) h2 hcP hcF hcR
  exact name_toStringWithSep_step_idFirst _ d (a ++ "." ++ b ++ "." ++ c) (by intro h; cases h) h3 hdP hdF hdR _

end Fir.LeanIR.CoreBodies
