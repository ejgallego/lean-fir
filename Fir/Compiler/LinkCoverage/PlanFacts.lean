import Fir.Compiler.LinkCoverage.DeadCode

/-! Facts used by the linking plans. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ### Part 3D: General Persistent-Planning & Helper-Tail-Call Coverage (Plan 1 + `.cacheSets` + Plan 2) -/

mutual
  def noRtInstrBool : Instruction → Bool
    | .call (.runtime _) => false
    | .block _ body => noRtListBool body
    | .loop _ body => noRtListBool body
    | .ifElse t e => noRtListBool t && noRtListBool e
    | _ => true

  def noRtListBool : List Instruction → Bool
    | [] => true
    | i :: rest => noRtInstrBool i && noRtListBool rest
end

private theorem noRuntimeOpInstr_of_noRtInstrBool :
    ∀ (i : Instruction), noRtInstrBool i = true → LinkerNoRuntimeOpInstr i := by
  have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → noRtInstrBool i = true → LinkerNoRuntimeOpInstr i := by
    intro n
    induction n with
    | zero => intro i hSz; cases i <;> simp at hSz
    | succ k ih =>
        have goList : ∀ (xs : List Instruction), sizeOf xs ≤ k → noRtListBool xs = true →
            ∀ x ∈ xs, LinkerNoRuntimeOpInstr x := by
          intro xs
          induction xs with
          | nil => intro _ _ _ h; cases h
          | cons a rest ihL =>
              intro hSz hL x hx
              simp only [noRtListBool, Bool.and_eq_true] at hL
              rcases List.mem_cons.mp hx with rfl | hR
              · exact ih x (by simp at hSz; omega) hL.1
              · exact ihL (by simp at hSz; omega) hL.2 x hR
        intro i hSz h
        cases i with
        | call t =>
            cases t with
            | runtime _ => simp [noRtInstrBool] at h
            | declaration _ => unfold LinkerNoRuntimeOpInstr; trivial
        | block _ body =>
            simp only [noRtInstrBool] at h
            unfold LinkerNoRuntimeOpInstr
            exact goList body (by simp at hSz; omega) h
        | loop _ body =>
            simp only [noRtInstrBool] at h
            unfold LinkerNoRuntimeOpInstr
            exact goList body (by simp at hSz; omega) h
        | ifElse t e =>
            simp only [noRtInstrBool, Bool.and_eq_true] at h
            unfold LinkerNoRuntimeOpInstr
            exact ⟨goList t (by simp at hSz; omega) h.1, goList e (by simp at hSz; omega) h.2⟩
        | _ => unfold LinkerNoRuntimeOpInstr; trivial
  intro i h
  exact go (sizeOf i) i (Nat.le_refl _) h

theorem noRuntimeOpInstr_of_noRtListBool :
    ∀ (xs : List Instruction), noRtListBool xs = true → ∀ i ∈ xs, LinkerNoRuntimeOpInstr i
  | [], _, _, h => by cases h
  | a :: rest, hL, i, hi => by
      simp only [noRtListBool, Bool.and_eq_true] at hL
      rcases List.mem_cons.mp hi with rfl | hR
      · exact noRuntimeOpInstr_of_noRtInstrBool i hL.1
      · exact noRuntimeOpInstr_of_noRtListBool rest hL.2 i hR

mutual
  private def callsInListInstr (allowed : List Name) : Instruction → Bool
    | .call (.declaration nm) => allowed.contains nm
    | .block _ body => callsInList allowed body
    | .loop _ body => callsInList allowed body
    | .ifElse t e => callsInList allowed t && callsInList allowed e
    | _ => true

  def callsInList (allowed : List Name) : List Instruction → Bool
    | [] => true
    | i :: rest => callsInListInstr allowed i && callsInList allowed rest
end

mutual
  private def collectDeclCallsInstr : Instruction → List Name
    | .call (.declaration nm) => [nm]
    | .block _ body => collectDeclCalls body
    | .loop _ body => collectDeclCalls body
    | .ifElse t e => collectDeclCalls t ++ collectDeclCalls e
    | _ => []

  private def collectDeclCalls : List Instruction → List Name
    | [] => []
    | i :: rest => collectDeclCallsInstr i ++ collectDeclCalls rest
end

private theorem callsInList_eq_all_collectDeclCalls (allowed : List Name) :
    (∀ (i : Instruction), callsInListInstr allowed i = (collectDeclCallsInstr i).all (allowed.contains ·)) ∧
    (∀ (xs : List Instruction), callsInList allowed xs = (collectDeclCalls xs).all (allowed.contains ·)) := by
  have go : ∀ (n : Nat),
      (∀ (i : Instruction), sizeOf i ≤ n →
        callsInListInstr allowed i = (collectDeclCallsInstr i).all (allowed.contains ·)) ∧
      (∀ (xs : List Instruction), sizeOf xs ≤ n →
        callsInList allowed xs = (collectDeclCalls xs).all (allowed.contains ·)) := by
    intro n
    induction n with
    | zero =>
        exact ⟨fun i h => by cases i <;> simp at h, fun xs h => by cases xs <;> simp at h⟩
    | succ k ih =>
        constructor
        · intro i hSz
          cases i with
          | call t =>
              cases t with
              | runtime _ => rfl
              | declaration nm => simp [callsInListInstr, collectDeclCallsInstr]
          | block _ body =>
              simp only [callsInListInstr, collectDeclCallsInstr]
              exact ih.2 body (by simp at hSz; omega)
          | loop _ body =>
              simp only [callsInListInstr, collectDeclCallsInstr]
              exact ih.2 body (by simp at hSz; omega)
          | ifElse t e =>
              simp only [callsInListInstr, collectDeclCallsInstr, List.all_append]
              rw [ih.2 t (by simp at hSz; omega), ih.2 e (by simp at hSz; omega)]
          | _ => rfl
        · intro xs hSz
          cases xs with
          | nil => rfl
          | cons a rest =>
              simp only [callsInList, collectDeclCalls, List.all_append]
              rw [ih.1 a (by simp at hSz; omega), ih.2 rest (by simp at hSz; omega)]
  exact ⟨fun i => (go (sizeOf i)).1 i (Nat.le_refl _),
         fun xs => (go (sizeOf xs)).2 xs (Nat.le_refl _)⟩

private def replaceDotChar (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '.' then '_' else c)

private theorem string_replace_dot_underscore (s : String) :
    s.replace "." "_" = replaceDotChar s := by
  open String.Slice.Pattern in
  have hSearch :=
    (String.Slice.Pattern.Model.ForwardStringSearcher.lawfulToForwardSearcherModel
      (pat := ".") (by decide)).isValidSearchFrom_toList s.toSlice
  have hCopySplit : ∀ {pos₁ pos₂ : s.toSlice.Pos} (h : pos₁ ≤ pos₂),
      (s.toSlice.sliceFrom pos₁).copy =
        (s.toSlice.slice pos₁ pos₂ h).copy ++ (s.toSlice.sliceFrom pos₂).copy := by
    intro pos₁ pos₂ h
    have h1 := String.Slice.copy_eq_copy_sliceTo (s := s.toSlice) (pos := pos₁)
    have h2 := String.Slice.copy_eq_copy_slice (s := s.toSlice) (pos₁ := pos₁) (pos₂ := pos₂) (h := h)
    rw [h1, String.append_assoc] at h2
    exact (String.append_right_inj _).mp h2
  have hMkSplit : ∀ {t₁ t₂ : String}, s.toSlice.copy = t₁ ++ t₂ →
      ∃ p : s.toSlice.Pos, p.Splits t₁ t₂ := by
    intro t₁ t₂ hEq
    have hEqS : s = t₁ ++ t₂ := by simpa using hEq
    have hValS : t₁.rawEndPos.IsValid s := by
      rw [hEqS]
      exact (String.Pos.Raw.isValid_rawEndPos (s := t₁)).append_right t₂
    exact ⟨s.toSlice.pos t₁.rawEndPos hValS.toSlice, ⟨hEq, rfl⟩⟩
  have go : ∀ {p : s.toSlice.Pos} {l : List (String.Slice.Pattern.SearchStep s.toSlice)} (acc : String),
      String.Slice.Pattern.Model.IsValidSearchFrom "." p l →
      (l.foldl (fun
        | sofar, .matched .. => sofar ++ String.ToSlice.toSlice "_"
        | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop) acc).toList =
      acc.toList ++ ((s.toSlice.sliceFrom p).copy.toList.map fun c => if c == '.' then '_' else c) := by
    intro p l acc hV
    induction hV generalizing acc with
    | endPos => simp
    | @matched l startPos endPos hMatch hRest ih =>
        simp only [List.foldl_cons]
        rw [ih]
        have hLe : startPos ≤ endPos := hMatch.le
        have hSlice : (s.toSlice.slice startPos endPos hLe).copy = "." := by
          have hM := hMatch.matches_slice
          simpa [String.Slice.Pattern.Model.PatternModel.Matches] using hM
        rw [hCopySplit hLe, hSlice]
        have hUnder : (String.ToSlice.toSlice "_").copy = "_" := rfl
        simp [String.toList_append, hUnder]
    | @mismatched l startPos endPos hLt hNoMatch hRest ih =>
        simp only [List.foldl_cons]
        rw [ih]
        have hLe : startPos ≤ endPos := Std.le_of_lt hLt
        have hBang : (s.toSlice.slice! startPos endPos).copy =
            (s.toSlice.slice startPos endPos hLe).copy := by
          simp [String.Slice.slice!, hLe]
        have hNoDot : ∀ c ∈ (s.toSlice.slice startPos endPos hLe).copy.toList, c ≠ '.' := by
          intro c hc hEq
          subst hEq
          obtain ⟨l1, l2, hL⟩ := List.append_of_mem hc
          have hEqApp : (s.toSlice.slice startPos endPos hLe).copy =
              String.ofList l1 ++ ("." ++ String.ofList l2) := by
            apply String.ext
            simp [String.toList_append, hL]
          have hEqApp2 : s.toSlice.copy =
              ((s.toSlice.sliceTo startPos).copy ++ String.ofList l1) ++
              ("." ++ (String.ofList l2 ++ (s.toSlice.sliceFrom endPos).copy)) := by
            rw [String.Slice.copy_eq_copy_slice (pos₁ := startPos) (pos₂ := endPos) (h := hLe), hEqApp]
            simp [String.append_assoc]
          obtain ⟨pos1, hp1⟩ := hMkSplit hEqApp2
          have hEqApp3 : s.toSlice.copy =
              (((s.toSlice.sliceTo startPos).copy ++ String.ofList l1) ++ ".") ++
              (String.ofList l2 ++ (s.toSlice.sliceFrom endPos).copy) := by
            simpa [String.append_assoc] using hEqApp2
          obtain ⟨pos2, hp2⟩ := hMkSplit hEqApp3
          have hStartS : startPos.Splits (s.toSlice.sliceTo startPos).copy (s.toSlice.sliceFrom startPos).copy :=
            String.Slice.Pos.splits startPos
          have hEndS : endPos.Splits (s.toSlice.sliceTo endPos).copy (s.toSlice.sliceFrom endPos).copy :=
            String.Slice.Pos.splits endPos
          have hPos1Ge : startPos ≤ pos1 := by
            rw [String.Slice.Pos.le_iff, hStartS.offset_eq_rawEndPos, hp1.offset_eq_rawEndPos]
            simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.utf8ByteSize_append]
            omega
          have hPos1Lt : pos1 < endPos := by
            rw [String.Slice.Pos.lt_iff, hp1.offset_eq_rawEndPos, hEndS.offset_eq_rawEndPos]
            have hEndTo : (s.toSlice.sliceTo endPos).copy =
                (s.toSlice.sliceTo startPos).copy ++ (s.toSlice.slice startPos endPos hLe).copy := by
              have h1 := String.Slice.copy_eq_copy_sliceTo (s := s.toSlice) (pos := endPos)
              have h2 := String.Slice.copy_eq_copy_slice (s := s.toSlice) (pos₁ := startPos) (pos₂ := endPos) (h := hLe)
              rw [h1] at h2
              exact (String.append_left_inj _).mp h2
            rw [hEndTo, hEqApp]
            simp only [String.Pos.Raw.lt_iff, String.rawEndPos, String.utf8ByteSize_append]
            have : ".".utf8ByteSize = 1 := by decide
            omega
          have hPos1Le2 : pos1 ≤ pos2 := by
            rw [String.Slice.Pos.le_iff, hp1.offset_eq_rawEndPos, hp2.offset_eq_rawEndPos]
            simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.utf8ByteSize_append]
            omega
          have hSliceDot : (s.toSlice.slice pos1 pos2 hPos1Le2).copy = "." := by
            have h1 := hp1.copy_sliceTo_eq
            have h2 := hp2.copy_sliceTo_eq
            have hEndTo : (s.toSlice.sliceTo pos2).copy =
                (s.toSlice.sliceTo pos1).copy ++ (s.toSlice.slice pos1 pos2 hPos1Le2).copy := by
              have ha := String.Slice.copy_eq_copy_sliceTo (s := s.toSlice) (pos := pos2)
              have hb := String.Slice.copy_eq_copy_slice (s := s.toSlice) (pos₁ := pos1) (pos₂ := pos2) (h := hPos1Le2)
              rw [ha] at hb
              exact (String.append_left_inj _).mp hb
            rw [h1, h2] at hEndTo
            exact ((String.append_right_inj _).mp hEndTo).symm
          have hMatches : String.Slice.Pattern.Model.MatchesAt "." pos1 := by
            refine ⟨pos2, hPos1Le2, ?_⟩
            rw [String.Slice.Pattern.Model.isLongestMatch_iff]
            refine ⟨by simpa [String.Slice.Pattern.Model.isMatch_iff,
              String.Slice.Pattern.Model.PatternModel.Matches] using hSliceDot, ?_⟩
            intro q hqLt hqM
            have hQCopy : ((s.toSlice.sliceFrom pos1).sliceTo q).copy = "." := by
              simpa [String.Slice.Pattern.Model.isMatch_iff,
                String.Slice.Pattern.Model.PatternModel.Matches] using hqM
            rw [String.Slice.Pos.lt_iff] at hqLt
            have hSq1 := (String.Slice.Pos.splits q).offset_eq_rawEndPos
            have hSq2 := (String.Slice.Pos.splits (pos1.sliceFrom pos2 hPos1Le2)).offset_eq_rawEndPos
            have hCopy2 : ((s.toSlice.sliceFrom pos1).sliceTo (pos1.sliceFrom pos2 hPos1Le2)).copy = "." := by
              simpa using hSliceDot
            rw [hSq1, hSq2, hQCopy, hCopy2] at hqLt
            exact Std.lt_irrefl hqLt
          exact hNoMatch pos1 hPos1Ge hPos1Lt hMatches
        rw [hCopySplit hLe, String.toList_append, List.map_append]
        have hMapId : ((s.toSlice.slice startPos endPos hLe).copy.toList.map fun c =>
            if c == '.' then '_' else c) = (s.toSlice.slice startPos endPos hLe).copy.toList := by
          generalize (s.toSlice.slice startPos endPos hLe).copy.toList = cs at hNoDot ⊢
          induction cs with
          | nil => rfl
          | cons ch rest ihc =>
              simp only [List.map_cons]
              have hNe : ch ≠ '.' := hNoDot ch List.mem_cons_self
              rw [ite_eq_right (by simpa using hNe), ihc (fun x hx => hNoDot x (List.mem_cons_of_mem _ hx))]
        rw [hMapId, ← hBang]
        simp [String.toList_append, List.append_assoc]
  apply String.ext
  have hRes := go "" hSearch
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  exact (congrArg (fun fn => (List.foldl fn ""
      (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList).toList)
      (by funext a b; cases b <;> rfl)).trans (hRes.trans (by simp [replaceDotChar]))

private theorem escapePart_plain (s : String) (hNE : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    Name.escapePart s false = some s := by
  have hNoEsc : nameNeedsNoEscape s hNE = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst s.front && (s.toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true, hFirst, true_and, Substring.Raw.all]
      simpa using hRest
    rw [h2, Bool.or_true]
  unfold Name.escapePart
  rw [dite_eq_left hNE]
  simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem one_part_toString (s : String) (hNE : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str .anonymous s).toString = s := by
  have hE := escapePart_plain s hNE hFirst hRest
  unfold Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hE]; rfl
  · rfl

private theorem two_part_toString (p s : String)
    (hNEp : p.utf8ByteSize > 0) (hFp : Lean.isIdFirst p.front = true)
    (hRp : ((p.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hNEs : s.utf8ByteSize > 0) (hFs : Lean.isIdFirst s.front = true)
    (hRs : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (.str .anonymous p) s).toString = p ++ "." ++ s := by
  have hEp := escapePart_plain p hNEp hFp hRp
  have hEs := escapePart_plain s hNEs hFs hRs
  unfold Name.toString Name.toStringWithToken
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Name.toStringWithSep, nameMaybeEscape]
  split
  · rw [hEp, hEs]; rfl
  · rfl

theorem rnumExt_eval :
    ResidentNumeric.externalName `Int.ofNat = `fir_ext_Int_ofNat ∧
    ResidentNumeric.externalName `Int.decLt = `fir_ext_Int_decLt ∧
    ResidentNumeric.externalName `Int.natAbs = `fir_ext_Int_natAbs ∧
    ResidentNumeric.externalName `Int.sub = `fir_ext_Int_sub ∧
    ResidentNumeric.externalName `Nat.add = `fir_ext_Nat_add ∧
    ResidentNumeric.externalName `Nat.decEq = `fir_ext_Nat_decEq ∧
    ResidentNumeric.externalName `Nat.sub = `fir_ext_Nat_sub ∧
    ResidentNumeric.externalName `Int.add = `fir_ext_Int_add ∧
    ResidentNumeric.externalName `Nat.decLt = `fir_ext_Nat_decLt ∧
    ResidentNumeric.externalName `Nat.decLe = `fir_ext_Nat_decLe ∧
    ResidentNumeric.externalName `Int.negSucc = `fir_ext_Int_negSucc ∧
    ResidentNumeric.externalName `Int.neg = `fir_ext_Int_neg ∧
    ResidentNumeric.externalName `Int.decEq = `fir_ext_Int_decEq ∧
    ResidentNumeric.externalName `Int.decLe = `fir_ext_Int_decLe := by
  have mk2 : ∀ p s out,
      p.utf8ByteSize > 0 → Lean.isIdFirst p.front = true →
      ((p.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      s.utf8ByteSize > 0 → Lean.isIdFirst s.front = true →
      ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      Name.mkSimple s!"fir_ext_{replaceDotChar (p ++ "." ++ s)}" = out →
      ResidentNumeric.externalName (Name.str (.str .anonymous p) s) = out := by
    intro p s out h1 h2 h3 h4 h5 h6 hOut
    unfold ResidentNumeric.externalName
    rw [two_part_toString p s h1 h2 h3 h4 h5 h6, string_replace_dot_underscore]
    exact hOut
  refine ⟨
    mk2 "Int" "ofNat" `fir_ext_Int_ofNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLt" `fir_ext_Int_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "natAbs" `fir_ext_Int_natAbs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "sub" `fir_ext_Int_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "add" `fir_ext_Nat_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decEq" `fir_ext_Nat_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "sub" `fir_ext_Nat_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "add" `fir_ext_Int_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLt" `fir_ext_Nat_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLe" `fir_ext_Nat_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "negSucc" `fir_ext_Int_negSucc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "neg" `fir_ext_Int_neg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decEq" `fir_ext_Int_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLe" `fir_ext_Int_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem rbnExt_eval :
    ResidentBigNumeric.externalName `Int.ofNat = `fir_big_ext_Int_ofNat ∧
    ResidentBigNumeric.externalName `Int.decLt = `fir_big_ext_Int_decLt ∧
    ResidentBigNumeric.externalName `Int.natAbs = `fir_big_ext_Int_natAbs ∧
    ResidentBigNumeric.externalName `Int.sub = `fir_big_ext_Int_sub ∧
    ResidentBigNumeric.externalName `Nat.add = `fir_big_ext_Nat_add ∧
    ResidentBigNumeric.externalName `Nat.decEq = `fir_big_ext_Nat_decEq ∧
    ResidentBigNumeric.externalName `Nat.sub = `fir_big_ext_Nat_sub ∧
    ResidentBigNumeric.externalName `Int.add = `fir_big_ext_Int_add ∧
    ResidentBigNumeric.externalName `Nat.decLt = `fir_big_ext_Nat_decLt ∧
    ResidentBigNumeric.externalName `Nat.decLe = `fir_big_ext_Nat_decLe ∧
    ResidentBigNumeric.externalName `Int.negSucc = `fir_big_ext_Int_negSucc ∧
    ResidentBigNumeric.externalName `Int.neg = `fir_big_ext_Int_neg ∧
    ResidentBigNumeric.externalName `Int.decEq = `fir_big_ext_Int_decEq ∧
    ResidentBigNumeric.externalName `Int.decLe = `fir_big_ext_Int_decLe := by
  have mk2 : ∀ p s out,
      p.utf8ByteSize > 0 → Lean.isIdFirst p.front = true →
      ((p.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      s.utf8ByteSize > 0 → Lean.isIdFirst s.front = true →
      ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      Name.mkSimple s!"fir_big_ext_{replaceDotChar (p ++ "." ++ s)}" = out →
      ResidentBigNumeric.externalName (Name.str (.str .anonymous p) s) = out := by
    intro p s out h1 h2 h3 h4 h5 h6 hOut
    unfold ResidentBigNumeric.externalName
    rw [two_part_toString p s h1 h2 h3 h4 h5 h6, string_replace_dot_underscore]
    exact hOut
  refine ⟨
    mk2 "Int" "ofNat" `fir_big_ext_Int_ofNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLt" `fir_big_ext_Int_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "natAbs" `fir_big_ext_Int_natAbs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "sub" `fir_big_ext_Int_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "add" `fir_big_ext_Nat_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decEq" `fir_big_ext_Nat_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "sub" `fir_big_ext_Nat_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "add" `fir_big_ext_Int_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLt" `fir_big_ext_Nat_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLe" `fir_big_ext_Nat_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "negSucc" `fir_big_ext_Int_negSucc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "neg" `fir_big_ext_Int_neg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decEq" `fir_big_ext_Int_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLe" `fir_big_ext_Int_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem rfb_and_rarr_ext_eval :
    ResidentFallback.helperNames.toList = [`fir_ext_panicCore] ∧
    ResidentArray.externalName `Array.get!InternalBorrowed = `fir_ext_Array_get!InternalBorrowed ∧
    ResidentArray.externalName `Array.get!Internal = `fir_ext_Array_get!Internal ∧
    ResidentArray.externalName `Array.set! = `fir_ext_Array_set! := by
  have hPanic : ResidentFallback.externalName `panicCore = `fir_ext_panicCore := by
    unfold ResidentFallback.externalName ResidentNumeric.externalName
    rw [one_part_toString "panicCore" (by decide) (by decide) (by decide), string_replace_dot_underscore]
    decide
  have mkArr : ∀ s out,
      s.utf8ByteSize > 0 → Lean.isIdFirst s.front = true →
      ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      Name.mkSimple s!"fir_ext_{replaceDotChar ("Array" ++ "." ++ s)}" = out →
      ResidentArray.externalName (Name.str (.str .anonymous "Array") s) = out := by
    intro s out h1 h2 h3 hOut
    unfold ResidentArray.externalName
    rw [two_part_toString "Array" s (by decide) (by decide) (by decide) h1 h2 h3, string_replace_dot_underscore]
    exact hOut
  refine ⟨by simp [ResidentFallback.helperNames, ResidentFallback.externalDeclarations, hPanic],
    mkArr "get!InternalBorrowed" `fir_ext_Array_get!InternalBorrowed (by decide) (by decide) (by decide) (by decide),
    mkArr "get!Internal" `fir_ext_Array_get!Internal (by decide) (by decide) (by decide) (by decide),
    mkArr "set!" `fir_ext_Array_set! (by decide) (by decide) (by decide) (by decide)⟩

def rnumHelperNamesLit : List Name :=
  ResidentNumeric.internalHelperNames.toList ++
    [`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
     `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
     `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
     `fir_ext_Int_decEq, `fir_ext_Int_decLe]

def rbnHelperNamesLit : List Name :=
  ResidentBigNumeric.internalHelperNames.toList ++
    [`fir_big_ext_Int_ofNat, `fir_big_ext_Int_decLt, `fir_big_ext_Int_natAbs, `fir_big_ext_Int_sub,
     `fir_big_ext_Nat_add, `fir_big_ext_Nat_decEq, `fir_big_ext_Nat_sub, `fir_big_ext_Int_add,
     `fir_big_ext_Nat_decLt, `fir_big_ext_Nat_decLe, `fir_big_ext_Int_negSucc, `fir_big_ext_Int_neg,
     `fir_big_ext_Int_decEq, `fir_big_ext_Int_decLe]

theorem rnum_helperNames_eq_lit :
    ResidentNumeric.helperNames.toList = rnumHelperNamesLit := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := rnumExt_eval
  simp only [ResidentNumeric.helperNames, ResidentNumeric.externalHelperNames,
    ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
    ResidentNumeric.additionalExternalDeclarations, Array.toList_append, Array.toList_map,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    rnumHelperNamesLit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem rbn_helperNames_eq_lit :
    ResidentBigNumeric.helperNames.toList = rbnHelperNamesLit := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := rbnExt_eval
  simp only [ResidentBigNumeric.helperNames, ResidentBigNumeric.externalHelperNames,
    ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
    ResidentNumeric.additionalExternalDeclarations, Array.toList_append, Array.toList_map,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    rbnHelperNamesLit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

def rnumFnNamesLit : List Name :=
  ResidentNumeric.internalHelperNames.toList ++
    [`fir_ext_Int_ofNat, `fir_ext_Int_negSucc, `fir_ext_Int_neg, `fir_ext_Int_decEq,
     `fir_ext_Int_decLt, `fir_ext_Int_decLe, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
     `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
     `fir_ext_Nat_decLt, `fir_ext_Nat_decLe]

def rbnFnNamesLit : List Name :=
  [`fir_big_numeric_validate_common, `fir_big_numeric_natural_count, `fir_big_numeric_natural_low,
   `fir_big_numeric_natural_high, `fir_big_numeric_validate_natural, `fir_big_numeric_integer_count,
   `fir_big_numeric_integer_sign, `fir_big_numeric_integer_low, `fir_big_numeric_integer_high,
   `fir_big_numeric_validate_integer, `fir_big_numeric_magnitude_count, `fir_big_numeric_magnitude_low,
   `fir_big_numeric_magnitude_high, `fir_big_numeric_allocate, `fir_big_numeric_compare_at,
   `fir_big_numeric_compare, `fir_big_numeric_copy_from, `fir_big_numeric_sum_carry_from,
   `fir_big_numeric_write_sum_from, `fir_big_numeric_difference_scan_from,
   `fir_big_numeric_write_difference_from, `fir_big_numeric_difference_low,
   `fir_big_numeric_difference_high, `fir_big_numeric_integer_combine,
   `fir_big_ext_Int_ofNat, `fir_big_ext_Int_negSucc, `fir_big_ext_Int_neg, `fir_big_ext_Int_decEq,
   `fir_big_ext_Int_decLt, `fir_big_ext_Int_decLe, `fir_big_ext_Int_natAbs, `fir_big_ext_Int_sub,
   `fir_big_ext_Nat_add, `fir_big_ext_Nat_decEq, `fir_big_ext_Nat_sub, `fir_big_ext_Int_add,
   `fir_big_ext_Nat_decLt, `fir_big_ext_Nat_decLe]

theorem rnumFnNames_mem_iff (nm : Name) :
    nm ∈ rnumFnNamesLit ↔ nm ∈ rnumHelperNamesLit := by
  have h1 : rnumFnNamesLit.all (rnumHelperNamesLit.contains ·) = true := by decide +kernel
  have h2 : rnumHelperNamesLit.all (rnumFnNamesLit.contains ·) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h1 nm h),
         fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h2 nm h)⟩

theorem rbnFnNames_mem_iff (nm : Name) :
    nm ∈ rbnFnNamesLit ↔ nm ∈ rbnHelperNamesLit := by
  have h1 : rbnFnNamesLit.all (rbnHelperNamesLit.contains ·) = true := by decide +kernel
  have h2 : rbnHelperNamesLit.all (rbnFnNamesLit.contains ·) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h1 nm h),
         fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h2 nm h)⟩

private theorem rdcCalls_subset_of_callsInListInstr (allowed : List Name) :
    ∀ (i : Instruction), callsInListInstr allowed i = true →
      ∀ c ∈ rdcInstructionCalls [] i, c ∈ allowed := by
  have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n →
      callsInListInstr allowed i = true → ∀ c ∈ rdcInstructionCalls [] i, c ∈ allowed := by
    intro n
    induction n with
    | zero => intro i hSz; cases i <;> simp at hSz
    | succ k ih =>
        have goList : ∀ (xs : List Instruction), sizeOf xs ≤ k → callsInList allowed xs = true →
            ∀ c ∈ xs.foldl rdcInstructionCalls [], c ∈ allowed := by
          intro xs
          induction xs with
          | nil => intro _ _ _ hc; cases hc
          | cons a rest ihL =>
              intro hSz hL c hc
              simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append] at hc
              rcases hc with hR | hA
              · exact ihL (by simp at hSz; omega) hL.2 c hR
              · exact ih a (by simp at hSz; omega) hL.1 c hA
        intro i hSz hOk c hc
        cases i with
        | call t =>
            cases t with
            | runtime _ => unfold rdcInstructionCalls at hc; cases hc
            | declaration nm =>
                unfold rdcInstructionCalls at hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                subst hc
                simp only [callsInListInstr] at hOk
                exact List.contains_iff_mem.mp hOk
        | block _ body =>
            unfold rdcInstructionCalls at hc
            simp only [callsInListInstr] at hOk
            exact goList body (by simp at hSz; omega) hOk c hc
        | loop _ body =>
            unfold rdcInstructionCalls at hc
            simp only [callsInListInstr] at hOk
            exact goList body (by simp at hSz; omega) hOk c hc
        | ifElse t e =>
            unfold rdcInstructionCalls at hc
            simp only [callsInListInstr, Bool.and_eq_true] at hOk
            rw [rdcInstructionCalls_foldl_append, List.mem_append] at hc
            rcases hc with hE | hT
            · exact goList e (by simp at hSz; omega) hOk.2 c hE
            · exact goList t (by simp at hSz; omega) hOk.1 c hT
        | _ => unfold rdcInstructionCalls at hc; cases hc
  intro i hOk c hc
  exact go (sizeOf i) i (Nat.le_refl _) hOk c hc

theorem rdcFunctionCalls_subset_of_callsInList (allowed : List Name) (f : Function)
    (hOk : callsInList allowed f.body = true) :
    ∀ c ∈ rdcFunctionCalls f [], c ∈ allowed := by
  unfold rdcFunctionCalls
  have go : ∀ (xs : List Instruction), callsInList allowed xs = true →
      ∀ c ∈ xs.foldl rdcInstructionCalls [], c ∈ allowed := by
    intro xs
    induction xs with
    | nil => intro _ _ hc; cases hc
    | cons x rest ih =>
        intro hL c hc
        simp only [callsInList, Bool.and_eq_true] at hL
        rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append] at hc
        rcases hc with hR | hX
        · exact ih hL.2 c hR
        · exact rdcCalls_subset_of_callsInListInstr allowed x hL.1 c hX
  exact go f.body hOk

def decOnce0 : Function :=
  match ResidentRelease.decrementOnceFunction #[] true with
  | .ok f => f
  | .error _ => default

theorem decrementOnceFunction_empty_ok :
    ResidentRelease.decrementOnceFunction #[] true = .ok decOnce0 := rfl

def plan1Helpers : Array Function :=
  ResidentAllocator.functions 0 ++
    #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]

def residentInstalledHelperNames : Array Name :=
  ResidentAllocator.installedFunctionNames ++
    #[ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
      ResidentRelease.decrementOnceName] ++
    ResidentNumeric.helperNames ++
    ResidentBigNumeric.helperNames

def residentInstalledHelperNamesLit : List Name :=
  ResidentAllocator.installedFunctionNames.toList ++
    [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
      ResidentRelease.decrementOnceName] ++
    rnumHelperNamesLit ++
    rbnHelperNamesLit

theorem residentInstalledHelperNames_eq_lit :
    residentInstalledHelperNames.toList = residentInstalledHelperNamesLit := by
  simp only [residentInstalledHelperNames, residentInstalledHelperNamesLit,
    Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]

theorem residentInstalledHelperNames_facts :
    (residentInstalledHelperNames.toList.all fun n =>
      match n with | .str .anonymous s => s.toList.take 4 == ['f', 'i', 'r', '_'] | _ => false) = true ∧
    residentInstalledHelperNames.toList.Nodup ∧
    ResidentPanicReport.appendName ∉ residentInstalledHelperNames.toList ∧
    ResidentPanicReport.resetName ∉ residentInstalledHelperNames.toList ∧
    ResidentPanicReport.appendBoundsName ∉ residentInstalledHelperNames.toList ∧
    rlRewriteProbeName ∉ residentInstalledHelperNames.toList ∧
    (residentInstalledHelperNames.toList.all fun n =>
      !ResidentFallback.helperNames.toList.contains n) = true ∧
    (residentInstalledHelperNames.toList.all fun n =>
      !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.any (·.name == n)) = true := by
  rw [residentInstalledHelperNames_eq_lit, rfb_and_rarr_ext_eval.1]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hBN : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
      [`fir_ext_Array_get!InternalBorrowed,
       `fir_ext_Array_get!Internal,
       `fir_ext_Array_set!,
       `fir_ext_Array_get!InternalBorrowed,
       `fir_ext_Array_get!Internal,
       `fir_ext_Array_set!] := by
    have hRaw : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
        [ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!,
         ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!] := rfl
    rw [hRaw, rfb_and_rarr_ext_eval.2.1, rfb_and_rarr_ext_eval.2.2.1, rfb_and_rarr_ext_eval.2.2.2]
  have hAnyMap : ∀ (nm : Name),
      ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.any (·.name == nm)) =
      ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name)).any (· == nm) := by
    intro nm
    rw [List.any_map]; rfl
  simp only [hAnyMap, hBN]
  decide +kernel

def allocFnNamesLit : List Name :=
  [`fir_heap_frontier, `fir_heap_set_frontier, `fir_heap_rewind, `fir_heap_alloc,
   `fir_heap_recycle, `fir_heap_oom, `fir_heap_store8, `fir_heap_store16,
   `fir_heap_store32, `fir_heap_store64]

theorem allocFnNames_mem_iff (nm : Name) :
    nm ∈ allocFnNamesLit ↔ nm ∈ ResidentAllocator.installedFunctionNames.toList := by
  have h1 : allocFnNamesLit.all (ResidentAllocator.installedFunctionNames.toList.contains ·) = true := by decide +kernel
  have h2 : ResidentAllocator.installedFunctionNames.toList.all (allocFnNamesLit.contains ·) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h1 nm h),
         fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h2 nm h)⟩

theorem plan1Helpers_facts :
    (plan1Helpers.map (·.name)).toList =
      allocFnNamesLit ++
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] ∧
    (plan1Helpers.toList.all fun f => noRtListBool f.body) = true ∧
    (plan1Helpers.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (∀ f ∈ plan1Helpers.toList, ∀ i ∈ f.body, NoCheckedDecInstr i) ∧
    (ResidentAllocator.frontierFunction 0 ∈ plan1Helpers ∧
     ResidentAllocator.setFrontierFunction 0 ∈ plan1Helpers ∧
     ResidentAllocator.rewindFunction 0 ∈ plan1Helpers ∧
     ResidentAllocator.allocateFunction 0 ∈ plan1Helpers) ∧
    ((TailCall.rewriteFunction (ResidentAllocator.frontierFunction 0)).1 = ResidentAllocator.frontierFunction 0 ∧
     (TailCall.rewriteFunction (ResidentAllocator.setFrontierFunction 0)).1 = ResidentAllocator.setFrontierFunction 0 ∧
     (TailCall.rewriteFunction (ResidentAllocator.rewindFunction 0)).1 = ResidentAllocator.rewindFunction 0 ∧
     (TailCall.rewriteFunction (ResidentAllocator.allocateFunction 0)).1 = ResidentAllocator.allocateFunction 0) ∧
    (rdcFunctionCalls (ResidentAllocator.frontierFunction 0) [] = [] ∧
     rdcFunctionCalls (ResidentAllocator.setFrontierFunction 0) [] = [] ∧
     rdcFunctionCalls (ResidentAllocator.rewindFunction 0) [] = [] ∧
     rdcFunctionCalls (ResidentAllocator.allocateFunction 0) [] = []) := by
  have hNoRt : (plan1Helpers.toList.all fun f => noRtListBool f.body) = true := by decide +kernel
  have hNoCD : ∀ f ∈ plan1Helpers.toList, ∀ i ∈ f.body, NoCheckedDecInstr i := by
    intro f hf i hi
    have hRt := noRuntimeOpInstr_of_noRtListBool f.body (List.all_eq_true.mp hNoRt f hf) i hi
    have go : ∀ (n : Nat) (j : Instruction), sizeOf j ≤ n → LinkerNoRuntimeOpInstr j → NoCheckedDecInstr j := by
      intro n
      induction n with
      | zero => intro j hSz; cases j <;> simp at hSz
      | succ k ih =>
          intro j hSz hj
          cases j with
          | call t =>
              cases t with
              | runtime _ => unfold LinkerNoRuntimeOpInstr at hj; exact False.elim hj
              | declaration _ => unfold NoCheckedDecInstr; trivial
          | block _ body =>
              unfold LinkerNoRuntimeOpInstr at hj; unfold NoCheckedDecInstr
              intro x hx
              exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj x hx)
          | loop _ body =>
              unfold LinkerNoRuntimeOpInstr at hj; unfold NoCheckedDecInstr
              intro x hx
              exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj x hx)
          | ifElse t e =>
              unfold LinkerNoRuntimeOpInstr at hj; unfold NoCheckedDecInstr
              exact ⟨fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj.1 x hx),
                     fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj.2 x hx)⟩
          | _ => unfold NoCheckedDecInstr; trivial
    exact go (sizeOf i) i (Nat.le_refl _) hRt
  have hCalls : (plan1Helpers.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]; decide +kernel
  refine ⟨by
      simp only [plan1Helpers, Array.map_append, Array.toList_append, Array.toList_map]
      decide +kernel,
    hNoRt, hCalls, hNoCD,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, rfl, rfl, rfl⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

theorem numeric_and_bigNumeric_facts :
    (ResidentNumeric.internalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (ResidentNumeric.externalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (ResidentBigNumeric.externalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (rbnIntRew.toList.all fun r => noRtListBool r.body) = true ∧
    (ResidentNumeric.internalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (ResidentNumeric.externalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (ResidentBigNumeric.externalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (rbnIntRew.toList.all fun r => callsInList residentInstalledHelperNames.toList r.body) = true ∧
    ((ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions).map (·.name)).toList =
      rnumFnNamesLit ∧
    ((ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions).map (·.name)).toList =
      rbnFnNamesLit := by
  obtain ⟨rn1, rn2, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10, rn11, rn12, rn13, rn14⟩ := rnumExt_eval
  obtain ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14⟩ := rbnExt_eval
  have hCallsNumInt : (ResidentNumeric.internalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]; decide +kernel
  have hCallsNumExt : (ResidentNumeric.externalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]
    simp only [(callsInList_eq_all_collectDeclCalls residentInstalledHelperNamesLit).2]
    have hNegSuccCalls : collectDeclCalls ResidentNumeric.intNegSuccFunction.body =
        [ResidentNumeric.externalName `Nat.add, ResidentNumeric.externalName `Int.ofNat,
         ResidentNumeric.integerCombineName, ResidentRelease.decrementOnceName,
         ResidentRelease.decrementOnceName] := rfl
    have hNegSuccOk : (collectDeclCalls ResidentNumeric.intNegSuccFunction.body).all
        (residentInstalledHelperNamesLit.contains ·) = true := by
      rw [hNegSuccCalls, rn5, rn1]; decide +kernel
    have hRestOk : (([ResidentNumeric.intOfNatFunction, ResidentNumeric.intNegFunction,
        ResidentNumeric.intDecEqFunction, ResidentNumeric.intDecLtFunction,
        ResidentNumeric.intDecLeFunction, ResidentNumeric.intNatAbsFunction,
        ResidentNumeric.intSubFunction, ResidentNumeric.natAddFunction,
        ResidentNumeric.natDecEqFunction, ResidentNumeric.natSubFunction,
        ResidentNumeric.intAddFunction, ResidentNumeric.natDecLtFunction,
        ResidentNumeric.natDecLeFunction]).all fun f =>
          (collectDeclCalls f.body).all (residentInstalledHelperNamesLit.contains ·)) = true := by
      decide +kernel
    rw [List.all_eq_true]
    intro f hf
    simp only [ResidentNumeric.externalFunctions, List.toList_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | hR
    · exact List.all_eq_true.mp hRestOk _ (by simp)
    · exact hNegSuccOk
    · exact List.all_eq_true.mp hRestOk f (by
        rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hCallsBigInt : (ResidentBigNumeric.internalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]; decide +kernel
  have hCallsBigExt : (ResidentBigNumeric.externalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]
    simp only [(callsInList_eq_all_collectDeclCalls residentInstalledHelperNamesLit).2]
    have hNegSuccOk : (collectDeclCalls ResidentBigNumeric.intNegSuccFunction.body).all
        (residentInstalledHelperNamesLit.contains ·) = true := by
      decide +kernel
    have hRestOk : (([ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNegFunction,
        ResidentBigNumeric.intDecEqFunction, ResidentBigNumeric.intDecLtFunction,
        ResidentBigNumeric.intDecLeFunction, ResidentBigNumeric.intNatAbsFunction,
        ResidentBigNumeric.intSubFunction, ResidentBigNumeric.natAddFunction,
        ResidentBigNumeric.natDecEqFunction, ResidentBigNumeric.natSubFunction,
        ResidentBigNumeric.intAddFunction, ResidentBigNumeric.natDecLtFunction,
        ResidentBigNumeric.natDecLeFunction]).all fun f =>
          (collectDeclCalls f.body).all (residentInstalledHelperNamesLit.contains ·)) = true := by
      decide +kernel
    rw [List.all_eq_true]
    intro f hf
    simp only [ResidentBigNumeric.externalFunctions, List.toList_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | hR
    · exact List.all_eq_true.mp hRestOk _ (by simp)
    · exact hNegSuccOk
    · exact List.all_eq_true.mp hRestOk f (by
        rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hCallsRbnRew : (rbnIntRew.toList.all fun r =>
      callsInList residentInstalledHelperNames.toList r.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]
    simp only [(callsInList_eq_all_collectDeclCalls residentInstalledHelperNamesLit).2]
    have hFlatEq : (rbnIntRew.toList.flatMap fun r => collectDeclCalls r.body) =
        [ResidentBigNumeric.externalName `Nat.add, ResidentBigNumeric.externalName `Nat.add,
         ResidentBigNumeric.externalName `Nat.sub, ResidentBigNumeric.externalName `Nat.decEq,
         ResidentBigNumeric.externalName `Nat.decLt, ResidentBigNumeric.externalName `Nat.decLe] := rfl
    have hFlat : (rbnIntRew.toList.flatMap fun r => collectDeclCalls r.body).all
        (residentInstalledHelperNamesLit.contains ·) = true := by
      rw [hFlatEq, rb5, rb7, rb6, rb9, rb10]
      decide +kernel
    rw [List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro nm hnm
    exact List.all_eq_true.mp hFlat nm (List.mem_flatMap.mpr ⟨r, hr, hnm⟩)
  have hNumNames : ((ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions).map (·.name)).toList =
      rnumFnNamesLit := by
    simp only [ResidentNumeric.internalFunctions, ResidentNumeric.externalFunctions,
      Array.map_append, Array.toList_append, Array.toList_map,       List.map_cons, List.map_nil]
    change ResidentNumeric.internalHelperNames.toList ++
        [ResidentNumeric.externalName `Int.ofNat, ResidentNumeric.externalName `Int.negSucc,
         ResidentNumeric.externalName `Int.neg, ResidentNumeric.externalName `Int.decEq,
         ResidentNumeric.externalName `Int.decLt, ResidentNumeric.externalName `Int.decLe,
         ResidentNumeric.externalName `Int.natAbs, ResidentNumeric.externalName `Int.sub,
         ResidentNumeric.externalName `Nat.add, ResidentNumeric.externalName `Nat.decEq,
         ResidentNumeric.externalName `Nat.sub, ResidentNumeric.externalName `Int.add,
         ResidentNumeric.externalName `Nat.decLt, ResidentNumeric.externalName `Nat.decLe] = rnumFnNamesLit
    rw [rn1, rn11, rn12, rn13, rn2, rn14, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10]; rfl
  have hBigNames : ((ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions).map (·.name)).toList =
      rbnFnNamesLit := by
    simp only [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.externalFunctions,
      Array.map_append, Array.toList_append, Array.toList_map,       List.map_cons, List.map_nil]
    change [`fir_big_numeric_validate_common, `fir_big_numeric_natural_count, `fir_big_numeric_natural_low,
       `fir_big_numeric_natural_high, `fir_big_numeric_validate_natural, `fir_big_numeric_integer_count,
       `fir_big_numeric_integer_sign, `fir_big_numeric_integer_low, `fir_big_numeric_integer_high,
       `fir_big_numeric_validate_integer, `fir_big_numeric_magnitude_count, `fir_big_numeric_magnitude_low,
       `fir_big_numeric_magnitude_high, `fir_big_numeric_allocate, `fir_big_numeric_compare_at,
       `fir_big_numeric_compare, `fir_big_numeric_copy_from, `fir_big_numeric_sum_carry_from,
       `fir_big_numeric_write_sum_from, `fir_big_numeric_difference_scan_from,
       `fir_big_numeric_write_difference_from, `fir_big_numeric_difference_low,
       `fir_big_numeric_difference_high, `fir_big_numeric_integer_combine] ++
        [ResidentBigNumeric.externalName `Int.ofNat, ResidentBigNumeric.externalName `Int.negSucc,
         ResidentBigNumeric.externalName `Int.neg, ResidentBigNumeric.externalName `Int.decEq,
         ResidentBigNumeric.externalName `Int.decLt, ResidentBigNumeric.externalName `Int.decLe,
         ResidentBigNumeric.externalName `Int.natAbs, ResidentBigNumeric.externalName `Int.sub,
         ResidentBigNumeric.externalName `Nat.add, ResidentBigNumeric.externalName `Nat.decEq,
         ResidentBigNumeric.externalName `Nat.sub, ResidentBigNumeric.externalName `Int.add,
         ResidentBigNumeric.externalName `Nat.decLt, ResidentBigNumeric.externalName `Nat.decLe] = rbnFnNamesLit
    rw [rb1, rb11, rb12, rb13, rb2, rb14, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10]; rfl
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, hCallsNumInt, hCallsNumExt, hCallsBigInt, hCallsBigExt,
    hCallsRbnRew, hNumNames, hBigNames⟩

theorem binaryName_not_in_residentInstalledHelperNames (n : Name) :
    binaryName n ∉ residentInstalledHelperNames.toList := by
  intro hMem
  have hFir := List.all_eq_true.mp residentInstalledHelperNames_facts.1 (binaryName n) hMem
  cases hBN : binaryName n with
  | anonymous => rw [hBN] at hFir; cases hFir
  | num _ _ => rw [hBN] at hFir; cases hFir
  | str p s =>
      cases p with
      | anonymous =>
          rw [hBN] at hFir
          have hTake : s.toList.take 4 = ['f', 'i', 'r', '_'] := beq_iff_eq.mp hFir
          have hSplit : s = "fir_" ++ String.ofList (s.toList.drop 4) := by
            apply String.ext
            simp only [String.toList_append, String.toList_ofList]
            have hFirL : ("fir_").toList = ['f', 'i', 'r', '_'] := rfl
            rw [hFirL, ← hTake]
            exact (List.take_append_drop 4 s.toList).symm
          rw [hSplit] at hBN
          exact simple_fir_name_ne_binaryName n (String.ofList (s.toList.drop 4)) hBN
      | str _ _ => rw [hBN] at hFir; cases hFir
      | num _ _ => rw [hBN] at hFir; cases hFir

/-- Operations that are untouched by every step of `closedApplicationAvailablePolicy`. -/
def UnhandledOp (op : RuntimeOp) : Prop :=
  op ≠ .getTag ∧ op ≠ .isShared ∧
  ResidentRuntime.supportsReadProjection op = false ∧
  ResidentRuntime.supportsClosureProjection op = false ∧
  ResidentRuntime.isClosureMatch op = false ∧
  ResidentConstructor.isConstructor op = false ∧
  ResidentLiteral.isNaturalLiteral op = false ∧
  ResidentClosureAllocation.isPartialApplication op = false ∧
  ResidentMutation.isSetter op = false ∧
  ResidentReferenceCount.isIncrement op = false ∧
  ResidentRelease.isRelease op = false ∧
  ResidentMutation.isTagSetter op = false ∧
  ResidentCache.isCacheSet op = false ∧
  (rsbRuntimeName? op).isNone = true ∧
  (rfRuntimeName? op).isNone = true ∧
  ResidentLiteral.isStringLiteral op = false ∧
  rrIsClosureAppOp op = false

theorem rcaRewriteInstr_empty (c : Nat) :
    ∀ (i : Instruction),
      rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding) i = [i] := by
  intro i
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ => unfold rcaRewriteInstr; rfl
      | runtime ro => unfold rcaRewriteInstr; simp
  | block l b =>
      unfold rcaRewriteInstr
      congr 1; congr 1
      unfold rcaRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block l b)) →
          xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | loop l b =>
      unfold rcaRewriteInstr
      congr 1; congr 1
      unfold rcaRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop l b)) →
          xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | ifElse t e =>
      unfold rcaRewriteInstr
      congr 1; congr 1
      · unfold rcaRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      · unfold rcaRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | _ => unfold rcaRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals exact hSz x List.mem_cons_self

private theorem rcsRewriteInstr_empty :
    ∀ (i : Instruction), rcsRewriteInstr #[] i = [i] := by
  intro i
  cases hi : i with
  | call t => unfold rcsRewriteInstr; simp
  | block l b =>
      unfold rcsRewriteInstr; congr 1; congr 1
      unfold rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block l b)) →
          xs.flatMap (rcsRewriteInstr #[]) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcsRewriteInstr_empty x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | loop l b =>
      unfold rcsRewriteInstr; congr 1; congr 1
      unfold rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop l b)) →
          xs.flatMap (rcsRewriteInstr #[]) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcsRewriteInstr_empty x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | ifElse t e =>
      unfold rcsRewriteInstr; congr 1; congr 1
      · unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcsRewriteInstr #[]) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcsRewriteInstr_empty x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      · unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcsRewriteInstr #[]) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcsRewriteInstr_empty x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | _ => unfold rcsRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals exact hSz x List.mem_cons_self

theorem rcsRewriteModuleFunctions_empty (m : Fir.Wasm.Module) :
    ResidentCallSite.rewriteModuleFunctions #[] m = .ok m.functions := by
  unfold ResidentCallSite.rewriteModuleFunctions
  have hVal : ResidentCallSite.validateRewrites #[] m = .ok () := rfl
  rw [hVal]
  simp only [Bind.bind, Except.bind]
  rw [array_mapM_except_eq_ok m.functions (rcsRewriteFn #[]) id (fun f _ => by
    unfold rcsRewriteFn
    rw [refineFunctionLocals_empty]
    dsimp only
    have hRes : ResidentCallSite.reserveLocals #[] f = .ok f := by
      unfold ResidentCallSite.reserveLocals
      simp [Bind.bind, Except.bind, pure, Except.pure]
    rw [hRes]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    have hB : rcsRewriteInstrs #[] f.body = f.body := by
      unfold rcsRewriteInstrs
      induction f.body with
      | nil => rfl
      | cons x rest ih => rw [List.flatMap_cons, rcsRewriteInstr_empty x, ih]; rfl
    rw [hB]; cases f; rfl)]
  simp

theorem rcsRefine_preserves_shape (rewrites : Array ResidentCallSite.Rewrite) (f : Function) :
    let g := ResidentCallSite.refineFunctionLocals rewrites f
    g.name = f.name ∧ g.params = f.params ∧ g.results = f.results ∧
    g.body = f.body ∧ g.locals.map (·.1) = f.locals.map (·.1) := by
  unfold ResidentCallSite.refineFunctionLocals
  have hStep : ∀ st,
      (rcsStateFn (rcsRefineOnce rewrites st)).name = (rcsStateFn st).name ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).params = (rcsStateFn st).params ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).results = (rcsStateFn st).results ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).body = (rcsStateFn st).body ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).locals.map (·.1) = (rcsStateFn st).locals.map (·.1) := by
    intro st
    unfold rcsRefineOnce
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    apply Array.ext'; simp only [Array.toList_map, List.map_map]
    apply List.map_congr_left
    intro p _; dsimp only [Function.comp]
    split
    · split <;> rfl
    · rfl
  have go : ∀ fuel st,
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).name = (rcsStateFn st).name ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).params = (rcsStateFn st).params ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).results = (rcsStateFn st).results ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).body = (rcsStateFn st).body ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).locals.map (·.1) =
        (rcsStateFn st).locals.map (·.1) := by
    intro fuel
    induction fuel with
    | zero => intro st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
        intro st
        unfold ResidentCallSite.refineFunctionLocals.loop
        dsimp only
        split
        · exact hStep st
        · have h1 := ih (rcsRefineOnce rewrites st)
          have h2 := hStep st
          exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
            h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩
  exact go _ _

theorem rcsRefine_empty_body (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hBody : f.body = []) :
    ResidentCallSite.refineFunctionLocals rewrites f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  have hOnce : ∀ st, (rcsStateFn st).body = [] →
      rcsStateFn (rcsRefineOnce rewrites st) = rcsStateFn st := by
    intro st hB
    unfold rcsRefineOnce
    dsimp only
    have hLocEq : ((rcsStateFn st).locals.map fun entry =>
        let applicable := (rewrites.filterMap fun rewrite =>
          rewrite.conditionalResultRefinement?.map fun refinement =>
            (refinement,
              rcsRefinedResultLocals rewrite.target
                ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                (rcsStateFn st).body)).filterMap fun candidate =>
          let count := rcsOccurrenceCount candidate.2 entry.1
          if count > 0 && count == rcsOccurrenceCount
              (rcsAssignedLocals (rcsStateFn st).body) entry.1 &&
              candidate.1.kind.refines entry.2 then
            some candidate.1.kind
          else none
        match applicable[0]? with
        | some kind =>
            if applicable.all (· == kind) &&
                !(rcsStateFn st).body.any (rcsReadsAsObject entry.1) then
              (entry.1, kind)
            else entry
        | none => entry) = (rcsStateFn st).locals := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro entry _
      have hZero : ∀ candidate ∈ (rewrites.filterMap fun rewrite =>
          rewrite.conditionalResultRefinement?.map fun refinement =>
            (refinement,
              rcsRefinedResultLocals rewrite.target
                ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                (rcsStateFn st).body)), candidate.2 = #[] := by
        intro cand hcand
        obtain ⟨rw_, _, hM⟩ := Array.mem_filterMap.mp hcand
        cases hCR : rw_.conditionalResultRefinement? with
        | none => simp [hCR] at hM
        | some ref =>
            simp only [hCR, Option.map_some, Option.some.injEq] at hM
            subst hM; rw [hB]; unfold rcsRefinedResultLocals; rfl
      have hAppEmpty : ((rewrites.filterMap fun rewrite =>
          rewrite.conditionalResultRefinement?.map fun refinement =>
            (refinement,
              rcsRefinedResultLocals rewrite.target
                ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                (rcsStateFn st).body)).filterMap fun candidate =>
          let count := rcsOccurrenceCount candidate.2 entry.1
          if count > 0 && count == rcsOccurrenceCount
              (rcsAssignedLocals (rcsStateFn st).body) entry.1 &&
              candidate.1.kind.refines entry.2 then
            some candidate.1.kind
          else none) = #[] := by
        rw [Array.filterMap_eq_empty_iff]
        intro cand hcand
        rw [hZero cand hcand]; rfl
      rw [hAppEmpty]; rfl
    have hRec : { rcsStateFn st with
        locals := ((rcsStateFn st).locals.map fun entry =>
          let applicable := (rewrites.filterMap fun rewrite =>
            rewrite.conditionalResultRefinement?.map fun refinement =>
              (refinement,
                rcsRefinedResultLocals rewrite.target
                  ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                  (rcsStateFn st).body)).filterMap fun candidate =>
            let count := rcsOccurrenceCount candidate.2 entry.1
            if count > 0 && count == rcsOccurrenceCount
                (rcsAssignedLocals (rcsStateFn st).body) entry.1 &&
                candidate.1.kind.refines entry.2 then
              some candidate.1.kind
            else none
          match applicable[0]? with
          | some kind =>
              if applicable.all (· == kind) &&
                  !(rcsStateFn st).body.any (rcsReadsAsObject entry.1) then
                (entry.1, kind)
              else entry
          | none => entry) } = rcsStateFn st := by
      rw [hLocEq]
    exact hRec
  have go : ∀ fuel st, (rcsStateFn st).body = [] →
      rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st) = rcsStateFn st := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro st hB
        unfold ResidentCallSite.refineFunctionLocals.loop
        dsimp only
        split
        · exact hOnce st hB
        · rw [ih _ (by rw [hOnce st hB]; exact hB), hOnce st hB]
  exact go _ _ hBody

theorem rcsRefine_no_locals (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hLoc : f.locals = #[]) :
    ResidentCallSite.refineFunctionLocals rewrites f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  simp [hLoc, ResidentCallSite.refineFunctionLocals.loop]

theorem array_forIn_empty {α β : Type} {m : Type → Type} [Monad m]
    (init : β) (f : α → β → m (ForInStep β)) :
    forIn (#[] : Array α) init f = pure init := by
  rw [← Array.forIn_toList]; rfl

theorem linker_mem_fst_of_mem_zipIdx {α : Type} {xs : List α} {a : α} {k i : Nat}
    (h : (a, k) ∈ xs.zipIdx i) : a ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons x rest ih =>
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | hR
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hR)

private theorem forIn_list_except_inv {α β ε : Type} (P : β → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ b', forIn xs init step = .ok b' ∧ P b' := by
  induction xs generalizing init with
  | nil => exact ⟨init, rfl, hInit⟩
  | cons a rest ih =>
      obtain ⟨b1, hOk1, hP1⟩ := hStep a List.mem_cons_self init hInit
      simp only [List.forIn_cons, hOk1, Bind.bind, Except.bind]
      exact ih b1 hP1 (fun x hx => hStep x (List.mem_cons_of_mem _ hx))

private theorem forIn_list_except_const {α β ε : Type}
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β)
    (hStep : ∀ a ∈ xs, step a init = .ok (.yield init)) :
    forIn xs init step = .ok init := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.forIn_cons, hStep a List.mem_cons_self, Bind.bind, Except.bind]
      exact ih (fun x hx => hStep x (List.mem_cons_of_mem _ hx))

theorem rcsReserveLocals_ok_of_no_calls (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hNoCalls : ∀ r ∈ rewrites, f.body.any (rcsInstrCalls r.target) = false) :
    ResidentCallSite.reserveLocals rewrites f = .ok f := by
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList]
  rw [forIn_list_except_const _ rewrites.toList #[] (fun r hr => by
    have hNC := hNoCalls r (Array.mem_toList_iff.mp hr)
    simp [hNC, pure, Except.pure])]
  simp [Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]

private theorem forIn_list_except_bind_exists {α β γ ε : Type} (P : β → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β) (k : β → γ)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ b', (do let b ← forIn xs init step; pure (k b)) = Except.ok (k b') ∧ P b' := by
  obtain ⟨b', hOk, hP⟩ := forIn_list_except_inv P step xs init hInit hStep
  exact ⟨b', by simp [hOk, Bind.bind, Except.bind, pure, Except.pure], hP⟩

private theorem except_bind_eq_ok_of_forIn {α β γ ε : Type} (P : β → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β) (k : β → γ)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ b', (do let b ← forIn xs init step; pure (k b)) = .ok (k b') := by
  obtain ⟨b', hOk, _⟩ := forIn_list_except_inv P step xs init hInit hStep
  exact ⟨b', by simp [hOk, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem except_forIn_bind_pure_unit {α β ε : Type} (P : β → List α → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β)
    (hInit : P init xs)
    (hStep : ∀ a rest b, P b (a :: rest) → ∃ b', step a b = .ok (.yield b') ∧ P b' rest) :
    (do let _ ← forIn xs init step; pure PUnit.unit) = Except.ok PUnit.unit := by
  have hGo : ∀ (ys : List α) (b : β), P b ys → ∃ b', forIn ys b step = .ok b' := by
    intro ys
    induction ys with
    | nil => intro b _; exact ⟨b, rfl⟩
    | cons a rest ih =>
        intro b hP
        obtain ⟨b1, hOk1, hP1⟩ := hStep a rest b hP
        simp only [List.forIn_cons, hOk1, Bind.bind, Except.bind]
        exact ih b1 hP1
  obtain ⟨b', hOk⟩ := hGo xs init hInit
  simp [hOk, Bind.bind, Except.bind, pure, Except.pure]

private theorem except_reserveLocals_of_forIn {α ε : Type} (f : Function)
    (P : Array (FVarId × AbiKind) → Prop)
    (step : α → Array (FVarId × AbiKind) → Except ε (ForInStep (Array (FVarId × AbiKind))))
    (xs : List α)
    (hInit : P #[])
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ locals', (do let reqs ← forIn xs #[] step; pure { f with locals := f.locals ++ reqs }) =
      Except.ok { f with locals := locals' } := by
  obtain ⟨reqs', hOk, _⟩ := forIn_list_except_inv P step xs #[] hInit hStep
  exact ⟨f.locals ++ reqs', by simp [hOk, Bind.bind, Except.bind, pure, Except.pure]⟩

theorem rcsReserveLocals_ok_of_disjoint (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hDisj : ∀ r ∈ rewrites, ∀ req ∈ r.locals,
      (f.params.any (·.1 == req.1) || f.locals.any (·.1 == req.1)) = false)
    (hConsist : ∀ r1 ∈ rewrites, ∀ q1 ∈ r1.locals, ∀ r2 ∈ rewrites, ∀ q2 ∈ r2.locals,
      q1.1 = q2.1 → q1.2 = q2.2) :
    ∃ locals', ResidentCallSite.reserveLocals rewrites f = .ok { f with locals := locals' } := by
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList]
  let Inv : Array (FVarId × AbiKind) → Prop :=
    fun reqs => ∀ q ∈ reqs, ∃ r ∈ rewrites, q ∈ r.locals
  apply except_reserveLocals_of_forIn f Inv _ rewrites.toList (fun _ h => by simp at h)
  intro r hr acc hInv
  have hrA : r ∈ rewrites := Array.mem_toList_iff.mp hr
  by_cases hCalls : f.body.any (rcsInstrCalls r.target) = true
  · simp only [hCalls, ↓reduceIte]
    rw [← Array.forIn_toList]
    apply forIn_list_except_bind_exists Inv _ r.locals.toList acc ForInStep.yield hInv
    intro q hq b hB
    have hqA : q ∈ r.locals := Array.mem_toList_iff.mp hq
    have hD := hDisj r hrA q hqA
    simp only [hD, Bool.false_eq_true, ↓reduceIte]
    cases hF : b.find? (·.1 == q.1) with
    | none =>
        exact ⟨b.push q, rfl, fun z hz => by
          rcases Array.mem_push.mp hz with hOld | rfl
          · exact hB z hOld
          · exact ⟨r, hrA, hqA⟩⟩
    | some prev =>
        have hMemPrev := Array.mem_of_find?_eq_some hF
        have hEqId : prev.1 = q.1 :=
          beq_iff_eq.mp (Array.find?_some (p := fun (x : FVarId × AbiKind) => x.1 == q.1) hF)
        obtain ⟨rPrev, hrPrev, hqPrev⟩ := hB prev hMemPrev
        have hEqKind : prev.2 = q.2 := hConsist rPrev hrPrev prev hqPrev r hrA q hqA hEqId
        simp only [hEqKind, beq_self_eq_true, ↓reduceIte]
        exact ⟨b, rfl, hB⟩
  · simp only [hCalls]
    exact ⟨acc, rfl, hInv⟩

theorem noRtListBool_append (a b : List Instruction) :
    noRtListBool (a ++ b) = (noRtListBool a && noRtListBool b) := by
  induction a with
  | nil => simp [noRtListBool]
  | cons x rest ih => simp [noRtListBool, ih, Bool.and_assoc]

theorem callsInList_append (allowed : List Name) (a b : List Instruction) :
    callsInList allowed (a ++ b) = (callsInList allowed a && callsInList allowed b) := by
  induction a with
  | nil => simp [callsInList]
  | cons x rest ih => simp [callsInList, ih, Bool.and_assoc]

theorem rcsRewriteInstr_preserves_noRt_calls
    (rewrites : Array ResidentCallSite.Rewrite) (allowed : List Name)
    (hRewNoRt : ∀ r ∈ rewrites, noRtListBool r.body = true)
    (hRewCalls : ∀ r ∈ rewrites, callsInList allowed r.body = true) :
    ∀ (i : Instruction),
      (noRtInstrBool i = true → noRtListBool (rcsRewriteInstr rewrites i) = true) ∧
      (callsInListInstr allowed i = true → callsInList allowed (rcsRewriteInstr rewrites i) = true) := by
  intro i
  cases hi : i with
  | call t =>
      unfold rcsRewriteInstr
      cases hF : rewrites.find? (·.target == t) with
      | none =>
          simp [noRtListBool, callsInList]
      | some r =>
          have hr := Array.mem_of_find?_eq_some hF
          exact ⟨fun _ => hRewNoRt r hr, fun _ => hRewCalls r hr⟩
  | block l b =>
      unfold rcsRewriteInstr rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block l b)) →
          (noRtListBool xs = true → noRtListBool (xs.flatMap (rcsRewriteInstr rewrites)) = true) ∧
          (callsInList allowed xs = true → callsInList allowed (xs.flatMap (rcsRewriteInstr rewrites)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rcsRewriteInstr_preserves_noRt_calls rewrites allowed hRewNoRt hRewCalls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, noRtListBool_append, h1.1 hL.1, h2.1 hL.2]; rfl
            · intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, callsInList_append, h1.2 hL.1, h2.2 hL.2]; rfl
      have hB := go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by simp [noRtListBool, noRtInstrBool] at h ⊢; exact hB.1 h,
             fun h => by simp [callsInList, callsInListInstr] at h ⊢; exact hB.2 h⟩
  | loop l b =>
      unfold rcsRewriteInstr rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop l b)) →
          (noRtListBool xs = true → noRtListBool (xs.flatMap (rcsRewriteInstr rewrites)) = true) ∧
          (callsInList allowed xs = true → callsInList allowed (xs.flatMap (rcsRewriteInstr rewrites)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rcsRewriteInstr_preserves_noRt_calls rewrites allowed hRewNoRt hRewCalls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, noRtListBool_append, h1.1 hL.1, h2.1 hL.2]; rfl
            · intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, callsInList_append, h1.2 hL.1, h2.2 hL.2]; rfl
      have hB := go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by simp [noRtListBool, noRtInstrBool] at h ⊢; exact hB.1 h,
             fun h => by simp [callsInList, callsInListInstr] at h ⊢; exact hB.2 h⟩
  | ifElse t e =>
      unfold rcsRewriteInstr rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          (noRtListBool xs = true → noRtListBool (xs.flatMap (rcsRewriteInstr rewrites)) = true) ∧
          (callsInList allowed xs = true → callsInList allowed (xs.flatMap (rcsRewriteInstr rewrites)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rcsRewriteInstr_preserves_noRt_calls rewrites allowed hRewNoRt hRewCalls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, noRtListBool_append, h1.1 hL.1, h2.1 hL.2]; rfl
            · intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, callsInList_append, h1.2 hL.1, h2.2 hL.2]; rfl
      have hT := go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      have hE := go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by
               simp only [noRtListBool, noRtInstrBool, Bool.and_eq_true, Bool.and_true] at h ⊢
               exact ⟨hT.1 h.1, hE.1 h.2⟩,
             fun h => by
               simp only [callsInList, callsInListInstr, Bool.and_eq_true, Bool.and_true] at h ⊢
               exact ⟨hT.2 h.1, hE.2 h.2⟩⟩
  | _ =>
      unfold rcsRewriteInstr
      exact ⟨fun h => by simp [noRtListBool, h], fun h => by simp [callsInList, h]⟩
termination_by i => sizeOf i
decreasing_by
  all_goals exact hSz x List.mem_cons_self

private theorem rbnReplNames_mem_allowed (k v : Name) (hGet : rbnReplNames.get? k = some v) :
    v ∈ residentInstalledHelperNames.toList := by
  have hInv : ∀ (xs : List Name) (acc : Std.HashMap Name Name),
      (∀ a b, acc.get? a = some b → b ∈ residentInstalledHelperNames.toList) →
      (∀ d ∈ xs, ResidentBigNumeric.externalName d ∈ residentInstalledHelperNames.toList) →
      ∀ a b, (xs.foldl (fun names decl =>
        names.insert (ResidentNumeric.externalName decl) (ResidentBigNumeric.externalName decl)) acc).get? a = some b →
        b ∈ residentInstalledHelperNames.toList := by
    intro xs
    induction xs with
    | nil => intro acc hA _ a b hG; exact hA a b hG
    | cons d rest ih =>
        intro acc hA hD a b hG
        apply ih _ _ (fun x hx => hD x (List.mem_cons_of_mem _ hx)) a b hG
        intro a' b' hG'
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG'
        split at hG'
        · cases hG'; exact hD d List.mem_cons_self
        · rw [← Std.HashMap.get?_eq_getElem?] at hG'; exact hA a' b' hG'
  unfold rbnReplNames at hGet
  rw [← Array.foldl_toList] at hGet
  exact hInv ResidentNumeric.externalDeclarations.toList _
    (fun _ _ h => by simp at h)
    (by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := rbnExt_eval
      have hSub : (ResidentNumeric.externalDeclarations.toList.all fun d =>
          residentInstalledHelperNames.toList.contains (ResidentBigNumeric.externalName d)) = true := by
        rw [residentInstalledHelperNames_eq_lit]
        simp only [ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
          ResidentNumeric.additionalExternalDeclarations, Array.toList_append,           List.all_append, List.all_cons, List.all_nil,
          e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
        decide +kernel
      intro d hd
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub d hd))
    k v hGet

-- Name substitution leaves runtime calls alone. It suffices to check that
-- replacement names for the permitted calls are still permitted.
private theorem rename_preserves_calls (allowed : List Name) (rename : Name → Name)
    (kept : ∀ n ∈ allowed, rename n ∈ allowed) (body : List Instruction) :
    (noRtListBool body = true →
      noRtListBool (body.map (Instruction.mapCalls rename (fun _ => none))) = true) ∧
    (callsInList allowed body = true →
      callsInList allowed (body.map (Instruction.mapCalls rename (fun _ => none))) = true) := by
  let φ := Instruction.mapCalls rename (fun _ => none)
  induction body using Instruction.rec_1 (motive_1 := fun i =>
    (noRtInstrBool i = true → noRtInstrBool (φ i) = true) ∧
    (callsInListInstr allowed i = true → callsInListInstr allowed (φ i) = true))
  case call t =>
    cases t with
    | declaration n =>
      simp only [φ, Instruction.mapCalls, noRtInstrBool, callsInListInstr, List.contains_iff_mem]
      exact ⟨id, kept n⟩
    | runtime => simp [φ, Instruction.mapCalls]
  case nil => exact ⟨id, id⟩
  case cons i is hi hs =>
    simp only [List.map_cons, noRtListBool, callsInList, Bool.and_eq_true]
    exact ⟨fun h => ⟨hi.1 h.1, hs.1 h.2⟩, fun h => ⟨hi.2 h.1, hs.2 h.2⟩⟩
  case ifElse a b ha hb =>
    simp only [φ, Instruction.mapCalls, noRtInstrBool, callsInListInstr, Bool.and_eq_true]
    exact ⟨fun h => ⟨ha.1 h.1, hb.1 h.2⟩, fun h => ⟨ha.2 h.1, hb.2 h.2⟩⟩
  case block _ _ ih | loop _ _ ih =>
    unfold φ; rw [Instruction.mapCalls]
    exact ih
  all_goals simp [φ, Instruction.mapCalls]

theorem rbnRewrite_preserves_calls (body : List Instruction) :
    (noRtListBool body = true →
      noRtListBool (body.map (rbnRewriteInstr rbnReplNames)) = true) ∧
    (callsInList residentInstalledHelperNames.toList body = true →
      callsInList residentInstalledHelperNames.toList
        (body.map (rbnRewriteInstr rbnReplNames)) = true) := by
  apply rename_preserves_calls _ (fun n => (rbnReplNames.get? n).getD n)
  intro n hn
  cases h : rbnReplNames.get? n with
  | none => exact hn
  | some repl => exact rbnReplNames_mem_allowed n repl h

private theorem tcRewrite_preserves_noRt_calls (f : Function) (lbl : FVarId)
    (restart : List Instruction) (allowed : List Name)
    (hRestNoRt : noRtListBool restart = true)
    (hRestCalls : callsInList allowed restart = true) :
    (∀ (is : List Instruction),
      (noRtListBool is = true → noRtListBool (tcRewriteInstrs f lbl restart is).1 = true) ∧
      (callsInList allowed is = true → callsInList allowed (tcRewriteInstrs f lbl restart is).1 = true)) := by
  have goList : ∀ (n : Nat) (is : List Instruction), sizeOf is ≤ n →
      (noRtListBool is = true → noRtListBool (tcRewriteInstrs f lbl restart is).1 = true) ∧
      (callsInList allowed is = true → callsInList allowed (tcRewriteInstrs f lbl restart is).1 = true) := by
    intro n
    induction n with
    | zero =>
        intro is hSz; cases is <;> simp at hSz
    | succ k ih =>
        have goInstr : ∀ (i : Instruction), sizeOf i ≤ k →
            (noRtInstrBool i = true → noRtInstrBool (tcRewriteInstr f lbl restart i).1 = true) ∧
            (callsInListInstr allowed i = true → callsInListInstr allowed (tcRewriteInstr f lbl restart i).1 = true) := by
          intro i hSz
          cases i with
          | block l b =>
              unfold tcRewriteInstr
              have hB := ih b (by simp at hSz; omega)
              exact ⟨fun h => by simpa [noRtInstrBool] using hB.1 h,
                     fun h => by simpa [callsInListInstr] using hB.2 h⟩
          | loop l b =>
              unfold tcRewriteInstr
              have hB := ih b (by simp at hSz; omega)
              exact ⟨fun h => by simpa [noRtInstrBool] using hB.1 h,
                     fun h => by simpa [callsInListInstr] using hB.2 h⟩
          | ifElse t e =>
              unfold tcRewriteInstr
              have hT := ih t (by simp at hSz; omega)
              have hE := ih e (by simp at hSz; omega)
              exact ⟨fun h => by simp only [noRtInstrBool, Bool.and_eq_true] at h ⊢; exact ⟨hT.1 h.1, hE.1 h.2⟩,
                     fun h => by simp only [callsInListInstr, Bool.and_eq_true] at h ⊢; exact ⟨hT.2 h.1, hE.2 h.2⟩⟩
          | _ => unfold tcRewriteInstr; exact ⟨id, id⟩
        intro is hSz
        cases is with
        | nil => unfold tcRewriteInstrs; exact ⟨id, id⟩
        | cons a rest =>
            have hStepCons :
                (noRtListBool (a :: rest) = true →
                  noRtListBool ((tcRewriteInstr f lbl restart a).1 :: (tcRewriteInstrs f lbl restart rest).1) = true) ∧
                (callsInList allowed (a :: rest) = true →
                  callsInList allowed ((tcRewriteInstr f lbl restart a).1 :: (tcRewriteInstrs f lbl restart rest).1) = true) := by
              have h1 := goInstr a (by simp at hSz; omega)
              have h2 := ih rest (by simp at hSz; omega)
              exact ⟨fun h => by simp only [noRtListBool, Bool.and_eq_true] at h ⊢; exact ⟨h1.1 h.1, h2.1 h.2⟩,
                     fun h => by simp only [callsInList, Bool.and_eq_true] at h ⊢; exact ⟨h1.2 h.1, h2.2 h.2⟩⟩
            cases a with
            | call t =>
                cases t with
                | runtime _ =>
                    unfold tcRewriteInstrs; exact hStepCons
                | declaration callee =>
                    cases rest with
                    | nil => unfold tcRewriteInstrs; exact hStepCons
                    | cons b rest1 =>
                        cases b with
                        | ret =>
                            cases rest1 with
                            | nil =>
                                unfold tcRewriteInstrs
                                split
                                · exact ⟨fun _ => hRestNoRt, fun _ => hRestCalls⟩
                                · exact ⟨id, id⟩
                            | cons c cs => unfold tcRewriteInstrs; exact hStepCons
                        | localSet res =>
                            cases rest1 with
                            | nil => unfold tcRewriteInstrs; exact hStepCons
                            | cons c rest2 =>
                                cases c with
                                | localGet retv =>
                                    cases rest2 with
                                    | nil => unfold tcRewriteInstrs; exact hStepCons
                                    | cons d rest3 =>
                                        cases d with
                                        | ret =>
                                            cases rest3 with
                                            | nil =>
                                                unfold tcRewriteInstrs
                                                split
                                                · exact ⟨fun _ => hRestNoRt, fun _ => hRestCalls⟩
                                                · exact ⟨id, id⟩
                                            | cons e es => unfold tcRewriteInstrs; exact hStepCons
                                        | _ => unfold tcRewriteInstrs; exact hStepCons
                                | _ => unfold tcRewriteInstrs; exact hStepCons
                        | _ => unfold tcRewriteInstrs; exact hStepCons
            | _ => unfold tcRewriteInstrs; exact hStepCons
  exact fun is => goList (sizeOf is) is (Nat.le_refl _)

theorem tailCall_rewriteFunction_preserves_noRt_calls (f : Function)
    (hNoRt : noRtListBool f.body = true)
    (hCalls : callsInList residentInstalledHelperNames.toList f.body = true) :
    (TailCall.rewriteFunction f).1.name = f.name ∧
    noRtListBool (TailCall.rewriteFunction f).1.body = true ∧
    callsInList residentInstalledHelperNames.toList (TailCall.rewriteFunction f).1.body = true := by
  have hRestart : ∀ (lbl : FVarId),
      noRtListBool (tcRestartInstrs f lbl) = true ∧
      callsInList residentInstalledHelperNames.toList (tcRestartInstrs f lbl) = true := by
    intro lbl
    unfold tcRestartInstrs tcParamAssigns tcLocalInits
    simp only [noRtListBool_append, callsInList_append, noRtListBool, noRtInstrBool,
      callsInList, callsInListInstr, Bool.and_true, Bool.and_eq_true]
    have hPA :
        noRtListBool (f.params.toList.reverse.map fun p => Instruction.localSet p.1) = true ∧
        callsInList residentInstalledHelperNames.toList
          (f.params.toList.reverse.map fun p => Instruction.localSet p.1) = true := by
      induction f.params.toList.reverse with
      | nil => exact ⟨rfl, rfl⟩
      | cons p pr ih => simp [noRtListBool, noRtInstrBool, callsInList, callsInListInstr, ih]
    have hLI : ∀ (xs : List (FVarId × AbiKind)) (s : Std.HashSet Name),
        noRtListBool (xs.flatMap fun p => if s.contains p.1.name then tcZeroValue p.2 ++ [.localSet p.1] else []) = true ∧
        callsInList residentInstalledHelperNames.toList
          (xs.flatMap fun p => if s.contains p.1.name then tcZeroValue p.2 ++ [.localSet p.1] else []) = true := by
      intro xs s
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons p pr ih =>
          simp only [List.flatMap_cons, noRtListBool_append, callsInList_append, Bool.and_eq_true]
          split
          · refine ⟨⟨?_, ih.1⟩, ⟨?_, ih.2⟩⟩
            · cases p.2 <;> rfl
            · cases p.2 <;> rfl
          · exact ⟨⟨rfl, ih.1⟩, ⟨rfl, ih.2⟩⟩
    exact ⟨⟨hPA.1, (hLI _ _).1⟩, ⟨hPA.2, (hLI _ _).2⟩⟩
  unfold TailCall.rewriteFunction
  split
  · exact ⟨rfl, hNoRt, hCalls⟩
  · dsimp only
    have hRS := hRestart (tcFreshLoopLabel f)
    have hR := tcRewrite_preserves_noRt_calls f (tcFreshLoopLabel f) (tcRestartInstrs f (tcFreshLoopLabel f))
      residentInstalledHelperNames.toList hRS.1 hRS.2 f.body
    refine ⟨rfl, ?_, ?_⟩
    · simp only [noRtListBool, noRtInstrBool, Bool.and_true]
      split
      · simp [noRtListBool_append, noRtListBool, noRtInstrBool, hR.1 hNoRt]
      · exact hR.1 hNoRt
    · simp only [callsInList, callsInListInstr, Bool.and_true]
      split
      · simp [callsInList_append, callsInList, callsInListInstr, hR.2 hCalls]
      · exact hR.2 hCalls

theorem linker_validateRewrites_rbnIntRew_ok (m : Fir.Wasm.Module)
    (hNoExt : ∀ imp ∈ m.imports, imp.declaration? = none)
    (hFns : ∃ prefixFns, m.functions = prefixFns ++
        (ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions) ∧
      ∀ f ∈ prefixFns, f.name ∉ ResidentNumeric.helperNames.toList) :
    ResidentCallSite.validateRewrites rbnIntRew m = .ok () := by
  obtain ⟨prefixFns, hFnsEq, hPrefixDisj⟩ := hFns
  let numericFns := ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions
  have hSig : ∀ nm ∈ ResidentNumeric.helperNames.toList,
      m.callSignature? (.declaration nm) =
      (numericFns.toList.find? (·.name == nm)).map Function.signature := by
    intro nm hnm
    unfold Module.callSignature?
    dsimp only
    have hImpNone : m.imports.find? (·.declaration? == some nm) = none := by
      rw [Array.find?_eq_none]
      intro imp himp
      simp [hNoExt imp himp]
    rw [hImpNone]
    dsimp only
    rw [hFnsEq, ← Array.find?_toList, Array.toList_append, List.find?_append]
    have hPrefNone : prefixFns.toList.find? (·.name == nm) = none := by
      rw [List.find?_eq_none]
      intro f hf hEq
      have hEqNm : f.name = nm := beq_iff_eq.mp hEq
      exact hPrefixDisj f (Array.mem_toList_iff.mp hf) (hEqNm ▸ hnm)
    rw [hPrefNone]
    rfl
  obtain ⟨rn1, rn2, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10, rn11, rn12, rn13, rn14⟩ := rnumExt_eval
  have hNumSigList : numericFns.toList.map (fun f => (f.name, f.signature)) =
      (ResidentNumeric.internalFunctions.toList.map fun f => (f.name, f.signature)) ++
      [(`fir_ext_Int_ofNat, ResidentNumeric.intOfNatFunction.signature),
       (`fir_ext_Int_negSucc, ResidentNumeric.intNegSuccFunction.signature),
       (`fir_ext_Int_neg, ResidentNumeric.intNegFunction.signature),
       (`fir_ext_Int_decEq, ResidentNumeric.intDecEqFunction.signature),
       (`fir_ext_Int_decLt, ResidentNumeric.intDecLtFunction.signature),
       (`fir_ext_Int_decLe, ResidentNumeric.intDecLeFunction.signature),
       (`fir_ext_Int_natAbs, ResidentNumeric.intNatAbsFunction.signature),
       (`fir_ext_Int_sub, ResidentNumeric.intSubFunction.signature),
       (`fir_ext_Nat_add, ResidentNumeric.natAddFunction.signature),
       (`fir_ext_Nat_decEq, ResidentNumeric.natDecEqFunction.signature),
       (`fir_ext_Nat_sub, ResidentNumeric.natSubFunction.signature),
       (`fir_ext_Int_add, ResidentNumeric.intAddFunction.signature),
       (`fir_ext_Nat_decLt, ResidentNumeric.natDecLtFunction.signature),
       (`fir_ext_Nat_decLe, ResidentNumeric.natDecLeFunction.signature)] := by
    simp only [numericFns, ResidentNumeric.externalFunctions, Array.toList_append, List.map_append,
      List.map_cons, List.map_nil]
    change _ ++ [(ResidentNumeric.externalName `Int.ofNat, _), (ResidentNumeric.externalName `Int.negSucc, _),
      (ResidentNumeric.externalName `Int.neg, _), (ResidentNumeric.externalName `Int.decEq, _),
      (ResidentNumeric.externalName `Int.decLt, _), (ResidentNumeric.externalName `Int.decLe, _),
      (ResidentNumeric.externalName `Int.natAbs, _), (ResidentNumeric.externalName `Int.sub, _),
      (ResidentNumeric.externalName `Nat.add, _), (ResidentNumeric.externalName `Nat.decEq, _),
      (ResidentNumeric.externalName `Nat.sub, _), (ResidentNumeric.externalName `Int.add, _),
      (ResidentNumeric.externalName `Nat.decLt, _), (ResidentNumeric.externalName `Nat.decLe, _)] = _
    rw [rn1, rn11, rn12, rn13, rn2, rn14, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10]
  have hNumSigFind : ∀ (nm : Name),
      (numericFns.toList.find? (·.name == nm)).map Function.signature =
      ((numericFns.toList.map fun f => (f.name, f.signature)).find? (·.1 == nm)).map Prod.snd := by
    intro nm
    induction numericFns.toList with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, List.find?_cons]
        cases (f.name == nm) <;> simp [ih]
  have hRbnMeta : rbnIntRew.toList.map (fun r => (r.target, r.signature, r.conditionalResultRefinement?)) =
      [(.declaration `fir_ext_Nat_add, (rbnIntRew[0]!).signature, (rbnIntRew[0]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_sub, (rbnIntRew[1]!).signature, (rbnIntRew[1]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_decEq, (rbnIntRew[2]!).signature, (rbnIntRew[2]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_decLt, (rbnIntRew[3]!).signature, (rbnIntRew[3]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_decLe, (rbnIntRew[4]!).signature, (rbnIntRew[4]!).conditionalResultRefinement?)] := by
    have hRaw : rbnIntRew.toList.map (fun r => (r.target, r.signature, r.conditionalResultRefinement?)) =
        [(.declaration (ResidentNumeric.externalName `Nat.add), (rbnIntRew[0]!).signature, (rbnIntRew[0]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.sub), (rbnIntRew[1]!).signature, (rbnIntRew[1]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.decEq), (rbnIntRew[2]!).signature, (rbnIntRew[2]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.decLt), (rbnIntRew[3]!).signature, (rbnIntRew[3]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.decLe), (rbnIntRew[4]!).signature, (rbnIntRew[4]!).conditionalResultRefinement?)] := rfl
    rw [hRaw, rn5, rn7, rn6, rn9, rn10]
  have hSigsMatch :
      (rbnIntRew.toList.all fun rw_ =>
        match rw_.target with
        | .declaration nm =>
            ResidentNumeric.helperNames.toList.contains nm &&
            ((numericFns.toList.find? (·.name == nm)).map Function.signature == some rw_.signature) &&
            (match rw_.conditionalResultRefinement? with
             | none => true
             | some ref =>
                 ref.argumentKinds.size == rw_.signature.params.size &&
                 (ref.argumentFacts.isEmpty || ref.argumentFacts.size == rw_.signature.params.size) &&
                 match rw_.signature.results[0]? with
                 | none => false
                 | some ord =>
                     rw_.signature.results.size == 1 && ref.kind.refines ord &&
                     (ref.argumentKinds.zip rw_.signature.params).toList.all fun pair =>
                       match pair.1 with | none => true | some act => act.refines pair.2)
        | .runtime _ => false) = true := by
    let chk : CallTarget × Signature × Option ResidentCallSite.ConditionalResultRefinement → Bool :=
      fun (tgt, sig, cref) =>
        match tgt with
        | .declaration nm =>
            rnumHelperNamesLit.contains nm &&
            (((numericFns.toList.map fun f => (f.name, f.signature)).find? (·.1 == nm)).map Prod.snd == some sig) &&
            (match cref with
             | none => true
             | some ref =>
                 ref.argumentKinds.size == sig.params.size &&
                 (ref.argumentFacts.isEmpty || ref.argumentFacts.size == sig.params.size) &&
                 match sig.results[0]? with
                 | none => false
                 | some ord =>
                     sig.results.size == 1 && ref.kind.refines ord &&
                     (ref.argumentKinds.zip sig.params).toList.all fun pair =>
                       match pair.1 with | none => true | some act => act.refines pair.2)
        | .runtime _ => false
    have hMapAll : (rbnIntRew.toList.all fun rw_ =>
        match rw_.target with
        | .declaration nm =>
            ResidentNumeric.helperNames.toList.contains nm &&
            ((numericFns.toList.find? (·.name == nm)).map Function.signature == some rw_.signature) &&
            (match rw_.conditionalResultRefinement? with
             | none => true
             | some ref =>
                 ref.argumentKinds.size == rw_.signature.params.size &&
                 (ref.argumentFacts.isEmpty || ref.argumentFacts.size == rw_.signature.params.size) &&
                 match rw_.signature.results[0]? with
                 | none => false
                 | some ord =>
                     rw_.signature.results.size == 1 && ref.kind.refines ord &&
                     (ref.argumentKinds.zip rw_.signature.params).toList.all fun pair =>
                       match pair.1 with | none => true | some act => act.refines pair.2)
        | .runtime _ => false) =
        (rbnIntRew.toList.map fun r => (r.target, r.signature, r.conditionalResultRefinement?)).all chk := by
      rw [List.all_map]
      simp only [chk, hNumSigFind, rnum_helperNames_eq_lit]
      rfl
    rw [hMapAll, hRbnMeta]
    simp only [chk, hNumSigList]
    decide +kernel
  have hTargetsEq : rbnIntRew.toList.map (·.target) =
      [.declaration `fir_ext_Nat_add, .declaration `fir_ext_Nat_sub,
       .declaration `fir_ext_Nat_decEq, .declaration `fir_ext_Nat_decLt,
       .declaration `fir_ext_Nat_decLe] := by
    have hRaw : rbnIntRew.toList.map (·.target) =
        [.declaration (ResidentNumeric.externalName `Nat.add),
         .declaration (ResidentNumeric.externalName `Nat.sub),
         .declaration (ResidentNumeric.externalName `Nat.decEq),
         .declaration (ResidentNumeric.externalName `Nat.decLt),
         .declaration (ResidentNumeric.externalName `Nat.decLe)] := rfl
    rw [hRaw, rn5, rn7, rn6, rn9, rn10]
  have hTargetsNd : (rbnIntRew.toList.map (·.target)).Nodup := by
    rw [hTargetsEq]
    simp [List.nodup_cons]
  unfold ResidentCallSite.validateRewrites
  dsimp only
  rw [← Array.forIn_toList]
  let xs0 := rbnIntRew.zipIdx.toList
  have hXs0Mem : ∀ p ∈ xs0, p.1 ∈ rbnIntRew.toList := by
    intro p hp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hp)
    have hLt : i < rbnIntRew.size := by simpa using hi
    have hP1 : p.1 = rbnIntRew[i]'hLt := by rw [← hAt]; simp
    rw [hP1]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hLt)
  have hXs0Nd : (xs0.map (·.1.target)).Nodup := by
    have hMapEq : xs0.map (·.1.target) = rbnIntRew.toList.map (·.target) := by
      apply List.ext_getElem
      · simp [xs0]
      · intro i h1 h2; simp [xs0]
    rw [hMapEq]; exact hTargetsNd
  let P : Std.HashMap CallTarget Nat → List (ResidentCallSite.Rewrite × Nat) → Prop :=
    fun seen xs =>
      (∀ p ∈ xs, p.1 ∈ rbnIntRew.toList) ∧
      (xs.map (·.1.target)).Nodup ∧
      (∀ p ∈ xs, seen.get? p.1.target = none)
  apply except_forIn_bind_pure_unit P _ xs0 (Std.HashMap.emptyWithCapacity rbnIntRew.size)
    ⟨hXs0Mem, hXs0Nd, fun _ _ => by simp⟩
  intro p rest seen ⟨hMem, hNd, hAbs⟩
  rcases p with ⟨rw_, idx⟩
  have hPIn := hMem (rw_, idx) List.mem_cons_self
  have hChk := List.all_eq_true.mp hSigsMatch rw_ hPIn
  have hAbsent := hAbs (rw_, idx) List.mem_cons_self
  have ⟨hNotInRest, hRestNd⟩ := List.nodup_cons.mp hNd
  simp only [hAbsent]
  cases hT : rw_.target with
  | runtime _ => rw [hT] at hChk; cases hChk
  | declaration nm =>
      rw [hT] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      have hInNum : nm ∈ ResidentNumeric.helperNames.toList :=
        List.contains_iff_mem.mp hChk.1.1
      have hSigEq : m.callSignature? (.declaration nm) = some rw_.signature := by
        rw [hSig nm hInNum]; exact hChk.1.2
      simp only [hSigEq, beq_self_eq_true, ↓reduceIte]
      have hNextP : P (seen.insert (.declaration nm) idx) rest := by
        refine ⟨fun q hq => hMem q (List.mem_cons_of_mem _ hq), hRestNd, fun q hq => ?_⟩
        have hNe : CallTarget.declaration nm ≠ q.1.target := fun hEq =>
          hNotInRest (List.mem_map.mpr ⟨q, hq, by rw [← hEq, ← hT]⟩)
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Std.HashMap.get?_eq_getElem?]
        exact hAbs q (List.mem_cons_of_mem _ hq)
      cases hRef : rw_.conditionalResultRefinement? with
      | none =>
          exact ⟨seen.insert (.declaration nm) idx, rfl, hNextP⟩
      | some ref =>
          rw [hRef] at hChk
          have hR := hChk.2
          simp only [Bool.and_eq_true] at hR
          dsimp only
          rw [hR.1.1, hR.1.2]
          simp only [↓reduceIte]
          cases hOrd : rw_.signature.results[0]? with
          | none => rw [hOrd] at hR; simp at hR
          | some ord =>
              rw [hOrd] at hR
              have hR2 := hR.2
              simp only [Bool.and_eq_true] at hR2
              dsimp only
              rw [hR2.1.1, hR2.1.2]
              simp only [Bool.and_self, ↓reduceIte]
              rw [forIn_array_except_ok (h := fun pair' hpair' => by
                have hPairOk := List.all_eq_true.mp hR2.2 pair' (Array.mem_toList_iff.mpr hpair')
                cases hAct : pair'.1 with
                | none => rfl
                | some act =>
                    rw [hAct] at hPairOk
                    simp only [hPairOk, ↓reduceIte]; rfl)]
              exact ⟨seen.insert (.declaration nm) idx, rfl, hNextP⟩

theorem collectRuntimeOps_nodup (fns : Array Function) :
    (collectRuntimeOps fns).toList.Nodup := by
  have hInv : ∀ (n : Nat) (instr : Instruction), sizeOf instr ≤ n →
      ∀ (acc : Array RuntimeOp) (s : Std.HashSet RuntimeOp),
        acc.toList.Nodup → (∀ op, s.contains op = true ↔ op ∈ acc.toList) →
        (collectRuntimeOpsFrom.collectInstruction (acc, s) instr).1.toList.Nodup ∧
        (∀ op, (collectRuntimeOpsFrom.collectInstruction (acc, s) instr).2.contains op = true ↔
          op ∈ (collectRuntimeOpsFrom.collectInstruction (acc, s) instr).1.toList) := by
    intro n
    induction n with
    | zero => intro instr hSz; cases instr <;> simp at hSz
    | succ k ih =>
        have goList : ∀ (xs : List Instruction), sizeOf xs ≤ k →
            ∀ (a : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
              a.toList.Nodup → (∀ op, st.contains op = true ↔ op ∈ a.toList) →
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList.Nodup ∧
              (∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).2.contains op = true ↔
                op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList) := by
          intro xs
          induction xs with
          | nil => intro _ a st h1 h2; exact ⟨h1, h2⟩
          | cons x rest ihL =>
              intro hSz a st h1 h2
              simp only [List.foldl_cons]
              have hStep := ih x (by simp at hSz; omega) a st h1 h2
              exact ihL (by simp at hSz; omega) _ _ hStep.1 hStep.2
        intro instr hSz acc s hN hS
        cases instr with
        | call t =>
            cases t with
            | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨hN, hS⟩
            | runtime ro =>
                unfold collectRuntimeOpsFrom.collectInstruction; dsimp only
                cases hC : s.contains ro with
                | true => exact ⟨hN, hS⟩
                | false =>
                    have hNotIn : ro ∉ acc.toList := fun hM => by rw [(hS ro).mpr hM] at hC; cases hC
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    refine ⟨by rw [Array.toList_push, List.nodup_append]; exact ⟨hN, by simp, fun x hx y hy hEq => by simp at hy; subst hy; subst hEq; exact hNotIn hx⟩, ?_⟩
                    intro op
                    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
                      Array.toList_push, List.mem_append, List.mem_singleton]
                    rw [hS op]
                    constructor
                    · intro h; rcases h with rfl | h2; exact Or.inr rfl; exact Or.inl h2
                    · intro h; rcases h with h1 | rfl; exact Or.inr h1; exact Or.inl rfl
        | block _ b =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact goList b (by simp at hSz; omega) acc s hN hS
        | loop _ b =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact goList b (by simp at hSz; omega) acc s hN hS
        | ifElse t e =>
            unfold collectRuntimeOpsFrom.collectInstruction
            have hT := goList t (by simp at hSz; omega) acc s hN hS
            exact goList e (by simp at hSz; omega) _ _ hT.1 hT.2
        | _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨hN, hS⟩
  have hGoList : ∀ (xs : List Instruction) (a : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      a.toList.Nodup → (∀ op, st.contains op = true ↔ op ∈ a.toList) →
      (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList.Nodup ∧
      (∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).2.contains op = true ↔
        op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList) := by
    intro xs
    induction xs with
    | nil => intro a st h1 h2; exact ⟨h1, h2⟩
    | cons x rest ih =>
        intro a st h1 h2
        simp only [List.foldl_cons]
        have hStep := hInv (sizeOf x) x (Nat.le_refl _) a st h1 h2
        exact ih _ _ hStep.1 hStep.2
  have hGoFns : ∀ (fs : List Function) (a : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      a.toList.Nodup → (∀ op, st.contains op = true ↔ op ∈ a.toList) →
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (a, st)).1.toList.Nodup := by
    intro fs
    induction fs with
    | nil => intro a _ h1 _; exact h1
    | cons f rest ih =>
        intro a st h1 h2
        simp only [List.foldl_cons]
        have hStep := hGoList f.body a st h1 h2
        exact ih _ _ hStep.1 hStep.2
  unfold collectRuntimeOps collectRuntimeOpsFrom
  simp only [Array.foldl_empty]
  rw [← Array.foldl_toList]
  exact hGoFns fns.toList #[] _ List.nodup_nil (fun op => by simp)

theorem collectRuntimeOps_probe_eq (skels : Array Function) (ops : Array RuntimeOp)
    (hSkelNo : ∀ f ∈ skels, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i)
    (hOpsNd : ops.toList.Nodup) :
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := (ops.map CallTarget.runtime).toList.zipIdx.map fun (t, i) =>
        .block (rlRewriteProbeLabel i) [.call t] }
    collectRuntimeOps (skels.push probe) = ops := by
  intro probe
  have hSkelFold : ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      skels.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro st
    rw [← Array.foldl_toList]
    have go : ∀ (xs : List Function), (∀ f ∈ xs, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) →
        xs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st = st := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons f rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          rw [collectRuntimeOpsFromInstrs_no_ops f.body _ (hxs f List.mem_cons_self)]
          exact ih (fun g hg => hxs g (List.mem_cons_of_mem _ hg))
    exact go skels.toList (fun f hf => hSkelNo f (Array.mem_toList_iff.mp hf))
  have hProbeFold : ∀ (xs : List RuntimeOp) (idx0 : Nat) (acc : Array RuntimeOp) (s : Std.HashSet RuntimeOp),
      xs.Nodup → (∀ op ∈ xs, s.contains op = false) →
      ((xs.map CallTarget.runtime |>.zipIdx idx0 |>.map fun (t, i) =>
          Instruction.block (rlRewriteProbeLabel i) [.call t]).foldl
        collectRuntimeOpsFrom.collectInstruction (acc, s)).1 = acc ++ xs.toArray := by
    intro xs
    induction xs with
    | nil => intro _ acc _ _ _; simp
    | cons op rest ih =>
        intro idx0 acc s hNd hAbs
        have ⟨hNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
        have hC : s.contains op = false := hAbs op List.mem_cons_self
        simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
        have hOne : collectRuntimeOpsFrom.collectInstruction (acc, s)
            (.block (rlRewriteProbeLabel idx0) [.call (.runtime op)]) =
            (acc.push op, s.insert op) := by
          simp [collectRuntimeOpsFrom.collectInstruction, hC]
        rw [hOne]
        rw [ih (idx0 + 1) (acc.push op) (s.insert op) hRestNd (fun x hx => by
          have hNe : op ≠ x := fun hEq => hNotIn (hEq ▸ hx)
          simp [Std.HashSet.contains_insert, hNe, hAbs x (List.mem_cons_of_mem _ hx)])]
        apply Array.ext'; simp
  unfold collectRuntimeOps collectRuntimeOpsFrom
  simp only [Array.foldl_empty]
  rw [Array.foldl_push, hSkelFold]
  simp only [probe, Array.toList_map]
  rw [hProbeFold ops.toList 0 #[] _ hOpsNd (fun _ _ => by simp)]
  simp

private theorem list_toArray_nil {α : Type} : ([] : List α).toArray = #[] := rfl

theorem array_mapIdxM_empty {α β : Type} {m : Type → Type} [Monad m]
    (f : Nat → α → m β) : (#[] : Array α).mapIdxM f = pure #[] := by
  simp [Array.mapIdxM, Array.mapFinIdxM, Array.mapFinIdxM.map]

theorem array_foldl_empty_0 {α β : Type} (f : β → α → β) (init : β) :
    (#[] : Array α).foldl f init 0 0 = init := rfl

theorem array_filter_const_false {α : Type} (xs : Array α) :
    xs.filter (fun _ => false) = #[] := by
  rw [Array.filter_eq_empty_iff]; intro _ _; simp

private theorem array_filter_const_true {α : Type} (xs : Array α) :
    xs.filter (fun _ => true) = xs := by
  apply Array.ext'; rw [Array.toList_filter]
  exact List.filter_eq_self.mpr (fun _ _ => rfl)

theorem array_filter_eq_empty_of_false {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = #[] := by
  rw [Array.filter_eq_empty_iff]; intro x hx; rw [h x hx]; decide

theorem array_filter_eq_self_of_true {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  apply Array.ext'; rw [Array.toList_filter]
  exact List.filter_eq_self.mpr (fun x hx => h x (Array.mem_toList_iff.mp hx))

theorem array_extract_append_right {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_extract, Array.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega

theorem forIn_range_except_ok {ε : Type} (n : Nat)
    (step : Nat → PUnit → Except ε (ForInStep PUnit))
    (h : ∀ i, i < n → step i PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn [:n] PUnit.unit step = .ok PUnit.unit := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have go : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) →
      forIn xs PUnit.unit step = .ok PUnit.unit := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro hxs
        simp only [List.forIn_cons, h a (hxs a List.mem_cons_self), Bind.bind, Except.bind]
        exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  apply go
  intro i hi
  simp [List.mem_range'] at hi
  omega

theorem forIn_array_except_const {α β ε : Type}
    (step : α → β → Except ε (ForInStep β)) (xs : Array α) (init : β)
    (h : ∀ a ∈ xs, step a init = .ok (.yield init)) :
    forIn xs init step = .ok init := by
  rw [← Array.forIn_toList]
  exact forIn_list_except_const step xs.toList init (fun a ha => h a (Array.mem_toList_iff.mp ha))

end Fir.Compiler.LinkCoverage
