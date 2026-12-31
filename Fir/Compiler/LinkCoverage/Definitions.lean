import Fir.Compiler.LinkCoverage.Names

/-! Shared definitions and helpers. -/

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

/-! ## Shared definitions and helpers -/

/-- The exact panic-report descriptor placed by `compileBinaryArtifact` on any
lowered module (whose `dataSegments` is empty). -/
def floorReportDescriptor : ResidentPanicReport.Descriptor :=
  { start := 1024, byteLength := 65544 }

/-- `ResidentPanicReport.place` on empty `dataSegments` with `floorReportBytes`
always produces `floorReportDescriptor`. -/
theorem place_floorReportBytes_empty :
    ResidentPanicReport.place { capacity := floorReportBytes } #[] =
      .ok floorReportDescriptor := rfl

/-- The exact policy constructed by `ResidentPanicReport.link` from
`ResidentLinker.closedApplicationAvailablePolicy`. -/
def closedReportPolicy (m : Fir.Wasm.Module) (entries : Array Name) : ResidentLinker.Policy :=
  let base := ResidentLinker.closedApplicationAvailablePolicy m (entries.map binaryName)
  { base with publicExports := base.publicExports.map (·.push ResidentPanicReport.resetName) }

theorem bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

theorem bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

private theorem array_contains_iff_mem [BEq α] [LawfulBEq α] {xs : Array α} {x : α} :
    xs.contains x = true ↔ x ∈ xs := by
  rw [← Array.mem_toList_iff, ← Array.contains_toList, List.contains_iff_mem]

private theorem rlFoldl_addUnique_eq_size_of_nodup [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (acc : Array α),
      xs.Nodup → (∀ x ∈ xs, ¬ (x ∈ acc)) →
      (xs.foldl rlAddUnique acc).size = acc.size + xs.length
  | [], acc, _, _ => by simp
  | x :: rest, acc, hNd, hDisj => by
      simp only [List.nodup_cons] at hNd
      have hNotIn : acc.contains x = false := by
        cases hC : acc.contains x with
        | false => rfl
        | true => exact absurd (array_contains_iff_mem.mp hC) (hDisj x List.mem_cons_self)
      simp only [List.foldl_cons, rlAddUnique, hNotIn, Bool.false_eq_true, ↓reduceIte]
      rw [rlFoldl_addUnique_eq_size_of_nodup rest (acc.push x) hNd.2]
      · simp; omega
      · intro y hy hyAcc
        simp only [Array.mem_push] at hyAcc
        rcases hyAcc with hyA | rfl
        · exact hDisj y (List.mem_cons_of_mem _ hy) hyA
        · exact hNd.1 hy

theorem rlHasDuplicates_false_of_nodup [BEq α] [LawfulBEq α] {xs : Array α}
    (hNd : xs.toList.Nodup) :
    rlHasDuplicates xs = false := by
  unfold rlHasDuplicates
  have hSz := rlFoldl_addUnique_eq_size_of_nodup xs.toList #[] hNd (by intro _ _ h; simp at h)
  simp only [← Array.foldl_toList, hSz, Array.size_empty, Nat.zero_add, Array.length_toList,
    beq_self_eq_true, Bool.not_true]

private theorem binaryName_ne_of_startsWith_fir (n m : Name)
    (hFir : m.toString.startsWith "fir_" = true) :
    binaryName n ≠ m := by
  intro hEq
  have hSep := (Fir.Wasm.Symbol.binaryName_separate n).2
  rw [hEq, hFir] at hSep
  cases hSep

private theorem splitOnAux_length_ge (s sep : String) (b i j : String.Pos.Raw) (r : List String) :
    r.length + 1 ≤ (String.splitOnAux s sep b i j r).length := by
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i j r hEnd r' => simp [r']
  | case2 b i j r _ _ i' j' _ ih =>
      have := ih
      simp only [List.length_cons] at this
      omega
  | case3 _ _ _ _ _ _ _ _ _ ih => exact ih
  | case4 _ _ _ _ _ _ ih => exact ih

private theorem splitOnAux_singleton_first_char {s sep t : String} {c : Char} {cs : List Char}
    (hs : s.toList = c :: cs) :
    ∀ (i j : String.Pos.Raw),
      String.splitOnAux s sep 0 i j [] = [t] →
      ∃ rest, t.toList = c :: rest := by
  intro i j h
  have go : ∀ (b i j : String.Pos.Raw) (r : List String),
      b = 0 → r = [] → String.splitOnAux s sep b i j r = [t] →
      ∃ rest, t.toList = c :: rest := by
    intro b i j r hb hr hEq
    fun_induction String.splitOnAux s sep b i j r with
    | case1 b i j r hEnd r' =>
        subst hb; subst hr
        simp only [r', List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq,
          and_true] at hEq
        subst hEq
        have hPos : 0 < s.utf8ByteSize := by
          have hNe0 : s ≠ "" := by intro h0; subst h0; simp at hs
          cases hZ : s.utf8ByteSize with
          | zero => exact absurd (String.utf8ByteSize_eq_zero_iff.mp hZ) hNe0
          | succ _ => omega
        have hI : 0 < i.byteIdx := by
          simp only [String.Pos.Raw.atEnd, ge_iff_le, decide_eq_true_eq] at hEnd
          omega
        have hNe : (0 : String.Pos.Raw) ≠ i := by
          intro h0; subst h0; simp at hI
        refine ⟨String.Pos.Raw.extract.go₂ cs ((0 : String.Pos.Raw) + c) i, ?_⟩
        unfold String.Pos.Raw.extract
        dsimp only
        rw [ite_eq_right (by simpa using Nat.pos_iff_ne_zero.mp hI), String.toList_ofList, hs]
        simp only [String.Pos.Raw.extract.go₁, ite_true, String.Pos.Raw.extract.go₂,
          ite_eq_right hNe]
    | case2 b i j r _ _ i' j' _ _ =>
        subst hr
        have hLen := splitOnAux_length_ge s sep i' i' 0 [String.Pos.Raw.extract s b (i'.unoffsetBy j')]
        rw [hEq] at hLen
        simp at hLen
    | case3 _ _ _ _ _ _ _ _ _ ih => exact ih hb hr hEq
    | case4 _ _ _ _ _ _ ih => exact ih hb hr hEq
  exact go 0 i j [] rfl rfl h

theorem simple_fir_name_ne_binaryName (e : Name) (suffix : String) :
    binaryName e ≠ Name.mkSimple ("fir_" ++ suffix) := by
  intro hEq
  unfold binaryName at hEq
  split at hEq
  · rename_i hPlain
    subst hEq
    simp only [Fir.Wasm.Symbol.binaryPlain, Fir.Wasm.Symbol.ordinary, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true'] at hPlain
    let s : String := "fir_" ++ suffix
    have hPrints : (Name.mkSimple s).toString = s ∨ (Name.mkSimple s).toString = nameEscape s := by
      unfold Name.toString Name.toStringWithToken Name.mkSimple
      simp only [Name.toStringWithSep, nameMaybeEscape]
      split
      · unfold Name.escapePart
        split
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · exact Or.inr rfl
        · exact Or.inr rfl
      · exact Or.inl rfl
    have hToStr : (Name.mkSimple s).toString = s := by
      refine hPrints.resolve_right fun hEsc => ?_
      have hReads := hPlain.1.1.1.1
      rw [hEsc] at hReads
      unfold symReadOrdinary String.splitOn at hReads
      rw [ite_eq_right (by decide)] at hReads
      generalize hParts : String.splitOnAux (nameEscape s) "." 0 0 0 [] = ps at hReads
      have hSingle : ps = [s] := by
        rcases List.eq_nil_or_concat ps with rfl | ⟨before, last, rfl⟩
        · cases hReads
        · rw [List.concat_eq_append, List.foldl_append] at hReads
          simp only [List.foldl_cons, List.foldl_nil] at hReads
          split at hReads
          · cases hReads
          · injection hReads with hParent hLast
            subst hLast
            rcases List.eq_nil_or_concat before with rfl | ⟨b, l, rfl⟩
            · rfl
            · rw [List.concat_eq_append, List.foldl_append] at hParent
              simp only [List.foldl_cons, List.foldl_nil] at hParent
              split at hParent <;> cases hParent
      subst hSingle
      have hEscList : (nameEscape s).toList = '«' :: (s.toList ++ ['»']) := by
        simp [nameEscape, Lean.idBeginEscape, Lean.idEndEscape, String.toList_append]
      obtain ⟨_, hFirst⟩ := splitOnAux_singleton_first_char hEscList 0 0 hParts
      have hSList : s.toList = 'f' :: ('i' :: 'r' :: '_' :: suffix.toList) := by
        simp [s, String.toList_append]
      rw [hSList] at hFirst
      injection hFirst with hChar
      exact absurd hChar (by decide)
    have hBad := hPlain.1.2
    rw [hToStr] at hBad
    have hStarts : s.startsWith "fir_" = true := by simp [s]
    rw [hStarts] at hBad
    cases hBad
  · unfold symEscapedName at hEq
    cases hEq

theorem publicExports_nodup {entries : Array Name} (hNd : entries.toList.Nodup) :
    ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName).toList.Nodup := by
  have hMap : (entries.map binaryName).toList.Nodup := by
    rw [Array.toList_map, List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp
      (fun ne h => ne (Fir.Wasm.Symbol.binaryName_inj (congrArg Name.toString h))) hNd
  have hSuffix : (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList.Nodup := by
    decide
  have hList :
      ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName).toList =
      (entries.map binaryName).toList ++
        (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList := by
    simp [Array.toList_push, Array.toList_append]
  rw [hList, List.nodup_append]
  refine ⟨hMap, hSuffix, ?_⟩
  intro a ha b hb hEq
  subst hEq
  rw [Array.toList_map] at ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  simp only [ResidentLinker.allocatorExports, Array.toList_push, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (h | h | h | h) | h
  · exact simple_fir_name_ne_binaryName e "heap_frontier" h
  · exact simple_fir_name_ne_binaryName e "heap_set_frontier" h
  · exact simple_fir_name_ne_binaryName e "heap_rewind" h
  · exact simple_fir_name_ne_binaryName e "heap_alloc" h
  · exact simple_fir_name_ne_binaryName e "panic_report_reset" h

end Fir.Compiler.LinkCoverage
