import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentNumeric
import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentNatArithmetic
import Fir.Wasm.Emit.ResidentNatShift
import FirTalos.ConcreteResidentNatSub
import FirTalos.Binary.LinkerStringRead
import FirTalos.Binary.LinkerAllocBlock

/-!
# Resident Binary Linker & `HostedStoreRel` Refinement for `Nat` Arithmetic, Bitwise, Shift, and `log2`

Covers the 7 core `Nat` arithmetic/bitwise/shift/log2 operations in
`Fir.Compiler.Primitives.natTable`:

1. `Nat.log2` (`ResidentNatShift.log2Function`, `.natShiftAvailable`, out-of-line)
2. `Nat.add` (`ResidentBigNumeric.natAddFunction`, `.numericAvailable`/`.bigNumeric`, inline-cold)
3. `Nat.sub` (`ResidentBigNumeric.natSubFunction`, `.numericAvailable`/`.bigNumeric`, inline-cold)
4. `Nat.land` (`ResidentNatArithmetic.landFunction`, `.natArithmeticAvailable`, inline-cold)
5. `Nat.lor` (`ResidentNatArithmetic.lorFunction`, `.natArithmeticAvailable`, out-of-line)
6. `Nat.shiftRight` (`ResidentNatShift.function`, `.natShiftAvailable`, inline-cold)
7. `Nat.shiftLeft` (`ResidentNatArithmetic.shiftLeftFunction`, `.natArithmeticAvailable`, out-of-line;
   zero-left short-circuit proved in `terminatesWith_shiftLeft_zeroLeft` closing
   `FIR-BUG-wasm-none-nat-shiftleft-zero-oom`, plus zero-shift refinement)

## Summary of semantic audit
- `Nat.log2`, `Nat.add`, `Nat.sub`, `Nat.land`, `Nat.lor`, and `Nat.shiftRight` are
  100% semantically sound against `Fir.Compiler.Primitives.natTable` across both
  immediate (`< 2^31`) and arbitrary-limb resident `Natural`s:
  - `Nat.log2` is non-allocating for every resident `Nat` with `n.log2 < 2^31`
    (all `Natural`s up to `2^25` limbs = 256 MiB!) and allocates a canonical 40-byte
    one-limb `Natural` via `ResidentNumeric.makeNaturalName` for 256 MiB..4 GiB inputs.
  - `Nat.add`, `Nat.sub`, `Nat.land`, `Nat.lor`, and `Nat.shiftRight` are non-allocating
    whenever the mathematical result fits `< 2^31`, allocate a 1-limb `Natural` via
    `ResidentNumeric.makeNaturalName` when `2^31 ≤ res < 2^64`, and allocate an exact
    `k`-limb `Natural` via `ResidentBigNumeric.allocateName` when `res ≥ 2^64` (with
    marked OOM via `ResidentAllocator.oomTrapName` on address-space overflow).
- `Nat.shiftLeft` validates both inputs via `ResidentBigNumeric.validateNaturalName` and
  short-circuits `leftParam == 0` (tagged word `1`) to return immediate `0` with zero heap
  growth for every canonical arbitrary-precision shift count `y` (proved in
  `terminatesWith_shiftLeft_zeroLeft`, resolving `bugs/FIR-BUG-wasm-none-nat-shiftleft-zero-oom.md`).
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerNatArith

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.HelperStays
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linker (Code Free Falls flows flowsOne bind_ok regl reglOne)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private adapted_import_results_length decodePhysicalLanes_singleton
  decodePhysicalLanes_pair decodePhysicalLane_word32 scalarTable_tagged_nonLeaf
  from FirTalos.Binary.LinkerStringRead

/-! ## Section 1: Decidable structural invariants (`Free`, `Still`, `Settled`, `Calls`) -/

section StructuralInvariants

mutual
private def isStillInst : Fir.Wasm.Instruction → Bool
  | .globalGet _ _ => false
  | .globalSet _ _ => false
  | .block _ body => isStillList body
  | .loop _ body => isStillList body
  | .ifElse a b => isStillList a && isStillList b
  | _ => true

private def isStillList : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => isStillInst i && isStillList is
end

mutual
private theorem still_of_isStillInst (i : Fir.Wasm.Instruction) (h : isStillInst i = true) :
    ∀ ρ, reglOne ρ i = i := by
  cases i with
  | globalGet _ _ => simp [isStillInst] at h
  | globalSet _ _ => simp [isStillInst] at h
  | block l b =>
      simp only [isStillInst] at h
      intro ρ; rw [reglOne, still_of_isStillList b h ρ]
  | loop l b =>
      simp only [isStillInst] at h
      intro ρ; rw [reglOne, still_of_isStillList b h ρ]
  | ifElse a b =>
      simp only [isStillInst, Bool.and_eq_true] at h
      intro ρ; rw [reglOne, still_of_isStillList a h.1 ρ, still_of_isStillList b h.2 ρ]
  | _ => intro ρ; rw [reglOne] <;> simp

private theorem still_of_isStillList (p : List Fir.Wasm.Instruction) (h : isStillList p = true) :
    Still p := by
  cases p with
  | nil => exact Still.nil
  | cons i is =>
      simp only [isStillList, Bool.and_eq_true] at h
      exact Still.cons (still_of_isStillInst i h.1) (still_of_isStillList is h.2)
end

mutual
private def hasRuntimeCallOne : Fir.Wasm.Instruction → Bool
  | .call (.runtime _) => true
  | .block _ b => hasRuntimeCall b
  | .loop _ b => hasRuntimeCall b
  | .ifElse a b => hasRuntimeCall a || hasRuntimeCall b
  | _ => false

private def hasRuntimeCall : List Fir.Wasm.Instruction → Bool
  | [] => false
  | i :: is => hasRuntimeCallOne i || hasRuntimeCall is
end

mutual
private def declCallsOne : Fir.Wasm.Instruction → List Name
  | .call (.declaration n) => [n]
  | .block _ b => declCalls b
  | .loop _ b => declCalls b
  | .ifElse a b => declCalls a ++ declCalls b
  | _ => []

private def declCalls : List Fir.Wasm.Instruction → List Name
  | [] => []
  | i :: is => declCallsOne i ++ declCalls is
end

mutual
private theorem callsOne_of_declCalls {P : Name → Prop} (i : Fir.Wasm.Instruction)
    (hNoRt : hasRuntimeCallOne i = false) (hAll : ∀ n ∈ declCallsOne i, P n) :
    CallsOne P i := by
  cases i with
  | call t =>
      cases t with
      | declaration n =>
          rw [CallsOne]
          exact hAll n (by simp [declCallsOne])
      | runtime op =>
          simp [hasRuntimeCallOne] at hNoRt
  | block l b =>
      rw [CallsOne]
      exact calls_of_declCalls b (by simpa [hasRuntimeCallOne] using hNoRt)
        (fun n hn => hAll n (by simpa [declCallsOne] using hn))
  | loop l b =>
      rw [CallsOne]
      exact calls_of_declCalls b (by simpa [hasRuntimeCallOne] using hNoRt)
        (fun n hn => hAll n (by simpa [declCallsOne] using hn))
  | ifElse a b =>
      rw [CallsOne]
      simp only [hasRuntimeCallOne, Bool.or_eq_false_iff] at hNoRt
      exact ⟨calls_of_declCalls a hNoRt.1 (fun n hn => hAll n (by simp [declCallsOne, hn])),
             calls_of_declCalls b hNoRt.2 (fun n hn => hAll n (by simp [declCallsOne, hn]))⟩
  | _ => rw [CallsOne] <;> simp

private theorem calls_of_declCalls {P : Name → Prop} (p : List Fir.Wasm.Instruction)
    (hNoRt : hasRuntimeCall p = false) (hAll : ∀ n ∈ declCalls p, P n) :
    Calls P p := by
  cases p with
  | nil => rw [Calls]; trivial
  | cons i is =>
      rw [Calls]
      simp only [hasRuntimeCall, Bool.or_eq_false_iff] at hNoRt
      exact ⟨callsOne_of_declCalls i hNoRt.1 (fun n hn => hAll n (by simp [declCalls, hn])),
             calls_of_declCalls is hNoRt.2 (fun n hn => hAll n (by simp [declCalls, hn]))⟩
end

open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
open private extName_char8 boundsFunctions_names_list name_head_Array name_head_Nat name_head_Int
  maybeEscape_id_eq from FirTalos.Binary.LinkerStringRead

/-- Helper: for any `p ≤ q` in `s.toSlice`, `(s.toSlice.sliceFrom p).copy` splits as
`(s.toSlice.slice p q hLe).copy ++ (s.toSlice.sliceFrom q).copy`. -/
private theorem sliceFrom_copy_append {s : String} {p q : s.toSlice.Pos} (hLe : p ≤ q) :
    (s.toSlice.sliceFrom p).copy =
      (s.toSlice.slice p q hLe).copy ++ (s.toSlice.sliceFrom q).copy := by
  have hStr : ∀ (r : s.toSlice.Pos), r.str.offset.byteIdx = r.offset.byteIdx := fun r => by
    simp [String.Slice.Pos.str, String.Pos.Raw.offsetBy, String.toSlice]
  have hP : p.str.offset.byteIdx ≤ q.str.offset.byteIdx := by
    rw [hStr, hStr]; exact hLe
  have hQ : q.str.offset.byteIdx ≤ s.toSlice.endExclusive.offset.byteIdx := by
    rw [hStr]
    have h1 := q.isValidForSlice.le_utf8ByteSize
    simpa [String.toSlice, String.Slice.utf8ByteSize, String.Pos.Raw.byteDistance] using h1
  have hEnd : s.toSlice.endExclusive.offset.byteIdx = s.toByteArray.size := rfl
  have hEnd2 : s.endPos.offset.byteIdx = s.toByteArray.size := rfl
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.ext
  · simp only [String.toByteArray_append, String.Slice.copy,
      String.toByteArray_extract, String.Slice.slice,
      String.Slice.sliceFrom, String.toSlice]
    change (s.toByteArray.extract p.str.offset.byteIdx s.endPos.offset.byteIdx).size =
      (s.toByteArray.extract p.str.offset.byteIdx q.str.offset.byteIdx ++
        s.toByteArray.extract q.str.offset.byteIdx s.endPos.offset.byteIdx).size
    rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
      ByteArray.size_extract, hEnd2]
    omega
  have hExtractGet : ∀ (ba : ByteArray) (a b i : Nat) (h1 : i < (ba.extract a b).data.size)
      (h2 : a + i < ba.data.size),
      (ba.extract a b).data[i]'h1 = ba.data[a + i]'h2 := fun ba a b i h1 _ =>
    ByteArray.getElem_extract (by change i < (ba.extract a b).data.size; exact h1)
  · intro i h1 h2
    simp only [String.toByteArray_append, ByteArray.data_append, String.Slice.copy,
      String.toByteArray_extract, String.Slice.slice, String.Slice.sliceFrom,
      String.toSlice] at h1 h2 ⊢
    have hSz1 : (s.toByteArray.extract p.str.offset.byteIdx q.str.offset.byteIdx).data.size =
        q.str.offset.byteIdx - p.str.offset.byteIdx := by
      change (s.toByteArray.extract p.str.offset.byteIdx q.str.offset.byteIdx).size = _
      rw [ByteArray.size_extract]; omega
    have hSzEnd : (s.toByteArray.extract p.str.offset.byteIdx s.endPos.offset.byteIdx).data.size =
        s.toByteArray.size - p.str.offset.byteIdx := by
      change (s.toByteArray.extract p.str.offset.byteIdx s.endPos.offset.byteIdx).size = _
      rw [ByteArray.size_extract, hEnd2]; omega
    have hDataSz : s.toByteArray.data.size = s.toByteArray.size := rfl
    by_cases hLt : i < (s.toByteArray.extract p.str.offset.byteIdx q.str.offset.byteIdx).data.size
    · rw [Array.getElem_append_left hLt]
      rw [hExtractGet s.toByteArray p.str.offset.byteIdx s.endPos.offset.byteIdx i h1 (by omega),
        hExtractGet s.toByteArray p.str.offset.byteIdx q.str.offset.byteIdx i hLt (by omega)]
    · rw [Array.getElem_append_right (Nat.le_of_not_lt hLt)]
      have hGe : q.str.offset.byteIdx - p.str.offset.byteIdx ≤ i := by
        rw [← hSz1]; exact Nat.le_of_not_lt hLt
      rw [hExtractGet s.toByteArray p.str.offset.byteIdx s.endPos.offset.byteIdx i h1 (by omega),
        hExtractGet s.toByteArray q.str.offset.byteIdx s.endPos.offset.byteIdx _ _ (by omega)]
      congr 1; simp only [hSz1]; omega

private theorem string_append_right_cancel {a b c : String} (h : a ++ c = b ++ c) : a = b := by
  apply String.toList_inj.mp
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  exact List.append_cancel_right this

private theorem string_append_left_cancel {a b c : String} (h : c ++ a = c ++ b) : a = b := by
  apply String.toList_inj.mp
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  exact List.append_cancel_left this

private theorem splits_copy_eq {s : String} {p : s.toSlice.Pos} {t1 t2 : String}
    (h : p.Splits t1 t2) :
    (s.toSlice.sliceTo p).copy = t1 ∧ (s.toSlice.sliceFrom p).copy = t2 := by
  have h1 := p.splits
  have hLen : (s.toSlice.sliceTo p).copy.utf8ByteSize = t1.utf8ByteSize := by
    have hO1 := congrArg String.Pos.Raw.byteIdx h1.offset_eq_rawEndPos
    have hO2 := congrArg String.Pos.Raw.byteIdx h.offset_eq_rawEndPos
    exact hO1.symm.trans hO2
  have hApp := h1.eq_append.symm.trans h.eq_append
  have hBA := congrArg (fun x => x.toByteArray.data) hApp
  simp only [String.toByteArray_append, ByteArray.data_append] at hBA
  have hSz : (s.toSlice.sliceTo p).copy.toByteArray.data.size = t1.toByteArray.data.size := by
    simpa [String.size_toByteArray] using hLen
  have hPair := (Array.append_eq_append_iff.mp hBA).elim
    (fun ⟨_, _⟩ => by
      have := Array.append_inj hBA hSz
      exact this)
    (fun ⟨_, _⟩ => by
      have := Array.append_inj hBA hSz
      exact this)
  exact ⟨String.toByteArray_inj.mp (ByteArray.ext hPair.1),
         String.toByteArray_inj.mp (ByteArray.ext hPair.2)⟩

/-- If no position in `[p, q)` matches `"."`, then `'.'` does not appear in
`(s.toSlice.slice p q hLe).copy.toList`. -/
private theorem slice_no_dot_of_no_match {s : String} (p q : s.toSlice.Pos) (hLe : p ≤ q)
    (hNoMatch : ∀ (r : s.toSlice.Pos), p ≤ r → r < q →
      ¬String.Slice.Pattern.Model.MatchesAt ".".toSlice r) :
    ∀ c ∈ (s.toSlice.slice p q hLe).copy.toList, c ≠ '.' := by
  suffices ∀ (k : Nat) (p : s.toSlice.Pos) (hLe : p ≤ q),
      q.offset.byteIdx - p.offset.byteIdx ≤ k →
      (∀ (r : s.toSlice.Pos), p ≤ r → r < q →
        ¬String.Slice.Pattern.Model.MatchesAt ".".toSlice r) →
      ∀ c ∈ (s.toSlice.slice p q hLe).copy.toList, c ≠ '.' by
    exact this (q.offset.byteIdx - p.offset.byteIdx) p hLe (Nat.le_refl _) hNoMatch
  intro k
  induction k with
  | zero =>
    intro p hLe hDist _ c hc
    have hEq : p.offset.byteIdx = q.offset.byteIdx := by
      have : p.offset.byteIdx ≤ q.offset.byteIdx := hLe; omega
    have hEmp : (s.toSlice.slice p q hLe).copy = "" := by
      apply String.utf8ByteSize_eq_zero_iff.mp
      simp [String.Slice.utf8ByteSize_copy, String.Slice.utf8ByteSize_slice,
        String.Pos.Raw.byteDistance, hEq]
    simp [hEmp] at hc
  | succ k ih =>
    intro p hLe hDist hNo
    by_cases hEq : p = q
    · subst hEq
      have hEmp : (s.toSlice.slice p p hLe).copy = "" := by
        apply String.utf8ByteSize_eq_zero_iff.mp
        simp
      intro c hc; simp [hEmp] at hc
    · have hLt : p < q := Std.lt_of_le_of_ne hLe hEq
      have hNeEnd : p ≠ s.toSlice.endPos := by
        intro hEnd; subst hEnd
        have h1 : q.offset.byteIdx ≤ s.toSlice.endPos.offset.byteIdx :=
          q.isValidForSlice.le_utf8ByteSize
        have h2 : s.toSlice.endPos.offset.byteIdx < q.offset.byteIdx := hLt
        omega
      have hSp := p.splits
      obtain ⟨t2', hT2'⟩ := hSp.exists_eq_singleton_append hNeEnd
      have hSp' : p.Splits (s.toSlice.sliceTo p).copy (String.singleton (p.get hNeEnd) ++ t2') :=
        hT2' ▸ hSp
      have hNextSp := hSp'.next
      have hNextLt : p < p.next hNeEnd := String.Slice.Pos.lt_next
      have hNextPos : p.offset.byteIdx < (p.next hNeEnd).offset.byteIdx := hNextLt
      have hNextLe : p.next hNeEnd ≤ q := String.Slice.Pos.next_le_of_lt hLt
      have hHeadNe : p.get hNeEnd ≠ '.' := by
        intro hDot
        have hLM : String.Slice.Pattern.Model.IsLongestMatchAt ".".toSlice p (p.next hNeEnd) := by
          rw [String.Slice.Pattern.Model.ForwardSliceSearcher.isLongestMatchAt_iff_splits]
          exact ⟨(s.toSlice.sliceTo p).copy, t2',
            by simpa [hDot] using hSp', by simpa [hDot] using hNextSp⟩
        exact hNo p (Std.le_refl _) hLt ⟨p.next hNeEnd, hLM⟩
      have hStepCopy : (s.toSlice.slice p q hLe).copy =
          String.singleton (p.get hNeEnd) ++ (s.toSlice.slice (p.next hNeEnd) q hNextLe).copy := by
        have h1 := sliceFrom_copy_append hLe
        have h2 := sliceFrom_copy_append hNextLe
        have hT2Eq : (s.toSlice.sliceFrom (p.next hNeEnd)).copy = t2' :=
          (splits_copy_eq hNextSp).2
        have h3 : (s.toSlice.sliceFrom p).copy =
            String.singleton (p.get hNeEnd) ++ (s.toSlice.sliceFrom (p.next hNeEnd)).copy := by
          rw [hT2', hT2Eq]
        rw [h2, ← String.append_assoc] at h3
        exact string_append_right_cancel (h1.symm.trans h3)
      intro c hc
      rw [hStepCopy, String.toList_append, String.toList_singleton, List.singleton_append,
        List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hHeadNe
      · exact ih (p.next hNeEnd) hNextLe (by omega)
          (fun r hr1 hr2 => hNo r (Std.le_trans (Std.le_of_lt hNextLt) hr1) hr2) c hc

private theorem list_map_dot_id {l : List Char} (h : ∀ c ∈ l, c ≠ '.') :
    l.map (fun c => if c == '.' then '_' else c) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : (x == '.') = false := beq_false_of_ne (h x (by simp))
    have hxs := ih (fun c hc => h c (by simp [hc]))
    simp only [List.map_cons, hx, Bool.false_eq_true, ↓reduceIte, hxs]

/-- Exact `toList` characterization of `s.replace "." "_"`: every `'.'` becomes `'_'`
and every other character is preserved. -/
private theorem list_foldl_ext {α β : Type} {f g : β → α → β}
    (h : ∀ b a, f b a = g b a) : ∀ (xs : List α) (init : β),
    xs.foldl f init = xs.foldl g init
  | [], _ => rfl
  | x :: xs, init => by simp only [List.foldl_cons, h]; exact list_foldl_ext h xs _

private theorem replace_dot_toList (s : String) :
    (s.replace "." "_").toList = s.toList.map (fun c => if c == '.' then '_' else c) := by
  have hFold : ∀ (pos : s.toSlice.Pos) (steps : List (String.Slice.Pattern.SearchStep s.toSlice))
      (acc : String),
      String.Slice.Pattern.Model.IsValidSearchFrom ".".toSlice pos steps →
      (steps.foldl (fun x x_1 => match x, x_1 with
        | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
        | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop) acc).toList =
      acc.toList ++ (s.toSlice.sliceFrom pos).copy.toList.map (fun c => if c == '.' then '_' else c) := by
    intro pos steps
    induction steps generalizing pos with
    | nil =>
      intro acc hV
      cases hV with
      | endPos =>
        have hEmp : (s.toSlice.sliceFrom s.toSlice.endPos).copy = "" := by
          apply String.utf8ByteSize_eq_zero_iff.mp
          simp
        rw [hEmp]; simp
    | cons st rest ih =>
      intro acc hV
      have hAppSlice : ∀ (a : String) (sl : String.Slice),
          (a ++ sl : String) = a ++ sl.copy := fun a sl => rfl
      cases hV with
      | @matched _ _ nextPos hMatch hRest =>
        rw [List.foldl_cons, ih nextPos (acc ++ String.ToSlice.toSlice "_") hRest,
          hAppSlice, String.toList_append]
        obtain ⟨t1, t2, hSp1, hSp2⟩ :=
          (String.Slice.Pattern.Model.ForwardSliceSearcher.isLongestMatchAt_iff_splits).mp hMatch
        have hSliceFrom1 : (s.toSlice.sliceFrom pos).copy = "." ++ t2 := (splits_copy_eq hSp1).2
        have hSliceFrom2 : (s.toSlice.sliceFrom nextPos).copy = t2 := (splits_copy_eq hSp2).2
        have hUnder : (String.ToSlice.toSlice "_").copy = "_" := by decide
        rw [hUnder, hSliceFrom1, hSliceFrom2, String.toList_append, List.map_append, List.append_assoc]
        rfl
      | @mismatched _ _ nextPos hLt hNoMatch hRest =>
        have hPosLe : pos ≤ nextPos := Std.le_of_lt hLt
        have hSubEq : (s.toSlice.slice! pos nextPos).copy =
            (s.toSlice.slice pos nextPos hPosLe).copy := by
          simp [String.Slice.slice!, hPosLe]
        rw [List.foldl_cons, ih nextPos (acc ++ s.toSlice.slice! pos nextPos) hRest,
          hAppSlice, String.toList_append, List.append_assoc, hSubEq, sliceFrom_copy_append hPosLe,
          String.toList_append, List.map_append]
        congr 1; congr 1
        exact (list_map_dot_id (slice_no_dot_of_no_match pos nextPos hPosLe hNoMatch)).symm
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  have hLaw := String.Slice.Pattern.Model.ForwardSliceSearcher.lawfulToForwardSearcherModel
    (pat := ".".toSlice) (by decide)
  have hV := hLaw.isValidSearchFrom_toList s.toSlice
  have hSearcher : (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList =
      (String.Slice.Pattern.ToForwardSearcher.toSearcher ".".toSlice s.toSlice).toList := rfl
  have hStart : (s.toSlice.sliceFrom s.toSlice.startPos).copy = s := by
    apply String.toByteArray_inj.mp
    simp only [String.Slice.copy, String.toByteArray_extract, String.Slice.sliceFrom,
      String.toSlice, String.Slice.startPos, String.Pos.Raw.offsetBy, String.Slice.Pos.str]
    exact ByteArray.extract_zero_size
  rw [hSearcher]
  have hRes := hFold s.toSlice.startPos
    (String.Slice.Pattern.ToForwardSearcher.toSearcher ".".toSlice s.toSlice).toList "" hV
  rw [hStart, String.toList_empty, List.nil_append] at hRes
  have hFoldEq : ∀ (xs : List (String.Slice.Pattern.SearchStep s.toSlice)) (a : String),
      xs.foldl (fun x x_1 => match x, x_1 with
        | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
        | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop) a =
      xs.foldl (fun x x_1 => match x, x_1 with
        | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
        | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop) a := fun _ _ => rfl
  rw [← hRes]
  congr 1
  exact list_foldl_ext (fun acc st => by cases st <;> rfl) _ _

private theorem replace_dot_eq (s r : String)
    (h : s.toList.map (fun c => if c == '.' then '_' else c) = r.toList) :
    s.replace "." "_" = r :=
  String.toList_inj.mp ((replace_dot_toList s).trans h)

private theorem toString_two (s1 s2 : String)
    (hPos1 : 0 < s1.utf8ByteSize) (hFirst1 : Lean.isIdFirst s1.front = true)
    (hRest1 : ((s1.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hPos2 : 0 < s2.utf8ByteSize) (hFirst2 : Lean.isIdFirst s2.front = true)
    (hRest2 : ((s2.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Lean.Name.str (Lean.Name.str .anonymous s1) s2).toString = s1 ++ "." ++ s2 := by
  unfold Lean.Name.toString Lean.Name.toStringWithToken
  simp only [Lean.Name.toStringWithSep, maybeEscape_id_eq s1 hPos1 hFirst1 hRest1,
    maybeEscape_id_eq s2 hPos2 hFirst2 hRest2]
  simp [String.append_assoc]

private theorem residentNumeric_extName_eq (s1 s2 res : String)
    (hPos1 : 0 < s1.utf8ByteSize) (hFirst1 : Lean.isIdFirst s1.front = true)
    (hRest1 : ((s1.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hPos2 : 0 < s2.utf8ByteSize) (hFirst2 : Lean.isIdFirst s2.front = true)
    (hRest2 : ((s2.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hMap : (s1 ++ "." ++ s2).toList.map (fun c => if c == '.' then '_' else c) = res.toList) :
    ResidentNumeric.externalName (Lean.Name.str (Lean.Name.str .anonymous s1) s2) =
      Name.mkSimple ("fir_ext_" ++ res) := by
  unfold ResidentNumeric.externalName
  rw [toString_two s1 s2 hPos1 hFirst1 hRest1 hPos2 hFirst2 hRest2,
    replace_dot_eq (s1 ++ "." ++ s2) res hMap]
  rfl

private theorem residentBigNumeric_extName_eq (s1 s2 res : String)
    (hPos1 : 0 < s1.utf8ByteSize) (hFirst1 : Lean.isIdFirst s1.front = true)
    (hRest1 : ((s1.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hPos2 : 0 < s2.utf8ByteSize) (hFirst2 : Lean.isIdFirst s2.front = true)
    (hRest2 : ((s2.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hMap : (s1 ++ "." ++ s2).toList.map (fun c => if c == '.' then '_' else c) = res.toList) :
    ResidentBigNumeric.externalName (Lean.Name.str (Lean.Name.str .anonymous s1) s2) =
      Name.mkSimple ("fir_big_ext_" ++ res) := by
  unfold ResidentBigNumeric.externalName
  rw [toString_two s1 s2 hPos1 hFirst1 hRest1 hPos2 hFirst2 hRest2,
    replace_dot_eq (s1 ++ "." ++ s2) res hMap]
  rfl

private theorem residentNumeric_extNames_exact :
    (ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).toList =
    [`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
     `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
     `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
     `fir_ext_Int_decEq, `fir_ext_Int_decLe] := by
  have hL : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub, `Int.add,
       `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := rfl
  rw [Array.toList_map, hL]
  simp only [List.map_cons, List.map_nil]
  repeat' apply congrArg₂ List.cons
  · exact residentNumeric_extName_eq "Int" "ofNat" "Int_ofNat" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "decLt" "Int_decLt" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "natAbs" "Int_natAbs" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "sub" "Int_sub" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Nat" "add" "Nat_add" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Nat" "decEq" "Nat_decEq" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Nat" "sub" "Nat_sub" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "add" "Int_add" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Nat" "decLt" "Nat_decLt" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Nat" "decLe" "Nat_decLe" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "negSucc" "Int_negSucc" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "neg" "Int_neg" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "decEq" "Int_decEq" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residentNumeric_extName_eq "Int" "decLe" "Int_decLe" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rfl

private theorem isHelper_of_simple (s : String)
    (hPre : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !([`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (Name.mkSimple s) = true) :
    isHelper (Name.mkSimple s) = true := by
  change "fir_".toList.isPrefixOf s.toList &&
      !(ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains
        (.str .anonymous s) = true
  rw [Bool.and_eq_true]
  refine ⟨hPre, ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hCont
  obtain ⟨y, hy, hEq⟩ := Array.contains_iff_exists_mem_beq.mp hCont
  have hyL : y ∈ (ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).toList :=
    Array.mem_toList_iff.mpr hy
  rw [residentNumeric_extNames_exact] at hyL
  have hYes : ([`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (Name.mkSimple s) = true :=
    List.contains_iff_exists_mem_beq.mpr ⟨y, hyL, by simpa [Name.mkSimple] using hEq⟩
  rw [hYes] at hNotNum; cases hNotNum

private theorem free_of_simple (s : String)
    (hRew : Name.mkSimple s ≠ ResidentAllocator.rewindName)
    (hBnd : Name.mkSimple s ≠ ResidentPanicReport.appendBoundsName)
    (hNotArr : s.toList[8]? ≠ some 'A') :
    Free (Name.mkSimple s) := by
  refine ⟨hRew, hBnd, fun h hh hEq => ?_⟩
  have hInMap : h.name ∈ ResidentArray.boundsFunctions.toList.map (·.name) :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr hh)
  rw [boundsFunctions_names_list] at hInMap
  have hExA : ∃ x, h.name = ResidentArray.externalName x ∧ x.toString.toList[0]? = some 'A' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hInMap
    rcases hInMap with h1 | h1 | h1 | h1 | h1 | h1 <;> exact ⟨_, h1, name_head_Array _⟩
  obtain ⟨x, hFx, hA⟩ := hExA
  rw [hFx] at hEq
  change Name.str .anonymous ("fir_ext_" ++ x.toString.replace "." "_") = Name.str .anonymous s at hEq
  injection hEq with _ hStr
  have h8 : ("fir_ext_" ++ x.toString.replace "." "_").toList[8]? = some 'A' :=
    extName_char8 x 'A' hA (by decide)
  rw [hStr] at h8
  exact hNotArr h8

private theorem bigExt_Nat_add_eq :
    ResidentBigNumeric.externalName `Nat.add = `fir_big_ext_Nat_add :=
  residentBigNumeric_extName_eq "Nat" "add" "Nat_add"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem bigExt_Nat_sub_eq :
    ResidentBigNumeric.externalName `Nat.sub = `fir_big_ext_Nat_sub :=
  residentBigNumeric_extName_eq "Nat" "sub" "Nat_sub"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem arithExt_Nat_land_eq :
    ResidentNatArithmetic.externalName `Nat.land = `fir_ext_Nat_land :=
  residentNumeric_extName_eq "Nat" "land" "Nat_land"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem arithExt_Nat_lor_eq :
    ResidentNatArithmetic.externalName `Nat.lor = `fir_ext_Nat_lor :=
  residentNumeric_extName_eq "Nat" "lor" "Nat_lor"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem arithExt_Nat_shiftLeft_eq :
    ResidentNatArithmetic.externalName `Nat.shiftLeft = `fir_ext_Nat_shiftLeft :=
  residentNumeric_extName_eq "Nat" "shiftLeft" "Nat_shiftLeft"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem arithExt_Nat_pow_eq :
    ResidentNatArithmetic.externalName `Nat.pow = `fir_ext_Nat_pow :=
  residentNumeric_extName_eq "Nat" "pow" "Nat_pow"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem arithExt_Nat_mul_eq :
    ResidentNatArithmetic.externalName `Nat.mul = `fir_ext_Nat_mul :=
  residentNumeric_extName_eq "Nat" "mul" "Nat_mul"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem mkNatHelperInvariants (f : Fir.Wasm.Function)
    (hHelper : isHelper f.name = true)
    (hFree : Free f.name)
    (hStill : isStillList f.body = true)
    (hNoRt : hasRuntimeCall f.body = false)
    (hAllHelper : ∀ n ∈ declCalls f.body, isHelper n = true)
    (hNotSelf : containsDirectSelfTailCall f f.body = false)
    (hReal : f.body.isEmpty = false) :
    ReadHelperInvariants f where
  helper := hHelper
  free := hFree
  still := still_of_isStillList f.body hStill
  settled := {
    name := hFree.1
    calls := calls_of_declCalls f.body hNoRt hAllHelper
    tail := hNotSelf
  }
  real := fun h => by simp [h] at hReal

private theorem helper_and_free (s : String)
    (hPre : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !([`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (Name.mkSimple s) = true)
    (hRew : Name.mkSimple s ≠ ResidentAllocator.rewindName)
    (hBnd : Name.mkSimple s ≠ ResidentPanicReport.appendBoundsName)
    (hNotArr : s.toList[8]? ≠ some 'A') :
    isHelper (Name.mkSimple s) = true ∧ Free (Name.mkSimple s) :=
  ⟨isHelper_of_simple s hPre hNotNum, free_of_simple s hRew hBnd hNotArr⟩

private theorem helper_names_all_isHelper (ns : List Name)
    (h : ∀ n ∈ ns, isHelper n = true) : ∀ n ∈ ns, isHelper n = true := h

private theorem alloc_isHelper : isHelper ResidentAllocator.allocateName = true :=
  isHelper_of_simple "fir_heap_alloc" (by decide) (by decide)
private theorem oomTrap_isHelper : isHelper ResidentAllocator.oomTrapName = true :=
  isHelper_of_simple "fir_heap_oom" (by decide) (by decide)
private theorem incOnce_isHelper : isHelper ResidentReferenceCount.incrementOnceName = true :=
  isHelper_of_simple "fir_inc_once" (by decide) (by decide)
private theorem decOnce_isHelper : isHelper ResidentRelease.decrementOnceName = true :=
  isHelper_of_simple "fir_dec_once" (by decide) (by decide)
private theorem bigIntCount_isHelper : isHelper ResidentBigNumeric.integerCountName = true :=
  isHelper_of_simple "fir_big_numeric_integer_count" (by decide) (by decide)
private theorem bigIntLow_isHelper : isHelper ResidentBigNumeric.integerLowName = true :=
  isHelper_of_simple "fir_big_numeric_integer_low" (by decide) (by decide)
private theorem bigIntHigh_isHelper : isHelper ResidentBigNumeric.integerHighName = true :=
  isHelper_of_simple "fir_big_numeric_integer_high" (by decide) (by decide)
private theorem bigNatAdd_isHelper : isHelper (ResidentBigNumeric.externalName `Nat.add) = true := by
  rw [bigExt_Nat_add_eq]; exact isHelper_of_simple "fir_big_ext_Nat_add" (by decide) (by decide)
private theorem bigNatSub_isHelper : isHelper (ResidentBigNumeric.externalName `Nat.sub) = true := by
  rw [bigExt_Nat_sub_eq]; exact isHelper_of_simple "fir_big_ext_Nat_sub" (by decide) (by decide)
private theorem arithMul_isHelper : isHelper (ResidentNatArithmetic.externalName `Nat.mul) = true := by
  rw [arithExt_Nat_mul_eq]; exact isHelper_of_simple "fir_ext_Nat_mul" (by decide) (by decide)
private theorem arithPow_isHelper : isHelper (ResidentNatArithmetic.externalName `Nat.pow) = true := by
  rw [arithExt_Nat_pow_eq]; exact isHelper_of_simple "fir_ext_Nat_pow" (by decide) (by decide)
private theorem arithMulGen_isHelper : isHelper ResidentNatArithmetic.mulGenericName = true :=
  isHelper_of_simple "fir_nat_mul_generic" (by decide) (by decide)

/-! ### `ResidentNumeric` helpers -/

theorem allocateOneLimb_invariants :
    ReadHelperInvariants ResidentNumeric.allocateOneLimbFunction := by
  have hf := helper_and_free "fir_numeric_allocate_one_limb" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentNumeric.allocateOneLimbFunction.body = [ResidentAllocator.allocateName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn; rw [hn]; exact alloc_isHelper

theorem makeNatural_invariants :
    ReadHelperInvariants ResidentNumeric.makeNaturalFunction := by
  have hf := helper_and_free "fir_numeric_make_natural" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentNumeric.makeNaturalFunction.body =
      [ResidentNumeric.allocateOneLimbName, ResidentNumeric.allocateOneLimbName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn; rw [hn]; exact allocateOneLimb_invariants.helper

theorem naturalSum_invariants :
    ReadHelperInvariants ResidentNumeric.naturalSumFunction := by
  have hf := helper_and_free "fir_numeric_natural_sum" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentNumeric.naturalSumFunction.body = [ResidentNumeric.makeNaturalName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn; rw [hn]; exact makeNatural_invariants.helper

/-! ### `ResidentBigNumeric` helpers -/

theorem bigValidateCommon_invariants :
    ReadHelperInvariants ResidentBigNumeric.validateCommonFunction := by
  have hf := helper_and_free "fir_big_numeric_validate_common" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.validateCommonFunction.body = [] := by decide +kernel
  rw [hD]; intro _ h; cases h

theorem bigNaturalCount_invariants :
    ReadHelperInvariants ResidentBigNumeric.naturalCountFunction := by
  have hf := helper_and_free "fir_big_numeric_natural_count" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.naturalCountFunction.body = [] := by decide +kernel
  rw [hD]; intro _ h; cases h

theorem bigNaturalLow_invariants :
    ReadHelperInvariants ResidentBigNumeric.naturalLowFunction := by
  have hf := helper_and_free "fir_big_numeric_natural_low" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.naturalLowFunction.body = [] := by decide +kernel
  rw [hD]; intro _ h; cases h

theorem bigNaturalHigh_invariants :
    ReadHelperInvariants ResidentBigNumeric.naturalHighFunction := by
  have hf := helper_and_free "fir_big_numeric_natural_high" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.naturalHighFunction.body = [] := by decide +kernel
  rw [hD]; intro _ h; cases h

theorem bigValidateNatural_invariants :
    ReadHelperInvariants ResidentBigNumeric.validateNaturalFunction := by
  have hf := helper_and_free "fir_big_numeric_validate_natural" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.validateNaturalFunction.body =
      [ResidentBigNumeric.validateCommonName, ResidentBigNumeric.naturalLowName,
       ResidentBigNumeric.naturalHighName, ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalLowName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact bigValidateCommon_invariants.helper
  · exact bigNaturalLow_invariants.helper
  · exact bigNaturalHigh_invariants.helper
  · exact bigNaturalHigh_invariants.helper
  · exact bigNaturalLow_invariants.helper

theorem bigMagnitudeCount_invariants :
    ReadHelperInvariants ResidentBigNumeric.magnitudeCountFunction := by
  have hf := helper_and_free "fir_big_numeric_magnitude_count" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.magnitudeCountFunction.body =
      [ResidentBigNumeric.integerCountName, ResidentBigNumeric.naturalCountName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn
  rcases hn with rfl | rfl
  · exact bigIntCount_isHelper
  · exact bigNaturalCount_invariants.helper

theorem bigMagnitudeLow_invariants :
    ReadHelperInvariants ResidentBigNumeric.magnitudeLowFunction := by
  have hf := helper_and_free "fir_big_numeric_magnitude_low" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.magnitudeLowFunction.body =
      [ResidentBigNumeric.magnitudeCountName, ResidentBigNumeric.integerLowName,
       ResidentBigNumeric.naturalLowName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn
  rcases hn with rfl | rfl | rfl
  · exact bigMagnitudeCount_invariants.helper
  · exact bigIntLow_isHelper
  · exact bigNaturalLow_invariants.helper

theorem bigMagnitudeHigh_invariants :
    ReadHelperInvariants ResidentBigNumeric.magnitudeHighFunction := by
  have hf := helper_and_free "fir_big_numeric_magnitude_high" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.magnitudeHighFunction.body =
      [ResidentBigNumeric.magnitudeCountName, ResidentBigNumeric.integerHighName,
       ResidentBigNumeric.naturalHighName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn
  rcases hn with rfl | rfl | rfl
  · exact bigMagnitudeCount_invariants.helper
  · exact bigIntHigh_isHelper
  · exact bigNaturalHigh_invariants.helper

theorem bigAllocate_invariants :
    ReadHelperInvariants ResidentBigNumeric.allocateFunction := by
  have hf := helper_and_free "fir_big_numeric_allocate" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.allocateFunction.body =
      [ResidentAllocator.oomTrapName, ResidentAllocator.allocateName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn
  rcases hn with rfl | rfl
  · exact oomTrap_isHelper
  · exact alloc_isHelper

theorem bigCompareAt_invariants :
    ReadHelperInvariants ResidentBigNumeric.compareAtFunction := by
  have hf := helper_and_free "fir_big_numeric_compare_at" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.compareAtFunction.body =
      [ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName,
       ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper

theorem bigCompare_invariants :
    ReadHelperInvariants ResidentBigNumeric.compareFunction := by
  have hf := helper_and_free "fir_big_numeric_compare" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.compareFunction.body =
      [ResidentBigNumeric.magnitudeCountName, ResidentBigNumeric.magnitudeCountName,
       ResidentBigNumeric.compareAtName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact bigMagnitudeCount_invariants.helper
  · exact bigMagnitudeCount_invariants.helper
  · exact bigCompareAt_invariants.helper

theorem bigSumCarryFrom_invariants :
    ReadHelperInvariants ResidentBigNumeric.sumCarryFromFunction := by
  have hf := helper_and_free "fir_big_numeric_sum_carry_from" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.sumCarryFromFunction.body =
      [ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName,
       ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper

theorem bigWriteSumFrom_invariants :
    ReadHelperInvariants ResidentBigNumeric.writeSumFromFunction := by
  have hf := helper_and_free "fir_big_numeric_write_sum_from" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.writeSumFromFunction.body =
      [ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName,
       ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper

theorem bigDifferenceScanFrom_invariants :
    ReadHelperInvariants ResidentBigNumeric.differenceScanFromFunction := by
  have hf := helper_and_free "fir_big_numeric_difference_scan_from" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.differenceScanFromFunction.body =
      [ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName,
       ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper

theorem bigWriteDifferenceFrom_invariants :
    ReadHelperInvariants ResidentBigNumeric.writeDifferenceFromFunction := by
  have hf := helper_and_free "fir_big_numeric_write_difference_from" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.writeDifferenceFromFunction.body =
      [ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName,
       ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper

theorem bigDifferenceLow_invariants :
    ReadHelperInvariants ResidentBigNumeric.differenceLowFunction := by
  have hf := helper_and_free "fir_big_numeric_difference_low" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.differenceLowFunction.body =
      [ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeLowName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn; rw [hn]; exact bigMagnitudeLow_invariants.helper

theorem bigDifferenceHigh_invariants :
    ReadHelperInvariants ResidentBigNumeric.differenceHighFunction := by
  have hf := helper_and_free "fir_big_numeric_difference_high" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentBigNumeric.differenceHighFunction.body =
      [ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName,
       ResidentBigNumeric.magnitudeLowName, ResidentBigNumeric.magnitudeHighName] := by decide +kernel
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper

private theorem notSelfTail_of_name_eq (f : Fir.Wasm.Function) (nm : Name)
    (hName : f.name = nm)
    (hCheck : containsDirectSelfTailCall { f with name := nm } f.body = false) :
    containsDirectSelfTailCall f f.body = false := by
  cases f; dsimp only at hName hCheck; subst hName; exact hCheck

theorem bigNatAdd_invariants :
    ReadHelperInvariants ResidentBigNumeric.natAddFunction := by
  have hf := helper_and_free "fir_big_ext_Nat_add" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hName : ResidentBigNumeric.natAddFunction.name = Name.mkSimple "fir_big_ext_Nat_add" := bigExt_Nat_add_eq
  refine mkNatHelperInvariants _ (by rw [hName]; exact hf.1) (by rw [hName]; exact hf.2) (by decide +kernel) (by decide +kernel) ?_
    (notSelfTail_of_name_eq _ _ hName (by decide +kernel)) (by decide +kernel)
  have hD : (declCalls ResidentBigNumeric.natAddFunction.body).all (fun n =>
      n == ResidentNumeric.naturalSumName ||
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.magnitudeCountName ||
      n == ResidentBigNumeric.sumCarryFromName ||
      n == ResidentBigNumeric.magnitudeLowName ||
      n == ResidentBigNumeric.magnitudeHighName ||
      n == ResidentBigNumeric.allocateName ||
      n == ResidentBigNumeric.writeSumFromName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp hD) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact naturalSum_invariants.helper
  · exact bigValidateNatural_invariants.helper
  · exact bigMagnitudeCount_invariants.helper
  · exact bigSumCarryFrom_invariants.helper
  · exact bigMagnitudeLow_invariants.helper
  · exact bigMagnitudeHigh_invariants.helper
  · exact bigAllocate_invariants.helper
  · exact bigWriteSumFrom_invariants.helper

theorem bigNatSub_invariants :
    ReadHelperInvariants ResidentBigNumeric.natSubFunction := by
  have hf := helper_and_free "fir_big_ext_Nat_sub" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hName : ResidentBigNumeric.natSubFunction.name = Name.mkSimple "fir_big_ext_Nat_sub" := bigExt_Nat_sub_eq
  refine mkNatHelperInvariants _ (by rw [hName]; exact hf.1) (by rw [hName]; exact hf.2) (by decide +kernel) (by decide +kernel) ?_
    (notSelfTail_of_name_eq _ _ hName (by decide +kernel)) (by decide +kernel)
  have hD : (declCalls ResidentBigNumeric.natSubFunction.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.magnitudeCountName ||
      n == ResidentBigNumeric.compareName ||
      n == ResidentBigNumeric.differenceScanFromName ||
      n == ResidentBigNumeric.differenceLowName ||
      n == ResidentBigNumeric.differenceHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName ||
      n == ResidentBigNumeric.writeDifferenceFromName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp hD) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact bigValidateNatural_invariants.helper
  · exact bigMagnitudeCount_invariants.helper
  · exact bigCompare_invariants.helper
  · exact bigDifferenceScanFrom_invariants.helper
  · exact bigDifferenceLow_invariants.helper
  · exact bigDifferenceHigh_invariants.helper
  · exact makeNatural_invariants.helper
  · exact bigAllocate_invariants.helper
  · exact bigWriteDifferenceFrom_invariants.helper

/-! ### `ResidentNatArithmetic` and `ResidentNatShift` helpers -/

theorem natLand_invariants :
    ReadHelperInvariants ResidentNatArithmetic.landFunction := by
  have hf := helper_and_free "fir_ext_Nat_land" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hName : ResidentNatArithmetic.landFunction.name = Name.mkSimple "fir_ext_Nat_land" := arithExt_Nat_land_eq
  refine mkNatHelperInvariants _ (by rw [hName]; exact hf.1) (by rw [hName]; exact hf.2) (by decide +kernel) (by decide +kernel) ?_
    (notSelfTail_of_name_eq _ _ hName (by decide +kernel)) (by decide +kernel)
  have hD : (declCalls ResidentNatArithmetic.landFunction.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.naturalLowName ||
      n == ResidentBigNumeric.naturalHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp hD) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact bigValidateNatural_invariants.helper
  · exact bigNaturalCount_invariants.helper
  · exact bigNaturalLow_invariants.helper
  · exact bigNaturalHigh_invariants.helper
  · exact makeNatural_invariants.helper
  · exact bigAllocate_invariants.helper

theorem natLor_invariants :
    ReadHelperInvariants ResidentNatArithmetic.lorFunction := by
  have hf := helper_and_free "fir_ext_Nat_lor" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hName : ResidentNatArithmetic.lorFunction.name = Name.mkSimple "fir_ext_Nat_lor" := arithExt_Nat_lor_eq
  refine mkNatHelperInvariants _ (by rw [hName]; exact hf.1) (by rw [hName]; exact hf.2) (by decide +kernel) (by decide +kernel) ?_
    (notSelfTail_of_name_eq _ _ hName (by decide +kernel)) (by decide +kernel)
  have hD : (declCalls ResidentNatArithmetic.lorFunction.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.naturalLowName ||
      n == ResidentBigNumeric.naturalHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp hD) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact bigValidateNatural_invariants.helper
  · exact bigNaturalCount_invariants.helper
  · exact bigNaturalLow_invariants.helper
  · exact bigNaturalHigh_invariants.helper
  · exact makeNatural_invariants.helper
  · exact bigAllocate_invariants.helper

theorem natShiftLeft_invariants :
    ReadHelperInvariants ResidentNatArithmetic.shiftLeftFunction := by
  have hf := helper_and_free "fir_ext_Nat_shiftLeft" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hName : ResidentNatArithmetic.shiftLeftFunction.name = Name.mkSimple "fir_ext_Nat_shiftLeft" := arithExt_Nat_shiftLeft_eq
  refine mkNatHelperInvariants _ (by rw [hName]; exact hf.1) (by rw [hName]; exact hf.2) (by decide +kernel) (by decide +kernel) ?_
    (notSelfTail_of_name_eq _ _ hName (by decide +kernel)) (by decide +kernel)
  have hD : declCalls ResidentNatArithmetic.shiftLeftFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentNatArithmetic.externalName `Nat.pow,
       ResidentNatArithmetic.externalName `Nat.mul,
       ResidentRelease.decrementOnceName] := rfl
  rw [hD]; intro n hn; simp at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact bigValidateNatural_invariants.helper
  · exact arithPow_isHelper
  · exact arithMul_isHelper
  · exact decOnce_isHelper

theorem natPow_invariants :
    ReadHelperInvariants ResidentNatArithmetic.powFunction := by
  have hf := helper_and_free "fir_ext_Nat_pow" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hName : ResidentNatArithmetic.powFunction.name = Name.mkSimple "fir_ext_Nat_pow" := arithExt_Nat_pow_eq
  refine mkNatHelperInvariants _ (by rw [hName]; exact hf.1) (by rw [hName]; exact hf.2) (by decide +kernel) (by decide +kernel) ?_
    (notSelfTail_of_name_eq _ _ hName (by decide +kernel)) (by decide +kernel)
  have hD : declCalls ResidentNatArithmetic.powFunction.body =
      [ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.naturalCountName, ResidentReferenceCount.incrementOnceName,
       ResidentBigNumeric.naturalHighName, ResidentRelease.decrementOnceName,
       ResidentBigNumeric.naturalHighName, ResidentBigNumeric.naturalLowName,
       ResidentRelease.decrementOnceName, ResidentNatArithmetic.externalName `Nat.mul,
       ResidentRelease.decrementOnceName, ResidentRelease.decrementOnceName,
       ResidentNatArithmetic.externalName `Nat.mul, ResidentRelease.decrementOnceName] := rfl
  rw [hD]; intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bigValidateNatural_invariants.helper
  · exact bigValidateNatural_invariants.helper
  · exact bigNaturalCount_invariants.helper
  · exact incOnce_isHelper
  · exact bigNaturalHigh_invariants.helper
  · exact decOnce_isHelper
  · exact bigNaturalHigh_invariants.helper
  · exact bigNaturalLow_invariants.helper
  · exact decOnce_isHelper
  · exact arithMul_isHelper
  · exact decOnce_isHelper
  · exact decOnce_isHelper
  · exact arithMul_isHelper
  · exact decOnce_isHelper

theorem natMul_invariants :
    ReadHelperInvariants ResidentNatArithmetic.mulFunction := by
  have hf := helper_and_free "fir_ext_Nat_mul" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hName : ResidentNatArithmetic.mulFunction.name = Name.mkSimple "fir_ext_Nat_mul" := arithExt_Nat_mul_eq
  refine mkNatHelperInvariants _ (by rw [hName]; exact hf.1) (by rw [hName]; exact hf.2) (by decide +kernel) (by decide +kernel) ?_
    (notSelfTail_of_name_eq _ _ hName (by decide +kernel)) (by decide +kernel)
  have hD : (declCalls ResidentNatArithmetic.mulFunction.body).all (fun n =>
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.naturalHighName ||
      n == ResidentBigNumeric.naturalLowName ||
      n == ResidentNatArithmetic.mulGenericName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp hD) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact makeNatural_invariants.helper
  · exact bigValidateNatural_invariants.helper
  · exact bigNaturalCount_invariants.helper
  · exact bigNaturalHigh_invariants.helper
  · exact bigNaturalLow_invariants.helper
  · exact arithMulGen_isHelper

theorem natMulGeneric_invariants :
    ReadHelperInvariants ResidentNatArithmetic.mulGenericFunction := by
  have hf := helper_and_free "fir_nat_mul_generic" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : (declCalls ResidentNatArithmetic.mulGenericFunction.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentReferenceCount.incrementOnceName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.allocateName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentRelease.decrementOnceName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp hD) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact bigValidateNatural_invariants.helper
  · exact incOnce_isHelper
  · exact bigNaturalCount_invariants.helper
  · exact bigAllocate_invariants.helper
  · exact makeNatural_invariants.helper
  · exact decOnce_isHelper

theorem natShiftRight_invariants :
    ReadHelperInvariants ResidentNatShift.function := by
  have hf := helper_and_free "fir_ext_Nat_shiftRight" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : (declCalls ResidentNatShift.function.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.naturalLowName ||
      n == ResidentBigNumeric.naturalHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp hD) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact bigValidateNatural_invariants.helper
  · exact bigNaturalCount_invariants.helper
  · exact bigNaturalLow_invariants.helper
  · exact bigNaturalHigh_invariants.helper
  · exact makeNatural_invariants.helper
  · exact bigAllocate_invariants.helper

theorem natLog2_invariants :
    ReadHelperInvariants ResidentNatShift.log2Function := by
  have hf := helper_and_free "fir_ext_Nat_log2" (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkNatHelperInvariants _ hf.1 hf.2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  have hD : declCalls ResidentNatShift.log2Function.body =
      [ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalHighName, ResidentBigNumeric.naturalLowName,
       ResidentNumeric.makeNaturalName] := by decide +kernel
  rw [hD]; intro n hn; simp at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact bigValidateNatural_invariants.helper
  · exact bigNaturalCount_invariants.helper
  · exact bigNaturalHigh_invariants.helper
  · exact bigNaturalLow_invariants.helper
  · exact makeNatural_invariants.helper

/-! ### Exact callee lists for the 7 `Nat` arithmetic/bitwise/shift/log2 helpers -/

theorem natLog2_callees :
    Calls (fun n =>
      n = ResidentBigNumeric.validateNaturalName ∨
      n = ResidentBigNumeric.naturalCountName ∨
      n = ResidentBigNumeric.naturalHighName ∨
      n = ResidentBigNumeric.naturalLowName ∨
      n = ResidentNumeric.makeNaturalName) ResidentNatShift.log2Function.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : declCalls ResidentNatShift.log2Function.body = [
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName,
      ResidentBigNumeric.naturalHighName,
      ResidentBigNumeric.naturalLowName,
      ResidentNumeric.makeNaturalName] := by decide +kernel
  rw [h]; intro n hn; simp at hn; tauto

theorem natShiftRight_callees :
    Calls (fun n =>
      n = ResidentBigNumeric.validateNaturalName ∨
      n = ResidentBigNumeric.naturalCountName ∨
      n = ResidentBigNumeric.naturalLowName ∨
      n = ResidentBigNumeric.naturalHighName ∨
      n = ResidentNumeric.makeNaturalName ∨
      n = ResidentBigNumeric.allocateName) ResidentNatShift.function.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : (declCalls ResidentNatShift.function.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.naturalLowName ||
      n == ResidentBigNumeric.naturalHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp h) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  tauto

theorem natLand_callees :
    Calls (fun n =>
      n = ResidentBigNumeric.validateNaturalName ∨
      n = ResidentBigNumeric.naturalCountName ∨
      n = ResidentBigNumeric.naturalLowName ∨
      n = ResidentBigNumeric.naturalHighName ∨
      n = ResidentNumeric.makeNaturalName ∨
      n = ResidentBigNumeric.allocateName) ResidentNatArithmetic.landFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : (declCalls ResidentNatArithmetic.landFunction.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.naturalLowName ||
      n == ResidentBigNumeric.naturalHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp h) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  tauto

theorem natLor_callees :
    Calls (fun n =>
      n = ResidentBigNumeric.validateNaturalName ∨
      n = ResidentBigNumeric.naturalCountName ∨
      n = ResidentBigNumeric.naturalLowName ∨
      n = ResidentBigNumeric.naturalHighName ∨
      n = ResidentNumeric.makeNaturalName ∨
      n = ResidentBigNumeric.allocateName) ResidentNatArithmetic.lorFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : (declCalls ResidentNatArithmetic.lorFunction.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.naturalCountName ||
      n == ResidentBigNumeric.naturalLowName ||
      n == ResidentBigNumeric.naturalHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp h) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  tauto

theorem natAdd_callees :
    Calls (fun n =>
      n = ResidentNumeric.naturalSumName ∨
      n = ResidentBigNumeric.validateNaturalName ∨
      n = ResidentBigNumeric.magnitudeCountName ∨
      n = ResidentBigNumeric.sumCarryFromName ∨
      n = ResidentBigNumeric.magnitudeLowName ∨
      n = ResidentBigNumeric.magnitudeHighName ∨
      n = ResidentBigNumeric.allocateName ∨
      n = ResidentBigNumeric.writeSumFromName) ResidentBigNumeric.natAddFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : (declCalls ResidentBigNumeric.natAddFunction.body).all (fun n =>
      n == ResidentNumeric.naturalSumName ||
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.magnitudeCountName ||
      n == ResidentBigNumeric.sumCarryFromName ||
      n == ResidentBigNumeric.magnitudeLowName ||
      n == ResidentBigNumeric.magnitudeHighName ||
      n == ResidentBigNumeric.allocateName ||
      n == ResidentBigNumeric.writeSumFromName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp h) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  tauto

theorem natSub_callees :
    Calls (fun n =>
      n = ResidentBigNumeric.validateNaturalName ∨
      n = ResidentBigNumeric.magnitudeCountName ∨
      n = ResidentBigNumeric.compareName ∨
      n = ResidentBigNumeric.differenceScanFromName ∨
      n = ResidentBigNumeric.differenceLowName ∨
      n = ResidentBigNumeric.differenceHighName ∨
      n = ResidentNumeric.makeNaturalName ∨
      n = ResidentBigNumeric.allocateName ∨
      n = ResidentBigNumeric.writeDifferenceFromName) ResidentBigNumeric.natSubFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : (declCalls ResidentBigNumeric.natSubFunction.body).all (fun n =>
      n == ResidentBigNumeric.validateNaturalName ||
      n == ResidentBigNumeric.magnitudeCountName ||
      n == ResidentBigNumeric.compareName ||
      n == ResidentBigNumeric.differenceScanFromName ||
      n == ResidentBigNumeric.differenceLowName ||
      n == ResidentBigNumeric.differenceHighName ||
      n == ResidentNumeric.makeNaturalName ||
      n == ResidentBigNumeric.allocateName ||
      n == ResidentBigNumeric.writeDifferenceFromName) = true := by decide +kernel
  intro n hn
  have hB := (List.all_eq_true.mp h) n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  tauto

theorem natShiftLeft_callees :
    Calls (fun n =>
      n = ResidentBigNumeric.validateNaturalName ∨
      n = ResidentNatArithmetic.externalName `Nat.pow ∨
      n = ResidentNatArithmetic.externalName `Nat.mul ∨
      n = ResidentRelease.decrementOnceName) ResidentNatArithmetic.shiftLeftFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : declCalls ResidentNatArithmetic.shiftLeftFunction.body = [
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.validateNaturalName,
      ResidentNatArithmetic.externalName `Nat.pow,
      ResidentNatArithmetic.externalName `Nat.mul,
      ResidentRelease.decrementOnceName] := rfl
  rw [h]; intro n hn; simp at hn; tauto

/-! ### Complete helper bundle lists for shipping and `Has` preservation -/

/-- The 7 core `Nat` arithmetic/bitwise/shift/log2 declarations covered by this module. -/
def NatArithDecl (n : Name) : Prop :=
  n = ``Nat.log2 ∨ n = ``Nat.add ∨ n = ``Nat.sub ∨
  n = ``Nat.land ∨ n = ``Nat.lor ∨ n = ``Nat.shiftLeft ∨ n = ``Nat.shiftRight

/-- Helper list for `Nat.log2` and all of its numeric callees (excluding the raw allocator). -/
def natLog2Helpers : List Fir.Wasm.Function := [
  ResidentNatShift.log2Function,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.allocateOneLimbFunction]

/-- Helper list for `Nat.add` and all of its numeric callees (excluding the raw allocator). -/
def natAddHelpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.natAddFunction,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.sumCarryFromFunction,
  ResidentBigNumeric.writeSumFromFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentNumeric.naturalSumFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.allocateOneLimbFunction]

/-- Helper list for `Nat.sub` and all of its numeric callees (excluding the raw allocator). -/
def natSubHelpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.natSubFunction,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.compareAtFunction,
  ResidentBigNumeric.compareFunction,
  ResidentBigNumeric.differenceScanFromFunction,
  ResidentBigNumeric.writeDifferenceFromFunction,
  ResidentBigNumeric.differenceLowFunction,
  ResidentBigNumeric.differenceHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.allocateOneLimbFunction]

/-- Helper list for `Nat.land` and all of its numeric callees. -/
def natLandHelpers : List Fir.Wasm.Function := [
  ResidentNatArithmetic.landFunction,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.allocateOneLimbFunction]

/-- Helper list for `Nat.lor` and all of its numeric callees. -/
def natLorHelpers : List Fir.Wasm.Function := [
  ResidentNatArithmetic.lorFunction,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.allocateOneLimbFunction]

/-- Helper list for `Nat.shiftRight` and all of its numeric callees. -/
def natShiftRightHelpers : List Fir.Wasm.Function := [
  ResidentNatShift.function,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.allocateOneLimbFunction]

/-- Helper list for `Nat.shiftLeft` and its arithmetic callees. -/
def natShiftLeftHelpers : List Fir.Wasm.Function := [
  ResidentNatArithmetic.shiftLeftFunction,
  ResidentNatArithmetic.powFunction,
  ResidentNatArithmetic.mulFunction,
  ResidentNatArithmetic.mulGenericFunction,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.allocateOneLimbFunction]

theorem natLog2Helpers_invariants : ∀ f ∈ natLog2Helpers, ReadHelperInvariants f := by
  intro f hf
  simp only [natLog2Helpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natLog2_invariants
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact makeNatural_invariants
  · exact allocateOneLimb_invariants

theorem natAddHelpers_invariants : ∀ f ∈ natAddHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [natAddHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bigNatAdd_invariants
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact bigMagnitudeCount_invariants
  · exact bigMagnitudeLow_invariants
  · exact bigMagnitudeHigh_invariants
  · exact bigSumCarryFrom_invariants
  · exact bigWriteSumFrom_invariants
  · exact bigAllocate_invariants
  · exact naturalSum_invariants
  · exact makeNatural_invariants
  · exact allocateOneLimb_invariants

theorem natSubHelpers_invariants : ∀ f ∈ natSubHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [natSubHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bigNatSub_invariants
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact bigMagnitudeCount_invariants
  · exact bigMagnitudeLow_invariants
  · exact bigMagnitudeHigh_invariants
  · exact bigCompareAt_invariants
  · exact bigCompare_invariants
  · exact bigDifferenceScanFrom_invariants
  · exact bigWriteDifferenceFrom_invariants
  · exact bigDifferenceLow_invariants
  · exact bigDifferenceHigh_invariants
  · exact bigAllocate_invariants
  · exact makeNatural_invariants
  · exact allocateOneLimb_invariants

theorem natLandHelpers_invariants : ∀ f ∈ natLandHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [natLandHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natLand_invariants
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact bigAllocate_invariants
  · exact makeNatural_invariants
  · exact allocateOneLimb_invariants

theorem natLorHelpers_invariants : ∀ f ∈ natLorHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [natLorHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natLor_invariants
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact bigAllocate_invariants
  · exact makeNatural_invariants
  · exact allocateOneLimb_invariants

theorem natShiftRightHelpers_invariants : ∀ f ∈ natShiftRightHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [natShiftRightHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natShiftRight_invariants
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact bigAllocate_invariants
  · exact makeNatural_invariants
  · exact allocateOneLimb_invariants

theorem natShiftLeftHelpers_invariants : ∀ f ∈ natShiftLeftHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [natShiftLeftHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natShiftLeft_invariants
  · exact natPow_invariants
  · exact natMul_invariants
  · exact natMulGeneric_invariants
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact bigAllocate_invariants
  · exact makeNatural_invariants
  · exact allocateOneLimb_invariants

/-- Any installed helper list for the 7 `Nat` operations stays intact across any
sequence of `ResidentLinker.Step` values. -/
theorem natHelpers_stay_steps {fs : List Fir.Wasm.Function}
    (hInv : ∀ f ∈ fs, ReadHelperInvariants f)
    {xs : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (has : Has m.functions fs)
    (ok : applySteps false xs m = .ok out) :
    Has out.functions fs :=
  readHelpers_stay_steps hInv has ok

/-- Installed `Nat` helpers survive `ResidentDeadCode.pruneToExports` (`Moved ρ`)
whenever their names are retained in the pruned module. -/
theorem natHelper_survives_prune {f g : Fir.Wasm.Function} {ρ : Nat → Nat}
    (hInv : ReadHelperInvariants f)
    (hMoved : Moved ρ f g) :
    Same f g :=
  moved_same_of_still hMoved hInv.still

end StructuralInvariants

/-! ## Section 2: `ResidentLinker` Step Installation & Slot Preservation for All 7 `Nat` Ops -/

section LinkerShipping
set_option linter.unusedTactic false

private theorem slot_of_rewriter {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction} (w : Rewriter φ)
    {n t : Name} (hCall : φ (.call (.declaration n)) = .call (.declaration t)) (f : Fir.Wasm.Function) :
    Slot n t f { f with body := f.body.map φ } := by
  intro cells
  refine ⟨⟨cells.name, ?_⟩, ?_⟩
  · intro i mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cells.blocks j hj
    exact ⟨l, b.map φ, w.block l b⟩
  · intro j l hAt
    rw [List.getElem?_map, hAt]
    simp only [Option.map_some, w.block, List.map_cons, List.map_nil, hCall]

private theorem slots_append {n t : Name} {a b : Array Fir.Wasm.Function} (c : Array Fir.Wasm.Function)
    (h : Slots n t a b) : Slots n t a (b ++ c) := by
  intro i f hAt
  obtain ⟨g, hG, hSlot⟩ := h i f hAt
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hG).1]; exact hG, hSlot⟩

private theorem slots_push {n t : Name} {a b : Array Fir.Wasm.Function} (c : Fir.Wasm.Function)
    (h : Slots n t a b) : Slots n t a (b.push c) := by
  rw [Array.push_eq_append]; exact slots_append _ h

private theorem slots_map {n t : Name} {a : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Fir.Wasm.Function} (h : ∀ f, Slot n t f (φ f)) :
    Slots n t a (a.map φ) :=
  fun i f hAt => ⟨φ f, by rw [Array.getElem?_map, hAt]; rfl, h f⟩

private theorem slots_mapM {ε : Type} {n t : Name} {a b : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    (h : ∀ f g, φ f = .ok g → Slot n t f g) (ok : a.mapM φ = .ok b) : Slots n t a b := by
  intro i f hAt
  have key : ∀ (xs ys : List Fir.Wasm.Function), xs.mapM φ = .ok ys →
      ∀ (i : Nat) f, xs[i]? = some f → ∃ g, ys[i]? = some g ∧ φ f = .ok g := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hA; simp at hA
    | cons x xs ih =>
      intro ys ok i f hA
      rw [List.mapM_cons] at ok
      obtain ⟨y, hy, ok⟩ := bind_ok ok
      obtain ⟨zs, hz, ok⟩ := bind_ok ok
      cases ok
      cases i with
      | zero => cases hA; exact ⟨y, rfl, hy⟩
      | succ i => exact ih zs hz i f hA
  obtain ⟨g, hG, hEq⟩ := key _ _ (FirTalos.Binary.CompiledAbi.mapM_at ok) i f (by simpa using hAt)
  exact ⟨g, by simpa using hG, h f g hEq⟩

open private callSite_slots_id from FirTalos.Binary.LinkerStringRead

private theorem callSite_slots {n : Name} {r : Array ResidentCallSite.Rewrite}
    (hAway : ∀ x ∈ r, x.target ≠ .declaration n) {m : Fir.Wasm.Module} {fs : Array Fir.Wasm.Function}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok fs) : Slots n n m.functions fs :=
  callSite_slots_id hAway ok

private theorem callTarget_ne_of_beq_false {a b : Fir.Wasm.CallTarget} (h : (a == b) = false) :
    a ≠ b := by
  intro heq; subst heq; simp at h

/-! ### 2A. `.natShiftAvailable`: `Nat.log2` and `Nat.shiftRight` installation -/

section NatShiftInstall
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift

private theorem natShift_rewriter (sr l2 : Bool) : Rewriter (rewriteInstruction sr l2) where
  block := fun _ _ => by rw [rewriteInstruction]
  loop := fun _ _ => by rw [rewriteInstruction]
  ifElse := fun _ _ => by rw [rewriteInstruction]
  other := by
    intro i h1 h2 h3 h4
    cases i with
    | call t => exact (h1 t rfl).elim
    | block l b => exact (h2 l b rfl).elim
    | loop l b => exact (h3 l b rfl).elim
    | ifElse a b => exact (h4 a b rfl).elim
    | _ => simp [rewriteInstruction]

private theorem except_bind_ok {ε α β : Type} {left : Except ε α} {next : α → Except ε β}
    {out : β} (ok : left >>= next = .ok out) :
    ∃ value, left = .ok value ∧ next value = .ok out := by
  cases left with
  | error e => simp [Bind.bind, Except.bind] at ok
  | ok value => exact ⟨value, rfl, by simpa [Bind.bind, Except.bind] using ok⟩

private theorem natShift_internalizeAvailable_extract {m out : Fir.Wasm.Module}
    (run : ResidentNatShift.internalizeAvailable m false = .ok out)
    (hActive : (!(m.imports.any (·.declaration? == some ResidentNatShift.declaration)) &&
        !(m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) = false) :
    ∃ (fs : Array Fir.Wasm.Function),
      (ResidentCallSite.rewriteModuleFunctions
        (if m.imports.any (·.declaration? == some ResidentNatShift.declaration) = true
         then ResidentNatShift.callSiteRewrites else #[]) m).mapError
        ResidentNatShift.LinkError.callSite = .ok fs ∧
      out.functions =
        let linked := fs.map fun c =>
          { c with body := c.body.map (rewriteInstruction
              (m.imports.any (·.declaration? == some ResidentNatShift.declaration))
              (m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) }
        let fns := if m.imports.any (·.declaration? == some ResidentNatShift.declaration) = true
          then linked.push ResidentNatShift.function else linked
        if m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) = true
        then fns.push ResidentNatShift.log2Function else fns := by
  unfold ResidentNatShift.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at run
  | true =>
    simp only [hMem, ite_true, hActive, Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, rest⟩ := except_bind_ok run
    obtain ⟨_, _, rest⟩ := except_bind_ok rest
    have hStep : ∀ (c : Bool) (e : ResidentNatShift.LinkError)
        (k : Except ResidentNatShift.LinkError Fir.Wasm.Module),
        (if c = true then k else Except.error e) = .ok out → k = .ok out := by
      intro c e k h; cases c <;> simp at h; exact h
    have hBranch : ∀ (c1 c2 c3 : Bool) (e1 e2 : ResidentNatShift.LinkError)
        (k : Except ResidentNatShift.LinkError Fir.Wasm.Module),
        (if c1 = true then
           if c2 = true then
             if c3 = true then k else Except.error e2
           else Except.error e1
         else k) = .ok out → k = .ok out := by
      intro c1 c2 c3 e1 e2 k h
      cases c1 <;> simp at h
      · exact h
      · exact hStep c3 e2 k (hStep c2 e1 _ h)
    have hAfterSR := hBranch _ _ _ _ _ _ rest
    have hAfterL2 := hBranch _ _ _ _ _ _ hAfterSR
    obtain ⟨fs, rewriteRun, finish⟩ := except_bind_ok hAfterL2
    cases finish
    exact ⟨fs, rewriteRun, rfl⟩

/-- `.natShiftAvailable` either leaves `Nat.log2` probe slots untouched (when `Nat.log2`
is not imported) or installs `ResidentNatShift.log2Function` and rewrites `Nat.log2`
slots to `ResidentNatShift.log2HelperName`. -/
theorem natLog2_step_installs {m out : Fir.Wasm.Module}
    (ok : applyStep false .natShiftAvailable m = .ok out) :
    Slots ``Nat.log2 ``Nat.log2 m.functions out.functions ∨
    (ResidentNatShift.log2Function ∈ out.functions ∧
     Slots ``Nat.log2 ResidentNatShift.log2HelperName m.functions out.functions) := by
  unfold applyStep at ok; dsimp only at ok
  have run := CompiledAbi.mapError_ok ok
  cases hBoth : (!(m.imports.any (·.declaration? == some ResidentNatShift.declaration)) &&
      !(m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) with
  | true =>
    unfold ResidentNatShift.internalizeAvailable at run
    simp only [Bool.false_eq_true, ite_false] at run
    cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
    | false => simp [hMem, Bind.bind, Except.bind] at run
    | true =>
      simp only [hMem, ite_true, hBoth, Bind.bind, Except.bind, pure, Except.pure] at run
      cases run; exact .inl (.refl _ _)
  | false =>
    obtain ⟨fs, rewriteRun, hFns⟩ := natShift_internalizeAvailable_extract run hBoth
    rw [hFns]
    have hAway : ∀ x ∈ (if m.imports.any (·.declaration? == some ResidentNatShift.declaration)
        then ResidentNatShift.callSiteRewrites else #[]),
        x.target ≠ .declaration ``Nat.log2 := by
      intro x hx
      split at hx
      · simp only [ResidentNatShift.callSiteRewrites, Array.mem_def,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact callTarget_ne_of_beq_false (by decide +kernel)
      · simp at hx
    have hS1 := callSite_slots hAway (CompiledAbi.mapError_ok rewriteRun)
    cases hL2 : (m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration)) with
    | false =>
      left
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hSR : (m.imports.any (·.declaration? == some ResidentNatShift.declaration)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hS2 : Slots ``Nat.log2 ``Nat.log2 fs
            (fs.map fun c => { c with body := c.body.map (rewriteInstruction false false) }) :=
          slots_map (slot_of_rewriter (natShift_rewriter false false) (by
            simp [rewriteInstruction, ResidentNatShift.declaration, ResidentNatShift.log2Declaration]))
        exact hS1.trans hS2
      | true =>
        simp only [↓reduceIte]
        have hS2 : Slots ``Nat.log2 ``Nat.log2 fs
            (fs.map fun c => { c with body := c.body.map (rewriteInstruction true false) }) :=
          slots_map (slot_of_rewriter (natShift_rewriter true false) (by
            simp [rewriteInstruction, ResidentNatShift.declaration, ResidentNatShift.log2Declaration]))
        exact slots_push _ (hS1.trans hS2)
    | true =>
      right
      simp only [↓reduceIte]
      refine ⟨Array.mem_push_self .., slots_push _ ?_⟩
      cases hSR : (m.imports.any (·.declaration? == some ResidentNatShift.declaration)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hS2 : Slots ``Nat.log2 ResidentNatShift.log2HelperName fs
            (fs.map fun c => { c with body := c.body.map (rewriteInstruction false true) }) :=
          slots_map (slot_of_rewriter (natShift_rewriter false true) (by
            simp [rewriteInstruction, ResidentNatShift.declaration, ResidentNatShift.log2Declaration]))
        exact hS1.trans hS2
      | true =>
        simp only [↓reduceIte]
        have hS2 : Slots ``Nat.log2 ResidentNatShift.log2HelperName fs
            (fs.map fun c => { c with body := c.body.map (rewriteInstruction true true) }) :=
          slots_map (slot_of_rewriter (natShift_rewriter true true) (by
            simp [rewriteInstruction, ResidentNatShift.declaration, ResidentNatShift.log2Declaration]))
        exact slots_push _ (hS1.trans hS2)

/-- `.natShiftAvailable` installs `ResidentNatShift.function` whenever `Nat.shiftRight`
is imported, and `ResidentNatShift.log2Function` whenever `Nat.log2` is imported. -/
theorem natShiftRight_step_installs {m out : Fir.Wasm.Module}
    (ok : applyStep false .natShiftAvailable m = .ok out) :
    (m.imports.any (·.declaration? == some ResidentNatShift.declaration) = true →
      ResidentNatShift.function ∈ out.functions) ∧
    (m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) = true →
      ResidentNatShift.log2Function ∈ out.functions) := by
  unfold applyStep at ok; dsimp only at ok
  have run := CompiledAbi.mapError_ok ok
  cases hBoth : (!(m.imports.any (·.declaration? == some ResidentNatShift.declaration)) &&
      !(m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) with
  | true =>
    refine ⟨fun hSR => ?_, fun hL2 => ?_⟩
    · simp [hSR] at hBoth
    · simp [hL2] at hBoth
  | false =>
    obtain ⟨fs, _, hFns⟩ := natShift_internalizeAvailable_extract run hBoth
    rw [hFns]
    refine ⟨fun hSR => ?_, fun hL2 => ?_⟩
    · simp only [hSR, ↓reduceIte]
      by_cases hL : (m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration)) = true
      · simp only [hL, ↓reduceIte]; exact Array.mem_push_of_mem _ (Array.mem_push_self ..)
      · simp only [hL]; exact Array.mem_push_self ..
    · simp only [hL2, ↓reduceIte]
      exact Array.mem_push_self ..

end NatShiftInstall

/-! ### 2B. `.natArithmeticAvailable`: `Nat.land`, `Nat.lor`, and `Nat.shiftLeft` installation -/

section NatArithInstall
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic

private theorem natArith_rewriter (present : Array Name) :
    Rewriter (rewriteInstruction present) where
  block := fun _ _ => by rw [rewriteInstruction]
  loop := fun _ _ => by rw [rewriteInstruction]
  ifElse := fun _ _ => by rw [rewriteInstruction]
  other := by
    intro i h1 h2 h3 h4
    cases i with
    | call t => exact (h1 t rfl).elim
    | block l b => exact (h2 l b rfl).elim
    | loop l b => exact (h3 l b rfl).elim
    | ifElse a b => exact (h4 a b rfl).elim
    | _ => simp [rewriteInstruction]

private theorem extName_ne_of_eq {a b sa sb : Name} (ha : a = sa) (hb : b = sb) (hne : sa ≠ sb) :
    a ≠ b := by rw [ha, hb]; exact hne

private theorem natArith_extFns_installs (present : Array Name) :
    let sel0 := ResidentNatArithmetic.externalFunctions.filter fun fn =>
      present.any fun d => ResidentNatArithmetic.externalName d == fn.name
    let needsMul := present.contains `Nat.pow || present.contains `Nat.shiftLeft ||
      present.contains `Int.mul
    let needsPow := present.contains `Nat.shiftLeft
    let sel1 := if needsMul && !sel0.any (·.name == ResidentNatArithmetic.mulFunction.name)
      then sel0.push ResidentNatArithmetic.mulFunction else sel0
    let sel2 := if needsPow && !sel1.any (·.name == ResidentNatArithmetic.powFunction.name)
      then sel1.push ResidentNatArithmetic.powFunction else sel1
    let selInt := ResidentNatArithmetic.internalFunctions.filter fun fn =>
      (fn.name == ResidentNatArithmetic.mulGenericName &&
        (present.contains `Nat.mul || present.contains `Nat.pow ||
          present.contains `Nat.shiftLeft || present.contains `Int.mul)) ||
      (fn.name == ResidentNatArithmetic.divGenericName && present.contains `Nat.div) ||
      (fn.name == ResidentNatArithmetic.modGenericName && present.contains `Nat.mod)
    (present.contains `Nat.land = true → ResidentNatArithmetic.landFunction ∈ sel2) ∧
    (present.contains `Nat.lor = true → ResidentNatArithmetic.lorFunction ∈ sel2) ∧
    (present.contains `Nat.shiftLeft = true →
      ResidentNatArithmetic.shiftLeftFunction ∈ sel2 ∧
      ResidentNatArithmetic.powFunction ∈ sel2 ∧
      ResidentNatArithmetic.mulFunction ∈ sel2 ∧
      ResidentNatArithmetic.mulGenericFunction ∈ selInt) := by
  intro sel0 needsMul needsPow sel1 sel2 selInt
  have hInSel2 : ∀ f ∈ sel0, f ∈ sel2 := by
    intro f hf
    have h1 : f ∈ sel1 := by
      dsimp only [sel1]; split; exact Array.mem_push_of_mem _ hf; exact hf
    dsimp only [sel2]; split; exact Array.mem_push_of_mem _ h1; exact h1
  have hExtIn : ∀ f ∈ ResidentNatArithmetic.externalFunctions, ∀ d,
      d ∈ present → ResidentNatArithmetic.externalName d = f.name → f ∈ sel2 := by
    intro f hf d hd hEq
    refine hInSel2 f (Array.mem_filter.mpr ⟨hf, ?_⟩)
    obtain ⟨idx, hIdx, rfl⟩ := Array.mem_iff_getElem.mp hd
    exact Array.any_eq_true.mpr ⟨idx, hIdx, by rw [hEq]; exact beq_self_eq_true _⟩
  have hMulGenMem : ResidentNatArithmetic.mulGenericFunction ∈ ResidentNatArithmetic.internalFunctions := by
    simp [ResidentNatArithmetic.internalFunctions]
  have hLandMem : ResidentNatArithmetic.landFunction ∈ ResidentNatArithmetic.externalFunctions := by
    simp [ResidentNatArithmetic.externalFunctions]
  have hLorMem : ResidentNatArithmetic.lorFunction ∈ ResidentNatArithmetic.externalFunctions := by
    simp [ResidentNatArithmetic.externalFunctions]
  have hSLMem : ResidentNatArithmetic.shiftLeftFunction ∈ ResidentNatArithmetic.externalFunctions := by
    simp [ResidentNatArithmetic.externalFunctions]
  have hPushOrAny : ∀ (a : Array Fir.Wasm.Function) (f : Fir.Wasm.Function),
      (∀ g ∈ a, g.name = f.name → g = f) →
      f ∈ (if !a.any (·.name == f.name) then a.push f else a) := by
    intro a f hUniq
    cases hA : a.any (·.name == f.name) with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨idx, hIdx, hEq⟩ := Array.any_eq_true.mp hA
      have hg : a[idx] ∈ a := Array.getElem_mem hIdx
      exact hUniq a[idx] hg (eq_of_beq hEq) ▸ hg
  have hExtNames :
      ResidentNatArithmetic.divFunction.name = `fir_ext_Nat_div ∧
      ResidentNatArithmetic.modFunction.name = `fir_ext_Nat_mod ∧
      ResidentNatArithmetic.intMulFunction.name = `fir_ext_Int_mul := by
    refine ⟨residentNumeric_extName_eq "Nat" "div" "Nat_div" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            residentNumeric_extName_eq "Nat" "mod" "Nat_mod" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            residentNumeric_extName_eq "Int" "mul" "Int_mul" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hMulUnique : ∀ g ∈ ResidentNatArithmetic.externalFunctions,
      g.name = ResidentNatArithmetic.mulFunction.name → g = ResidentNatArithmetic.mulFunction := by
    intro g hg hEq
    simp only [ResidentNatArithmetic.externalFunctions, Array.mem_def,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; exact extName_ne_of_eq arithExt_Nat_pow_eq arithExt_Nat_mul_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq arithExt_Nat_land_eq arithExt_Nat_mul_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq arithExt_Nat_lor_eq arithExt_Nat_mul_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq hExtNames.1 arithExt_Nat_mul_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq hExtNames.2.1 arithExt_Nat_mul_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq arithExt_Nat_shiftLeft_eq arithExt_Nat_mul_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq hExtNames.2.2 arithExt_Nat_mul_eq (by decide) hEq
  have hPowUnique : ∀ g ∈ ResidentNatArithmetic.externalFunctions,
      g.name = ResidentNatArithmetic.powFunction.name → g = ResidentNatArithmetic.powFunction := by
    intro g hg hEq
    simp only [ResidentNatArithmetic.externalFunctions, Array.mem_def,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; exact extName_ne_of_eq arithExt_Nat_mul_eq arithExt_Nat_pow_eq (by decide) hEq
    · rfl
    · exfalso; exact extName_ne_of_eq arithExt_Nat_land_eq arithExt_Nat_pow_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq arithExt_Nat_lor_eq arithExt_Nat_pow_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq hExtNames.1 arithExt_Nat_pow_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq hExtNames.2.1 arithExt_Nat_pow_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq arithExt_Nat_shiftLeft_eq arithExt_Nat_pow_eq (by decide) hEq
    · exfalso; exact extName_ne_of_eq hExtNames.2.2 arithExt_Nat_pow_eq (by decide) hEq
  refine ⟨?_, ?_, ?_⟩
  · intro hLand
    exact hExtIn _ hLandMem `Nat.land (Array.mem_of_contains_eq_true hLand) rfl
  · intro hLor
    exact hExtIn _ hLorMem `Nat.lor (Array.mem_of_contains_eq_true hLor) rfl
  · intro hSL
    have hSLIn : ResidentNatArithmetic.shiftLeftFunction ∈ sel2 :=
      hExtIn _ hSLMem `Nat.shiftLeft (Array.mem_of_contains_eq_true hSL) rfl
    have hNM : needsMul = true := by
      simp [needsMul, Array.mem_of_contains_eq_true hSL]
    have hMulIn1 : ResidentNatArithmetic.mulFunction ∈ sel1 := by
      have hUniq0 : ∀ g ∈ sel0, g.name = ResidentNatArithmetic.mulFunction.name →
          g = ResidentNatArithmetic.mulFunction := fun g hg => hMulUnique g (Array.mem_filter.mp hg).1
      simpa only [sel1, hNM, Bool.true_and] using hPushOrAny sel0 ResidentNatArithmetic.mulFunction hUniq0
    have hMulIn2 : ResidentNatArithmetic.mulFunction ∈ sel2 := by
      dsimp only [sel2]; split; exact Array.mem_push_of_mem _ hMulIn1; exact hMulIn1
    have hPowIn2 : ResidentNatArithmetic.powFunction ∈ sel2 := by
      have hUniq1 : ∀ g ∈ sel1, g.name = ResidentNatArithmetic.powFunction.name →
          g = ResidentNatArithmetic.powFunction := by
        intro g hg hEq
        dsimp only [sel1] at hg
        split at hg
        · rcases Array.mem_push.mp hg with h0 | rfl
          · exact hPowUnique g (Array.mem_filter.mp h0).1 hEq
          · exfalso; exact extName_ne_of_eq arithExt_Nat_mul_eq arithExt_Nat_pow_eq (by decide) hEq
        · exact hPowUnique g (Array.mem_filter.mp hg).1 hEq
      simpa only [sel2, needsPow, hSL, Bool.true_and] using
        hPushOrAny sel1 ResidentNatArithmetic.powFunction hUniq1
    have hMulGenIn : ResidentNatArithmetic.mulGenericFunction ∈ selInt := by
      refine Array.mem_filter.mpr ⟨hMulGenMem, ?_⟩
      have hNameEq : (ResidentNatArithmetic.mulGenericFunction.name == ResidentNatArithmetic.mulGenericName) = true := rfl
      simp [hNameEq, Array.mem_of_contains_eq_true hSL]
    exact ⟨hSLIn, hPowIn2, hMulIn2, hMulGenIn⟩

/-- `.natArithmeticAvailable` installs `landFunction`, `lorFunction`, and `shiftLeftFunction`
(plus `powFunction`, `mulFunction`, `mulGenericFunction` for `Nat.shiftLeft`) whenever
the corresponding declaration is imported in `m`. -/
theorem natArithmetic_step_installs {m out : Fir.Wasm.Module}
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    (m.imports.any (·.declaration? == some `Nat.land) = true →
      ResidentNatArithmetic.landFunction ∈ out.functions) ∧
    (m.imports.any (·.declaration? == some `Nat.lor) = true →
      ResidentNatArithmetic.lorFunction ∈ out.functions) ∧
    (m.imports.any (·.declaration? == some `Nat.shiftLeft) = true →
      ResidentNatArithmetic.shiftLeftFunction ∈ out.functions ∧
      ResidentNatArithmetic.powFunction ∈ out.functions ∧
      ResidentNatArithmetic.mulFunction ∈ out.functions ∧
      ResidentNatArithmetic.mulGenericFunction ∈ out.functions) := by
  unfold applyStep at ok; dsimp only at ok
  have run := CompiledAbi.mapError_ok ok
  unfold ResidentNatArithmetic.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at run
  | true =>
    simp only [hMem, ite_true] at run
    cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)).isEmpty with
    | true =>
      have hNil : ∀ d, d ∈ ResidentNatArithmetic.externalDeclarations →
          m.imports.any (·.declaration? == some d) = true → False := by
        intro d hd hImp
        have hM : d ∈ ResidentNatArithmetic.externalDeclarations.filter
            (fun d => m.imports.any (·.declaration? == some d)) := Array.mem_filter.mpr ⟨hd, hImp⟩
        have hPos := Array.size_pos_of_mem hM
        have hSz0 := Array.isEmpty_iff_size_eq_zero.mp hEmpty
        omega
      exact ⟨fun h => (hNil `Nat.land (by simp [ResidentNatArithmetic.externalDeclarations]) h).elim,
             fun h => (hNil `Nat.lor (by simp [ResidentNatArithmetic.externalDeclarations]) h).elim,
             fun h => (hNil `Nat.shiftLeft (by simp [ResidentNatArithmetic.externalDeclarations]) h).elim⟩
    | false =>
      simp only [hEmpty, Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, rest⟩ := except_bind_ok run
      obtain ⟨_, _, rest⟩ := except_bind_ok rest
      obtain ⟨_, _, rest⟩ := except_bind_ok rest
      obtain ⟨fs, _, finish⟩ := except_bind_ok rest
      cases finish
      have hCore := natArith_extFns_installs
        (ResidentNatArithmetic.externalDeclarations.filter fun d =>
          m.imports.any (·.declaration? == some d))
      have hCont : ∀ d ∈ ResidentNatArithmetic.externalDeclarations,
          m.imports.any (·.declaration? == some d) = true →
          (ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)).contains d = true := fun d hd hImp =>
        Array.contains_iff_exists_mem_beq.mpr ⟨d, Array.mem_filter.mpr ⟨hd, hImp⟩, beq_self_eq_true _⟩
      refine ⟨fun h => Array.mem_append_right _ (hCore.1 (hCont `Nat.land
                (by simp [ResidentNatArithmetic.externalDeclarations]) h)),
              fun h => Array.mem_append_right _ (hCore.2.1 (hCont `Nat.lor
                (by simp [ResidentNatArithmetic.externalDeclarations]) h)),
              fun h => ?_⟩
      have hS := hCore.2.2 (hCont `Nat.shiftLeft
        (by simp [ResidentNatArithmetic.externalDeclarations]) h)
      exact ⟨Array.mem_append_right _ hS.1, Array.mem_append_right _ hS.2.1,
             Array.mem_append_right _ hS.2.2.1,
             Array.mem_append_left _ (Array.mem_append_right _ hS.2.2.2)⟩

/-- `.natArithmeticAvailable` either leaves `Nat.lor` (or `Nat.shiftLeft`) probe slots
unchanged or installs its helper and rewrites its probe slots directly (neither has a
call-site rewrite). -/
theorem natArith_outOfLine_step_installs {n : Name}
    (hDecl : n = ``Nat.lor ∨ n = ``Nat.shiftLeft)
    {m out : Fir.Wasm.Module} (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    Slots n n m.functions out.functions ∨
    ((if n == ``Nat.lor then ResidentNatArithmetic.lorFunction
      else ResidentNatArithmetic.shiftLeftFunction) ∈ out.functions ∧
     Slots n (ResidentNatArithmetic.externalName n) m.functions out.functions) := by
  unfold applyStep at ok; dsimp only at ok
  have run := CompiledAbi.mapError_ok ok
  unfold ResidentNatArithmetic.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at run
  | true =>
    simp only [hMem, ite_true] at run
    cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)).isEmpty with
    | true =>
      simp only [hEmpty, ite_true, Bind.bind, Except.bind, pure, Except.pure] at run
      cases run; exact .inl (.refl _ _)
    | false =>
      simp only [hEmpty, Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, rest⟩ := except_bind_ok run
      obtain ⟨_, _, rest⟩ := except_bind_ok rest
      obtain ⟨_, _, rest⟩ := except_bind_ok rest
      obtain ⟨fs, rewriteRun, finish⟩ := except_bind_ok rest
      cases finish
      set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)
      have hAway : ∀ x ∈ (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
          match rw.target with
          | .declaration d => present.contains d
          | .runtime _ => false), x.target ≠ .declaration n := by
        intro x hx
        have hM := (Array.mem_filter.mp hx).1
        simp only [ResidentNatArithmetic.callSiteRewrites, Array.mem_def,
          List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hDecl with rfl | rfl <;>
          (rcases hM with rfl | rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel))
      have hS1 := callSite_slots hAway (CompiledAbi.mapError_ok rewriteRun)
      cases hCont : present.contains n with
      | false =>
        left
        have hS2 : Slots n n fs
            (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          slots_map (slot_of_rewriter (natArith_rewriter present) (by
            rw [rewriteInstruction, hCont]; rfl))
        exact slots_append _ (slots_append _ (hS1.trans hS2))
      | true =>
        right
        have hCore := natArith_extFns_installs present
        have hS2 : Slots n (ResidentNatArithmetic.externalName n) fs
            (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          slots_map (slot_of_rewriter (natArith_rewriter present) (by
            rw [rewriteInstruction, hCont]; rfl))
        refine ⟨?_, slots_append _ (slots_append _ (hS1.trans hS2))⟩
        rcases hDecl with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte]
          exact Array.mem_append_right _ (hCore.2.1 hCont)
        · simp only [show (``Nat.shiftLeft == ``Nat.lor) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact Array.mem_append_right _ (hCore.2.2 hCont).1

end NatArithInstall

/-! ### 2C. `.numericAvailable`/`.numericStrict` + `.bigNumeric`: `Nat.add` and `Nat.sub` installation -/

section BigNumericInstall

/-- `.numericAvailable` and `.numericStrict` always install `ResidentNumeric.makeNaturalFunction`,
`ResidentNumeric.allocateOneLimbFunction`, and `ResidentNumeric.naturalSumFunction`. -/
theorem numeric_step_installs_core {s : ResidentLinker.Step}
    (hStep : s = .numericAvailable ∨ s = .numericStrict)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    ResidentNumeric.makeNaturalFunction ∈ out.functions ∧
    ResidentNumeric.allocateOneLimbFunction ∈ out.functions ∧
    ResidentNumeric.naturalSumFunction ∈ out.functions := by
  have hCheck : ∀ (res : Except ResidentNumeric.LinkError Fir.Wasm.Module),
      Post (fun o =>
        ResidentNumeric.makeNaturalFunction ∈ o.functions ∧
        ResidentNumeric.allocateOneLimbFunction ∈ o.functions ∧
        ResidentNumeric.naturalSumFunction ∈ o.functions) res →
      res = .ok out →
      ResidentNumeric.makeNaturalFunction ∈ out.functions ∧
      ResidentNumeric.allocateOneLimbFunction ∈ out.functions ∧
      ResidentNumeric.naturalSumFunction ∈ out.functions := fun _ hp h => hp out h
  rcases hStep with rfl | rfl
  · unfold applyStep at ok; dsimp only at ok
    refine hCheck _ ?_ (CompiledAbi.mapError_ok ok)
    unfold ResidentNumeric.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    repeat' with_reducible first
      | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
      | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
    all_goals
      exact ⟨Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions])),
             Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions])),
             Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions]))⟩
  · unfold applyStep at ok; dsimp only at ok
    refine hCheck _ ?_ (CompiledAbi.mapError_ok ok)
    unfold ResidentNumeric.internalize
    simp only [Bool.false_eq_true, ite_false]
    repeat' with_reducible first
      | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
      | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
    all_goals
      exact ⟨Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions])),
             Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions])),
             Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions]))⟩

/-- `.bigNumeric` unconditionally installs every `ResidentBigNumeric.internalFunctions`
and `ResidentBigNumeric.externalFunctions` entry, including `natAddFunction`, `natSubFunction`,
and all validation, limb-access, comparison, addition, subtraction, and allocation helpers. -/
theorem bigNumeric_step_installs_all {m out : Fir.Wasm.Module}
    (ok : applyStep false .bigNumeric m = .ok out) :
    (∀ f ∈ ResidentBigNumeric.internalFunctions, f ∈ out.functions) ∧
    (∀ f ∈ ResidentBigNumeric.externalFunctions, f ∈ out.functions) := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  unfold ResidentBigNumeric.internalize at ok'
  simp only [Bool.false_eq_true, ite_false] at ok'
  cases hA : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
      m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
  | false => simp [hA, Bind.bind, Except.bind] at ok'
  | true =>
    cases hM : (m.memory == some ResidentRuntime.residentMemory) with
    | false => simp [hA, hM, Bind.bind, Except.bind] at ok'
    | true =>
      simp only [hA, hM, ↓reduceIte, Bind.bind, Except.bind] at ok'
      obtain ⟨_, _, ok'⟩ := bind_ok ok'
      obtain ⟨_, _, ok'⟩ := bind_ok ok'
      obtain ⟨_, _, ok'⟩ := bind_ok ok'
      cases ok'
      exact ⟨fun f hf => Array.mem_append_left _ (Array.mem_append_right _ hf),
             fun f hf => Array.mem_append_right _ hf⟩

/-- `.bigNumeric` installs `natAddFunction` and `natSubFunction` plus all 15 BigNumeric
internal helpers used by the 7 `Nat` arithmetic/bitwise/shift/log2 operations. -/
theorem bigNumeric_step_installs_natArith_callees {m out : Fir.Wasm.Module}
    (ok : applyStep false .bigNumeric m = .ok out) :
    Has out.functions [
      ResidentBigNumeric.natAddFunction,
      ResidentBigNumeric.natSubFunction,
      ResidentBigNumeric.validateCommonFunction,
      ResidentBigNumeric.validateNaturalFunction,
      ResidentBigNumeric.naturalCountFunction,
      ResidentBigNumeric.naturalLowFunction,
      ResidentBigNumeric.naturalHighFunction,
      ResidentBigNumeric.magnitudeCountFunction,
      ResidentBigNumeric.magnitudeLowFunction,
      ResidentBigNumeric.magnitudeHighFunction,
      ResidentBigNumeric.allocateFunction,
      ResidentBigNumeric.compareAtFunction,
      ResidentBigNumeric.compareFunction,
      ResidentBigNumeric.sumCarryFromFunction,
      ResidentBigNumeric.writeSumFromFunction,
      ResidentBigNumeric.differenceScanFromFunction,
      ResidentBigNumeric.writeDifferenceFromFunction,
      ResidentBigNumeric.differenceLowFunction,
      ResidentBigNumeric.differenceHighFunction] := by
  obtain ⟨hInt, hExt⟩ := bigNumeric_step_installs_all ok
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hExt _ (by simp [ResidentBigNumeric.externalFunctions]), .refl _⟩
  · exact ⟨_, hExt _ (by simp [ResidentBigNumeric.externalFunctions]), .refl _⟩
  all_goals
    exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions,
      ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩

end BigNumericInstall

/-! ### 2D. Non-owning step `Slots` preservation for ALL 7 `Nat` arithmetic/bitwise/shift/log2 ops -/

section OtherStepSlots
open private internalizeSelected from Fir.Wasm.Emit.ResidentString
open private internalizeSelected checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentByteArray
open private getTag_slots_id isShared_slots_id getObjTagNat_slots_id readProj_slots_id
  closureProj_slots_id closureMatch_slots_id allocator_slots_id constructors_slots_id
  literals_slots_id partialApps_slots_id setters_slots_id tagSetters_slots_id
  inc_slots_id releases_slots_id scalarBox_slots_id numericStrict_slots_id
  numericAvailable_slots_id bigNumeric_slots_id natArith_slots_id fixedWidth_slots_id
  hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id arraysStrict_slots_id arraysTrustedStrict_slots_id
  arraysAvailable_slots_id arraysTrustedAvailable_slots_id natModStrict_slots_id
  natModAvailable_slots_id natShift_slots_id platform_slots_id usize_slots_id
  string_selected_slots byteArray_selected_slots not_contains_filter
  from FirTalos.Binary.LinkerStringRead

/-- Every non-owning, non-cache, non-tail `ResidentLinker.Step` preserves probe slots
`Slots n n` for any `n` among our 7 `Nat` operations (excluding the step(s) that own `n`). -/
theorem natArith_other_step_slots_id {n : Name} (hDecl : NatArithDecl n)
    {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoShift : (n = ``Nat.log2 ∨ n = ``Nat.shiftRight) → s ≠ .natShiftAvailable)
    (hNoArith : (n = ``Nat.land ∨ n = ``Nat.lor ∨ n = ``Nat.shiftLeft) → s ≠ .natArithmeticAvailable)
    (hNoNum : (n = ``Nat.add ∨ n = ``Nat.sub) → s ≠ .numericStrict ∧ s ≠ .numericAvailable)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions := by
  have hNonFlat : ∀ str : String, n ≠ .str .anonymous str := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ h; cases h)
  have hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotFW : n ∉ ResidentFixedWidth.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotHash : n ∉ ResidentHash.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotName : n ≠ ResidentName.declaration := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotFall : n ∉ ResidentFallback.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotFloat : n ∉ ResidentFloat.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotArr : n ∉ ResidentArray.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotArrAv : n ∉ ResidentArray.availableExternalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotMod : n ≠ ResidentNatMod.declaration := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotPlat : n ≠ ResidentPlatform.declaration := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotUSize : n ∉ ResidentUSize.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotStr : n ∉ ResidentString.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotStrAv : n ∉ ResidentString.availableExternalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hNotBA : n ∉ ResidentByteArray.externalDeclarations.toList := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentRuntime.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact callTarget_ne_of_beq_false (by decide +kernel)
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      (rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentUSize.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      (rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hPost : Post (fun y => Slots n n m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id hRtCS m)
    case isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
    case getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
    case readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
    case closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
    case closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
    case allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
    case constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
    case immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
    case setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
    case tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
    case increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
    case releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
    case scalarBoxesAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id hNotBox m _)
    case numericStrict =>
      have hNum : n ∉ ResidentNumeric.externalDeclarations.toList := by
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · exact ((hNoNum (.inl rfl)).1 rfl).elim
        · exact ((hNoNum (.inr rfl)).1 rfl).elim
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
      unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id hNum m)
    case numericAvailable =>
      have hNum : n ∉ ResidentNumeric.externalDeclarations.toList := by
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · exact ((hNoNum (.inl rfl)).2 rfl).elim
        · exact ((hNoNum (.inr rfl)).2 rfl).elim
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
      unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id hNum m)
    case bigNumeric =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id hNonFlat m)
    case natArithmeticAvailable =>
      have hArith : n ∉ ResidentNatArithmetic.externalDeclarations.toList := by
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact (hNoArith (.inl rfl) rfl).elim
        · exact (hNoArith (.inr (.inl rfl)) rfl).elim
        · exact (hNoArith (.inr (.inr rfl)) rfl).elim
        · decide +kernel
      have hArithCS : ∀ x ∈ ResidentNatArithmetic.callSiteRewrites.toList, x.target ≠ .declaration n := by
        intro x hx
        simp only [ResidentNatArithmetic.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
        · rcases hx with rfl | rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
        · rcases hx with rfl | rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
        · exact (hNoArith (.inl rfl) rfl).elim
        · exact (hNoArith (.inr (.inl rfl)) rfl).elim
        · exact (hNoArith (.inr (.inr rfl)) rfl).elim
        · rcases hx with rfl | rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
      unfold applyStep; dsimp only; exact HelperExports.transform_post (natArith_slots_id hArith hArithCS m)
    case fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id hNotFW m)
    case hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id hNotHash m)
    case nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id hNotName m)
    case fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id hNotFall m)
    case fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id hNotFall m)
    case floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id hNotFloat m)
    case floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id hNotFloat m)
    case arraysStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id hNotArr hArrCS m)
    case arraysTrustedStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id hNotArr hArrCS m)
    case arraysAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id hNotArrAv hArrCS m)
    case arraysTrustedAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id hNotArrAv hArrCS m)
    case natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id hNotMod m)
    case natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id hNotMod m)
    case natShiftAvailable =>
      have hSR : n ≠ ResidentNatShift.declaration := by
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hNoShift (.inl rfl) rfl).elim
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact (hNoShift (.inr rfl) rfl).elim
      have hL2 : n ≠ ResidentNatShift.log2Declaration := by
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hNoShift (.inl rfl) rfl).elim
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact (hNoShift (.inr rfl) rfl).elim
      have hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration n := by
        intro x hx
        simp only [ResidentNatShift.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hNoShift (.inl rfl) rfl).elim
        · exact callTarget_ne_of_beq_false (by decide +kernel)
        · exact callTarget_ne_of_beq_false (by decide +kernel)
        · exact callTarget_ne_of_beq_false (by decide +kernel)
        · exact callTarget_ne_of_beq_false (by decide +kernel)
        · exact callTarget_ne_of_beq_false (by decide +kernel)
        · exact (hNoShift (.inr rfl) rfl).elim
      unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id hSR hL2 hShiftCS m)
    case platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id hNotPlat m)
    case usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id hNotUSize hUSizeCS m)
    case stringOperations =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hSl := string_selected_slots (n := n) hNotBox m ResidentString.externalDeclarations y
        (CompiledAbi.mapError_ok hy)
      have hF : ResidentString.externalDeclarations.contains n = false := by
        cases hC : ResidentString.externalDeclarations.contains n with
        | false => rfl
        | true => exact (hNotStr (Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hC))).elim
      rw [hF] at hSl; exact hSl
    case stringOperationsAvailable =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentString.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · have hSl := string_selected_slots (n := n) hNotBox m _ y hy'
        rw [not_contains_filter hNotStrAv] at hSl; exact hSl
    case byteArraysAvailable =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots n n m.functions mid.functions ∧
            internalizeSelected mid ds checkedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := n) mid ds checkedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl
        exact hMid.trans hSl
    case byteArraysTrustedAvailable =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailableTrusted at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots n n m.functions mid.functions ∧
            internalizeSelected mid ds trustedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := n) mid ds trustedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl
        exact hMid.trans hSl
  exact hPost out ok

/-- Specialization of `natArith_other_step_slots_id` for `Nat.log2`: every step
other than `.natShiftAvailable`, `.cacheSets`, and tail-call steps preserves
`Slots ``Nat.log2 ``Nat.log2`. -/
theorem natLog2_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoShift : s ≠ .natShiftAvailable)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots ``Nat.log2 ``Nat.log2 m.functions out.functions :=
  natArith_other_step_slots_id (.inl rfl) hNoCache hNoTail
    (fun _ => hNoShift)
    (fun h => by rcases h with h | h | h <;> exact absurd h (by decide))
    (fun h => by rcases h with h | h <;> exact absurd h (by decide)) ok

/-- Specialization for `Nat.lor`: every step other than `.natArithmeticAvailable`,
`.cacheSets`, and tail-call steps preserves `Slots ``Nat.lor ``Nat.lor`. -/
theorem natLor_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoArith : s ≠ .natArithmeticAvailable)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots ``Nat.lor ``Nat.lor m.functions out.functions :=
  natArith_other_step_slots_id (.inr (.inr (.inr (.inr (.inl rfl))))) hNoCache hNoTail
    (fun h => by rcases h with h | h <;> exact absurd h (by decide))
    (fun _ => hNoArith)
    (fun h => by rcases h with h | h <;> exact absurd h (by decide)) ok

/-- Specialization for `Nat.shiftLeft`: every step other than `.natArithmeticAvailable`,
`.cacheSets`, and tail-call steps preserves `Slots ``Nat.shiftLeft ``Nat.shiftLeft`. -/
theorem natShiftLeft_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoArith : s ≠ .natArithmeticAvailable)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots ``Nat.shiftLeft ``Nat.shiftLeft m.functions out.functions :=
  natArith_other_step_slots_id (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) hNoCache hNoTail
    (fun h => by rcases h with h | h <;> exact absurd h (by decide))
    (fun _ => hNoArith)
    (fun h => by rcases h with h | h <;> exact absurd h (by decide)) ok

end OtherStepSlots

end LinkerShipping

/-! ## Section 3: Shared `Mirrors` + `HostedStoreRel` Natural Infrastructure -/

section SharedNaturalInfra

open FirTalos.Concrete.ResidentBigNumeric
open FirTalos.Concrete.ResidentNat

/-! ### 3A. `CanonicalNaturalHeap`, `CanonicalNatLiveCall`, and `Mirrors` transport -/

/-- Every live heap-backed `.natural n` cell in `h` satisfies the canonical
`NaturalValidatorAdmission` required by `ResidentBigNumeric.validateNaturalFunction`.
Holds vacuously on the empty heap `#[]` and is preserved by every `allocateNatural`
and every `PrefixExtension`. -/
def CanonicalNaturalHeap (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap) : Prop :=
  ∀ l c a hdr, h[l]? = some c → c.live = true → am l = some a →
    s.readLiveHeader a = .ok hdr →
    ∀ n, c.object = .natural n → NaturalValidatorAdmission s a n hdr

theorem canonicalNaturalHeap_initial :
    CanonicalNaturalHeap #[] MemoryState.initial AddrMap.empty := by
  intro _ _ _ _ hAt; simp at hAt

private theorem readUInt64_of_bytes_eq {m1 m2 : LinearMemory} {off : Nat} {v : UInt64}
    (hRead : m1.readUInt64 off = .ok v)
    (hBytes : ∀ i, off ≤ i → i < off + 8 → m2.readByte i = m1.readByte i) :
    m2.readUInt64 off = .ok v := by
  have hU32 : ∀ {base : Nat} {w : UInt32},
      m1.readUInt32 base = .ok w →
      (∀ i, base ≤ i → i < base + 4 → m2.readByte i = m1.readByte i) →
      m2.readUInt32 base = .ok w := by
    intro base w hr hb
    unfold LinearMemory.readUInt32 at hr ⊢
    rw [hb base (by omega) (by omega), hb (base + 1) (by omega) (by omega),
      hb (base + 2) (by omega) (by omega), hb (base + 3) (by omega) (by omega)]
    exact hr
  unfold LinearMemory.readUInt64 at hRead ⊢
  cases hLo : m1.readUInt32 off with
  | error e => rw [hLo] at hRead; cases hRead
  | ok lo =>
    rw [hLo] at hRead
    simp only [Bind.bind, Except.bind] at hRead
    cases hHi : m1.readUInt32 (off + 4) with
    | error e => rw [hHi] at hRead; cases hRead
    | ok hi =>
      rw [hHi] at hRead
      rw [hU32 hLo (fun i h1 h2 => hBytes i h1 (by omega)),
        hU32 hHi (fun i h1 h2 => hBytes i (by omega) (by omega))]
      exact hRead

/-- `CanonicalNaturalHeap` transports across `Mirrors start s t` on every live `.natural` cell. -/
theorem CanonicalNaturalHeap.mirrors {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat}
    (view : Mirrors start s t) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) (canon : CanonicalNaturalHeap h s am) :
    CanonicalNaturalHeap h t am := by
  intro l c a hdr atCell alive map readT n hNat
  obtain ⟨a', map', _, hdrS, readS, _, _, _⟩ := rel.live l c atCell alive
  cases map.symm.trans map'
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s a hdrS readS
  have hLeast := hFacts.2.2.2.1
  have hBytesRange : ∀ off, a.value ≤ off → off < a.value + hdrS.allocationBytes.toNat →
      t.memory.readByte off = s.memory.readByte off := fun off lo hi =>
    readByte_of_get (view.bytes off (view.own free atCell alive map readS lo hi)
      (by have := hFacts.2.2.2.2.2; omega))
      (by have := hFacts.2.2.2.2.2; omega)
  have hHdrBytes : ∀ off, a.value ≤ off → off < a.value + headerBytes →
      t.memory.readByte off = s.memory.readByte off :=
    fun off lo hi => hBytesRange off lo (by omega)
  have hSame := readLiveHeader_of_bytes_eq view.size readS hHdrBytes
  cases hSame.symm.trans readT
  have hAdm := canon l c a hdr atCell alive map readS n hNat
  refine {
    headerRead := readT
    rawHeader := exactWords_of_bytes_eq hAdm.rawHeader hHdrBytes
    addressBase := hAdm.addressBase
    headerKind := hAdm.headerKind
    marker := hAdm.marker
    limbCount := hAdm.limbCount
    reserved2 := hAdm.reserved2
    reserved3 := hAdm.reserved3
    allocationBytes := hAdm.allocationBytes
    limbAt := fun offset limb hAt => by
      have hOffLt := (List.getElem?_eq_some_iff.mp hAt).1
      have hAlloc := hAdm.allocationBytes
      exact readUInt64_of_bytes_eq (hAdm.limbAt offset limb hAt) (fun i h1 h2 =>
        hBytesRange i (by omega) (by simp only [naturalLimbBytes] at h1 h2 hAlloc ⊢; omega))
    heapBacked := hAdm.heapBacked
    ownership := hAdm.ownership
    extent := by rw [view.cursor]; exact hAdm.extent }

/-- Live source arguments together with canonical heap-`Natural` admissions
(`CanonicalNaturalHeap`), needed by arbitrary-limb `ResidentBigNumeric` validators. -/
def CanonicalNatLiveCall (m : Spec.Module) (tables : ClosureTables) (n : Name)
    (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
    n = q.name ∧ q.wellFormed m ∧ LiveArgs h q.args ∧
    MemRel true tables h s am ∧ CanonicalNaturalHeap h s am ∧
    TraceRel (SpecValueRel am) args q.args

/-- Target oracle guarded by `CanonicalNatLiveCall`. -/
noncomputable def canonicalNatLiveTarget (m : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) : TargetOracle := by
  classical
  exact fun n args s w =>
    if CanonicalNatLiveCall m tables n args s then tgt n args s w
    else .refuse "no related canonical-natural live arguments"

theorem CanonicalNatLiveCall.toLiveCall {m : Spec.Module} {tables : ClosureTables}
    {n : Name} {args : Array ConcreteValue} {s : MemoryState}
    (h : CanonicalNatLiveCall m tables n args s) : LiveCall m tables n args s := by
  obtain ⟨q, hp, am, rfl, wf, live, mem, _, vals⟩ := h
  exact ⟨q, hp, am, rfl, wf, live, mem, vals⟩

theorem call_of_canonicalNatLive {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (canonicalNatLiveTarget m tables tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
      by_cases pass : CanonicalNatLiveCall m tables req.name
          (req.args.map ConcreteValue.ofLaneValue) rt.heap
      · simpa only [hostedServices, panic, ExternalOracleReply, canonicalNatLiveTarget, pass,
          ↓reduceIte] using ok
      · simp [hostedServices, panic, ExternalOracleReply, canonicalNatLiveTarget, pass] at ok

theorem canonicalNatLive_cursorGrow {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {Ext : Name → Prop}
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (canonicalNatLiveTarget m tables tgt)) := by
  intro req rt resp member ok
  exact grows member (call_of_canonicalNatLive ok)

theorem canonicalNatLive_observe_none {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {e : ConcreteExternalEvent}
    (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (canonicalNatLiveTarget m tables tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
      by_cases pass : CanonicalNatLiveCall m tables e.name
          (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
      · simpa only [hostedServices, panic, canonicalNatLiveTarget, pass, ↓reduceIte] using silent
      · simp [hostedServices, panic, canonicalNatLiveTarget, pass]

theorem canonicalNatLive_of_return {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {a a' : Store Host} {op : ExternalOperation} {kind : AbiKind}
    {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (canonicalNatLiveTarget m tables tgt))
    (ordinary : op.isPanicCore = false)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    CanonicalNatLiveCall m tables op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
      a.host.runtime.heap := by
  by_contra bad
  have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
      a.host.runtime =
      .error (.source (.externalFailure op.name "no related canonical-natural live arguments")) := by
    rw [pinned]
    simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
      ↓reduceIte, ExternalOracleReply, canonicalNatLiveTarget, bad]
  simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, refused, trap] at ran

/-! ### 3B. Unified `NaturalRep` operand relation (immediate or canonical arbitrary-limb heap) -/

/-- Unified physical representation of a `Nat` operand `n` in resident memory `t`:
either a tagged immediate word (`n ≤ maxImmediatePayload`, odd low bit) or a
canonical arbitrary-limb heap `Natural` object satisfying `NaturalValidatorAdmission`
(even low bit). -/
inductive NaturalRep (t : MemoryState) (word : Word32) (n : Nat) : Prop where
  | immediate (hFits : n ≤ maxImmediatePayload) (hWord : word = Word32.encodeImmediate n hFits)
  | heap (hdr : Header) (hAdm : NaturalValidatorAdmission t word n hdr)

theorem NaturalRep.immediate_lowBit {w : Word32} {n : Nat}
    (hFits : n ≤ maxImmediatePayload) (hW : w = Word32.encodeImmediate n hFits) :
    (1 : UInt32) &&& UInt32.ofNat w.value = 1 := by
  subst hW
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, Word32.encodeImmediate_uint32_toNat]
  change 1 &&& (n * 2 + 1) = 1
  rw [Nat.and_comm, Nat.and_one_is_mod]
  omega

theorem NaturalRep.immediate_shr1 {n : Nat} (hFits : n ≤ maxImmediatePayload) :
    UInt32.ofNat (Word32.encodeImmediate n hFits).value >>> (1 : UInt32) = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, Word32.encodeImmediate_uint32_toNat]
  have hLt : n < UInt32.size := by
    unfold maxImmediatePayload at hFits; simp [UInt32.size]; omega
  rw [UInt32.toNat_ofNat_of_lt' hLt]
  have h1 : (1 : UInt32).toNat % 32 = 1 := rfl
  rw [h1, Nat.shiftRight_eq_div_pow]
  omega

theorem NaturalRep.immediate_naturalLimbs {n : Nat} (hFits : n ≤ maxImmediatePayload) :
    naturalLimbs n = [UInt64.ofNat n] := by
  rw [naturalLimbs]
  have hLt : n < UInt64.size := by
    unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
  simp [hLt]

/-- Recover `NaturalRep t w n` from `SpecValueRel` + `CanonicalNaturalHeap` + `Mirrors`,
matching either an immediate tagged `Nat` or a live heap `.natural n`. -/
theorem naturalRep_of_specValueRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat} {w : Word32} {v : Spec.Value .bits32}
    {n : Nat}
    (view : Mirrors start s t) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) (canon : CanonicalNaturalHeap h s am)
    (hVal : SpecValueRel am (.word32 w) v)
    (hLive : LiveValue h v)
    (hDec : (∃ hb, v = .object (.tagged n hb)) ∨
      (∃ l c, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .natural n)) :
    NaturalRep t w n := by
  rcases hDec with ⟨hb, rfl⟩ | ⟨l, c, rfl, hAt, hNat⟩
  · cases hVal with
    | tagged _ hFits => exact .immediate hFits rfl
  · cases hVal with
    | heap _ _ hMap _ =>
      have hAlive : c.live = true := by
        obtain ⟨c', hAt', hL'⟩ := hLive l rfl
        cases hAt.symm.trans hAt'
        exact hL'
      have hCanonT := canon.mirrors view rel free
      obtain ⟨a', hMap', _, hdrS, hReadS, _, _, _⟩ := rel.live l c hAt hAlive
      cases hMap.symm.trans hMap'
      have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s w hdrS hReadS
      have hLeast := hFacts.2.2.2.1
      have hHdrBytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
          t.memory.readByte off = s.memory.readByte off := fun off lo hi =>
        readByte_of_get (view.bytes off (view.own free hAt hAlive hMap hReadS lo (by omega))
          (by have := hFacts.2.2.2.2.2; omega))
          (by have := hFacts.2.2.2.2.2; omega)
      have hReadT := readLiveHeader_of_bytes_eq view.size hReadS hHdrBytes
      exact .heap hdrS (hCanonT l c w hdrS hAt hAlive hMap hReadT n hNat)

/-! ### 3C. Unified core helper runners (`validateNatural`, `naturalCount`, `naturalLow`, `naturalHigh`, `makeNatural`) -/

/-- Immediate branch of `ResidentBigNumeric.validateNaturalFunction`: returns immediately
with zero memory accesses when `1 &&& word = 1`. -/
theorem terminatesWith_validateNatural_immediate
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {validateNaturalTarget : Wasm.Function}
    {validateNaturalIndex validateCommonIndex naturalLowIndex naturalHighIndex : Nat}
    {store : Wasm.Store host} {word : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sourceModule
      ResidentBigNumeric.validateNaturalFunction = .ok validateNaturalTarget)
    (validateCommonFound : FirTalos.callIndex? sourceModule
      (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIndex)
    (naturalLowFound : FirTalos.callIndex? sourceModule
      (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIndex)
    (naturalHighFound : FirTalos.callIndex? sourceModule
      (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIndex)
    (notImport : module.imports[validateNaturalIndex]? = none)
    (installed : module.funcs[validateNaturalIndex - module.imports.length]? =
      some validateNaturalTarget)
    (immediate : 1 &&& word = 1) :
    Wasm.TerminatesWith env module validateNaturalIndex store
      ([.i32 word] ++ tail)
      (fun final values => final = store ∧ values = tail) := by
  have signature := FirTalos.Correctness.function_preserves_signature adapted
  rcases signature with ⟨paramsEq, _, resultsEq⟩
  have body := adaptedValidateNaturalFunction_body adapted
    validateCommonFound naturalLowFound naturalHighFound
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport installed
  rw [body]
  let arguments := [.i32 word] ++ tail
  let entry := validateNaturalTarget.toLocals
    (arguments.take validateNaturalTarget.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 word) := by
    simp [entry, arguments, Wasm.Function.toLocals,
      Wasm.Function.numParams, paramsEq, validateNaturalFunction_params]
  have hWp : Wasm.wp module (validateNaturalProgram validateCommonIndex naturalLowIndex
      naturalHighIndex ++ FirTalos.functionTerminal sourceModule
        ResidentBigNumeric.validateNaturalFunction)
      (FirTalos.Correctness.FunctionBodyPost validateNaturalTarget arguments
        (fun final values => final = store ∧ values = tail))
      store { entry with values := [] } env := by
    unfold validateNaturalProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 word) from valueLocal,
      Wasm.wp_const_cons, Wasm.wp_and_cons, immediate]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, arguments,
      Wasm.Function.numParams, paramsEq, resultsEq,
      validateNaturalFunction_params, validateNaturalFunction_results]
  simpa [entry, arguments, Wasm.Function.toLocals] using hWp

/-- Immediate branch of `ResidentBigNumeric.naturalLowFunction` / `naturalHighFunction`:
at index 0 returns `word >>> 1` (low) or `0` (high); at any index `≠ 0` returns `0`. -/
theorem terminatesWith_naturalLimb_immediate
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {part : NaturalLimbPart} {store : Wasm.Store host}
    {word index : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sourceModule (sourceFunction part) = .ok targetFunction)
    (notImport : module.imports[functionIndex]? = none)
    (installed : module.funcs[functionIndex - module.imports.length]? = some targetFunction)
    (immediate : 1 &&& word = 1) :
    Wasm.TerminatesWith env module functionIndex store
      ([.i32 index, .i32 word] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (if index = 0 then match part with
          | .low => word >>> 1
          | .high => 0
          else 0) :: tail) := by
  cases part with
  | low =>
    have signature := FirTalos.Correctness.function_preserves_signature adapted
    rcases signature with ⟨paramsEq, _, resultsEq⟩
    have body := adaptedSourceFunction_body adapted
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport installed
    rw [body]
    let arguments := [.i32 index, .i32 word] ++ tail
    let entry := targetFunction.toLocals (arguments.take targetFunction.numParams).reverse
    have valueLocal : entry.get 0 = some (.i32 word) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq, sourceFunction_params]
    have indexLocal : entry.get 1 = some (.i32 index) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq, sourceFunction_params]
    have hWp : Wasm.wp module (naturalLimbProgram .low ++ FirTalos.functionTerminal sourceModule (sourceFunction .low))
        (FirTalos.Correctness.FunctionBodyPost targetFunction arguments
          (fun final values => final = store ∧ values = .i32 (if index = 0 then word >>> 1 else 0) :: tail))
        store { entry with values := [] } env := by
      unfold naturalLimbProgram
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 word) from valueLocal,
        Wasm.wp_const_cons, Wasm.wp_and_cons, immediate]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 index) from indexLocal,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hZ : index = 0
      · subst hZ
        simp only [↓reduceIte, ite_eq_left (by decide : (1 : UInt32) ≠ 0), immediateLimbProgram,
          Wasm.wp_localGet_cons,
          show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 word) from valueLocal,
          Wasm.wp_const_cons, Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
          paramsEq, resultsEq, sourceFunction_params, sourceFunction_results]
      · simp only [ite_eq_right hZ, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
          Wasm.wp_const_cons, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
          paramsEq, resultsEq, sourceFunction_params, sourceFunction_results]
    simpa [entry, arguments, Wasm.Function.toLocals] using hWp
  | high =>
    have signature := FirTalos.Correctness.function_preserves_signature adapted
    rcases signature with ⟨paramsEq, _, resultsEq⟩
    have body := adaptedSourceFunction_body adapted
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport installed
    rw [body]
    let arguments := [.i32 index, .i32 word] ++ tail
    let entry := targetFunction.toLocals (arguments.take targetFunction.numParams).reverse
    have valueLocal : entry.get 0 = some (.i32 word) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq, sourceFunction_params]
    have indexLocal : entry.get 1 = some (.i32 index) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq, sourceFunction_params]
    have hWp : Wasm.wp module (naturalLimbProgram .high ++ FirTalos.functionTerminal sourceModule (sourceFunction .high))
        (FirTalos.Correctness.FunctionBodyPost targetFunction arguments
          (fun final values => final = store ∧ values = .i32 (if index = 0 then 0 else 0) :: tail))
        store { entry with values := [] } env := by
      unfold naturalLimbProgram
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 word) from valueLocal,
        Wasm.wp_const_cons, Wasm.wp_and_cons, immediate]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 index) from indexLocal,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hZ : index = 0
      · subst hZ
        simp only [↓reduceIte, ite_eq_left (by decide : (1 : UInt32) ≠ 0), immediateLimbProgram,
          Wasm.wp_const_cons, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
          paramsEq, resultsEq, sourceFunction_params, sourceFunction_results]
      · simp only [ite_eq_right hZ, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
          Wasm.wp_const_cons, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
          paramsEq, resultsEq, sourceFunction_params, sourceFunction_results]
    simpa [entry, arguments, Wasm.Function.toLocals] using hWp

/-- `FirTalos.findFVar?` depends only on the `FVarId` keys of bindings. -/
private theorem findFVar?_eq_of_map_fst {bs1 bs2 : List (FVarId × AbiKind)} (x : FVarId)
    (h : bs1.map Prod.fst = bs2.map Prod.fst) :
    FirTalos.findFVar? bs1 x = FirTalos.findFVar? bs2 x := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p ps ih =>
    cases bs2 with
    | nil => simp at h
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [FirTalos.findFVar?, h.1, ih h.2]

/-- `FirTalos.instruction` and `FirTalos.instructions` depend on `fn` only through
`fn.params.map Prod.fst` and `fn.locals.map Prod.fst`, so `Same f g` yields identical
instruction adaptation. -/
private theorem instruction_eq_of_same {sm : Fir.Wasm.Module} {f g : Fir.Wasm.Function}
    (same : Same f g) :
    (∀ labels inst, FirTalos.instruction sm g labels inst = FirTalos.instruction sm f labels inst) ∧
    (∀ labels insts, FirTalos.instructions sm g labels insts = FirTalos.instructions sm f labels insts) := by
  have hFst : (g.params.toList ++ g.locals.toList).map Prod.fst =
      (f.params.toList ++ f.locals.toList).map Prod.fst := by
    rw [same.params, List.map_append, List.map_append]
    congr 1
    have hS := congrArg (List.map Prod.fst) same.locals
    simpa [FirTalos.Linker.slots, List.map_map, Function.comp_def] using hS
  have hFind : ∀ x, FirTalos.findFVar? (g.params.toList ++ g.locals.toList) x =
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) x :=
    fun x => findFVar?_eq_of_map_fst x hFst
  have hMutual : ∀ (n : Nat),
      (∀ inst, sizeOf inst ≤ n → ∀ labels,
        FirTalos.instruction sm g labels inst = FirTalos.instruction sm f labels inst) ∧
      (∀ insts, sizeOf insts ≤ n → ∀ labels,
        FirTalos.instructions sm g labels insts = FirTalos.instructions sm f labels insts) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun inst h => by cases inst <;> simp at h, fun insts h => by cases insts <;> simp at h⟩
    | succ k ih =>
      refine ⟨fun inst hSz labels => ?_, fun insts hSz labels => ?_⟩
      · cases inst with
        | localGet x => simp [FirTalos.instruction, hFind x]
        | localGetObject x => simp [FirTalos.instruction, hFind x]
        | localSet x => simp [FirTalos.instruction, hFind x]
        | block lbl body =>
          have hSub : sizeOf body ≤ k := by simp at hSz; omega
          simp [FirTalos.instruction, ih.2 body hSub]
        | loop lbl body =>
          have hSub : sizeOf body ≤ k := by simp at hSz; omega
          simp [FirTalos.instruction, ih.2 body hSub]
        | ifElse a b =>
          have hSubA : sizeOf a ≤ k := by simp at hSz; omega
          have hSubB : sizeOf b ≤ k := by simp at hSz; omega
          simp [FirTalos.instruction, ih.2 a hSubA, ih.2 b hSubB]
        | _ => simp [FirTalos.instruction]
      · cases insts with
        | nil => simp [FirTalos.instructions]
        | cons hd tl =>
          have hSubH : sizeOf hd ≤ k := by simp at hSz; omega
          have hSubT : sizeOf tl ≤ k := by simp at hSz; omega
          simp [FirTalos.instructions, ih.1 hd hSubH, ih.2 tl hSubT]
  exact ⟨fun labels inst => (hMutual (sizeOf inst)).1 inst (Nat.le_refl _) labels,
         fun labels insts => (hMutual (sizeOf insts)).2 insts (Nat.le_refl _) labels⟩

/-- For any `Same f g`, adapting `g` yields the exact same params, locals, results, and
prefix instructions as `f`, up to an unreachable `functionTerminal` suffix. -/
theorem function_decomp_of_same {sm : Fir.Wasm.Module} {f g : Fir.Wasm.Function}
    {adapted : Wasm.Function} {prog : Wasm.Program}
    (same : Same f g)
    (hAdapt : FirTalos.function sm g = .ok adapted)
    (hProg : FirTalos.instructions sm f [] f.body = .ok prog) :
    adapted.params = f.params.toList.map (fun b => FirTalos.abiKind b.2) ∧
    adapted.locals = f.locals.toList.map (fun b => FirTalos.abiKind b.2) ∧
    adapted.results = f.results.toList.map FirTalos.abiKind ∧
    adapted.body = prog ++ FirTalos.functionTerminal sm g := by
  have hLocVal : g.locals.toList.map (fun b => FirTalos.abiKind b.2) =
      f.locals.toList.map (fun b => FirTalos.abiKind b.2) := by
    have hS := congrArg (List.map (fun p : FVarId × Fir.Wasm.ValueType => FirTalos.valueType p.2))
      same.locals
    simpa [FirTalos.Linker.slots, FirTalos.abiKind, List.map_map, Function.comp_def] using hS
  have hInst := (instruction_eq_of_same (sm := sm) same).2 [] f.body
  unfold FirTalos.function at hAdapt
  rw [same.params, same.results, same.body, hInst, hProg, hLocVal] at hAdapt
  simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapt
  subst adapted
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- When `f` ends with `.ret`, `Same f g` preserves `FirTalos.function sm` identically
(since `functionTerminal` is `[]` for both `f` and `g`). -/
theorem function_eq_of_same_ret {sm : Fir.Wasm.Module} {f g : Fir.Wasm.Function}
    (same : Same f g) (hRet : f.body.getLast? = some .ret) :
    FirTalos.function sm g = FirTalos.function sm f := by
  have hLocVal : g.locals.toList.map (fun b => FirTalos.abiKind b.2) =
      f.locals.toList.map (fun b => FirTalos.abiKind b.2) := by
    have hS := congrArg (List.map (fun p : FVarId × Fir.Wasm.ValueType => FirTalos.valueType p.2))
      same.locals
    simpa [FirTalos.Linker.slots, FirTalos.abiKind, List.map_map, Function.comp_def] using hS
  have hTermEmpty : ∀ h : Fir.Wasm.Function, h.body = f.body → FirTalos.functionTerminal sm h = [] := by
    intro h hb
    unfold FirTalos.functionTerminal
    rw [hb]; dsimp only
    cases Fir.Wasm.checkInstructions _ (some []) f.body with
    | error _ => rfl
    | ok flow =>
      cases flow.fallthrough.isNone <;> simp [hRet]
  have hInst := (instruction_eq_of_same (sm := sm) same).2 [] f.body
  unfold FirTalos.function
  rw [same.params, same.results, same.body, hInst, hLocVal,
    hTermEmpty g same.body, hTermEmpty f rfl]

/-- `Same`-aware wrapper for `ResidentBigNumeric.validateNaturalFunction` (both immediate
and canonical heap `Natural`s), independent of the unreachable `functionTerminal` suffix. -/
theorem terminatesWith_validateNatural_of_same
    {host : Type} {sourceModule : Fir.Wasm.Module} {module : Wasm.Module}
    {env : Wasm.HostEnv host}
    {validateNaturalActual validateCommonTarget naturalLowActual naturalHighActual : Fir.Wasm.Function}
    {validateNaturalTarget validateCommonFn naturalLowTarget naturalHighTarget : Wasm.Function}
    {validateNaturalIndex validateCommonIndex naturalLowIndex naturalHighIndex : Nat}
    {heap : MemoryState} {store : Wasm.Store host}
    {word : Word32} {value : Nat} {tail : List Wasm.Value}
    (hVNSame : Same ResidentBigNumeric.validateNaturalFunction validateNaturalActual)
    (hVNAdapted : FirTalos.function sourceModule validateNaturalActual = .ok validateNaturalTarget)
    (hVCFound : FirTalos.callIndex? sourceModule (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIndex)
    (hNLFound : FirTalos.callIndex? sourceModule (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIndex)
    (hNHFound : FirTalos.callIndex? sourceModule (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIndex)
    (hVNNotImp : module.imports[validateNaturalIndex]? = none)
    (hVNAt : module.funcs[validateNaturalIndex - module.imports.length]? = some validateNaturalTarget)
    (hVCSame : Same ResidentBigNumeric.validateCommonFunction validateCommonTarget)
    (hVCAdapted : FirTalos.function sourceModule validateCommonTarget = .ok validateCommonFn)
    (hVCNotImp : module.imports[validateCommonIndex]? = none)
    (hVCAt : module.funcs[validateCommonIndex - module.imports.length]? = some validateCommonFn)
    (hNLSame : Same ResidentBigNumeric.naturalLowFunction naturalLowActual)
    (hNLAdapted : FirTalos.function sourceModule naturalLowActual = .ok naturalLowTarget)
    (hNLNotImp : module.imports[naturalLowIndex]? = none)
    (hNLAt : module.funcs[naturalLowIndex - module.imports.length]? = some naturalLowTarget)
    (hNHSame : Same ResidentBigNumeric.naturalHighFunction naturalHighActual)
    (hNHAdapted : FirTalos.function sourceModule naturalHighActual = .ok naturalHighTarget)
    (hNHNotImp : module.imports[naturalHighIndex]? = none)
    (hNHAt : module.funcs[naturalHighIndex - module.imports.length]? = some naturalHighTarget)
    (hMem : ResidentMemoryRel heap store.mem)
    (hRep : NaturalRep heap word value) :
    Wasm.TerminatesWith env module validateNaturalIndex store
      ([.i32 (UInt32.ofNat word.value)] ++ tail)
      (fun final values => final = store ∧ values = tail) := by
  have hVNDecomp := function_decomp_of_same hVNSame hVNAdapted
    (instructions_validateNaturalFunction hVCFound hNLFound hNHFound)
  rcases hVNDecomp with ⟨hVNParams, hVNLocals, hVNResults, hVNBody⟩
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hVNNotImp hVNAt
  rw [hVNBody]
  let w32 := UInt32.ofNat word.value
  let arguments := [.i32 w32] ++ tail
  let entry := validateNaturalTarget.toLocals (arguments.take validateNaturalTarget.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 w32) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hVNParams,
      validateNaturalFunction_params]
  have hPost : FirTalos.Correctness.FunctionBodyPost validateNaturalTarget arguments
      (fun final values => final = store ∧ values = tail) (.Return store []) := by
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
      hVNParams, hVNResults, validateNaturalFunction_params, validateNaturalFunction_results]
  cases hRep with
  | immediate hFits hW =>
    have hLowBit : (1 : UInt32) &&& w32 = 1 := NaturalRep.immediate_lowBit hFits hW
    have hWp : Wasm.wp module (validateNaturalProgram validateCommonIndex naturalLowIndex
        naturalHighIndex ++ FirTalos.functionTerminal sourceModule validateNaturalActual)
        (FirTalos.Correctness.FunctionBodyPost validateNaturalTarget arguments
          (fun final values => final = store ∧ values = tail))
        store { entry with values := [] } env := by
      unfold validateNaturalProgram
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w32) from valueLocal,
        Wasm.wp_const_cons, Wasm.wp_and_cons, hLowBit]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_ret_cons]
      exact hPost
    simpa [entry, arguments, Wasm.Function.toLocals] using hWp
  | heap hdr hAdm =>
    have hVCAdaptOrig : FirTalos.function sourceModule ResidentBigNumeric.validateCommonFunction = .ok validateCommonFn := by
      rwa [function_eq_of_same_ret hVCSame rfl] at hVCAdapted
    have hLimbSame : ∀ (part : NaturalLimbPart) (fnActual : Fir.Wasm.Function) (fnTarget : Wasm.Function)
        (fnIdx : Nat) (index result : UInt32) (t' : List Wasm.Value),
        Same (sourceFunction part) fnActual →
        FirTalos.function sourceModule fnActual = .ok fnTarget →
        module.imports[fnIdx]? = none →
        module.funcs[fnIdx - module.imports.length]? = some fnTarget →
        1 &&& w32 = 0 →
        ¬((ResidentPrimitives.scale8Word index + (UInt32.ofNat headerBytes + w32)).toNat +
          (byteOffset part).toNat + 4 > store.mem.pages * 65536) →
        store.mem.read32 (ResidentPrimitives.scale8Word index + (UInt32.ofNat headerBytes + w32) +
          byteOffset part) = result →
        Wasm.TerminatesWith env module fnIdx store ([.i32 index, .i32 w32] ++ t')
          (fun final values => final = store ∧ values = .i32 result :: t') := by
      intro part fnActual fnTarget fnIdx index result t' hS hA hNI hAt hNotImm hInB hRd
      have hD := function_decomp_of_same hS hA (instructions_sourceFunction (part := part))
      rcases hD with ⟨hP, hL, hR, hB⟩
      apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNI hAt
      rw [hB]
      let args' := [.i32 index, .i32 w32] ++ t'
      let ent := fnTarget.toLocals (args'.take fnTarget.numParams).reverse
      have vLoc : ent.get 0 = some (.i32 w32) := by
        simp [ent, args', Wasm.Function.toLocals, Wasm.Function.numParams, hP, sourceFunction_params]
      have iLoc : ent.get 1 = some (.i32 index) := by
        simp [ent, args', Wasm.Function.toLocals, Wasm.Function.numParams, hP, sourceFunction_params]
      have lLen : ent.params.length + ent.locals.length = 3 := by
        simp [ent, args', Wasm.Function.toLocals, Wasm.Function.numParams, hP, hL,
          sourceFunction_params, sourceFunction_locals]
      obtain ⟨a1, s1⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { ent with values := [.i32 (index + index)] })
        (value := .i32 (index + index)) (index := 2) (by dsimp only; omega)
      have l1 := FirTalos.Correctness.locals_lengths_of_set? s1
      dsimp only at l1
      obtain ⟨a2, s2⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { a1 with values := [.i32 (index + index + (index + index))] })
        (value := .i32 (index + index + (index + index))) (index := 2) (by dsimp only; omega)
      have l2 := FirTalos.Correctness.locals_lengths_of_set? s2
      dsimp only at l2
      obtain ⟨a3, s3⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { a2 with values := [.i32 (ResidentPrimitives.scale8Word index)] })
        (value := .i32 (ResidentPrimitives.scale8Word index)) (index := 2) (by dsimp only; omega)
      have hRet : FirTalos.Correctness.FunctionBodyPost fnTarget args'
          (fun final values => final = store ∧ values = .i32 result :: t')
          (.Return store [.i32 result]) := by
        simp [FirTalos.Correctness.FunctionBodyPost, args', Wasm.Function.numParams,
          hP, hR, sourceFunction_params, sourceFunction_results]
      simpa [ent, args', Wasm.Function.toLocals] using
        (wp_naturalLimbProgram_heap (module := module) (env := env) (store := store)
          (initial := ent) (rest := FirTalos.functionTerminal sourceModule fnActual)
          (tail := []) hNotImm vLoc iLoc s1 s2 s3 hInB hRd hRet)
    have hLimbConc : ∀ (part : NaturalLimbPart) (fnActual : Fir.Wasm.Function) (fnTarget : Wasm.Function)
        (fnIdx : Nat) (index result : UInt32) (t' : List Wasm.Value),
        Same (sourceFunction part) fnActual →
        FirTalos.function sourceModule fnActual = .ok fnTarget →
        module.imports[fnIdx]? = none →
        module.funcs[fnIdx - module.imports.length]? = some fnTarget →
        word.classify = .heap →
        word.value + headerBytes + 8 * index.toNat + (byteOffset part).toNat + 4 ≤ heap.memory.size →
        heap.memory.readUInt32 (word.value + headerBytes + 8 * index.toNat + (byteOffset part).toNat) = .ok result →
        Wasm.TerminatesWith env module fnIdx store ([.i32 index, .i32 w32] ++ t')
          (fun final values => final = store ∧ values = .i32 result :: t') := by
      intro part fnActual fnTarget fnIdx index result t' hS hA hNI hAt hHeap hInB hRd
      have hNotImm : 1 &&& w32 = 0 := heapWord_selected word hHeap
      have hBase := limbBaseAddress_eq_ofNat word index
      have hBaseLt : word.value + headerBytes + 8 * index.toNat + (byteOffset part).toNat + 4 ≤ UInt32.size :=
        Nat.le_trans hInB hMem.size_le
      have hBaseToNat : (ResidentPrimitives.scale8Word index + (UInt32.ofNat headerBytes + w32)).toNat =
          word.value + headerBytes + 8 * index.toNat := by
        rw [hBase]; exact UInt32.toNat_ofNat_of_lt' (by omega)
      have hSzEq : heap.memory.size = store.mem.pages * 65536 := by simpa [wasmPageBytes] using hMem.size_eq
      have hWasmInB : ¬((ResidentPrimitives.scale8Word index + (UInt32.ofNat headerBytes + w32)).toNat +
          (byteOffset part).toNat + 4 > store.mem.pages * 65536) := by rw [hBaseToNat, ← hSzEq]; omega
      have hTrans := hMem.readUInt32_eq_read32 (address := word.value + headerBytes + 8 * index.toNat +
        (byteOffset part).toNat) (by omega)
      rw [hRd] at hTrans
      have hAddrEq : UInt32.ofNat (word.value + headerBytes + 8 * index.toNat + (byteOffset part).toNat) =
          ResidentPrimitives.scale8Word index + (UInt32.ofNat headerBytes + w32) + byteOffset part := by
        rw [hBase, UInt32.ofNat_add]; congr 1; exact UInt32.toNat_inj.mp (by simp)
      have hWasmRd : store.mem.read32 (ResidentPrimitives.scale8Word index +
          (UInt32.ofNat headerBytes + w32) + byteOffset part) = result := by
        rw [← hAddrEq]; exact (Except.ok.inj hTrans).symm
      exact hLimbSame part fnActual fnTarget fnIdx index result t' hS hA hNI hAt hNotImm hWasmInB hWasmRd
    obtain ⟨addressHeap, _, headerLive, _, _, objectInBounds⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts heap word hdr hAdm.headerRead
    have headerInBounds : word.value + headerBytes ≤ heap.memory.size := by omega
    obtain ⟨kindInBounds, kindRead⟩ := residentHeaderUInt32 hMem headerInBounds (by decide) hAdm.rawHeader.readKind
    obtain ⟨flagsInBounds, flagsRead⟩ := residentHeaderUInt32 hMem headerInBounds (by decide) hAdm.rawHeader.readFlags
    obtain ⟨refCountInBounds, refCountRead⟩ := residentHeaderUInt32 hMem headerInBounds (by decide) hAdm.rawHeader.readRefCount
    obtain ⟨aux0InBounds, aux0Read⟩ := residentHeaderUInt32 hMem headerInBounds (by decide) hAdm.rawHeader.readAux0
    obtain ⟨aux2InBounds, aux2Read⟩ := residentHeaderUInt32 hMem headerInBounds (by decide) hAdm.rawHeader.readAux2
    obtain ⟨aux3InBounds, aux3Read⟩ := residentHeaderUInt32 hMem headerInBounds (by decide) hAdm.rawHeader.readAux3
    have countPositive : 0 < hdr.aux1.toNat := by
      rw [hAdm.limbCount]; cases h : naturalLimbs value with
      | nil => exact (naturalLimbs_ne_nil value h).elim | cons _ _ => simp
    have topIndexToNat : (hdr.aux1 - 1).toNat = hdr.aux1.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le hdr.aux1 1 (by rw [UInt32.le_iff_toNat_le]; change 1 ≤ hdr.aux1.toNat; omega)]; rfl
    obtain ⟨low, high, lowRead, highRead, topNonzero, oneLow⟩ := NaturalValidatorAdmission.topWords hAdm
    have hLenPos : 1 ≤ (naturalLimbs value).length := by rw [← hAdm.limbCount]; exact countPositive
    have payloadExtent := objectInBounds
    rw [hAdm.allocationBytes] at payloadExtent
    have calls : NaturalValidationCalls env module validateCommonIndex naturalLowIndex naturalHighIndex
        store w32 hdr.aux1 (hdr.aux1 - 1) low high := {
      common := fun t' => terminatesWith_validateCommon_of_naturalAdmission
        hVCAdaptOrig hVCNotImp hVCAt hMem hAdm
      low := fun t' => hLimbConc .low naturalLowActual naturalLowTarget naturalLowIndex
        (hdr.aux1 - 1) low t' hNLSame hNLAdapted hNLNotImp hNLAt addressHeap
        (by rw [topIndexToNat, hAdm.limbCount]; simp only [byteOffset, UInt32.toNat_zero, Nat.add_zero, headerBytes, naturalLimbBytes] at payloadExtent ⊢; omega)
        (by simpa [topIndexToNat, byteOffset] using lowRead)
      high := fun t' => hLimbConc .high naturalHighActual naturalHighTarget naturalHighIndex
        (hdr.aux1 - 1) high t' hNHSame hNHAdapted hNHNotImp hNHAt addressHeap
        (by rw [topIndexToNat, hAdm.limbCount]; simp only [byteOffset, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod, headerBytes, naturalLimbBytes] at payloadExtent ⊢; omega)
        (by simpa [topIndexToNat, byteOffset] using highRead) }
    have hLenE : entry.params.length + entry.locals.length = 2 := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams,
        hVNParams, hVNLocals, validateNaturalFunction_params, validateNaturalFunction_locals]
    obtain ⟨afterCount, countSet⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { entry with values := [.i32 hdr.aux1] })
      (value := .i32 hdr.aux1) (index := 1) (by dsimp only; omega)
    have ownership : (hdr.flags = liveFlag + persistentFlag ∧ hdr.refCount = 0) ∨
        (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) := by
      cases hp : hdr.persistent with
      | false => right; exact ⟨by simp [Header.flags, hp, headerLive, liveFlag], by simpa [hp] using hAdm.ownership⟩
      | true => left; exact ⟨by simp [Header.flags, hp, headerLive, liveFlag, persistentFlag], by simpa [hp] using hAdm.ownership⟩
    simpa [entry, arguments, w32, Wasm.Function.toLocals] using
      (wp_validateNaturalProgram_big (module := module) (env := env) (store := store)
        (initial := entry) (afterCount := afterCount) (tail := [])
        (rest := FirTalos.functionTerminal sourceModule validateNaturalActual)
        calls valueLocal countSet (heapWord_selected word addressHeap) rfl
        kindInBounds flagsInBounds refCountInBounds aux0InBounds aux2InBounds aux3InBounds
        kindRead flagsRead refCountRead aux0Read aux2Read aux3Read
        (by rw [hAdm.headerKind]) hAdm.marker ownership hAdm.reserved2 hAdm.reserved3
        topNonzero (fun h1 => oneLow (by have := congrArg UInt32.toNat h1; simpa using this)) hPost)

/-- Installed bundle of the 6 core resident natural helpers shared by all 7 `Nat`
arithmetic/bitwise/shift/log2 operations, storing `Same` actuals directly from `Kept`. -/
structure NatCoreInstalled (sm : Fir.Wasm.Module) (m : Wasm.Module) where
  validateCommonIdx : Nat
  validateNaturalIdx : Nat
  naturalCountIdx : Nat
  naturalLowIdx : Nat
  naturalHighIdx : Nat
  makeNaturalIdx : Nat
  validateCommonActual : Fir.Wasm.Function
  validateNaturalActual : Fir.Wasm.Function
  naturalLowActual : Fir.Wasm.Function
  naturalHighActual : Fir.Wasm.Function
  validateCommonFn : Wasm.Function
  validateNaturalFn : Wasm.Function
  naturalCountFn : Wasm.Function
  naturalLowFn : Wasm.Function
  naturalHighFn : Wasm.Function
  makeNaturalFn : Wasm.Function
  validateCommonFound : FirTalos.callIndex? sm
    (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIdx
  validateNaturalFound : FirTalos.callIndex? sm
    (.declaration ResidentBigNumeric.validateNaturalName) = some validateNaturalIdx
  naturalCountFound : FirTalos.callIndex? sm
    (.declaration ResidentBigNumeric.naturalCountName) = some naturalCountIdx
  naturalLowFound : FirTalos.callIndex? sm
    (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIdx
  naturalHighFound : FirTalos.callIndex? sm
    (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIdx
  makeNaturalFound : FirTalos.callIndex? sm
    (.declaration ResidentNumeric.makeNaturalName) = some makeNaturalIdx
  validateCommonSame : Same ResidentBigNumeric.validateCommonFunction validateCommonActual
  validateNaturalSame : Same ResidentBigNumeric.validateNaturalFunction validateNaturalActual
  naturalLowSame : Same ResidentBigNumeric.naturalLowFunction naturalLowActual
  naturalHighSame : Same ResidentBigNumeric.naturalHighFunction naturalHighActual
  validateCommonAdapted : FirTalos.function sm validateCommonActual = .ok validateCommonFn
  validateNaturalAdapted : FirTalos.function sm validateNaturalActual = .ok validateNaturalFn
  naturalCountAdapted : FirTalos.function sm ResidentBigNumeric.naturalCountFunction = .ok naturalCountFn
  naturalLowAdapted : FirTalos.function sm naturalLowActual = .ok naturalLowFn
  naturalHighAdapted : FirTalos.function sm naturalHighActual = .ok naturalHighFn
  makeNaturalAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeNaturalFn
  validateCommonNotImp : m.imports[validateCommonIdx]? = none
  validateCommonAt : m.funcs[validateCommonIdx - m.imports.length]? = some validateCommonFn
  validateNaturalNotImp : m.imports[validateNaturalIdx]? = none
  validateNaturalAt : m.funcs[validateNaturalIdx - m.imports.length]? = some validateNaturalFn
  naturalCountNotImp : m.imports[naturalCountIdx]? = none
  naturalCountAt : m.funcs[naturalCountIdx - m.imports.length]? = some naturalCountFn
  naturalLowNotImp : m.imports[naturalLowIdx]? = none
  naturalLowAt : m.funcs[naturalLowIdx - m.imports.length]? = some naturalLowFn
  naturalHighNotImp : m.imports[naturalHighIdx]? = none
  naturalHighAt : m.funcs[naturalHighIdx - m.imports.length]? = some naturalHighFn
  makeNaturalNotImp : m.imports[makeNaturalIdx]? = none
  makeNaturalAt : m.funcs[makeNaturalIdx - m.imports.length]? = some makeNaturalFn

theorem NatCoreInstalled.validateNatural {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {t : MemoryState} {store : Wasm.Store host} {w : Word32} {n : Nat} {tail : List Wasm.Value}
    (hMem : ResidentMemoryRel t store.mem)
    (hRep : NaturalRep t w n) :
    Wasm.TerminatesWith env m core.validateNaturalIdx store
      ([.i32 (UInt32.ofNat w.value)] ++ tail)
      (fun final values => final = store ∧ values = tail) :=
  terminatesWith_validateNatural_of_same
    core.validateNaturalSame core.validateNaturalAdapted
    core.validateCommonFound core.naturalLowFound core.naturalHighFound
    core.validateNaturalNotImp core.validateNaturalAt
    core.validateCommonSame core.validateCommonAdapted core.validateCommonNotImp core.validateCommonAt
    core.naturalLowSame core.naturalLowAdapted core.naturalLowNotImp core.naturalLowAt
    core.naturalHighSame core.naturalHighAdapted core.naturalHighNotImp core.naturalHighAt
    hMem hRep

theorem NatCoreInstalled.naturalCount {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {t : MemoryState} {store : Wasm.Store host} {w : Word32} {n : Nat} {tail : List Wasm.Value}
    (hMem : ResidentMemoryRel t store.mem)
    (hRep : NaturalRep t w n) :
    Wasm.TerminatesWith env m core.naturalCountIdx store
      ([.i32 (UInt32.ofNat w.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (naturalLimbs n).length) :: tail) := by
  cases hRep with
  | immediate hFits hW =>
    have hLen : (naturalLimbs n).length = 1 := by
      rw [NaturalRep.immediate_naturalLimbs hFits]; rfl
    rw [hLen]
    exact terminatesWith_naturalCountImmediate_of_adapted core.naturalCountAdapted
      core.naturalCountNotImp core.naturalCountAt (NaturalRep.immediate_lowBit hFits hW)
  | heap hdr hAdm =>
    have hAux1 : hdr.aux1 = UInt32.ofNat (naturalLimbs n).length := by
      apply UInt32.toNat_inj.mp
      rw [hAdm.limbCount]
      have hLt : (naturalLimbs n).length < UInt32.size := by
        rw [← hAdm.limbCount]; exact hdr.aux1.toNat_lt
      exact (UInt32.toNat_ofNat_of_lt' hLt).symm
    rw [← hAux1]
    exact terminatesWith_naturalCount_of_liveHeader core.naturalCountAdapted
      core.naturalCountNotImp core.naturalCountAt hMem hAdm.headerRead

private theorem nat_shiftLeft_or_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]
  by_cases hi : k ≤ i
  · have hGe : decide (k ≤ i) = true := decide_eq_true hi
    have hB0 : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    have hNotLt : ¬(i < k) := by omega
    simp [hGe, hB0, hNotLt]
  · have hLt : i < k := by omega
    have hGe : decide (k ≤ i) = false := decide_eq_false hi
    simp [hGe, hLt]

private theorem readUInt64_words {m : LinearMemory} {off : Nat} {v : UInt64}
    (hRead : m.readUInt64 off = .ok v) :
    m.readUInt32 off = .ok v.toUInt32 ∧
    m.readUInt32 (off + 4) = .ok (v >>> 32).toUInt32 := by
  unfold LinearMemory.readUInt64 at hRead
  cases hLo : m.readUInt32 off with
  | error _ => rw [hLo] at hRead; cases hRead
  | ok lo =>
    rw [hLo] at hRead; simp only [Bind.bind, Except.bind] at hRead
    cases hHi : m.readUInt32 (off + 4) with
    | error _ => rw [hHi] at hRead; cases hRead
    | ok hi =>
      rw [hHi] at hRead
      simp only [pure, Except.pure, Except.ok.injEq] at hRead
      subst hRead
      have hLoLt : lo.toNat < 2 ^ 32 := lo.toNat_lt
      have hHiLt : hi.toNat < 2 ^ 32 := hi.toNat_lt
      have hOrNat : (hi.toNat * 2 ^ 32) ||| lo.toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
        have h := nat_shiftLeft_or_of_lt (a := hi.toNat) (b := lo.toNat) (k := 32) hLoLt
        rwa [Nat.shiftLeft_eq] at h
      have hPowPos : 0 < 2 ^ 32 := Nat.pow_pos (by decide : 0 < 2)
      have hProdLt : hi.toNat * 2 ^ 32 < 2 ^ 64 := by
        have h1 : hi.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_lt_mul_of_pos_right hHiLt hPowPos
        have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by
          rw [← Nat.pow_add]
        exact h2 ▸ h1
      have hFull : (lo.toUInt64 + hi.toUInt64 * 4294967296).toNat =
          hi.toNat * 2 ^ 32 + lo.toNat := by
        have h4294 : (4294967296 : UInt64).toNat = 2 ^ 32 := rfl
        have hMulLt : hi.toNat * 2 ^ 32 < 2 ^ 64 := hProdLt
        have hAddLt : lo.toNat + hi.toNat * 2 ^ 32 < 2 ^ 64 := by
          have h1 : hi.toNat * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 :=
            Nat.mul_le_mul_right (2 ^ 32) (Nat.le_sub_one_of_lt hHiLt)
          have h2 : (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 = 2 ^ 64 := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (by
              have : 1 ≤ 2 ^ 32 := hPowPos
              exact Nat.le_mul_of_pos_left (2 ^ 32) this), ← Nat.pow_add]
          omega
        rw [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
          h4294, Nat.mod_eq_of_lt hMulLt, Nat.mod_eq_of_lt hAddLt, Nat.add_comm]
      have hLoEq : (lo.toUInt64 + hi.toUInt64 * 4294967296).toUInt32 = lo := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, hFull, Nat.mul_comm hi.toNat (2 ^ 32), Nat.mul_add_mod,
          Nat.mod_eq_of_lt hLoLt]
      have hHiEq : ((lo.toUInt64 + hi.toUInt64 * 4294967296) >>> 32).toUInt32 = hi := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, hFull]
        have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
        rw [h32, Nat.shiftRight_eq_div_pow, Nat.mul_comm hi.toNat (2 ^ 32),
          Nat.mul_add_div hPowPos, Nat.div_eq_of_lt hLoLt, Nat.add_zero,
          Nat.mod_eq_of_lt hHiLt]
      exact ⟨congrArg Except.ok hLoEq.symm, congrArg Except.ok hHiEq.symm⟩

private theorem locals_get_with_values (s : Wasm.Locals) (vs : List Wasm.Value) (i : Nat) :
    ({ s with values := vs } : Wasm.Locals).get i = s.get i := rfl

theorem NatCoreInstalled.naturalLimb {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {t : MemoryState} {store : Wasm.Store host} {w : Word32} {n : Nat}
    {part : NaturalLimbPart} {idx : Nat} {limb : UInt64} {tail : List Wasm.Value}
    (hMem : ResidentMemoryRel t store.mem)
    (hRep : NaturalRep t w n)
    (hAt : (naturalLimbs n)[idx]? = some limb) :
    Wasm.TerminatesWith env m
      (match part with | .low => core.naturalLowIdx | .high => core.naturalHighIdx) store
      ([.i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (match part with
          | .low => limb.toUInt32
          | .high => (limb >>> 32).toUInt32) :: tail) := by
  have hSrcLow : sourceFunction .low = ResidentBigNumeric.naturalLowFunction := rfl
  have hSrcHigh : sourceFunction .high = ResidentBigNumeric.naturalHighFunction := rfl
  cases part with
  | low =>
    have hD := function_decomp_of_same (f := sourceFunction .low) core.naturalLowSame core.naturalLowAdapted (instructions_sourceFunction (part := .low))
    rcases hD with ⟨hP, hL, hR, hB⟩
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.naturalLowNotImp core.naturalLowAt
    rw [hB]
    let w32 := UInt32.ofNat w.value
    let i32 := UInt32.ofNat idx
    let outWord : UInt32 := limb.toUInt32
    let arguments := [.i32 i32, .i32 w32] ++ tail
    let entry := core.naturalLowFn.toLocals (arguments.take core.naturalLowFn.numParams).reverse
    have valueLocal : entry.get 0 = some (.i32 w32) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP, sourceFunction_params]
    have indexLocal : entry.get 1 = some (.i32 i32) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP, sourceFunction_params]
    have hPost : FirTalos.Correctness.FunctionBodyPost core.naturalLowFn arguments
        (fun final values => final = store ∧ values = .i32 outWord :: tail)
        (.Return store [.i32 outWord]) := by
      simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
        hP, hR, sourceFunction_params, sourceFunction_results]
    cases hRep with
    | immediate hFits hW =>
      rw [NaturalRep.immediate_naturalLimbs hFits] at hAt
      cases idx with
      | succ _ => simp at hAt
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
        subst hAt
        have hLowBit : (1 : UInt32) &&& w32 = 1 := NaturalRep.immediate_lowBit hFits hW
        have hS : w32 >>> 1 = outWord := by
          simp only [w32, outWord, hW, NaturalRep.immediate_shr1 hFits]
          apply UInt32.toNat_inj.mp
          have hLt32 : n < UInt32.size := by unfold maxImmediatePayload at hFits; simp [UInt32.size]; omega
          have hLt64 : n < UInt64.size := by unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
          simp [UInt32.toNat_ofNat_of_lt' hLt32]
        have hWp : Wasm.wp m (naturalLimbProgram .low ++
            FirTalos.functionTerminal sm core.naturalLowActual)
            (FirTalos.Correctness.FunctionBodyPost core.naturalLowFn arguments
              (fun final values => final = store ∧ values = .i32 outWord :: tail))
            store { entry with values := [] } env := by
          unfold naturalLimbProgram
          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
            show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w32) from valueLocal,
            Wasm.wp_const_cons, Wasm.wp_and_cons, hLowBit]
          apply Wasm.wp_iff_cons rfl
          simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_localGet_cons,
            show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 i32) from indexLocal,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, show i32 = 0 from rfl, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), immediateLimbProgram,
            Wasm.wp_localGet_cons,
            show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w32) from valueLocal,
            Wasm.wp_const_cons, Wasm.wp_shrU_cons,
            show (1 % 32 : UInt32) = 1 from rfl, hS, Wasm.wp_ret_cons]
          exact hPost
        have hOutEq : outWord = UInt32.ofNat n := by
          simp only [outWord]
          apply UInt32.toNat_inj.mp
          have hLt32 : n < UInt32.size := by unfold maxImmediatePayload at hFits; simp [UInt32.size]; omega
          simp [UInt32.toNat_ofNat_of_lt' hLt32]
        simpa [entry, arguments, i32, w32, hOutEq, Wasm.Function.toLocals] using hWp
    | heap hdr hAdm =>
      have hIdxLt : idx < (naturalLimbs n).length := (List.getElem?_eq_some_iff.mp hAt).1
      have hIdxLt32 : idx < UInt32.size :=
        Nat.lt_trans (by rw [hAdm.limbCount]; exact hIdxLt) hdr.aux1.toNat_lt
      have hIdxToNat : i32.toNat = idx := UInt32.toNat_ofNat_of_lt' hIdxLt32
      have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead
      have hObjInBounds := hFacts.2.2.2.2.2
      rw [hAdm.allocationBytes] at hObjInBounds
      have hWords := readUInt64_words (hAdm.limbAt idx limb hAt)
      have hInB : w.value + headerBytes + 8 * i32.toNat + (byteOffset .low).toNat + 4 ≤ t.memory.size := by
        rw [hIdxToNat]; simp only [byteOffset, UInt32.toNat_zero, Nat.add_zero, headerBytes, naturalLimbBytes] at hObjInBounds ⊢; omega
      have hRd : t.memory.readUInt32 (w.value + headerBytes + 8 * i32.toNat + (byteOffset .low).toNat) = .ok outWord := by
        rw [hIdxToNat]; simpa [outWord, byteOffset, naturalLimbBytes] using hWords.1
      have hBase := limbBaseAddress_eq_ofNat w i32
      have hBaseLt : w.value + headerBytes + 8 * i32.toNat + (byteOffset .low).toNat + 4 ≤ UInt32.size :=
        Nat.le_trans hInB hMem.size_le
      have hBaseToNat : (ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32)).toNat =
          w.value + headerBytes + 8 * i32.toNat := by rw [hBase]; exact UInt32.toNat_ofNat_of_lt' (by omega)
      have hSzEq : t.memory.size = store.mem.pages * 65536 := by simpa [wasmPageBytes] using hMem.size_eq
      have hWasmInB : ¬((ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32)).toNat +
          (byteOffset .low).toNat + 4 > store.mem.pages * 65536) := by rw [hBaseToNat, ← hSzEq]; omega
      have hTrans := hMem.readUInt32_eq_read32 (address := w.value + headerBytes + 8 * i32.toNat + (byteOffset .low).toNat) (by omega)
      rw [hRd] at hTrans
      have hAddrEq : UInt32.ofNat (w.value + headerBytes + 8 * i32.toNat + (byteOffset .low).toNat) =
          ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32) + byteOffset .low := by
        rw [hBase, UInt32.ofNat_add, UInt32.ofNat_toNat]
      have hWasmRd : store.mem.read32 (ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32) + byteOffset .low) = outWord := by
        rw [← hAddrEq]; exact (Except.ok.inj hTrans).symm
      have lLen : entry.params.length + entry.locals.length = 3 := by
        simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP, hL, sourceFunction_params, sourceFunction_locals]
      obtain ⟨a1, s1⟩ := FirTalos.Correctness.locals_set?_exists (locals := { entry with values := [.i32 (i32 + i32)] }) (value := .i32 (i32 + i32)) (index := 2) (by dsimp only; omega)
      have l1 := FirTalos.Correctness.locals_lengths_of_set? s1; dsimp only at l1
      obtain ⟨a2, s2⟩ := FirTalos.Correctness.locals_set?_exists (locals := { a1 with values := [.i32 (i32 + i32 + (i32 + i32))] }) (value := .i32 (i32 + i32 + (i32 + i32))) (index := 2) (by dsimp only; omega)
      have l2 := FirTalos.Correctness.locals_lengths_of_set? s2; dsimp only at l2
      obtain ⟨a3, s3⟩ := FirTalos.Correctness.locals_set?_exists (locals := { a2 with values := [.i32 (ResidentPrimitives.scale8Word i32)] }) (value := .i32 (ResidentPrimitives.scale8Word i32)) (index := 2) (by dsimp only; omega)
      simpa [entry, arguments, Wasm.Function.toLocals] using
        (wp_naturalLimbProgram_heap (module := m) (env := env) (store := store) (initial := entry)
          (rest := FirTalos.functionTerminal sm core.naturalLowActual) (tail := [])
          (heapWord_selected w hFacts.1) valueLocal indexLocal s1 s2 s3 hWasmInB hWasmRd hPost)
  | high =>
    have hD := function_decomp_of_same (f := sourceFunction .high) core.naturalHighSame core.naturalHighAdapted (instructions_sourceFunction (part := .high))
    rcases hD with ⟨hP, hL, hR, hB⟩
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.naturalHighNotImp core.naturalHighAt
    rw [hB]
    let w32 := UInt32.ofNat w.value
    let i32 := UInt32.ofNat idx
    let outWord : UInt32 := (limb >>> 32).toUInt32
    let arguments := [.i32 i32, .i32 w32] ++ tail
    let entry := core.naturalHighFn.toLocals (arguments.take core.naturalHighFn.numParams).reverse
    have valueLocal : entry.get 0 = some (.i32 w32) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP, sourceFunction_params]
    have indexLocal : entry.get 1 = some (.i32 i32) := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP, sourceFunction_params]
    have hPost : FirTalos.Correctness.FunctionBodyPost core.naturalHighFn arguments
        (fun final values => final = store ∧ values = .i32 outWord :: tail)
        (.Return store [.i32 outWord]) := by
      simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
        hP, hR, sourceFunction_params, sourceFunction_results]
    cases hRep with
    | immediate hFits hW =>
      rw [NaturalRep.immediate_naturalLimbs hFits] at hAt
      cases idx with
      | succ _ => simp at hAt
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
        subst hAt
        have hLowBit : (1 : UInt32) &&& w32 = 1 := NaturalRep.immediate_lowBit hFits hW
        have hH : outWord = 0 := by
          simp only [outWord]
          apply UInt32.toNat_inj.mp
          have hLt32 : n < 2 ^ 32 := by unfold maxImmediatePayload at hFits; omega
          have hLt64 : n < UInt64.size := by unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
          simp [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' hLt64, Nat.shiftRight_eq_div_pow]; omega
        have hWp : Wasm.wp m (naturalLimbProgram .high ++
            FirTalos.functionTerminal sm core.naturalHighActual)
            (FirTalos.Correctness.FunctionBodyPost core.naturalHighFn arguments
              (fun final values => final = store ∧ values = .i32 outWord :: tail))
            store { entry with values := [] } env := by
          unfold naturalLimbProgram
          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
            show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w32) from valueLocal,
            Wasm.wp_const_cons, Wasm.wp_and_cons, hLowBit]
          apply Wasm.wp_iff_cons rfl
          simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_localGet_cons,
            show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 i32) from indexLocal,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, show i32 = 0 from rfl, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), immediateLimbProgram,
            Wasm.wp_const_cons, Wasm.wp_ret_cons]
          rw [← hH]
          exact hPost
        simpa [entry, arguments, i32, w32, outWord, Wasm.Function.toLocals] using hWp
    | heap hdr hAdm =>
      have hIdxLt : idx < (naturalLimbs n).length := (List.getElem?_eq_some_iff.mp hAt).1
      have hIdxLt32 : idx < UInt32.size :=
        Nat.lt_trans (by rw [hAdm.limbCount]; exact hIdxLt) hdr.aux1.toNat_lt
      have hIdxToNat : i32.toNat = idx := UInt32.toNat_ofNat_of_lt' hIdxLt32
      have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead
      have hObjInBounds := hFacts.2.2.2.2.2
      rw [hAdm.allocationBytes] at hObjInBounds
      have hWords := readUInt64_words (hAdm.limbAt idx limb hAt)
      have hInB : w.value + headerBytes + 8 * i32.toNat + (byteOffset .high).toNat + 4 ≤ t.memory.size := by
        rw [hIdxToNat]; simp only [byteOffset, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod, headerBytes, naturalLimbBytes] at hObjInBounds ⊢; omega
      have hRd : t.memory.readUInt32 (w.value + headerBytes + 8 * i32.toNat + (byteOffset .high).toNat) = .ok outWord := by
        rw [hIdxToNat]; simpa [outWord, byteOffset, naturalLimbBytes] using hWords.2
      have hBase := limbBaseAddress_eq_ofNat w i32
      have hBaseLt : w.value + headerBytes + 8 * i32.toNat + (byteOffset .high).toNat + 4 ≤ UInt32.size :=
        Nat.le_trans hInB hMem.size_le
      have hBaseToNat : (ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32)).toNat =
          w.value + headerBytes + 8 * i32.toNat := by rw [hBase]; exact UInt32.toNat_ofNat_of_lt' (by omega)
      have hSzEq : t.memory.size = store.mem.pages * 65536 := by simpa [wasmPageBytes] using hMem.size_eq
      have hWasmInB : ¬((ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32)).toNat +
          (byteOffset .high).toNat + 4 > store.mem.pages * 65536) := by rw [hBaseToNat, ← hSzEq]; omega
      have hTrans := hMem.readUInt32_eq_read32 (address := w.value + headerBytes + 8 * i32.toNat + (byteOffset .high).toNat) (by omega)
      rw [hRd] at hTrans
      have hAddrEq : UInt32.ofNat (w.value + headerBytes + 8 * i32.toNat + (byteOffset .high).toNat) =
          ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32) + byteOffset .high := by
        rw [hBase, UInt32.ofNat_add, UInt32.ofNat_toNat]
      have hWasmRd : store.mem.read32 (ResidentPrimitives.scale8Word i32 + (UInt32.ofNat headerBytes + w32) + byteOffset .high) = outWord := by
        rw [← hAddrEq]; exact (Except.ok.inj hTrans).symm
      have lLen : entry.params.length + entry.locals.length = 3 := by
        simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP, hL, sourceFunction_params, sourceFunction_locals]
      obtain ⟨a1, s1⟩ := FirTalos.Correctness.locals_set?_exists (locals := { entry with values := [.i32 (i32 + i32)] }) (value := .i32 (i32 + i32)) (index := 2) (by dsimp only; omega)
      have l1 := FirTalos.Correctness.locals_lengths_of_set? s1; dsimp only at l1
      obtain ⟨a2, s2⟩ := FirTalos.Correctness.locals_set?_exists (locals := { a1 with values := [.i32 (i32 + i32 + (i32 + i32))] }) (value := .i32 (i32 + i32 + (i32 + i32))) (index := 2) (by dsimp only; omega)
      have l2 := FirTalos.Correctness.locals_lengths_of_set? s2; dsimp only at l2
      obtain ⟨a3, s3⟩ := FirTalos.Correctness.locals_set?_exists (locals := { a2 with values := [.i32 (ResidentPrimitives.scale8Word i32)] }) (value := .i32 (ResidentPrimitives.scale8Word i32)) (index := 2) (by dsimp only; omega)
      simpa [entry, arguments, Wasm.Function.toLocals] using
        (wp_naturalLimbProgram_heap (module := m) (env := env) (store := store) (initial := entry)
          (rest := FirTalos.functionTerminal sm core.naturalHighActual) (tail := [])
          (heapWord_selected w hFacts.1) valueLocal indexLocal s1 s2 s3 hWasmInB hWasmRd hPost)

theorem NatCoreInstalled.makeNatural_immediate {host : Type} {sm : Fir.Wasm.Module}
    {m : Wasm.Module} {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {store : Wasm.Store host} {n : Nat} {tail : List Wasm.Value}
    (hFits : n ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m core.makeNaturalIdx store
      ([.i32 0, .i32 (UInt32.ofNat n)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate n hFits).value) :: tail) :=
  terminatesWith_makeNaturalImmediate_of_adapted core.makeNaturalAdapted hFits
    core.makeNaturalNotImp core.makeNaturalAt

end SharedNaturalInfra

/-! ## Section 4: `Nat.log2` Complete Execution & `ScalarHelperOperation` Refinement -/

section NatLog2Exec

open FirTalos.Concrete.ResidentBigNumeric
open FirTalos.Concrete.ResidentNat
open private log2Loop retypeNatural from Fir.Wasm.Emit.ResidentNatShift

/-! ### 4A. Exact `Nat.log2` limb decomposition arithmetic -/

private theorem nat_log2_mul_pow2_add {a b k : Nat} (ha : 0 < a) (hb : b < 2 ^ k) :
    (a * 2 ^ k + b).log2 = k + a.log2 := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hPos : 2 ≤ a * 2 ^ (k + 1) + b := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have h3 : 2 ≤ 2 ^ (k + 1) := by omega
      have h4 : 2 ^ (k + 1) ≤ a * 2 ^ (k + 1) := Nat.le_mul_of_pos_left _ ha
      omega
    rw [Nat.log2_def]
    simp only [hPos, ↓reduceIte]
    have hDiv : (a * 2 ^ (k + 1) + b) / 2 = a * 2 ^ k + b / 2 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ k) 2,
        Nat.mul_add_div (by decide : 0 < 2)]
    rw [hDiv, ih (by rw [Nat.pow_succ] at hb; omega)]
    omega

private theorem naturalLimbsValue_eq_top_mul_add (limbs : List UInt64) (hNe : limbs ≠ []) :
    ∃ rem < 2 ^ (64 * (limbs.length - 1)),
      naturalLimbsValue limbs = (limbs[limbs.length - 1]'(by
        cases limbs with | nil => exact (hNe rfl).elim | cons _ _ => simp)).toNat *
          2 ^ (64 * (limbs.length - 1)) + rem := by
  induction limbs with
  | nil => exact (hNe rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨0, by simp, ?_⟩
      simp [naturalLimbsValue]
    | cons y ys =>
      obtain ⟨rem, hRemLt, hEq⟩ := ih (by simp)
      refine ⟨x.toNat + 2 ^ 64 * rem, ?_, ?_⟩
      · have hXLt : x.toNat < 2 ^ 64 := x.toNat_lt
        have hPow : 2 ^ (64 * ((x :: y :: ys).length - 1)) =
            2 ^ 64 * 2 ^ (64 * ((y :: ys).length - 1)) := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          rw [show 64 * (ys.length + 1) = 64 + 64 * ys.length by omega, Nat.pow_add]
        rw [hPow]
        have hStep : x.toNat + 2 ^ 64 * rem < 2 ^ 64 * (rem + 1) := by omega
        have hStep2 : 2 ^ 64 * (rem + 1) ≤ 2 ^ 64 * 2 ^ (64 * ((y :: ys).length - 1)) :=
          Nat.mul_le_mul_left _ hRemLt
        omega
      · have hSz : UInt64.size = 2 ^ 64 := rfl
        have hPow : 2 ^ (64 * ((x :: y :: ys).length - 1)) =
            2 ^ 64 * 2 ^ (64 * ((y :: ys).length - 1)) := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          rw [show 64 * (ys.length + 1) = 64 + 64 * ys.length by omega, Nat.pow_add]
        have hLast : (x :: y :: ys)[(x :: y :: ys).length - 1]'(by simp) =
            (y :: ys)[(y :: ys).length - 1]'(by simp) := by
          simp
        calc naturalLimbsValue (x :: y :: ys)
            = x.toNat + 2 ^ 64 * naturalLimbsValue (y :: ys) := by simp [naturalLimbsValue, hSz]
          _ = x.toNat + 2 ^ 64 *
                ((y :: ys)[(y :: ys).length - 1]'(by simp)).toNat *
                  2 ^ (64 * ((y :: ys).length - 1)) + 2 ^ 64 * rem := by
              rw [hEq, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
          _ = ((x :: y :: ys)[(x :: y :: ys).length - 1]'(by simp)).toNat *
                2 ^ (64 * ((x :: y :: ys).length - 1)) + (x.toNat + 2 ^ 64 * rem) := by
              rw [hLast, hPow]
              have hComm : 2 ^ 64 * ((y :: ys)[(y :: ys).length - 1]'(by simp)).toNat *
                  2 ^ (64 * ((y :: ys).length - 1)) =
                ((y :: ys)[(y :: ys).length - 1]'(by simp)).toNat *
                  (2 ^ 64 * 2 ^ (64 * ((y :: ys).length - 1))) := by
                rw [Nat.mul_comm (2 ^ 64), Nat.mul_assoc]
              rw [hComm]; omega

/-- Exact `Nat.log2` identity for every `n : Nat` in terms of the top 64-bit limb of
`naturalLimbs n` split into its low and high 32-bit words. -/
theorem nat_log2_of_naturalLimbs (n : Nat) :
    let limbs := naturalLimbs n
    let k := limbs.length
    let top := limbs[k - 1]'(by
      cases h : limbs with
      | nil => exact (naturalLimbs_ne_nil n h).elim
      | cons _ _ => simp [k, h])
    let lo := top.toUInt32
    let hi := (top >>> 32).toUInt32
    n.log2 = 64 * (k - 1) + (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) ∧
    (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) < 64 := by
  intro limbs k top lo hi
  have hTopLog : top.toNat.log2 = if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2 := by
    have hHiVal : hi.toNat = top.toNat / 2 ^ 32 := by
      simp only [hi, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hLt : top.toNat < 2 ^ 64 := top.toNat_lt
      have hDivLt : top.toNat / 2 ^ 32 < UInt32.size := by simp [UInt32.size]; omega
      exact Nat.mod_eq_of_lt hDivLt
    have hLoVal : lo.toNat = top.toNat % 2 ^ 32 := by
      simp only [lo, UInt64.toNat_toUInt32]
    by_cases hZ : hi = 0
    · simp only [hZ, ↓reduceIte]
      have hDiv0 : top.toNat / 2 ^ 32 = 0 := by
        rw [← hHiVal, hZ]; rfl
      have hEq : top.toNat = lo.toNat := by rw [hLoVal]; omega
      rw [hEq]
    · simp only [hZ, ↓reduceIte]
      have hHiPos : 0 < hi.toNat := by
        have : hi.toNat ≠ 0 := fun hz => hZ (UInt32.toNat_inj.mp hz)
        omega
      have hDecomp : top.toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
        rw [hHiVal, hLoVal]; omega
      rw [hDecomp]
      exact nat_log2_mul_pow2_add hHiPos (by rw [hLoVal]; exact Nat.mod_lt _ (by decide))
  have hBound : (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) < 64 := by
    have hU32Log : ∀ w : UInt32, w.toNat.log2 < 32 := by
      intro w
      by_cases hw : w.toNat = 0
      · rw [hw]; decide
      · exact (Nat.log2_lt hw).mpr (by simpa [UInt32.size] using w.toNat_lt)
    split
    · exact Nat.lt_trans (hU32Log lo) (by decide)
    · have := hU32Log hi; omega
  refine ⟨?_, hBound⟩
  rw [← hTopLog]
  cases hk : k with
  | zero =>
    exfalso
    cases h : limbs with
    | nil => exact naturalLimbs_ne_nil n h
    | cons _ _ => simp [k, h] at hk
  | succ k' =>
    cases k' with
    | zero =>
      simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      have hEq : n = top.toNat := by
        have hv := naturalLimbs_value n
        cases h : naturalLimbs n with
        | nil => exact (naturalLimbs_ne_nil n h).elim
        | cons x xs =>
          cases xs with
          | nil =>
            have hTopEq : top = x := by simp [top, limbs, h]
            rw [hTopEq, ← hv, h]; simp [naturalLimbsValue]
          | cons _ _ => simp [k, limbs, h] at hk
      rw [hEq]
    | succ k'' =>
      have hPos : 0 < n := by
        by_contra hLe
        have hn0 : n = 0 := by omega
        subst hn0
        have hL0 : naturalLimbs 0 = [0] := by rw [naturalLimbs]; decide
        simp [k, limbs, hL0] at hk
      have hLastSome : limbs.getLast? = some top := by
        rw [List.getLast?_eq_getElem?]
        exact List.getElem?_eq_getElem (by omega)
      have hTopNe : top ≠ 0 := naturalLimbs_getLast_ne_zero n hPos top hLastSome
      have hTopPos : 0 < top.toNat := by
        have : top.toNat ≠ 0 := fun hz => hTopNe (UInt64.toNat_inj.mp hz)
        omega
      obtain ⟨rem, hRemLt, hValEq⟩ := naturalLimbsValue_eq_top_mul_add limbs (naturalLimbs_ne_nil n)
      have hnEq : n = top.toNat * 2 ^ (64 * (limbs.length - 1)) + rem := by
        rw [← naturalLimbs_value n]; exact hValEq
      rw [hnEq]
      simpa [k, hk] using nat_log2_mul_pow2_add hTopPos hRemLt

/-! ### 4B. Exact Talos adaptation and `Wasm.wp` proof of `ResidentNatShift.log2Function` -/

/-- Exact Talos program for the `log2Loop` body in `ResidentNatShift.log2Function`.
Locals: 3 = `word`, 4 = `bitCount`. -/
def log2LoopBodyProgram : Wasm.Program := [
  .localGet 3,
  .const 2,
  .ltU,
  .iff 0 0 [] [
    .localGet 3,
    .const 1,
    .shrU,
    .localSet 3,
    .localGet 4,
    .const 1,
    .add,
    .localSet 4,
    .br 1]]

/-- Exact Talos program for `ResidentNatShift.log2Function`. -/
def log2Program (validateNaturalIdx naturalCountIdx naturalHighIdx naturalLowIdx makeNaturalIdx : Nat) :
    Wasm.Program := [
  .localGet 0,
  .call validateNaturalIdx,
  .localGet 0,
  .call naturalCountIdx,
  .localSet 1,
  .localGet 1,
  .const 1,
  .sub,
  .localSet 2,
  .localGet 0,
  .localGet 2,
  .call naturalHighIdx,
  .localSet 3,
  .localGet 3,
  .const 0,
  .eq,
  .iff 0 0 [
    .localGet 0,
    .localGet 2,
    .call naturalLowIdx,
    .localSet 3,
    .const 0,
    .localSet 4] [
    .const 32,
    .localSet 4],
  .loop 0 0 log2LoopBodyProgram,
  .localGet 2,
  .extendUI32,
  .constI64 6,
  .shlI64,
  .localGet 4,
  .extendUI32,
  .orI64,
  .localSet 5,
  .localGet 5,
  .wrapI64,
  .localSet 6,
  .localGet 5,
  .constI64 32,
  .shrUI64,
  .wrapI64,
  .localSet 7,
  .localGet 6,
  .localGet 7,
  .call makeNaturalIdx] ++
  ResidentNat.retypeRawObjectResultProgram 8 9 10

theorem instructions_log2Function {sm : Fir.Wasm.Module}
    {valIdx cntIdx hiIdx loIdx mkIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some cntIdx)
    (hHi : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some hiIdx)
    (hLo : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some loIdx)
    (hMk : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx) :
    FirTalos.instructions sm ResidentNatShift.log2Function [] ResidentNatShift.log2Function.body =
      .ok (log2Program valIdx cntIdx hiIdx loIdx mkIdx) := by
  have f0 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.params[0]!.1 = some 0 := by decide
  have f1 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[0]!.1 = some 1 := by decide
  have f2 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[1]!.1 = some 2 := by decide
  have f3 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[2]!.1 = some 3 := by decide
  have f4 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[3]!.1 = some 4 := by decide
  have f5 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[4]!.1 = some 5 := by decide
  have f6 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[5]!.1 = some 6 := by decide
  have f7 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[6]!.1 = some 7 := by decide
  have f8 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[7]!.1 = some 8 := by decide
  have f9 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[8]!.1 = some 9 := by decide
  have f10 : FirTalos.findFVar? (ResidentNatShift.log2Function.params.toList ++
      ResidentNatShift.log2Function.locals.toList) ResidentNatShift.log2Function.locals[9]!.1 = some 10 := by decide
  have hBody : ResidentNatShift.log2Function.body = [
      .localGet ResidentNatShift.log2Function.params[0]!.1,
      .call (.declaration ResidentBigNumeric.validateNaturalName),
      .localGet ResidentNatShift.log2Function.params[0]!.1,
      .call (.declaration ResidentBigNumeric.naturalCountName),
      .localSet ResidentNatShift.log2Function.locals[0]!.1,
      .localGet ResidentNatShift.log2Function.locals[0]!.1,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet ResidentNatShift.log2Function.locals[1]!.1,
      .localGet ResidentNatShift.log2Function.params[0]!.1,
      .localGet ResidentNatShift.log2Function.locals[1]!.1,
      .call (.declaration ResidentBigNumeric.naturalHighName),
      .localSet ResidentNatShift.log2Function.locals[2]!.1,
      .localGet ResidentNatShift.log2Function.locals[2]!.1,
      .i32Const .uint32 0,
      .i32Eq,
      .ifElse [
        .localGet ResidentNatShift.log2Function.params[0]!.1,
        .localGet ResidentNatShift.log2Function.locals[1]!.1,
        .call (.declaration ResidentBigNumeric.naturalLowName),
        .localSet ResidentNatShift.log2Function.locals[2]!.1,
        .i32Const .uint32 0,
        .localSet ResidentNatShift.log2Function.locals[3]!.1] [
        .i32Const .uint32 32,
        .localSet ResidentNatShift.log2Function.locals[3]!.1],
      .loop log2Loop [
        .localGet ResidentNatShift.log2Function.locals[2]!.1,
        .i32Const .uint32 2,
        .i32LtU,
        .ifElse [] [
          .localGet ResidentNatShift.log2Function.locals[2]!.1,
          .i32Const .uint32 1,
          .i32ShrU,
          .localSet ResidentNatShift.log2Function.locals[2]!.1,
          .localGet ResidentNatShift.log2Function.locals[3]!.1,
          .i32Const .uint32 1,
          .i32Add,
          .localSet ResidentNatShift.log2Function.locals[3]!.1,
          .br log2Loop]],
      .localGet ResidentNatShift.log2Function.locals[1]!.1,
      .i64ExtendI32U .uint64,
      .i64Const .uint64 6,
      .i64Shl,
      .localGet ResidentNatShift.log2Function.locals[3]!.1,
      .i64ExtendI32U .uint64,
      .i64Or,
      .localSet ResidentNatShift.log2Function.locals[4]!.1,
      .localGet ResidentNatShift.log2Function.locals[4]!.1,
      .i32WrapI64 .uint32,
      .localSet ResidentNatShift.log2Function.locals[5]!.1,
      .localGet ResidentNatShift.log2Function.locals[4]!.1,
      .i64Const .uint64 32,
      .i64ShrU,
      .i32WrapI64 .uint32,
      .localSet ResidentNatShift.log2Function.locals[6]!.1,
      .localGet ResidentNatShift.log2Function.locals[5]!.1,
      .localGet ResidentNatShift.log2Function.locals[6]!.1,
      .call (.declaration ResidentNumeric.makeNaturalName),
      .localSet ResidentNatShift.log2Function.locals[7]!.1,
      .i32Const .uint32 0,
      .i32Load .uint32 0,
      .localSet ResidentNatShift.log2Function.locals[8]!.1,
      .i32Const .uint32 0,
      .localGet ResidentNatShift.log2Function.locals[7]!.1,
      .i32Store .uint32 0,
      .i32Const .uint32 0,
      .i32Load .tobject 0,
      .localSet ResidentNatShift.log2Function.locals[9]!.1,
      .i32Const .uint32 0,
      .localGet ResidentNatShift.log2Function.locals[8]!.1,
      .i32Store .uint32 0,
      .localGet ResidentNatShift.log2Function.locals[9]!.1,
      .ret] := rfl
  have hLbl : FirTalos.findLabel? [none, some log2Loop] log2Loop = some 1 := by decide
  have hPart1 : FirTalos.instructions sm ResidentNatShift.log2Function [] [
      .localGet ResidentNatShift.log2Function.params[0]!.1,
      .call (.declaration ResidentBigNumeric.validateNaturalName),
      .localGet ResidentNatShift.log2Function.params[0]!.1,
      .call (.declaration ResidentBigNumeric.naturalCountName),
      .localSet ResidentNatShift.log2Function.locals[0]!.1,
      .localGet ResidentNatShift.log2Function.locals[0]!.1,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet ResidentNatShift.log2Function.locals[1]!.1,
      .localGet ResidentNatShift.log2Function.params[0]!.1,
      .localGet ResidentNatShift.log2Function.locals[1]!.1,
      .call (.declaration ResidentBigNumeric.naturalHighName),
      .localSet ResidentNatShift.log2Function.locals[2]!.1,
      .localGet ResidentNatShift.log2Function.locals[2]!.1,
      .i32Const .uint32 0,
      .i32Eq,
      .ifElse [
        .localGet ResidentNatShift.log2Function.params[0]!.1,
        .localGet ResidentNatShift.log2Function.locals[1]!.1,
        .call (.declaration ResidentBigNumeric.naturalLowName),
        .localSet ResidentNatShift.log2Function.locals[2]!.1,
        .i32Const .uint32 0,
        .localSet ResidentNatShift.log2Function.locals[3]!.1] [
        .i32Const .uint32 32,
        .localSet ResidentNatShift.log2Function.locals[3]!.1]] =
      .ok [.localGet 0, .call valIdx, .localGet 0, .call cntIdx, .localSet 1,
        .localGet 1, .const 1, .sub, .localSet 2, .localGet 0, .localGet 2,
        .call hiIdx, .localSet 3, .localGet 3, .const 0, .eq,
        .iff 0 0 [.localGet 0, .localGet 2, .call loIdx, .localSet 3, .const 0, .localSet 4]
          [.const 32, .localSet 4]] := by
    simp only [FirTalos.instructions, FirTalos.instruction, hVal, hCnt, hHi, hLo,
      f0, f1, f2, f3, f4, Bind.bind, Except.bind, pure, Except.pure]
  have hPart2 : FirTalos.instructions sm ResidentNatShift.log2Function [] [
      .loop log2Loop [
        .localGet ResidentNatShift.log2Function.locals[2]!.1,
        .i32Const .uint32 2,
        .i32LtU,
        .ifElse [] [
          .localGet ResidentNatShift.log2Function.locals[2]!.1,
          .i32Const .uint32 1,
          .i32ShrU,
          .localSet ResidentNatShift.log2Function.locals[2]!.1,
          .localGet ResidentNatShift.log2Function.locals[3]!.1,
          .i32Const .uint32 1,
          .i32Add,
          .localSet ResidentNatShift.log2Function.locals[3]!.1,
          .br log2Loop]],
      .localGet ResidentNatShift.log2Function.locals[1]!.1,
      .i64ExtendI32U .uint64,
      .i64Const .uint64 6,
      .i64Shl,
      .localGet ResidentNatShift.log2Function.locals[3]!.1,
      .i64ExtendI32U .uint64,
      .i64Or,
      .localSet ResidentNatShift.log2Function.locals[4]!.1,
      .localGet ResidentNatShift.log2Function.locals[4]!.1,
      .i32WrapI64 .uint32,
      .localSet ResidentNatShift.log2Function.locals[5]!.1,
      .localGet ResidentNatShift.log2Function.locals[4]!.1,
      .i64Const .uint64 32,
      .i64ShrU,
      .i32WrapI64 .uint32,
      .localSet ResidentNatShift.log2Function.locals[6]!.1,
      .localGet ResidentNatShift.log2Function.locals[5]!.1,
      .localGet ResidentNatShift.log2Function.locals[6]!.1,
      .call (.declaration ResidentNumeric.makeNaturalName)] =
      .ok [.loop 0 0 log2LoopBodyProgram, .localGet 2, .extendUI32, .constI64 6, .shlI64,
        .localGet 4, .extendUI32, .orI64, .localSet 5, .localGet 5, .wrapI64, .localSet 6,
        .localGet 5, .constI64 32, .shrUI64, .wrapI64, .localSet 7, .localGet 6, .localGet 7,
        .call mkIdx] := by
    simp only [log2LoopBodyProgram, FirTalos.instructions, FirTalos.instruction, hLbl, hMk,
      f2, f3, f4, f5, f6, f7, Bind.bind, Except.bind, pure, Except.pure]
  have hPart3 : FirTalos.instructions sm ResidentNatShift.log2Function [] [
      .localSet ResidentNatShift.log2Function.locals[7]!.1,
      .i32Const .uint32 0,
      .i32Load .uint32 0,
      .localSet ResidentNatShift.log2Function.locals[8]!.1,
      .i32Const .uint32 0,
      .localGet ResidentNatShift.log2Function.locals[7]!.1,
      .i32Store .uint32 0,
      .i32Const .uint32 0,
      .i32Load .tobject 0,
      .localSet ResidentNatShift.log2Function.locals[9]!.1,
      .i32Const .uint32 0,
      .localGet ResidentNatShift.log2Function.locals[8]!.1,
      .i32Store .uint32 0,
      .localGet ResidentNatShift.log2Function.locals[9]!.1,
      .ret] =
      .ok (ResidentNat.retypeRawObjectResultProgram 8 9 10) := by
    simp only [ResidentNat.retypeRawObjectResultProgram, FirTalos.instructions, FirTalos.instruction,
      f8, f9, f10, Bind.bind, Except.bind, pure, Except.pure]
  have hAll := instructions_append_ok hPart1 (instructions_append_ok hPart2 hPart3)
  simpa only [hBody, log2Program, List.cons_append, List.nil_append] using hAll

/-- Exact fuel-free `Wasm.wp` specification of `log2Loop`: shifts `word` right by 1
and increments `bitCount` until `word < 2`, preserving all other locals and the store. -/
theorem wp_log2Loop {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {rest : Wasm.Program} {tail : List Wasm.Value}
    (w bc : UInt32) (loc : Wasm.Locals)
    (hLen : 5 ≤ loc.params.length + loc.locals.length)
    (hW : loc.get 3 = some (.i32 w))
    (hBC : loc.get 4 = some (.i32 bc))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = loc.params.length →
      loc'.locals.length = loc.locals.length →
      (∀ idx, idx ≠ 3 → idx ≠ 4 → loc'.get idx = loc.get idx) →
      loc'.get 4 = some (.i32 (bc + UInt32.ofNat w.toNat.log2)) →
      Wasm.wp m rest Q store { loc' with values := tail } env) :
    Wasm.wp m (.loop 0 0 log2LoopBodyProgram :: rest) Q store { loc with values := tail } env := by
  let Inv : Wasm.AssertionF host := fun st s =>
    st = store ∧ s.values = tail ∧
    s.params.length = loc.params.length ∧
    s.locals.length = loc.locals.length ∧
    (∀ idx, idx ≠ 3 → idx ≠ 4 → s.get idx = loc.get idx) ∧
    ∃ w' bc' : UInt32, s.get 3 = some (.i32 w') ∧ s.get 4 = some (.i32 bc') ∧
      bc' + UInt32.ofNat w'.toNat.log2 = bc + UInt32.ofNat w.toNat.log2
  let μ : Wasm.Store host → Wasm.Locals → Nat := fun _ s =>
    match s.get 3 with
    | some (.i32 w') => w'.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, w, bc, hW, hBC, rfl⟩ ?_
  rintro st s ⟨rfl, hVals, hPL, hLL, hOther, w', bc', hW', hBC', hSumEq⟩
  unfold log2LoopBodyProgram
  by_cases hLt2 : w' < 2
  · have hLog0 : w'.toNat.log2 = 0 := by
      have : w'.toNat < 2 := by simpa [UInt32.lt_iff_toNat_lt] using hLt2
      interval_cases w'.toNat <;> decide
    have hBCFinal : bc' = bc + UInt32.ofNat w.toNat.log2 := by
      simpa [hLog0] using hSumEq
    simp only [Wasm.wp_localGet_cons, hW', Wasm.wp_const_cons, Wasm.wp_ltU_cons, hLt2, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil,
      List.take_zero, List.drop_zero, List.nil_append, hVals]
    exact hCont s hPL hLL hOther (by rw [hBC', hBCFinal])
  · have hGe2 : 2 ≤ w'.toNat := by
      have := mt UInt32.lt_iff_toNat_lt.mpr hLt2; simp at this; omega
    have hShrNat : (w' >>> (1 : UInt32)).toNat = w'.toNat / 2 := by
      rw [UInt32.toNat_shiftRight]
      have h1 : (1 : UInt32).toNat % 32 = 1 := rfl
      rw [h1, Nat.shiftRight_eq_div_pow]
    have hLogStep : w'.toNat.log2 = (w' >>> (1 : UInt32)).toNat.log2 + 1 := by
      rw [hShrNat, Nat.log2_def]; simp [hGe2]
    obtain ⟨loc1, hSet1⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { s with values := .i32 (w' >>> 1) :: s.values })
      (value := .i32 (w' >>> 1)) (index := 3) (by dsimp only; omega)
    have hLen1 := FirTalos.Correctness.locals_lengths_of_set? hSet1; dsimp only at hLen1
    have hUpd1 := FirTalos.Correctness.localUpdate_of_set? hSet1
    have hBC1 : ({ loc1 with values := s.values } : Wasm.Locals).get 4 = some (.i32 bc') := by
      change loc1.get 4 = _; rw [hUpd1.2 (by decide : 4 ≠ 3)]; exact hBC'
    obtain ⟨loc2, hSet2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { loc1 with values := .i32 (bc' + 1) :: s.values })
      (value := .i32 (bc' + 1)) (index := 4) (by dsimp only; omega)
    have hLen2 := FirTalos.Correctness.locals_lengths_of_set? hSet2; dsimp only at hLen2
    have hUpd2 := FirTalos.Correctness.localUpdate_of_set? hSet2
    simp only [Wasm.wp_localGet_cons, hW', Wasm.wp_const_cons, Wasm.wp_ltU_cons, hLt2, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), Wasm.wp_localGet_cons, hW',
      Wasm.wp_const_cons, Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl,
      Wasm.wp_localSet_cons, hSet1, hBC1, Wasm.wp_add_cons,
      show (1 : UInt32) + bc' = bc' + 1 from UInt32.add_comm _ _, hSet2, Wasm.wp_br_cons,
      List.take_zero, List.drop_zero, List.nil_append]
    have hW2 : ({ loc2 with values := s.values } : Wasm.Locals).get 3 = some (.i32 (w' >>> 1)) := by
      change loc2.get 3 = _; rw [hUpd2.2 (by decide : 3 ≠ 4)]; exact hUpd1.1
    refine ⟨⟨rfl, hVals, hLen2.1.trans (hLen1.1.trans hPL), hLen2.2.trans (hLen1.2.trans hLL),
      fun idx h3 h4 => by
        rw [locals_get_with_values, hUpd2.2 h4, locals_get_with_values, hUpd1.2 h3,
          locals_get_with_values, hOther idx h3 h4],
      w' >>> 1, bc' + 1, hW2, hUpd2.1, ?_⟩, ?_⟩
    · rw [← hSumEq, hLogStep]
      have hEqAdd : bc' + (1 : UInt32) + UInt32.ofNat (w' >>> 1).toNat.log2 =
          bc' + UInt32.ofNat ((w' >>> 1).toNat.log2 + 1) := by
        rw [UInt32.ofNat_add, UInt32.add_assoc]; congr 1; rw [UInt32.add_comm]; rfl
      rw [hEqAdd]
    · simp only [μ, hW2, hW', hShrNat]; omega

/-- Complete fuel-free Wasm execution refinement for `ResidentNatShift.log2Function`
on EVERY immediate or canonical arbitrary-limb heap `Natural` whose `n.log2 ≤ maxImmediatePayload`
(covering all resident `Natural`s up to `2^25` limbs = 256 MiB): returns the exact canonical
tagged `Word32.encodeImmediate n.log2 hFits` with zero heap allocation and store unchanged! -/
theorem terminatesWith_log2_immediate {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {log2Idx : Nat} {log2Fn : Wasm.Function}
    {t : MemoryState} {store : Wasm.Store host} {w : Word32} {n : Nat} {tail : List Wasm.Value}
    (hLog2Adapted : FirTalos.function sm ResidentNatShift.log2Function = .ok log2Fn)
    (hLog2NotImp : m.imports[log2Idx]? = none)
    (hLog2At : m.funcs[log2Idx - m.imports.length]? = some log2Fn)
    (hMem : ResidentMemoryRel t store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (hRep : NaturalRep t w n)
    (hFits : n.log2 ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m log2Idx store
      ([.i32 (UInt32.ofNat w.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate n.log2 hFits).value) :: tail) := by
  have signature := FirTalos.Correctness.function_preserves_signature hLog2Adapted
  rcases signature with ⟨paramsEq, localsEq, resultsEq⟩
  have body := adapted_body_eq hLog2Adapted
    (instructions_log2Function core.validateNaturalFound core.naturalCountFound
      core.naturalHighFound core.naturalLowFound core.makeNaturalFound)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hLog2NotImp hLog2At
  rw [body]
  let arguments := [.i32 (UInt32.ofNat w.value)] ++ tail
  let entry := log2Fn.toLocals (arguments.take log2Fn.numParams).reverse
  have hPLen : entry.params.length = 1 := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq,
      ResidentNatShift.log2Function]
  have hLLen : entry.locals.length = 10 := by
    simp [entry, Wasm.Function.toLocals, localsEq, ResidentNatShift.log2Function]
  have hG0 : entry.get 0 = some (.i32 (UInt32.ofNat w.value)) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq,
      ResidentNatShift.log2Function]
  let limbs := naturalLimbs n
  let k := limbs.length
  have hKPos : 0 < k := by
    cases h : limbs with | nil => exact (naturalLimbs_ne_nil n h).elim | cons _ _ => simp [k, h]
  have hKLt32 : k < UInt32.size := by
    cases hRep with
    | immediate hIF _ =>
      have : k = 1 := by simp [k, limbs, NaturalRep.immediate_naturalLimbs hIF]
      rw [this]; decide
    | heap hdr hAdm =>
      have := hdr.aux1.toNat_lt; rwa [hAdm.limbCount] at this
  have hKSub : UInt32.ofNat k - 1 = UInt32.ofNat (k - 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le (UInt32.ofNat k) 1 (by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hKLt32]; change 1 ≤ k; omega),
      UInt32.toNat_ofNat_of_lt' hKLt32, UInt32.toNat_ofNat_of_lt' (by omega)]
    rfl
  let top : UInt64 := limbs[k - 1]'(by omega)
  have hTopAt : (naturalLimbs n)[k - 1]? = some top := List.getElem?_eq_getElem (by change k - 1 < k; omega)
  let lo : UInt32 := top.toUInt32
  let hi : UInt32 := (top >>> 32).toUInt32
  have hArith := nat_log2_of_naturalLimbs n
  have hWpBody : Wasm.wp m (log2Program core.validateNaturalIdx core.naturalCountIdx
      core.naturalHighIdx core.naturalLowIdx core.makeNaturalIdx ++
      FirTalos.functionTerminal sm ResidentNatShift.log2Function)
      (FirTalos.Correctness.FunctionBodyPost log2Fn arguments
        (fun final values => final = store ∧
          values = .i32 (UInt32.ofNat (Word32.encodeImmediate n.log2 hFits).value) :: tail))
      store { entry with values := [] } env := by
    unfold log2Program
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w.value)) from hG0]
    -- Step 1: validateNatural(value)
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep (tail := []))
    intro final1 vals1 ⟨hF1, hV1⟩
    rw [hF1, hV1]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w.value)) from hG0]
    -- Step 2: limbCount := naturalCount(value)
    apply Wasm.wp_call_tw (core.naturalCount hMem hRep (tail := []))
    intro final2 vals2 ⟨hF2, hV2⟩
    rw [hF2, hV2]
    change Wasm.wp m (.localSet 1 :: _) _ store { entry with values := [.i32 (UInt32.ofNat k)] } env
    obtain ⟨l1, hS1⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { entry with values := [.i32 (UInt32.ofNat k)] })
      (value := .i32 (UInt32.ofNat k)) (index := 1) (by dsimp only; omega)
    have hL1 := FirTalos.Correctness.locals_lengths_of_set? hS1; dsimp only at hL1
    have hU1 := FirTalos.Correctness.localUpdate_of_set? hS1
    simp only [Wasm.wp_localSet_cons, hS1, Wasm.wp_localGet_cons,
      show ({ l1 with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat k)) from hU1.1,
      Wasm.wp_const_cons, Wasm.wp_sub_cons, hKSub]
    -- Step 3: limbIndex := limbCount - 1
    obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l1 with values := [.i32 (UInt32.ofNat (k - 1))] })
      (value := .i32 (UInt32.ofNat (k - 1))) (index := 2) (by dsimp only; omega)
    have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
    have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
    have hG0_2 : ({ l2 with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w.value)) := by
      rw [locals_get_with_values, hU2.2 (by decide : 0 ≠ 2), locals_get_with_values,
        hU1.2 (by decide : 0 ≠ 1), locals_get_with_values]; exact hG0
    have hG2_2 : ({ l2 with values := [.i32 (UInt32.ofNat w.value)] } : Wasm.Locals).get 2 =
        some (.i32 (UInt32.ofNat (k - 1))) := hU2.1
    simp only [hS2, hG0_2, hG2_2]
    -- Step 4: word := naturalHigh(value, limbIndex)
    apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep hTopAt (tail := []))
    intro final3 vals3 ⟨hF3, hV3⟩
    rw [hF3, hV3]
    change Wasm.wp m (.localSet 3 :: _) _ store { l2 with values := [.i32 hi] } env
    obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l2 with values := [.i32 hi] }) (value := .i32 hi) (index := 3) (by dsimp only; omega)
    have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
    have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
    simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_localGet_cons,
      show ({ l3 with values := [] } : Wasm.Locals).get 3 = some (.i32 hi) from hU3.1,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    -- Step 5: branch on word == 0 to select (lo, 0) or (hi, 32), then run log2Loop + finish
    have hArith' :
        n.log2 = 64 * (k - 1) + (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) ∧
        (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) < 64 := hArith
    have hAfterBranch : ∀ (wInit bcInit : UInt32) (locB : Wasm.Locals),
        locB.params.length = 1 → locB.locals.length = 10 →
        locB.get 2 = some (.i32 (UInt32.ofNat (k - 1))) →
        locB.get 3 = some (.i32 wInit) →
        locB.get 4 = some (.i32 bcInit) →
        bcInit.toNat + wInit.toNat.log2 =
          (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) →
        Wasm.wp m ([.loop 0 0 log2LoopBodyProgram, .localGet 2, .extendUI32, .constI64 6,
            .shlI64, .localGet 4, .extendUI32, .orI64, .localSet 5, .localGet 5,
            .wrapI64, .localSet 6, .localGet 5, .constI64 32, .shrUI64, .wrapI64,
            .localSet 7, .localGet 6, .localGet 7, .call core.makeNaturalIdx] ++
            ResidentNat.retypeRawObjectResultProgram 8 9 10 ++
            FirTalos.functionTerminal sm ResidentNatShift.log2Function)
          (FirTalos.Correctness.FunctionBodyPost log2Fn arguments
            (fun final values => final = store ∧
              values = .i32 (UInt32.ofNat (Word32.encodeImmediate n.log2 hFits).value) :: tail))
          store { locB with values := [] } env := by
      intro wInit bcInit locB hPB hLB hB2 hB3 hB4 hSum
      simp only [List.cons_append, List.nil_append]
      apply wp_log2Loop wInit bcInit locB (by omega) hB3 hB4
      intro locC hPC hLC hCOther hC4
      have hC2 : ({ locC with values := [] } : Wasm.Locals).get 2 =
          some (.i32 (UInt32.ofNat (k - 1))) := by
        rw [show ({ locC with values := [] } : Wasm.Locals).get 2 = locC.get 2 from rfl,
          hCOther 2 (by decide) (by decide)]; exact hB2
      have hBCFinalNat : (bcInit + UInt32.ofNat wInit.toNat.log2).toNat =
          (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) := by
        have hLt64 := hArith'.2
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega), hSum]
        exact Nat.mod_eq_of_lt (by omega)
      have hRes64 :
          ((UInt64.ofNat (UInt32.ofNat (k - 1)).toNat <<< (6 : UInt64)) |||
            UInt64.ofNat (bcInit + UInt32.ofNat wInit.toNat.log2).toNat) =
          UInt64.ofNat n.log2 := by
        apply UInt64.toNat_inj.mp
        have hLogLt : n.log2 < UInt64.size := by
          unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
        rw [UInt64.toNat_ofNat_of_lt' hLogLt, UInt64.toNat_or, UInt64.toNat_shiftLeft,
          UInt64.toNat_ofNat_of_lt' (by have := (UInt32.ofNat (k - 1)).toNat_lt; simp [UInt64.size]; omega),
          UInt64.toNat_ofNat_of_lt' (by have := (bcInit + UInt32.ofNat wInit.toNat.log2).toNat_lt; simp [UInt64.size]; omega),
          UInt32.toNat_ofNat_of_lt' (by omega), hBCFinalNat]
        have h6 : (6 : UInt64).toNat % 64 = 6 := rfl
        rw [h6]
        have hKShl : (k - 1) <<< 6 < 2 ^ 64 := by
          rw [Nat.shiftLeft_eq]; simp [UInt32.size] at hKLt32; omega
        rw [Nat.mod_eq_of_lt hKShl, nat_shiftLeft_or_of_lt hArith'.2,
          show (2 : Nat) ^ 6 = 64 from rfl, Nat.mul_comm (k - 1) 64]
        exact hArith'.1.symm
      have hLoRes : UInt32.ofNat ((UInt64.ofNat n.log2).toNat % 2 ^ 32) = UInt32.ofNat n.log2 := by
        have hL32 : n.log2 < 2 ^ 32 := by unfold maxImmediatePayload at hFits; omega
        have hL64 : n.log2 < UInt64.size := by unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
        rw [UInt64.toNat_ofNat_of_lt' hL64, Nat.mod_eq_of_lt hL32]
      have hHiRes : UInt32.ofNat ((UInt64.ofNat n.log2 >>> (32 : UInt64)).toNat % 2 ^ 32) = 0 := by
        have hL32 : n.log2 < 2 ^ 32 := by unfold maxImmediatePayload at hFits; omega
        have hL64 : n.log2 < UInt64.size := by unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
        rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hL64]
        have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
        rw [h32, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hL32]
        rfl
      obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { locC with values := [.i64 (UInt64.ofNat n.log2)] })
        (value := .i64 (UInt64.ofNat n.log2)) (index := 5) (by dsimp only; omega)
      have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
      have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
      obtain ⟨l6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l5 with values := [.i32 (UInt32.ofNat n.log2)] })
        (value := .i32 (UInt32.ofNat n.log2)) (index := 6) (by dsimp only; omega)
      have hL6 := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6
      have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
      obtain ⟨l7, hS7⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l6 with values := [.i32 0] })
        (value := .i32 0) (index := 7) (by dsimp only; omega)
      have hL7 := FirTalos.Correctness.locals_lengths_of_set? hS7; dsimp only at hL7
      have hU7 := FirTalos.Correctness.localUpdate_of_set? hS7
      let resWord : UInt32 := UInt32.ofNat (Word32.encodeImmediate n.log2 hFits).value
      obtain ⟨l8, hS8⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l7 with values := [.i32 resWord] })
        (value := .i32 resWord) (index := 8) (by dsimp only; omega)
      have hL8 := FirTalos.Correctness.locals_lengths_of_set? hS8; dsimp only at hL8
      obtain ⟨l9, hS9⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l8 with values := [.i32 (store.mem.read32 0)] })
        (value := .i32 (store.mem.read32 0)) (index := 9) (by dsimp only; omega)
      have hL9 := FirTalos.Correctness.locals_lengths_of_set? hS9; dsimp only at hL9
      obtain ⟨l10, hS10⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l9 with values := [.i32 resWord] })
        (value := .i32 resWord) (index := 10) (by dsimp only; omega)
      simp only [Wasm.wp_localGet_cons, hC2, Wasm.wp_extendUI32_cons,
        Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons, show (6 % 64 : UInt64) = 6 from rfl,
        show ({ locC with values := [.i64 (UInt64.ofNat (UInt32.ofNat (k - 1)).toNat <<< 6)] } :
          Wasm.Locals).get 4 = some (.i32 (bcInit + UInt32.ofNat wInit.toNat.log2)) from hC4,
        Wasm.wp_orI64_cons, hRes64, Wasm.wp_localSet_cons, hS5,
        show ({ l5 with values := [] } : Wasm.Locals).get 5 = some (.i64 (UInt64.ofNat n.log2)) from hU5.1,
        Wasm.wp_wrapI64_cons, hLoRes, hS6,
        show ({ l6 with values := [] } : Wasm.Locals).get 5 = some (.i64 (UInt64.ofNat n.log2)) from by
          rw [locals_get_with_values, hU6.2 (by decide : 5 ≠ 6), locals_get_with_values]; exact hU5.1,
        Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 from rfl, hHiRes, hS7,
        show ({ l7 with values := [] } : Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat n.log2)) from by
          rw [locals_get_with_values, hU7.2 (by decide : 6 ≠ 7), locals_get_with_values]; exact hU6.1,
        show ({ l7 with values := [.i32 (UInt32.ofNat n.log2)] } : Wasm.Locals).get 7 =
          some (.i32 0) from hU7.1]
      apply Wasm.wp_call_tw (core.makeNatural_immediate hFits (tail := []))
      intro final4 vals4 ⟨hF4, hV4⟩
      rw [hF4, hV4]
      have hLast : ResidentNatShift.log2Function.body.getLast? = some .ret := rfl
      have hTermNil : FirTalos.functionTerminal sm ResidentNatShift.log2Function = [] := by
        unfold FirTalos.functionTerminal
        simp only [hLast]
        split
        · split <;> rfl
        · rfl
      rw [hTermNil, List.append_nil]
      apply ResidentNat.wp_retypeRawObjectResultProgram (module := m) (env := env)
        (store := store) (initial := l7) (afterRaw := l8) (afterSaved := l9) (afterResult := l10)
        (rawIndex := 8) (savedIndex := 9) (resultIndex := 10) (rawValue := resWord) (tail := [])
        hPagesPos (by decide) (by decide) hS8 hS9 hS10
      simp [FirTalos.Correctness.FunctionBodyPost, arguments, resWord,
        Wasm.Function.numParams, paramsEq, resultsEq, ResidentNatShift.log2Function]
    apply Wasm.wp_iff_cons rfl
    by_cases hHiZ : hi = 0
    · simp only [ite_eq_left hHiZ, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        show ({ l3 with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w.value)) from by
          rw [locals_get_with_values, hU3.2 (by decide : 0 ≠ 3), locals_get_with_values,
            hU2.2 (by decide : 0 ≠ 2), locals_get_with_values, hU1.2 (by decide : 0 ≠ 1),
            locals_get_with_values]; exact hG0,
        show ({ l3 with values := [.i32 (UInt32.ofNat w.value)] } : Wasm.Locals).get 2 =
            some (.i32 (UInt32.ofNat (k - 1))) from by
          rw [locals_get_with_values, hU3.2 (by decide : 2 ≠ 3), locals_get_with_values]; exact hU2.1]
      apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep hTopAt (tail := []))
      intro final3' vals3' ⟨hF3', hV3'⟩
      rw [hF3', hV3']
      change Wasm.wp m (.localSet 3 :: _) _ store { l3 with values := [.i32 lo] } env
      obtain ⟨l3', hS3'⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l3 with values := [.i32 lo] }) (value := .i32 lo) (index := 3) (by dsimp only; omega)
      have hL3' := FirTalos.Correctness.locals_lengths_of_set? hS3'; dsimp only at hL3'
      have hU3' := FirTalos.Correctness.localUpdate_of_set? hS3'
      obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l3' with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
      have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
      have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
      simp only [Wasm.wp_localSet_cons, hS3', Wasm.wp_const_cons, hS4, Wasm.wp_nil]
      exact hAfterBranch lo 0 l4 (by omega) (by omega)
        (by rw [hU4.2 (by decide : 2 ≠ 4), locals_get_with_values, hU3'.2 (by decide : 2 ≠ 3),
              locals_get_with_values, hU3.2 (by decide : 2 ≠ 3), locals_get_with_values]; exact hU2.1)
        (by rw [hU4.2 (by decide : 3 ≠ 4), locals_get_with_values]; exact hU3'.1)
        hU4.1 (by simp [hHiZ])
    · simp only [ite_eq_right hHiZ, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
      obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l3 with values := [.i32 32] }) (value := .i32 32) (index := 4) (by dsimp only; omega)
      have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
      have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
      simp only [Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
      exact hAfterBranch hi 32 l4 (by omega) (by omega)
        (by rw [hU4.2 (by decide : 2 ≠ 4), locals_get_with_values, hU3.2 (by decide : 2 ≠ 3),
              locals_get_with_values]; exact hU2.1)
        (by rw [hU4.2 (by decide : 3 ≠ 4), locals_get_with_values]; exact hU3.1)
        hU4.1 (by simp [hHiZ])
  simpa [entry, arguments, Wasm.Function.toLocals] using hWpBody

private theorem terminatesWith_mono {α : Type} {env : Wasm.HostEnv α} {m : Wasm.Module}
    {idx : Nat} {st : Wasm.Store α} {args : List Wasm.Value}
    {P Q : Wasm.Store α → List Wasm.Value → Prop}
    (h : Wasm.TerminatesWith env m idx st args P)
    (hImp : ∀ s vs, P s vs → Q s vs) :
    Wasm.TerminatesWith env m idx st args Q := by
  obtain ⟨N, hRun⟩ := h
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEq, hP⟩ := hRun fuel hle
  exact ⟨vs, st', hEq, hImp st' vs hP⟩

private theorem canonicalNatLiveTarget_noExhaust {mod : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {name : Name}
    (hNo : ∀ xs s w e, tgt name xs s w ≠ .exhausted e) :
    ∀ xs s w e, canonicalNatLiveTarget mod tables tgt name xs s w ≠ .exhausted e := by
  intro xs s w e hEx
  unfold canonicalNatLiveTarget at hEx
  split at hEx
  · exact hNo xs s w e hEx
  · cases hEx

private theorem list_mapM_eq_singleton' {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (h : xs.mapM f = some [y]) : ∃ x, xs = [x] ∧ f x = some y := by
  cases xs with
  | nil => simp at h
  | cons x xs' =>
      simp only [List.mapM_cons, Bind.bind, Option.bind] at h
      cases hx : f x with
      | none => simp [hx] at h
      | some v =>
          rw [hx] at h
          cases hRest : xs'.mapM f with
          | none => simp [hRest] at h
          | some ys =>
              rw [hRest] at h
              simp only [Pure.pure, Option.some.injEq, List.cons.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              cases xs' with
              | nil => exact ⟨x, rfl, hx⟩
              | cons z zs =>
                  simp only [List.mapM_cons, Bind.bind, Option.bind] at hRest
                  cases hz : f z with
                  | none => simp [hz] at hRest
                  | some vz =>
                      rw [hz] at hRest
                      cases hZ : zs.mapM f <;> simp [hZ, Pure.pure] at hRest

private theorem nat_from_content {h : Spec.Heap .bits32} {v : Spec.Value .bits32} {c : Content}
    {n : Nat}
    (hCont : content h v = some c) (hRead : (Leaf.read c : Option Nat) = some n) :
    (∃ hb, v = .object (.tagged n hb)) ∨
    (∃ loc cell, v = .object (.heap loc) ∧ h[loc]? = some cell ∧ cell.object = .natural n) := by
  cases v with
  | erased => simp [content] at hCont; subst hCont; simp [Leaf.read] at hRead
  | scalar _ => simp [content] at hCont; subst hCont; simp [Leaf.read] at hRead
  | object ref =>
    cases ref with
    | tagged m hb =>
      simp only [content, Option.some.injEq] at hCont
      subst hCont
      simp only [Leaf.read, Option.some.injEq] at hRead
      subst hRead
      exact .inl ⟨hb, rfl⟩
    | heap loc =>
      simp only [content] at hCont
      cases hAt : h[loc]? with
      | none => simp [hAt] at hCont
      | some cell =>
        simp only [hAt, Bind.bind, Option.bind] at hCont
        split at hCont
        · simp only [Option.some.injEq] at hCont
          subst hCont
          cases hObj : cell.object <;> rw [hObj] at hRead <;> simp [Leaf.read] at hRead
          subst hRead; exact .inr ⟨loc, cell, rfl, hAt, hObj⟩
        · simp at hCont

private theorem word32_of_specValueRel_nat {am : AddrMap} {lv : LaneValue}
    {v : Spec.Value .bits32} {h : Spec.Heap .bits32} {n : Nat}
    (hVal : SpecValueRel am (ConcreteValue.ofLaneValue lv) v)
    (hNat : (∃ hb, v = .object (.tagged n hb)) ∨
      (∃ loc cell, v = .object (.heap loc) ∧ h[loc]? = some cell ∧ cell.object = .natural n)) :
    ∃ w : Word32, lv = .word32 w := by
  rcases hNat with ⟨_, rfl⟩ | ⟨_, _, rfl, _, _⟩
  · cases lv with
    | word32 w => exact ⟨w, rfl⟩
    | word64 _ | float32Bits _ | float64Bits _ => simp [ConcreteValue.ofLaneValue] at hVal; cases hVal
  · cases lv with
    | word32 w => exact ⟨w, rfl⟩
    | word64 _ | float32Bits _ | float64Bits _ => simp [ConcreteValue.ofLaneValue] at hVal; cases hVal

/-- Extract `NatCoreInstalled` from `Decoded` + `Kept` + a calling helper adapted via `Same`. -/
theorem natCoreInstalled_of_kept {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {fs : List Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (kept : Kept art.linked.functions fs)
    (hVC : ResidentBigNumeric.validateCommonFunction ∈ fs)
    (hVN : ResidentBigNumeric.validateNaturalFunction ∈ fs)
    (hNC : ResidentBigNumeric.naturalCountFunction ∈ fs)
    (hNL : ResidentBigNumeric.naturalLowFunction ∈ fs)
    (hNH : ResidentBigNumeric.naturalHighFunction ∈ fs)
    (hMN : ResidentNumeric.makeNaturalFunction ∈ fs)
    {vnIdx ncIdx nlIdx nhIdx mnIdx : Nat}
    (hVNIdx : FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.validateNaturalName) = some vnIdx)
    (hNCIdx : FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.naturalCountName) = some ncIdx)
    (hNLIdx : FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.naturalLowName) = some nlIdx)
    (hNHIdx : FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.naturalHighName) = some nhIdx)
    (hMNIdx : FirTalos.callIndex? art.linked (.declaration ResidentNumeric.makeNaturalName) = some mnIdx) :
    ∃ core : NatCoreInstalled art.linked (translated art.linked rows),
      core.validateNaturalIdx = vnIdx ∧
      core.naturalCountIdx = ncIdx ∧
      core.naturalLowIdx = nlIdx ∧
      core.naturalHighIdx = nhIdx ∧
      core.makeNaturalIdx = mnIdx := by
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨vnAct, vnFn, vnSame, vnA, vnAt⟩ := kept_func_at d kept hVN hVNIdx
  obtain ⟨ncAct, ncFn, ncSame, ncA, ncAt⟩ := kept_func_at d kept hNC hNCIdx
  obtain ⟨nlAct, nlFn, nlSame, nlA, nlAt⟩ := kept_func_at d kept hNL hNLIdx
  obtain ⟨nhAct, nhFn, nhSame, nhA, nhAt⟩ := kept_func_at d kept hNH hNHIdx
  obtain ⟨mnAct, mnFn, mnSame, mnA, mnAt⟩ := kept_func_at d kept hMN hMNIdx
  rw [eq_of_same_noLocals ncSame rfl] at ncA
  rw [eq_of_same_noLocals mnSame rfl] at mnA
  obtain ⟨vcIdx, vcIdxEq⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.validateCommonName) vnSame vnA (by decide)
  obtain ⟨vcAct, vcFn, vcSame, vcA, vcAt⟩ := kept_func_at d kept hVC vcIdxEq
  exact ⟨{
    validateCommonIdx := vcIdx, validateNaturalIdx := vnIdx
    naturalCountIdx := ncIdx, naturalLowIdx := nlIdx
    naturalHighIdx := nhIdx, makeNaturalIdx := mnIdx
    validateCommonActual := vcAct, validateNaturalActual := vnAct
    naturalLowActual := nlAct, naturalHighActual := nhAct
    validateCommonFn := vcFn, validateNaturalFn := vnFn
    naturalCountFn := ncFn, naturalLowFn := nlFn
    naturalHighFn := nhFn, makeNaturalFn := mnFn
    validateCommonFound := vcIdxEq, validateNaturalFound := hVNIdx
    naturalCountFound := hNCIdx, naturalLowFound := hNLIdx
    naturalHighFound := hNHIdx, makeNaturalFound := hMNIdx
    validateCommonSame := vcSame, validateNaturalSame := vnSame
    naturalLowSame := nlSame, naturalHighSame := nhSame
    validateCommonAdapted := vcA, validateNaturalAdapted := vnA
    naturalCountAdapted := ncA, naturalLowAdapted := nlA
    naturalHighAdapted := nhA, makeNaturalAdapted := mnA
    validateCommonNotImp := by rw [hClosed]; rfl
    validateCommonAt := by rw [hClosed]; simpa using vcAt
    validateNaturalNotImp := by rw [hClosed]; rfl
    validateNaturalAt := by rw [hClosed]; simpa using vnAt
    naturalCountNotImp := by rw [hClosed]; rfl
    naturalCountAt := by rw [hClosed]; simpa using ncAt
    naturalLowNotImp := by rw [hClosed]; rfl
    naturalLowAt := by rw [hClosed]; simpa using nlAt
    naturalHighNotImp := by rw [hClosed]; rfl
    naturalHighAt := by rw [hClosed]; simpa using nhAt
    makeNaturalNotImp := by rw [hClosed]; rfl
    makeNaturalAt := by rw [hClosed]; simpa using mnAt }, rfl, rfl, rfl, rfl, rfl⟩

/-- **Binary `ScalarHelperOperation` for `Nat.log2` (non-allocating domain):**
Plugs directly into `ExternalOperations.ScalarHelperOperation` over
`canonicalNatLiveTarget mod tables (scalarExternalTarget mod)`.
For any hosted call where `Nat.log2` is declared `.tagged`-returning (or where the
result fits in `maxImmediatePayload`, which holds for EVERY `Nat` up to `2^25` limbs =
256 MiB!), the linked `ResidentNatShift.log2Function` refines `natTable ``Nat.log2`
with zero heap allocation, zero traps, and complete store preservation. -/
theorem natLog2_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (hDeclTy : ((mod.program.findDecl? ``Nat.log2).map (·.type)).bind ImpureType.ofExpr? =
      some .tagged)
    (kept : Kept art.linked.functions natLog2Helpers)
    (hExt : OrdinaryExternalImport hosted l ``Nat.log2) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``Nat.log2 l ResidentNatShift.log2Function := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g _ R ends store V view full z
  have hResSz := hExt.1 srcImp srcAt key
  obtain ⟨rKind, hResEq⟩ : ∃ rKind, srcImp.signature.results = #[rKind] := by
    cases hR : srcImp.signature.results.toList with
    | nil =>
      have : srcImp.signature.results.size = 0 := by simpa using congrArg List.length hR
      omega
    | cons rk tl =>
      cases tl with
      | nil => exact ⟨rk, Array.toList_inj.mp (by simpa using hR)⟩
      | cons _ _ =>
        have : srcImp.signature.results.size ≥ 2 := by
          have := congrArg List.length hR; simp at this; omega
        omega
  obtain ⟨types, hTypes, _, hHostAt⟩ := resolveHostsIn_external_at resolved srcAt key hResEq
  let op : ExternalOperation := {
    name := ``Nat.log2
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  obtain ⟨vnIdx, hVNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.validateNaturalName) same hAdapt (by decide)
  obtain ⟨ncIdx, hNCIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalCountName) same hAdapt (by decide)
  obtain ⟨nlIdx, hNLIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalLowName) same hAdapt (by decide)
  obtain ⟨nhIdx, hNHIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalHighName) same hAdapt (by decide)
  obtain ⟨mnIdx, hMNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨core, hVN, hNC, hNL, hNH, hMN⟩ := natCoreInstalled_of_kept d kept
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    hVNIdx hNCIdx hNLIdx hNHIdx hMNIdx
  rw [function_eq_of_same_ret same rfl] at hAdapt
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, _, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive := canonicalNatLive_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``Nat.log2
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalNatLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, hHasTy, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanonNat, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn1 Nat.log2) cArgs = some cRes at hTbl
    match cArgs with
    | [] | _ :: _ :: _ => cases hTbl
    | [c0] =>
      unfold fn1 fn1? at hTbl
      cases hR0 : (Leaf.read c0 : Option Nat) with
      | none => simp [hR0] at hTbl
      | some nVal =>
        simp only [hR0, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
        have hDTy : ImpureType.ofExpr? dDecl.type = some .tagged := by
          simpa [hFindD] using hDeclTy
        have hSmall : nVal.log2 ≤ maxImmediatePayload := by
          by_contra hBig
          have hCRes : cRes = .leaf (.natural nVal.log2) := by
            rw [← hTbl]; exact dite_eq_right hBig
          rw [hCRes, hDTy] at hHasTy
          simp only [Option.any_some, hasType, build, Spec.alloc,
            Spec.Value.matchesType] at hHasTy
          cases hHasTy
        have hSmallT : nVal.log2 ≤ WordSize.bits32.maxTaggedPayload := hSmall
        have hCRes : cRes = .tagged nVal.log2 hSmallT := by
          rw [← hTbl]; exact dite_eq_left hSmallT
        rw [hCRes] at hAns
        simp only [answer, TargetReply.ok.injEq] at hAns
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
        obtain ⟨v0, hQList, hContent0⟩ := list_mapM_eq_singleton'
          (by simpa [contents] using hContentsAt)
        have hQArr : q.args = #[v0] := Array.toList_inj.mp (by simpa using hQList)
        have hLanesLen : lanes.length = 1 := by
          have h := hVals.1; rw [hQArr] at h; simpa using h
        obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
          match lanes with
          | [l0] => exact ⟨l0, rfl⟩
          | [] | _ :: _ :: _ => simp at hLanesLen
        obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
        subst hArgsEq
        have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
          have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
        have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
        have hNat0 := nat_from_content hContent0 hR0
        obtain ⟨w0, rfl⟩ := word32_of_specValueRel_nat hVal0 hNat0
        have hA0 : a0 = .i32 (UInt32.ofNat w0.value) := decodePhysicalLane_word32 hDec0
        subst hA0
        obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
        have hRep0 : NaturalRep t w0 nVal :=
          naturalRep_of_specValueRel hMirr hMemRel.1 hMemRel.2.blocks hCanonNat hVal0 hAlive0 hNat0
        have hPagesPos : 0 < b.mem.pages := by
          have hCurPos : 0 < a.host.runtime.heap.heapCursor := hMemRel.1.cursorPos
          have hCurLe : a.host.runtime.heap.heapCursor ≤ a.host.runtime.heap.memory.size :=
            hMemRel.1.frontier.cursorInBounds
          have hSzEq : t.memory.size = b.mem.pages * wasmPageBytes := hMemT.size_eq
          have hMirrSz : a.host.runtime.heap.memory.size ≤ t.memory.size := hMirr.size
          have hPagePos : 0 < wasmPageBytes := by decide
          have hProdPos : 0 < b.mem.pages * wasmPageBytes := by omega
          exact Nat.pos_of_mul_pos_right hProdPos
        have hRuns := terminatesWith_log2_immediate (env := {}) core (log2Idx := i) (log2Fn := adapted)
          (tail := tail) hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFunc)
          hMemT hPagesPos hRep0 hSmall
        have hPostRel : R a' b := by
          rw [hA']
          refine store.response rel rfl rfl ?_
          refine canonicalNatLive_observe_none ?_
          exact hostedServices_observe_scalar_none hOrd hScalar
        refine terminatesWith_mono hRuns ?_
        rintro final values ⟨rfl, rfl⟩
        refine ⟨?_, hPostRel⟩
        simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
          List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalNatLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``Nat.log2)
        (scalarTable_tagged_nonLeaf hDeclTy))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

end NatLog2Exec

/-! ## Section 5: Reusable Binary-Nat `ScalarHelperOperation` Bridge, `Nat.add`, and `Nat.sub` -/

section NatBinaryBridge

/-- Canonical live-Nat binary call predicate restricting a binary `Nat` primitive `name`
to canonical live arguments `(x, y)` satisfying `P x y`. -/
def NatBinaryDomain (mod : Spec.Module) (tables : ClosureTables)
    (name : Name) (P : Nat → Nat → Prop) (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap)
    (x y : Nat) (v0 v1 : Spec.Value .bits32),
    q.name = name ∧ q.wellFormed mod ∧ LiveArgs h q.args ∧
    MemRel true tables h s am ∧ CanonicalNaturalHeap h s am ∧
    TraceRel (SpecValueRel am) args q.args ∧
    q.args = #[v0, v1] ∧
    (∃ c0, content h v0 = some c0 ∧ Leaf.read c0 = some x) ∧
    (∃ c1, content h v1 = some c1 ∧ Leaf.read c1 = some y) ∧
    P x y

/-- Target oracle wrapping `canonicalNatLiveTarget` with an explicit binary-Nat domain
predicate `P x y` on `name` (returning `.refuse` outside `P`). Used for non-allocating
`ScalarHelperOperation` instances of binary `Nat` helpers when `P x y → op x y ≤ maxImmediatePayload`. -/
noncomputable def natBinaryDomTarget (mod : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) (name : Name) (P : Nat → Nat → Prop) : TargetOracle := by
  classical
  exact fun n args s w =>
    if n = name then
      if NatBinaryDomain mod tables name P args s then tgt n args s w
      else .refuse "outside binary Nat immediate domain"
    else canonicalNatLiveTarget mod tables tgt n args s w

private theorem natBinaryDom_observe_none {mod : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {name : Name} {P : Nat → Nat → Prop} {e : ConcreteExternalEvent}
    (hNone : hostedServices.observe tgt e = none) :
    hostedServices.observe (natBinaryDomTarget mod tables tgt name P) e = none := by
  unfold hostedServices at hNone ⊢
  cases hP : e.isPanicCore
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hNone ⊢
    unfold natBinaryDomTarget
    by_cases hEq : e.name = name
    · subst hEq
      simp only [↓reduceIte]
      by_cases hD : NatBinaryDomain mod tables e.name P (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
      · simp only [hD, ↓reduceIte]; exact hNone
      · simp only [hD, ↓reduceIte]
    · simp only [hEq, ↓reduceIte]
      unfold canonicalNatLiveTarget
      by_cases hC : CanonicalNatLiveCall mod tables e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
      · simp only [hC, ↓reduceIte]; exact hNone
      · simp only [hC, ↓reduceIte]
  · simp only [hP, ↓reduceIte] at hNone ⊢; exact hNone

private theorem natBinaryDom_of_return {mod : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {name : Name} {P : Nat → Nat → Prop}
    {a a' : Wasm.Store Host} {op : ExternalOperation} {rKind : AbiKind}
    {args vs : List Wasm.Value} {lanes : List LaneValue}
    (hPin : a.host.externals = hostedServices.externals (natBinaryDomTarget mod tables tgt name P))
    (hName : op.name = name)
    (hOrd : op.isPanicCore = false)
    (hDec : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (hRan : (externalFn op rKind).invoke a args = .Return vs a') :
    NatBinaryDomain mod tables name P (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap ∧
    ∃ res mem' w' ev,
      tgt name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
        .ok res mem' w' ev := by
  obtain ⟨lanes', res, mem', w', ev, hDec', hTgt, _, _, _⟩ :=
    externalFn_return_decomp hPin hOrd hRan
  rw [hDec] at hDec'
  cases hDec'
  rw [hName] at hTgt
  unfold natBinaryDomTarget at hTgt
  simp only [↓reduceIte] at hTgt
  by_cases hD : NatBinaryDomain mod tables name P (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
  · simp only [hD, ↓reduceIte] at hTgt
    exact ⟨hD, res, mem', w', ev, hTgt⟩
  · simp only [hD, ↓reduceIte] at hTgt
    cases hTgt

private theorem natBinaryDomTarget_noExhaust {mod : Spec.Module} {tables : ClosureTables}
    {name : Name} {op : Nat → Nat → Nat} {P : Nat → Nat → Prop}
    (hTbl : scalarTable name = fn2 op)
    (hFits : ∀ x y, P x y → op x y ≤ maxImmediatePayload) :
    ∀ xs s w e,
      natBinaryDomTarget mod tables (scalarExternalTarget mod) name P name xs s w ≠ .exhausted e := by
  intro xs s w e hEx
  unfold natBinaryDomTarget at hEx
  simp only [↓reduceIte] at hEx
  by_cases hD : NatBinaryDomain mod tables name P xs s
  · simp only [hD, ↓reduceIte] at hEx
    obtain ⟨q, hSpec, am, x, y, v0, v1, hQName, hWf, hLiveArgs, hMemRel, _, hVals, hQArr,
      ⟨c0, hC0, hR0⟩, ⟨c1, hC1, hR1⟩, hPxy⟩ := hD
    unfold scalarExternalTarget withPublicHost at hEx
    cases hPub : (mod.metaOf name).publicIO with
    | true => simp [hPub] at hEx
    | false =>
      simp only [hPub, leafHost] at hEx
      cases hFind : mod.program.findDecl? name with
      | none => simp [hFind] at hEx
      | some d =>
        simp only [hFind] at hEx
        by_cases hLent : (allLentAt d.params xs && (mod.metaOf name).resultMode == .owned) = true
        · simp only [hLent, ↓reduceIte] at hEx
          cases hDecC : contentsAt s d.params xs with
          | none => simp [hDecC] at hEx
          | some cArgs =>
            simp only [hDecC, Option.bind_some, hTbl] at hEx
            cases hApp : (fn2 op) cArgs with
            | none => simp [hApp] at hEx
            | some cRes =>
              simp only [hApp] at hEx
              by_cases hAcc : (answerable cRes && (ImpureType.ofExpr? d.type).any (hasType cRes)) = true
              · simp only [hAcc, ↓reduceIte] at hEx
                obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
                rw [hQName] at hFindWf
                cases hFind.symm.trans hFindWf
                have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
                rw [← hParamsWf] at hDecC
                rw [hSameArgs.1] at hDecC
                have hEqArgs : cArgs = [c0, c1] := by
                  have hC : contents hSpec q.args = some [c0, c1] := by
                    simp only [contents, hQArr, show #[v0, v1].toList = [v0, v1] from rfl,
                      List.mapM, List.mapM.loop, hC0, hC1, Bind.bind, Option.bind, pure,
                      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                  rw [hC] at hDecC; exact Option.some.inj hDecC.symm
                rw [hEqArgs] at hApp
                simp only [fn2, fn2?, hR0, hR1, Bind.bind, Option.bind, Pure.pure,
                  Option.some.injEq] at hApp
                have hSmall : op x y ≤ WordSize.bits32.maxTaggedPayload := hFits x y hPxy
                have hTag : cRes = .tagged (op x y) hSmall := by
                  rw [← hApp]; exact dite_eq_left hSmall
                rw [hTag] at hEx
                simp only [answer] at hEx
                cases hEx
              · simp [hAcc] at hEx
        · simp [hLent] at hEx
  · simp only [hD, ↓reduceIte] at hEx
    cases hEx

/-- Reusable polymorphic `ScalarHelperOperation` builder for ANY binary `Nat` helper
`helper` whose Wasm body computes `Word32.encodeImmediate (op x y)` without allocating
on canonical live-Nat arguments satisfying `P x y`. -/
theorem natBinary_scalarHelperOperation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {name : Name} {l : Nat} {helper : Fir.Wasm.Function}
    {op : Nat → Nat → Nat} {P : Nat → Nat → Prop}
    (hTbl : scalarTable name = fn2 op)
    (hFits : ∀ x y, P x y → op x y ≤ maxImmediatePayload)
    (hExt : OrdinaryExternalImport hosted l name)
    (hExec : ∀ {rows decoded} (_ : Decoded art.linked art.bytes rows decoded)
      {i actual adapted} (_ : Same helper actual)
      (_ : FirTalos.function art.linked actual = .ok adapted)
      (_ : (translated art.linked rows).funcs[i]? = some adapted)
      {t : MemoryState} {b : Wasm.Store Unit} {w0 w1 : Word32} {x y : Nat}
      {tail : List Wasm.Value},
      ResidentMemoryRel t b.mem → 0 < b.mem.pages →
      NaturalRep t w0 x → NaturalRep t w1 y → (hP : P x y) →
      Wasm.TerminatesWith {} (translated art.linked rows) i b
        ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
        (fun final values =>
          final = b ∧
          values = .i32 (UInt32.ofNat (Word32.encodeImmediate (op x y) (hFits x y hP)).value) :: tail)) :
    ScalarHelperOperation art hosted
      (natBinaryDomTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod) name P)
      name l helper := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g _ R ends store V view full z
  have hResSz := hExt.1 srcImp srcAt key
  obtain ⟨rKind, hResEq⟩ : ∃ rKind, srcImp.signature.results = #[rKind] := by
    cases hR : srcImp.signature.results.toList with
    | nil =>
      have : srcImp.signature.results.size = 0 := by simpa using congrArg List.length hR
      omega
    | cons rk tl =>
      cases tl with
      | nil => exact ⟨rk, Array.toList_inj.mp (by simpa using hR)⟩
      | cons _ _ =>
        have : srcImp.signature.results.size ≥ 2 := by
          have := congrArg List.length hR; simp at this; omega
        omega
  obtain ⟨types, hTypes, _, hHostAt⟩ := resolveHostsIn_external_at resolved srcAt key hResEq
  let extOp : ExternalOperation := {
    name := name
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : extOp.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, _, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    obtain ⟨hDom, _, _, _, _, _⟩ :=
      natBinaryDom_of_return (op := extOp) (rKind := rKind) (store.pinned rel) rfl hOrd hDec ran
    have hScalar : scalarExternalTarget mod name
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [extOp] at hTgt
      unfold natBinaryDomTarget at hTgt
      simp only [↓reduceIte, hDom] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTblAt, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, xVal, yVal, v0, v1, hQName, hWf, hLiveArgs, hMemRel, hCanonNat,
      hVals, hQArr, ⟨c0, hC0, hR0⟩, ⟨c1, hC1, hR1⟩, hPxy⟩ := hDom
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    have hEqArgs : cArgs = [c0, c1] := by
      have hC : contents hSpec q.args = some [c0, c1] := by
        simp only [contents, hQArr, show #[v0, v1].toList = [v0, v1] from rfl,
          List.mapM, List.mapM.loop, hC0, hC1, Bind.bind, Option.bind, pure,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rw [hC] at hContentsAt; exact Option.some.inj hContentsAt.symm
    have hTblApp : (fn2 op) [c0, c1] = some cRes := by
      rw [hTbl, hEqArgs] at hTblAt
      exact hTblAt
    simp only [fn2, fn2?, hR0, hR1, Bind.bind, Option.bind, Pure.pure,
      Option.some.injEq] at hTblApp
    have hSmall : op xVal yVal ≤ maxImmediatePayload := hFits xVal yVal hPxy
    have hSmallT : op xVal yVal ≤ WordSize.bits32.maxTaggedPayload := hSmall
    have hCRes : cRes = .tagged (op xVal yVal) hSmallT := by
      rw [← hTblApp]; exact dite_eq_left hSmallT
    rw [hCRes] at hAns
    simp only [answer, TargetReply.ok.injEq] at hAns
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
    have hLanesLen : lanes.length = 2 := by
      have h := hVals.1; rw [hQArr] at h; simpa using h
    obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, lanes = [l0, l1] := by
      match lanes with
      | [l0, l1] => exact ⟨l0, l1, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp at hLanesLen
    obtain ⟨k0, k1, a0, a1, _, hArgsEq, hDec0, hDec1⟩ := decodePhysicalLanes_pair hDec
    subst hArgsEq
    have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
      have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
    have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
      have h := hVals.2 1 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
    have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
    have hAlive1 : LiveValue hSpec v1 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
    have hNat0 := nat_from_content hC0 hR0
    have hNat1 := nat_from_content hC1 hR1
    obtain ⟨w0, rfl⟩ := word32_of_specValueRel_nat hVal0 hNat0
    obtain ⟨w1, rfl⟩ := word32_of_specValueRel_nat hVal1 hNat1
    have hA0 : a0 = .i32 (UInt32.ofNat w0.value) := decodePhysicalLane_word32 hDec0
    have hA1 : a1 = .i32 (UInt32.ofNat w1.value) := decodePhysicalLane_word32 hDec1
    subst hA0; subst hA1
    obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
    have hRep0 : NaturalRep t w0 xVal :=
      naturalRep_of_specValueRel hMirr hMemRel.1 hMemRel.2.blocks hCanonNat hVal0 hAlive0 hNat0
    have hRep1 : NaturalRep t w1 yVal :=
      naturalRep_of_specValueRel hMirr hMemRel.1 hMemRel.2.blocks hCanonNat hVal1 hAlive1 hNat1
    have hPagesPos : 0 < b.mem.pages := by
      have hCurPos : 0 < a.host.runtime.heap.heapCursor := hMemRel.1.cursorPos
      have hCurLe : a.host.runtime.heap.heapCursor ≤ a.host.runtime.heap.memory.size :=
        hMemRel.1.frontier.cursorInBounds
      have hSzEq : t.memory.size = b.mem.pages * wasmPageBytes := hMemT.size_eq
      have hMirrSz : a.host.runtime.heap.memory.size ≤ t.memory.size := hMirr.size
      have hPagePos : 0 < wasmPageBytes := by decide
      have hProdPos : 0 < b.mem.pages * wasmPageBytes := by omega
      exact Nat.pos_of_mul_pos_right hProdPos
    have hRuns := hExec d same hAdapt hFunc hMemT hPagesPos hRep0 hRep1 hPxy (tail := tail)
    have hPostRel : R a' b := by
      rw [hA']
      refine store.response rel rfl rfl ?_
      refine natBinaryDom_observe_none ?_
      exact hostedServices_observe_scalar_none hOrd hScalar
    refine terminatesWith_mono hRuns ?_
    rintro final values ⟨rfl, rfl⟩
    refine ⟨?_, hPostRel⟩
    simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := natBinaryDomTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic) hTbl hFits
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-- Extract adapted `else`-branch instructions from any adapted `withImmediateNaturalPair`
function (`natAddFunction` or `natSubFunction`). -/
private theorem withImmediateNaturalPair_fallback_ok {sm : Fir.Wasm.Module}
    {f actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {imm fallback : List Fir.Wasm.Instruction}
    (same : Same f actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hBody : f.body = ResidentBigNumeric.withImmediateNaturalPair
      f.params[0]!.1 f.params[1]!.1 imm fallback) :
    ∃ targetFallback, FirTalos.instructions sm f [none] fallback = .ok targetFallback := by
  unfold FirTalos.function at hAdapt
  obtain ⟨prog, hProg, _⟩ := except_bind_ok hAdapt
  rw [same.body, (instruction_eq_of_same (sm := sm) same).2 [] f.body, hBody] at hProg
  unfold ResidentBigNumeric.withImmediateNaturalPair ResidentBigNumeric.bothImmediateNaturals at hProg
  simp only [List.cons_append, List.nil_append] at hProg
  have hStep : ∀ (inst : Fir.Wasm.Instruction) (rest : List Fir.Wasm.Instruction) (out : Wasm.Program),
      FirTalos.instructions sm f [] (inst :: rest) = .ok out →
      ∃ out', FirTalos.instructions sm f [] rest = .ok out' := by
    intro inst rest out h
    simp only [FirTalos.instructions] at h
    obtain ⟨_, _, hRest⟩ := except_bind_ok h
    obtain ⟨out', hOut', _⟩ := except_bind_ok hRest
    exact ⟨out', hOut'⟩
  obtain ⟨_, h1⟩ := hStep _ _ _ hProg
  obtain ⟨_, h2⟩ := hStep _ _ _ h1
  obtain ⟨_, h3⟩ := hStep _ _ _ h2
  obtain ⟨_, h4⟩ := hStep _ _ _ h3
  obtain ⟨_, h5⟩ := hStep _ _ _ h4
  obtain ⟨_, h6⟩ := hStep _ _ _ h5
  obtain ⟨_, h7⟩ := hStep _ _ _ h6
  simp only [FirTalos.instructions] at h7
  obtain ⟨iIf, hIf, _⟩ := except_bind_ok h7
  simp only [FirTalos.instruction] at hIf
  obtain ⟨_, _, hElseBind⟩ := except_bind_ok hIf
  obtain ⟨targetFallback, hFb, _⟩ := except_bind_ok hElseBind
  exact ⟨targetFallback, hFb⟩

private theorem immediateNaturalPairRel_of_fits {w0 w1 : Word32} {x y : Nat}
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (hw0 : w0 = Word32.encodeImmediate x hx) (hw1 : w1 = Word32.encodeImmediate y hy) :
    ImmediateNaturalPairRel w0 w1 (.tagged (UInt64.ofNat x)) (.tagged (UInt64.ofNat y))
      (UInt64.ofNat x) (UInt64.ofNat y) := by
  have hx64 : (UInt64.ofNat x).toNat = x :=
    UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hx; simp [UInt64.size]; omega)
  have hy64 : (UInt64.ofNat y).toNat = y :=
    UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hy; simp [UInt64.size]; omega)
  exact {
    leftReferenceEq := rfl
    rightReferenceEq := rfl
    leftFits := by rw [hx64]; exact hx
    rightFits := by rw [hy64]; exact hy
    leftWordEq := by simpa [hx64] using hw0
    rightWordEq := by simpa [hy64] using hw1 }

private theorem naturalRep_immediate_of_le {t : MemoryState} {w : Word32} {n : Nat}
    (hRep : NaturalRep t w n) (hLe : n ≤ maxImmediatePayload) :
    w = Word32.encodeImmediate n hLe := by
  cases hRep with
  | immediate _ hW => exact hW
  | heap hdr hAdm =>
    exfalso
    have hGt : 2 ^ 31 - 1 < n := hAdm.heapBacked
    have hLe' : n ≤ 2 ^ 31 - 1 := hLe
    omega

/-! ### Section 5A: `Nat.add` non-allocating immediate refinement -/

/-- Immediate non-allocating execution of `ResidentBigNumeric.natAddFunction` (for any
`Same`-refined linked actual, wrapping `ConcreteResidentNat.wp_immediateAddDispatch`
and `terminatesWith_naturalSumImmediate_of_adapted`). -/
theorem terminatesWith_natAdd_immediate {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host}
    {addActual sumActual makeActual : Fir.Wasm.Function}
    {addFn sumFn makeFn : Wasm.Function}
    {addIdx sumIdx makeIdx : Nat}
    {store : Wasm.Store host} {w0 w1 : Word32} {x y : Nat} {tail : List Wasm.Value}
    (hAddSame : Same ResidentBigNumeric.natAddFunction addActual)
    (hAddAdapted : FirTalos.function sm addActual = .ok addFn)
    (hAddNotImp : m.imports[addIdx]? = none)
    (hAddAt : m.funcs[addIdx - m.imports.length]? = some addFn)
    (hSumFound : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalSumName) = some sumIdx)
    (hSumSame : Same ResidentNumeric.naturalSumFunction sumActual)
    (hSumAdapted : FirTalos.function sm sumActual = .ok sumFn)
    (hSumNotImp : m.imports[sumIdx]? = none)
    (hSumAt : m.funcs[sumIdx - m.imports.length]? = some sumFn)
    (hMakeFound : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (hMakeSame : Same ResidentNumeric.makeNaturalFunction makeActual)
    (hMakeAdapted : FirTalos.function sm makeActual = .ok makeFn)
    (hMakeNotImp : m.imports[makeIdx]? = none)
    (hMakeAt : m.funcs[makeIdx - m.imports.length]? = some makeFn)
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (hw0 : w0 = Word32.encodeImmediate x hx) (hw1 : w1 = Word32.encodeImmediate y hy)
    (hSumFits : x + y ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m addIdx store
      ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hSumFits).value) :: tail) := by
  obtain ⟨sourceFallback, hShape⟩ := ResidentNat.natAddFunction_immediate_shape
  obtain ⟨targetFallback, hFb⟩ :=
    withImmediateNaturalPair_fallback_ok hAddSame hAddAdapted hShape
  have hIns := ResidentNat.instructions_natAddFunctionBody_of_shape hShape hSumFound hFb
  obtain ⟨hP, _, hR, hB⟩ := function_decomp_of_same hAddSame hAddAdapted hIns
  have hSumAd' : FirTalos.function sm ResidentNumeric.naturalSumFunction = .ok sumFn := by
    rw [← function_eq_of_same_ret hSumSame rfl]; exact hSumAdapted
  have hMakeAd' : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeFn := by
    rw [eq_of_same_noLocals hMakeSame rfl] at hMakeAdapted; exact hMakeAdapted
  have hx64 : (UInt64.ofNat x).toNat = x :=
    UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hx; simp [UInt64.size]; omega)
  have hy64 : (UInt64.ofNat y).toNat = y :=
    UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hy; simp [UInt64.size]; omega)
  have hxy64 : (UInt64.ofNat (x + y)).toNat = x + y :=
    UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hSumFits; simp [UInt64.size]; omega)
  have hPair := immediateNaturalPairRel_of_fits hx hy hw0 hw1
  have hSumRun : Wasm.TerminatesWith env m sumIdx store
      ([.i32 0, .i32 (UInt32.ofNat (UInt64.ofNat y).toNat),
        .i32 0, .i32 (UInt32.ofNat (UInt64.ofNat x).toNat)] ++ [])
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hSumFits).value) :: []) := by
    have hS := ResidentNat.terminatesWith_naturalSumImmediate_of_adapted
      (env := env) (store := store) (left := x) (right := y) (tail := [])
      hSumFits hSumAd' hMakeFound hMakeAd' hSumNotImp hSumAt hMakeNotImp hMakeAt
    simpa [hx64, hy64] using hS
  let resWord := Word32.encodeImmediate (x + y) hSumFits
  have hResRel : ValueRel (default : RefinementWitness) .tobject
      (.word32 resWord) (.object (.tagged (UInt64.ofNat (x + y)))) := by
    have hTag := TaggedReferenceRel.immediate (witness := (default : RefinementWitness))
      (UInt64.ofNat (x + y)) (by rw [hxy64]; exact hSumFits)
    have hW : Word32.encodeImmediate (UInt64.ofNat (x + y)).toNat (by rw [hxy64]; exact hSumFits) =
        resWord := by
      simp only [resWord, Word32.encodeImmediate, hxy64]
    rw [hW] at hTag
    exact .tobject (.tagged hTag)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hAddNotImp hAddAt
  rw [hB]
  let arguments := [.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail
  let entry := addFn.toLocals (arguments.take addFn.numParams).reverse
  have leftLocal : entry.get 0 = some (.i32 (UInt32.ofNat w0.value)) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentBigNumeric.natAddFunction]
  have rightLocal : entry.get 1 = some (.i32 (UInt32.ofNat w1.value)) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentBigNumeric.natAddFunction]
  have hWp : Wasm.wp m
      (ResidentPrimitives.immediateNaturalPairDispatch 0 1
          (ResidentNat.immediateAddProgram sumIdx) targetFallback ++
        FirTalos.functionTerminal sm addActual)
      (FirTalos.Correctness.FunctionBodyPost addFn arguments
        (fun final values => final = store ∧ values = .i32 (UInt32.ofNat resWord.value) :: tail))
      store { entry with values := [] } env := by
    apply ResidentNat.wp_immediateAddDispatch (module := m) (env := env) (store := store)
      (locals := entry) (rest := FirTalos.functionTerminal sm addActual) (tail := [])
      hPair hResRel leftLocal rightLocal hSumRun
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, resWord,
      Wasm.Function.numParams, hP, hR, ResidentBigNumeric.natAddFunction]
  simpa [entry, arguments, resWord, Wasm.Function.toLocals] using hWp

/-- **Binary `ScalarHelperOperation` for `Nat.add` (non-allocating immediate-sum domain):**
For all canonical immediate operands `x, y ≤ maxImmediatePayload` with `x + y ≤ maxImmediatePayload`,
the linked `ResidentBigNumeric.natAddFunction` refines `natTable ``Nat.add` with zero allocation,
zero traps, and complete store preservation. -/
theorem natAdd_immediate_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions
      [ResidentNumeric.naturalSumFunction, ResidentNumeric.makeNaturalFunction])
    (hExt : OrdinaryExternalImport hosted l ``Nat.add) :
    ScalarHelperOperation art hosted
      (natBinaryDomTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod) ``Nat.add
        (fun x y => x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload ∧ x + y ≤ maxImmediatePayload))
      ``Nat.add l ResidentBigNumeric.natAddFunction := by
  refine natBinary_scalarHelperOperation
    (op := Nat.add)
    (P := fun x y => x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload ∧ x + y ≤ maxImmediatePayload)
    rfl (fun _ _ h => h.2.2) hExt ?_
  intro rows decoded d i actual adapted same hAdapt hFunc t b w0 w1 x y tail _ _ hRep0 hRep1 hP
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨sumIdx, hSumIdx⟩ := callIndex_of_same_contains
    (callee := ResidentNumeric.naturalSumName) same hAdapt (by decide)
  obtain ⟨sumActual, sumFn, hSumSame, hSumAd, hSumAt⟩ :=
    kept_func_at (f := ResidentNumeric.naturalSumFunction) d kept (by simp) hSumIdx
  obtain ⟨makeIdx, hMakeIdx⟩ := callIndex_of_same_contains
    (callee := ResidentNumeric.makeNaturalName) hSumSame hSumAd (by decide)
  obtain ⟨makeActual, makeFn, hMakeSame, hMakeAd, hMakeAt⟩ :=
    kept_func_at (f := ResidentNumeric.makeNaturalFunction) d kept (by simp) hMakeIdx
  exact terminatesWith_natAdd_immediate (env := {})
    same hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFunc)
    hSumIdx hSumSame hSumAd (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hSumAt)
    hMakeIdx hMakeSame hMakeAd (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hMakeAt)
    hP.1 hP.2.1 (naturalRep_immediate_of_le hRep0 hP.1) (naturalRep_immediate_of_le hRep1 hP.2.1)
    hP.2.2

/-! ### Section 5B: `Nat.sub` non-allocating immediate refinement -/

/-- Immediate non-allocating execution of `ResidentBigNumeric.natSubFunction` for ALL
immediate pairs `x, y ≤ maxImmediatePayload` (wrapping
`ConcreteResidentNatSub.wp_immediateSubDispatch`). -/
theorem terminatesWith_natSub_immediate {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host}
    {subActual : Fir.Wasm.Function} {subFn : Wasm.Function} {subIdx : Nat}
    {store : Wasm.Store host} {w0 w1 : Word32} {x y : Nat} {tail : List Wasm.Value}
    (hSubSame : Same ResidentBigNumeric.natSubFunction subActual)
    (hSubAdapted : FirTalos.function sm subActual = .ok subFn)
    (hSubNotImp : m.imports[subIdx]? = none)
    (hSubAt : m.funcs[subIdx - m.imports.length]? = some subFn)
    (hPagesPos : 0 < store.mem.pages)
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (hw0 : w0 = Word32.encodeImmediate x hx) (hw1 : w1 = Word32.encodeImmediate y hy) :
    Wasm.TerminatesWith env m subIdx store
      ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) (Nat.le_trans (Nat.sub_le x y) hx)).value) :: tail) := by
  obtain ⟨sourceFallback, hShape⟩ := ResidentNatSub.natSubFunction_immediate_shape
  obtain ⟨targetFallback, hFb⟩ :=
    withImmediateNaturalPair_fallback_ok hSubSame hSubAdapted hShape
  have hIns := ResidentNatSub.instructions_natSubFunctionBody_of_shape hShape hFb
  obtain ⟨hP, hL, hR, hB⟩ := function_decomp_of_same hSubSame hSubAdapted hIns
  have hx64 : (UInt64.ofNat x).toNat = x :=
    UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hx; simp [UInt64.size]; omega)
  have hy64 : (UInt64.ofNat y).toNat = y :=
    UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hy; simp [UInt64.size]; omega)
  have hPair := immediateNaturalPairRel_of_fits hx hy hw0 hw1
  have hDiffEq : ResidentNatSub.immediateDifferenceWord hPair =
      UInt32.ofNat (Word32.encodeImmediate (x - y) (Nat.le_trans (Nat.sub_le x y) hx)).value := by
    simp [ResidentNatSub.immediateDifferenceWord, Word32.encodeImmediate, hx64, hy64]
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hSubNotImp hSubAt
  rw [hB]
  let arguments := [.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail
  let entry := subFn.toLocals (arguments.take subFn.numParams).reverse
  have leftLocal : entry.get 0 = some (.i32 (UInt32.ofNat w0.value)) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentBigNumeric.natSubFunction]
  have rightLocal : entry.get 1 = some (.i32 (UInt32.ofNat w1.value)) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentBigNumeric.natSubFunction]
  have hLocLen : entry.params.length + entry.locals.length = 19 := by
    have hP2 : entry.params.length = 2 := by
      simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
        ResidentBigNumeric.natSubFunction]
    have hL17 : entry.locals.length = 17 := by
      simp [entry, Wasm.Function.toLocals, hL, ResidentNatSub.natSubFunction_locals_size]
    omega
  obtain ⟨afterChoice, choiceSet⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { entry with values := [.i32 (ResidentNatSub.immediateDifferenceWord hPair)] })
    (value := .i32 (ResidentNatSub.immediateDifferenceWord hPair)) (index := 2) (by dsimp only; omega)
  have hLChoice := FirTalos.Correctness.locals_lengths_of_set? choiceSet; dsimp only at hLChoice
  obtain ⟨afterRaw, rawSet⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { afterChoice with values := [.i32 (ResidentNatSub.immediateDifferenceWord hPair)] })
    (value := .i32 (ResidentNatSub.immediateDifferenceWord hPair)) (index := 2) (by dsimp only; omega)
  have hLRaw := FirTalos.Correctness.locals_lengths_of_set? rawSet; dsimp only at hLRaw
  obtain ⟨afterSaved, savedSet⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { afterRaw with values := [.i32 (store.mem.read32 0)] })
    (value := .i32 (store.mem.read32 0)) (index := 3) (by dsimp only; omega)
  have hLSaved := FirTalos.Correctness.locals_lengths_of_set? savedSet; dsimp only at hLSaved
  obtain ⟨afterResult, resultSet⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { afterSaved with values := [.i32 (ResidentNatSub.immediateDifferenceWord hPair)] })
    (value := .i32 (ResidentNatSub.immediateDifferenceWord hPair)) (index := 4) (by dsimp only; omega)
  have hWp : Wasm.wp m
      (ResidentPrimitives.immediateNaturalPairDispatch 0 1
          ResidentNatSub.immediateSubProgram targetFallback ++
        FirTalos.functionTerminal sm subActual)
      (FirTalos.Correctness.FunctionBodyPost subFn arguments
        (fun final values =>
          final = store ∧
          values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) (Nat.le_trans (Nat.sub_le x y) hx)).value) :: tail))
      store { entry with values := [] } env := by
    apply ResidentNatSub.wp_immediateSubDispatch (module := m) (env := env) (store := store)
      (locals := entry) (afterChoice := afterChoice) (afterRaw := afterRaw)
      (afterSaved := afterSaved) (afterResult := afterResult)
      (rest := FirTalos.functionTerminal sm subActual) (tail := [])
      hPair hPagesPos leftLocal rightLocal choiceSet rawSet savedSet resultSet
    rw [hDiffEq]
    simp [FirTalos.Correctness.FunctionBodyPost, arguments,
      Wasm.Function.numParams, hP, hR, ResidentBigNumeric.natSubFunction]
  simpa [entry, arguments, Wasm.Function.toLocals] using hWp

/-- **Binary `ScalarHelperOperation` for `Nat.sub` (all immediate pairs — zero allocation):**
For ALL immediate operands `x, y ≤ maxImmediatePayload`, `x - y ≤ maxImmediatePayload` holds
unconditionally, and the linked `ResidentBigNumeric.natSubFunction` refines `natTable ``Nat.sub`
with zero allocation, zero traps, and complete store preservation. -/
theorem natSub_immediate_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (hExt : OrdinaryExternalImport hosted l ``Nat.sub) :
    ScalarHelperOperation art hosted
      (natBinaryDomTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod) ``Nat.sub
        (fun x y => x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload))
      ``Nat.sub l ResidentBigNumeric.natSubFunction := by
  refine natBinary_scalarHelperOperation
    (op := Nat.sub)
    (P := fun x y => x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload)
    rfl (fun x y h => Nat.le_trans (Nat.sub_le x y) h.1) hExt ?_
  intro rows decoded d i actual adapted same hAdapt hFunc t b w0 w1 x y tail _ hPagesPos hRep0 hRep1 hP
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  exact terminatesWith_natSub_immediate (env := {})
    same hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFunc)
    hPagesPos hP.1 hP.2 (naturalRep_immediate_of_le hRep0 hP.1) (naturalRep_immediate_of_le hRep1 hP.2)

end NatBinaryBridge

/-! ## Section 6: Arbitrary-Limb `Nat.land` and `Nat.lor` Execution & `ScalarHelperOperation` -/

section NatBitwiseExec

open FirTalos.Concrete.ResidentBigNumeric

private theorem naturalLimbs_len_pos (n : Nat) : 0 < (naturalLimbs n).length := by
  rw [naturalLimbs.eq_def]
  split <;> simp

private theorem naturalLimbs_getElem_toNat : ∀ (n j : Nat) (hj : j < (naturalLimbs n).length),
    ((naturalLimbs n)[j]).toNat = (n / 2 ^ (64 * j)) % 2 ^ 64 := by
  intro n
  refine Nat.strongRecOn n (fun n ih j hj => ?_)
  have hDef := naturalLimbs.eq_def n
  generalize hLs : naturalLimbs n = ls at hj ⊢
  rw [hLs] at hDef
  subst hDef
  by_cases hLt : n < UInt64.size
  · simp only [dite_eq_left hLt] at hj ⊢
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have hLt64 : n < 2 ^ 64 := hLt
    rw [List.getElem_singleton, UInt64.toNat_ofNat_of_lt' hLt, Nat.mul_zero, Nat.pow_zero,
      Nat.div_one, Nat.mod_eq_of_lt hLt64]
  · simp only [dite_eq_right hLt] at hj ⊢
    cases j with
    | zero =>
      have hModLt : n % UInt64.size < UInt64.size := Nat.mod_lt _ (by decide)
      rw [List.getElem_cons_zero, UInt64.toNat_ofNat_of_lt' hModLt, Nat.mul_zero, Nat.pow_zero,
        Nat.div_one]; rfl
    | succ j' =>
      have hSzPos : 0 < UInt64.size := by decide
      have hDivLt : n / UInt64.size < n :=
        Nat.div_lt_self (by omega) (by decide)
      have hRec := ih (n / UInt64.size) hDivLt j' (by simpa using hj)
      simpa only [List.getElem_cons_succ] using hRec.trans (by
        rw [Nat.div_div_eq_div_mul]
        have hSz : UInt64.size = 2 ^ 64 := rfl
        rw [hSz, ← Nat.pow_add, show 64 + 64 * j' = 64 * (j' + 1) by omega])

private theorem naturalLimbs_div_eq_zero_of_ge : ∀ (n j : Nat),
    (naturalLimbs n).length ≤ j → n / 2 ^ (64 * j) = 0 := by
  intro n
  refine Nat.strongRecOn n (fun n ih j hj => ?_)
  rw [naturalLimbs.eq_def] at hj
  by_cases hLt : n < UInt64.size
  · simp only [dite_eq_left hLt, List.length_singleton] at hj
    have hSz : UInt64.size = 2 ^ 64 := rfl
    have hPow : 2 ^ 64 ≤ 2 ^ (64 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (hSz ▸ hLt) hPow)
  · simp only [dite_eq_right hLt, List.length_cons] at hj
    cases j with
    | zero => omega
    | succ j' =>
      have hSzPos : 0 < UInt64.size := by decide
      have hDivLt : n / UInt64.size < n :=
        Nat.div_lt_self (by omega) (by decide)
      have hRec := ih (n / UInt64.size) hDivLt j' (by omega)
      rw [Nat.div_div_eq_div_mul] at hRec
      have hSz : UInt64.size = 2 ^ 64 := rfl
      rw [hSz, ← Nat.pow_add, show 64 + 64 * j' = 64 * (j' + 1) by omega] at hRec
      exact hRec

private theorem nat_land_limb_div_mod (x y j : Nat) :
    (((x / 2 ^ (64 * j)) % 2 ^ 64) &&& ((y / 2 ^ (64 * j)) % 2 ^ 64)) =
    ((x &&& y) / 2 ^ (64 * j)) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases hi : i < 64
  · simp [hi]
  · simp [hi]

private theorem nat_lor_limb_div_mod (x y j : Nat) :
    (((x / 2 ^ (64 * j)) % 2 ^ 64) ||| ((y / 2 ^ (64 * j)) % 2 ^ 64)) =
    ((x ||| y) / 2 ^ (64 * j)) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
  by_cases hi : i < 64
  · simp [hi]
  · simp [hi]

private theorem u64_land_words_zero_iff (a b : UInt64) :
    (a.toUInt32 &&& b.toUInt32 = 0 ∧ (a >>> 32).toUInt32 &&& (b >>> 32).toUInt32 = 0) ↔
    (a.toNat &&& b.toNat = 0) := by
  constructor
  · rintro ⟨hLo, hHi⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_cases h64 : i < 64
    · by_cases h32 : i < 32
      · have hL := congrArg (fun u : UInt32 => u.toNat.testBit i) hLo
        simp only [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt32.toNat_zero, Nat.zero_testBit,
          Nat.testBit_and, Nat.testBit_mod_two_pow, decide_eq_true h32, Bool.true_and] at hL
        exact hL
      · have hSub : i - 32 < 32 := by omega
        have hH := congrArg (fun u : UInt32 => u.toNat.testBit (i - 32)) hHi
        simp only [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
          show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
          UInt32.toNat_zero, Nat.zero_testBit, Nat.testBit_and, Nat.testBit_mod_two_pow,
          decide_eq_true hSub, Bool.true_and, Nat.testBit_div_two_pow,
          show i - 32 + 32 = i by omega] at hH
        exact hH
    · have hA : a.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hA]
  · intro hZ
    constructor
    · apply UInt32.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt32.toNat_zero,
        Nat.zero_testBit, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases h32 : i < 32
      · have h := congrArg (fun k => k.testBit i) hZ
        rw [Nat.testBit_and, Nat.zero_testBit] at h
        simpa [h32] using h
      · simp [h32]
    · apply UInt32.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
        UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
        show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, UInt32.toNat_zero, Nat.zero_testBit, Nat.testBit_and,
        Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_div_two_pow]
      by_cases h32 : i < 32
      · have h := congrArg (fun k => k.testBit (i + 32)) hZ
        rw [Nat.testBit_and, Nat.zero_testBit] at h
        simpa [h32] using h
      · simp [h32]

private theorem u64_land_limb0_words {x y : Nat} (hFits : x &&& y ≤ maxImmediatePayload) :
    let lx := (naturalLimbs x)[0]'(naturalLimbs_len_pos x)
    let ly := (naturalLimbs y)[0]'(naturalLimbs_len_pos y)
    lx.toUInt32 &&& ly.toUInt32 = UInt32.ofNat (x &&& y) ∧
    (lx >>> 32).toUInt32 &&& (ly >>> 32).toUInt32 = 0 := by
  dsimp only
  have hLx : ((naturalLimbs x)[0]'(naturalLimbs_len_pos x)).toNat = x % 2 ^ 64 := by
    simpa using naturalLimbs_getElem_toNat x 0 (naturalLimbs_len_pos x)
  have hLy : ((naturalLimbs y)[0]'(naturalLimbs_len_pos y)).toNat = y % 2 ^ 64 := by
    simpa using naturalLimbs_getElem_toNat y 0 (naturalLimbs_len_pos y)
  have hAndEq : ((naturalLimbs x)[0]'(naturalLimbs_len_pos x)).toNat &&&
      ((naturalLimbs y)[0]'(naturalLimbs_len_pos y)).toNat = x &&& y := by
    rw [hLx, hLy]
    have h := nat_land_limb_div_mod x y 0
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h]
    exact Nat.mod_eq_of_lt (by unfold maxImmediatePayload at hFits; omega)
  constructor
  · apply UInt32.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    have hLt32 : x &&& y < UInt32.size := by unfold maxImmediatePayload at hFits; simp [UInt32.size]; omega
    rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
      UInt32.toNat_ofNat_of_lt' hLt32, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow]
    by_cases h32 : i < 32
    · have h := congrArg (fun k => k.testBit i) hAndEq
      rw [Nat.testBit_and] at h
      simpa [h32] using h
    · have hLt : x &&& y < 2 ^ i :=
        Nat.lt_of_lt_of_le (m := 2 ^ 31) (by unfold maxImmediatePayload at hFits; omega)
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp [h32, Nat.testBit_lt_two_pow hLt]
  · apply UInt32.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
      UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, UInt32.toNat_zero, Nat.zero_testBit, Nat.testBit_and,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_div_two_pow]
    by_cases h32 : i < 32
    · have h := congrArg (fun k => k.testBit (i + 32)) hAndEq
      rw [Nat.testBit_and] at h
      have hLt : x &&& y < 2 ^ (i + 32) :=
        Nat.lt_of_lt_of_le (m := 2 ^ 31) (by unfold maxImmediatePayload at hFits; omega)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hLt] at h
      simpa [h32] using h
    · simp [h32]

private def landPartsProgram (nlIdx nhIdx : Nat) : Wasm.Program := [
  .localGet 0, .localGet 5, .call nlIdx,
  .localGet 1, .localGet 5, .call nlIdx,
  .and, .localSet 7,
  .localGet 0, .localGet 5, .call nhIdx,
  .localGet 1, .localGet 5, .call nhIdx,
  .and, .localSet 8]

private def landFinishProgram (nlIdx nhIdx mnIdx : Nat) (allocTail : Wasm.Program) : Wasm.Program := [
  .localGet 6, .const 0, .eq,
  .iff 0 0 [.const 1, .ret] [],
  .localGet 6, .const 1, .eq,
  .iff 0 0 ([.const 0, .localSet 5] ++ landPartsProgram nlIdx nhIdx ++
    [.localGet 7, .localGet 8, .call mnIdx] ++
    ResidentNat.retypeRawObjectResultProgram 10 11 12) []] ++ allocTail

private def landScanBodyProgram (nlIdx nhIdx mnIdx : Nat) (allocTail : Wasm.Program) : Wasm.Program := [
  .localGet 5, .localGet 4, .eq,
  .iff 0 0 (landFinishProgram nlIdx nhIdx mnIdx allocTail) []] ++
  landPartsProgram nlIdx nhIdx ++ [
  .localGet 7, .const 0, .eq,
  .localGet 8, .const 0, .eq,
  .and,
  .iff 0 0 [] [.localGet 5, .const 1, .add, .localSet 6],
  .localGet 5, .const 1, .add, .localSet 5,
  .br 0]

private def landProgram (vnIdx ncIdx nlIdx nhIdx mnIdx : Nat) (allocTail : Wasm.Program) : Wasm.Program := [
  .localGet 0, .call vnIdx,
  .localGet 1, .call vnIdx,
  .localGet 0, .call ncIdx, .localSet 2,
  .localGet 1, .call ncIdx, .localSet 3,
  .localGet 2, .localGet 3, .ltU,
  .iff 0 0 [.localGet 2, .localSet 4] [.localGet 3, .localSet 4],
  .const 0, .localSet 5,
  .const 0, .localSet 6,
  .loop 0 0 (landScanBodyProgram nlIdx nhIdx mnIdx allocTail)]

private theorem instructions_append_inv {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {lbl : LabelContext}
    {xs ys : List Fir.Wasm.Instruction} {out : Wasm.Program}
    (h : FirTalos.instructions sm f lbl (xs ++ ys) = .ok out) :
    ∃ px py, FirTalos.instructions sm f lbl xs = .ok px ∧
      FirTalos.instructions sm f lbl ys = .ok py ∧ out = px ++ py := by
  induction xs generalizing out with
  | nil => exact ⟨[], out, by simp [FirTalos.instructions, pure, Except.pure], h, rfl⟩
  | cons x xs ih =>
    simp only [List.cons_append, FirTalos.instructions] at h ⊢
    obtain ⟨ix, hix, hRest⟩ := except_bind_ok h
    obtain ⟨r, hr, hEq⟩ := except_bind_ok hRest
    obtain ⟨px, py, hpx, hpy, hR⟩ := ih hr
    have hOut : out = ix :: r := (Except.ok.inj hEq).symm
    exact ⟨ix :: px, py, by rw [hix, hpx]; rfl, hpy, by rw [hOut, hR]; rfl⟩

private theorem instructions_drop_ok {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {lbl : LabelContext} {xs : List Fir.Wasm.Instruction} {out : Wasm.Program}
    (n : Nat) (h : FirTalos.instructions sm f lbl xs = .ok out) :
    ∃ py, FirTalos.instructions sm f lbl (xs.drop n) = .ok py := by
  rw [← List.take_append_drop n xs] at h
  obtain ⟨_, py, _, hpy, _⟩ := instructions_append_inv h
  exact ⟨py, hpy⟩

private theorem instructions_landFunction {sm : Fir.Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {vnIdx ncIdx nlIdx nhIdx mnIdx : Nat}
    (same : Same ResidentNatArithmetic.landFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hVN : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some vnIdx)
    (hNC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some ncIdx)
    (hNL : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some nlIdx)
    (hNH : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some nhIdx)
    (hMN : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mnIdx) :
    ∃ allocTail,
      FirTalos.instructions sm ResidentNatArithmetic.landFunction []
        ResidentNatArithmetic.landFunction.body =
      .ok (landProgram vnIdx ncIdx nlIdx nhIdx mnIdx allocTail) := by
  unfold FirTalos.function at hAdapt
  obtain ⟨prog, hProg, _⟩ := except_bind_ok hAdapt
  rw [same.body, (instruction_eq_of_same (sm := sm) same).2 [] ResidentNatArithmetic.landFunction.body] at hProg
  let f := ResidentNatArithmetic.landFunction
  let pPre : List Fir.Wasm.Instruction := [
    .localGet ⟨`left⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet ⟨`right⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet ⟨`left⟩, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet ⟨`leftCount⟩,
    .localGet ⟨`right⟩, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet ⟨`rightCount⟩,
    .localGet ⟨`leftCount⟩, .localGet ⟨`rightCount⟩, .i32LtU,
    .ifElse [.localGet ⟨`leftCount⟩, .localSet ⟨`countValue⟩]
      [.localGet ⟨`rightCount⟩, .localSet ⟨`countValue⟩],
    .i32Const .uint32 0, .localSet ⟨`indexValue⟩,
    .i32Const .uint32 0, .localSet ⟨`lastNonzero⟩]
  let pParts : List Fir.Wasm.Instruction := [
    .localGet ⟨`left⟩, .localGet ⟨`indexValue⟩, .call (.declaration ResidentBigNumeric.naturalLowName),
    .localGet ⟨`right⟩, .localGet ⟨`indexValue⟩, .call (.declaration ResidentBigNumeric.naturalLowName),
    .i32And, .localSet ⟨`lowValue⟩,
    .localGet ⟨`left⟩, .localGet ⟨`indexValue⟩, .call (.declaration ResidentBigNumeric.naturalHighName),
    .localGet ⟨`right⟩, .localGet ⟨`indexValue⟩, .call (.declaration ResidentBigNumeric.naturalHighName),
    .i32And, .localSet ⟨`highValue⟩]
  let pRetype : List Fir.Wasm.Instruction := [
    .localGet ⟨`lowValue⟩, .localGet ⟨`highValue⟩, .call (.declaration ResidentNumeric.makeNaturalName),
    .localSet ⟨`raw⟩, .i32Const .uint32 0, .i32Load .uint32 0, .localSet ⟨`savedScratch⟩,
    .i32Const .uint32 0, .localGet ⟨`raw⟩, .i32Store .uint32 0,
    .i32Const .uint32 0, .i32Load .tobject 0, .localSet ⟨`objectResult⟩,
    .i32Const .uint32 0, .localGet ⟨`savedScratch⟩, .i32Store .uint32 0,
    .localGet ⟨`objectResult⟩, .ret]
  let pFinHead : List Fir.Wasm.Instruction := [
    .localGet ⟨`lastNonzero⟩, .i32Const .uint32 0, .i32Eq,
    .ifElse [.i32Const .tobject 1, .ret] [],
    .localGet ⟨`lastNonzero⟩, .i32Const .uint32 1, .i32Eq,
    .ifElse ([.i32Const .uint32 0, .localSet ⟨`indexValue⟩] ++ pParts ++ pRetype) []]
  let pScanTail : List Fir.Wasm.Instruction := [
    .localGet ⟨`lowValue⟩, .i32Const .uint32 0, .i32Eq,
    .localGet ⟨`highValue⟩, .i32Const .uint32 0, .i32Eq,
    .i32And,
    .ifElse [] [.localGet ⟨`indexValue⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`lastNonzero⟩],
    .localGet ⟨`indexValue⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`indexValue⟩,
    .br ⟨`natLandScanLoop⟩]
  -- Extract the exact concrete decomposition of `landFunction.body` via `rfl`!
  have hBodyDecomp : ∃ srcAlloc,
      f.body = pPre ++ [.loop ⟨`natLandScanLoop⟩
        ([.localGet ⟨`indexValue⟩, .localGet ⟨`countValue⟩, .i32Eq,
          .ifElse (pFinHead ++ srcAlloc) []] ++ pParts ++ pScanTail)] :=
    ⟨_, rfl⟩
  obtain ⟨srcAlloc, hBodyEq⟩ := hBodyDecomp
  rw [hBodyEq] at hProg
  obtain ⟨_, pLoop, _, hLoopOk, _⟩ := instructions_append_inv hProg
  simp only [FirTalos.instructions, FirTalos.instruction] at hLoopOk
  obtain ⟨_, hLp, _⟩ := except_bind_ok hLoopOk
  obtain ⟨lpBody, hLpBody, _⟩ := except_bind_ok hLp
  obtain ⟨pL1, _, hpL1, _, _⟩ := instructions_append_inv (xs := [.localGet ⟨`indexValue⟩, .localGet ⟨`countValue⟩, .i32Eq, .ifElse (pFinHead ++ srcAlloc) []]) (by simpa only [List.append_assoc] using hLpBody)
  obtain ⟨_, hpIfFin⟩ := instructions_drop_ok 3 hpL1
  simp only [List.drop, FirTalos.instructions, FirTalos.instruction] at hpIfFin
  obtain ⟨_, hIfF, _⟩ := except_bind_ok hpIfFin
  obtain ⟨finProg, hFinProg, _⟩ := except_bind_ok hIfF
  obtain ⟨_, allocTail, _, hAllocTail, _⟩ := instructions_append_inv hFinProg
  refine ⟨allocTail, ?_⟩
  have hPreOk : FirTalos.instructions sm f [] pPre =
      .ok [.localGet 0, .call vnIdx, .localGet 1, .call vnIdx,
        .localGet 0, .call ncIdx, .localSet 2,
        .localGet 1, .call ncIdx, .localSet 3,
        .localGet 2, .localGet 3, .ltU,
        .iff 0 0 [.localGet 2, .localSet 4] [.localGet 3, .localSet 4],
        .const 0, .localSet 5, .const 0, .localSet 6] := by
    simp only [pPre, f, ResidentNatArithmetic.landFunction,
      FirTalos.instructions, FirTalos.instruction,
      hVN, hNC, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hPartsOk : ∀ lbl, FirTalos.instructions sm f lbl pParts =
      .ok (landPartsProgram nlIdx nhIdx) := by
    intro lbl
    simp only [pParts, landPartsProgram, f, ResidentNatArithmetic.landFunction,
      FirTalos.instructions, FirTalos.instruction,
      hNL, hNH, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hRetypeOk : ∀ lbl, FirTalos.instructions sm f lbl pRetype =
      .ok ([.localGet 7, .localGet 8, .call mnIdx] ++
        ResidentNat.retypeRawObjectResultProgram 10 11 12) := by
    intro lbl
    simp only [pRetype, ResidentNat.retypeRawObjectResultProgram, f, ResidentNatArithmetic.landFunction,
      FirTalos.instructions, FirTalos.instruction,
      hMN, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hArm1Ok : FirTalos.instructions sm f [none, none, some ⟨`natLandScanLoop⟩]
      ([.i32Const .uint32 0, .localSet ⟨`indexValue⟩] ++ pParts ++ pRetype) =
      .ok ([.const 0, .localSet 5] ++ landPartsProgram nlIdx nhIdx ++
        [.localGet 7, .localGet 8, .call mnIdx] ++
        ResidentNat.retypeRawObjectResultProgram 10 11 12) := by
    have hZ : FirTalos.instructions sm f [none, none, some ⟨`natLandScanLoop⟩]
        [.i32Const .uint32 0, .localSet ⟨`indexValue⟩] = .ok [.const 0, .localSet 5] := by
      simp only [f, ResidentNatArithmetic.landFunction, FirTalos.instructions, FirTalos.instruction,
        Bind.bind, Except.bind, pure, Except.pure]; rfl
    have h12 := instructions_append_ok hZ (hPartsOk _)
    simpa only [List.append_assoc] using instructions_append_ok h12 (hRetypeOk _)
  have hFinHeadOk : FirTalos.instructions sm f [none, some ⟨`natLandScanLoop⟩] pFinHead =
      .ok [.localGet 6, .const 0, .eq,
        .iff 0 0 [.const 1, .ret] [],
        .localGet 6, .const 1, .eq,
        .iff 0 0 ([.const 0, .localSet 5] ++ landPartsProgram nlIdx nhIdx ++
          [.localGet 7, .localGet 8, .call mnIdx] ++
          ResidentNat.retypeRawObjectResultProgram 10 11 12) []] := by
    simp only [pFinHead, FirTalos.instructions, FirTalos.instruction, hArm1Ok,
      Bind.bind, Except.bind, pure, Except.pure]
    simp only [f, ResidentNatArithmetic.landFunction]; rfl
  have hFinFull : FirTalos.instructions sm f [none, some ⟨`natLandScanLoop⟩] (pFinHead ++ srcAlloc) =
      .ok (landFinishProgram nlIdx nhIdx mnIdx allocTail) :=
    instructions_append_ok hFinHeadOk hAllocTail
  have hScanTailOk : FirTalos.instructions sm f [some ⟨`natLandScanLoop⟩] pScanTail =
      .ok [.localGet 7, .const 0, .eq, .localGet 8, .const 0, .eq, .and,
        .iff 0 0 [] [.localGet 5, .const 1, .add, .localSet 6],
        .localGet 5, .const 1, .add, .localSet 5, .br 0] := by
    simp only [pScanTail, f, ResidentNatArithmetic.landFunction,
      FirTalos.instructions, FirTalos.instruction, FirTalos.findLabel?,
      Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hLoopHeadOk : FirTalos.instructions sm f [some ⟨`natLandScanLoop⟩]
      [.localGet ⟨`indexValue⟩, .localGet ⟨`countValue⟩, .i32Eq, .ifElse (pFinHead ++ srcAlloc) []] =
      .ok [.localGet 5, .localGet 4, .eq, .iff 0 0 (landFinishProgram nlIdx nhIdx mnIdx allocTail) []] := by
    simp only [FirTalos.instructions, FirTalos.instruction, hFinFull,
      Bind.bind, Except.bind, pure, Except.pure]
    simp only [f, ResidentNatArithmetic.landFunction]; rfl
  have hLoopAll : FirTalos.instructions sm f [some ⟨`natLandScanLoop⟩]
      ([.localGet ⟨`indexValue⟩, .localGet ⟨`countValue⟩, .i32Eq, .ifElse (pFinHead ++ srcAlloc) []] ++
        pParts ++ pScanTail) =
      .ok (landScanBodyProgram nlIdx nhIdx mnIdx allocTail) := by
    have h12 := instructions_append_ok hLoopHeadOk (hPartsOk _)
    simpa only [landScanBodyProgram, List.append_assoc] using instructions_append_ok h12 hScanTailOk
  rw [hBodyEq]
  apply instructions_append_ok hPreOk
  simp only [FirTalos.instructions, FirTalos.instruction, hLoopAll, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Arbitrary-limb non-allocating execution of `ResidentNatArithmetic.landFunction`:
for ANY canonical `NaturalRep` operands `x, y` (immediate OR arbitrarily large multi-limb!)
whose bitwise AND fits in an immediate (`x &&& y ≤ maxImmediatePayload`, which includes ALL
immediate pairs and ALL mixed immediate/big-Nat pairs!), `landFunction` scans all
`min (naturalLimbs x).length (naturalLimbs y).length` limbs and returns the canonical tagged
`Word32.encodeImmediate (x &&& y)` with zero heap allocation and complete store preservation. -/
theorem terminatesWith_land_immediate {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {landActual : Fir.Wasm.Function} {landFn : Wasm.Function} {landIdx : Nat}
    {t : MemoryState} {store : Wasm.Store host} {w0 w1 : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (hSame : Same ResidentNatArithmetic.landFunction landActual)
    (hAdapted : FirTalos.function sm landActual = .ok landFn)
    (hNotImp : m.imports[landIdx]? = none)
    (hAt : m.funcs[landIdx - m.imports.length]? = some landFn)
    (hMem : ResidentMemoryRel t store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (hRep0 : NaturalRep t w0 x) (hRep1 : NaturalRep t w1 y)
    (hFits : x &&& y ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m landIdx store
      ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x &&& y) hFits).value) :: tail) := by
  obtain ⟨allocTail, hIns⟩ := instructions_landFunction hSame hAdapted
    core.validateNaturalFound core.naturalCountFound core.naturalLowFound
    core.naturalHighFound core.makeNaturalFound
  obtain ⟨hP, hL, hR, hB⟩ := function_decomp_of_same hSame hAdapted hIns
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hAt
  rw [hB]
  let lx := naturalLimbs x
  let ly := naturalLimbs y
  let cx := lx.length
  let cy := ly.length
  let c := min cx cy
  have hCxPos : 0 < cx := naturalLimbs_len_pos x
  have hCyPos : 0 < cy := naturalLimbs_len_pos y
  have hCxLt32 : cx < UInt32.size := by
    dsimp only [cx, lx]
    cases hRep0 with
    | immediate hF _ => rw [NaturalRep.immediate_naturalLimbs hF, List.length_singleton]; decide
    | heap hdr hA => have := hdr.aux1.toNat_lt; rw [hA.limbCount] at this; exact this
  have hCyLt32 : cy < UInt32.size := by
    dsimp only [cy, ly]
    cases hRep1 with
    | immediate hF _ => rw [NaturalRep.immediate_naturalLimbs hF, List.length_singleton]; decide
    | heap hdr hA => have := hdr.aux1.toNat_lt; rw [hA.limbCount] at this; exact this
  have hCLt32 : c < UInt32.size := by omega
  have hCPos : 0 < c := by omega
  let w0u := UInt32.ofNat w0.value
  let w1u := UInt32.ofNat w1.value
  let resWord : UInt32 := UInt32.ofNat (Word32.encodeImmediate (x &&& y) hFits).value
  let arguments := [.i32 w1u, .i32 w0u] ++ tail
  let entry := landFn.toLocals (arguments.take landFn.numParams).reverse
  have hPLen : entry.params.length = 2 := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatArithmetic.landFunction]
  have hLLen : entry.locals.length = 11 := by
    simp [entry, Wasm.Function.toLocals, hL, ResidentNatArithmetic.landFunction]
  have hG0 : entry.get 0 = some (.i32 w0u) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatArithmetic.landFunction]
  have hG1 : entry.get 1 = some (.i32 w1u) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatArithmetic.landFunction]
  have hPost : FirTalos.Correctness.FunctionBodyPost landFn arguments
      (fun final values => final = store ∧ values = .i32 resWord :: tail)
      (.Return store [.i32 resWord]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, resWord,
      Wasm.Function.numParams, hP, hR, ResidentNatArithmetic.landFunction]
  -- Helper: WP for `landPartsProgram` at any valid index `idx < c`
  have hWpParts : ∀ (idx : Nat) (hIdx : idx < c) (loc : Wasm.Locals)
      (rest : Wasm.Program) (Q : Wasm.Assertion host),
      loc.params.length = 2 → loc.locals.length = 11 →
      loc.get 0 = some (.i32 w0u) → loc.get 1 = some (.i32 w1u) →
      loc.get 5 = some (.i32 (UInt32.ofNat idx)) →
      (∀ (loc' : Wasm.Locals), loc'.params.length = 2 → loc'.locals.length = 11 →
        (∀ j, j ≠ 7 → j ≠ 8 → loc'.get j = loc.get j) →
        loc'.get 7 = some (.i32 ((lx[idx]'(by omega)).toUInt32 &&& (ly[idx]'(by omega)).toUInt32)) →
        loc'.get 8 = some (.i32 (((lx[idx]'(by omega)) >>> 32).toUInt32 &&& ((ly[idx]'(by omega)) >>> 32).toUInt32)) →
        Wasm.wp m rest Q store { loc' with values := [] } env) →
      Wasm.wp m (landPartsProgram core.naturalLowIdx core.naturalHighIdx ++ rest) Q store
        { loc with values := [] } env := by
    intro idx hIdx loc rest Q hPL hLL hL0 hL1 hL5 hCont
    let lxI := lx[idx]'(by omega)
    let lyI := ly[idx]'(by omega)
    have hAtX : (naturalLimbs x)[idx]? = some lxI := List.getElem?_eq_getElem (by dsimp only [c, cx, lx] at hIdx; omega)
    have hAtY : (naturalLimbs y)[idx]? = some lyI := List.getElem?_eq_getElem (by dsimp only [c, cy, ly] at hIdx; omega)
    unfold landPartsProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ loc with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hL0,
      show ({ loc with values := [.i32 w0u] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat idx)) from hL5]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep0 hAtX (tail := []))
    intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    simp only [Wasm.wp_localGet_cons,
      show ({ loc with values := [.i32 lxI.toUInt32] } : Wasm.Locals).get 1 = some (.i32 w1u) from hL1,
      show ({ loc with values := [.i32 w1u, .i32 lxI.toUInt32] } : Wasm.Locals).get 5 =
        some (.i32 (UInt32.ofNat idx)) from hL5]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep1 hAtY (tail := [.i32 lxI.toUInt32]))
    intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
    have hAndLoComm : lyI.toUInt32 &&& lxI.toUInt32 = lxI.toUInt32 &&& lyI.toUInt32 :=
      UInt32.and_comm _ _
    simp only [Wasm.wp_and_cons, hAndLoComm]
    obtain ⟨loc1, hS1⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { loc with values := [.i32 (lxI.toUInt32 &&& lyI.toUInt32)] })
      (value := .i32 (lxI.toUInt32 &&& lyI.toUInt32)) (index := 7) (by dsimp only; omega)
    have hL1' := FirTalos.Correctness.locals_lengths_of_set? hS1; dsimp only at hL1'
    have hU1 := FirTalos.Correctness.localUpdate_of_set? hS1
    have h1_0 : ({ loc1 with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) := by
      rw [locals_get_with_values, hU1.2 (by decide : 0 ≠ 7), locals_get_with_values]; exact hL0
    have h1_5 : ({ loc1 with values := [.i32 w0u] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat idx)) := by
      rw [locals_get_with_values, hU1.2 (by decide : 5 ≠ 7), locals_get_with_values]; exact hL5
    simp only [Wasm.wp_localSet_cons, hS1, Wasm.wp_localGet_cons, h1_0, h1_5]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep0 hAtX (tail := []))
    intro f3 vs3 ⟨hf3, hvs3⟩; rw [hf3, hvs3]
    have h1_1 : ({ loc1 with values := [.i32 (lxI >>> 32).toUInt32] } : Wasm.Locals).get 1 = some (.i32 w1u) := by
      rw [locals_get_with_values, hU1.2 (by decide : 1 ≠ 7), locals_get_with_values]; exact hL1
    have h1_5b : ({ loc1 with values := [.i32 w1u, .i32 (lxI >>> 32).toUInt32] } : Wasm.Locals).get 5 =
        some (.i32 (UInt32.ofNat idx)) := by
      rw [locals_get_with_values, hU1.2 (by decide : 5 ≠ 7), locals_get_with_values]; exact hL5
    simp only [Wasm.wp_localGet_cons, h1_1, h1_5b]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep1 hAtY (tail := [.i32 (lxI >>> 32).toUInt32]))
    intro f4 vs4 ⟨hf4, hvs4⟩; rw [hf4, hvs4]
    have hAndHiComm : (lyI >>> 32).toUInt32 &&& (lxI >>> 32).toUInt32 =
        (lxI >>> 32).toUInt32 &&& (lyI >>> 32).toUInt32 := UInt32.and_comm _ _
    simp only [Wasm.wp_and_cons, hAndHiComm]
    obtain ⟨loc2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { loc1 with values := [.i32 ((lxI >>> 32).toUInt32 &&& (lyI >>> 32).toUInt32)] })
      (value := .i32 ((lxI >>> 32).toUInt32 &&& (lyI >>> 32).toUInt32)) (index := 8) (by dsimp only; omega)
    have hL2' := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2'
    have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
    simp only [Wasm.wp_localSet_cons, hS2]
    refine hCont loc2 (by omega) (by omega) (fun j hj7 hj8 => ?_) ?_ hU2.1
    · rw [hU2.2 hj8, locals_get_with_values, hU1.2 hj7, locals_get_with_values]
    · rw [hU2.2 (by decide : 7 ≠ 8), locals_get_with_values]; exact hU1.1
  -- Exact expected `last` value after scanning all `c` limbs: 0 if `x &&& y = 0`, 1 otherwise!
  let expectedLast : Nat := if x &&& y = 0 then 0 else 1
  -- For every limb `idx ≥ 1` with `idx < c`, both low and high AND words are 0!
  have hHigherZero : ∀ idx (hIdx : idx < c), 1 ≤ idx →
      (lx[idx]'(Nat.lt_of_lt_of_le hIdx (Nat.min_le_left _ _))).toUInt32 &&&
        (ly[idx]'(Nat.lt_of_lt_of_le hIdx (Nat.min_le_right _ _))).toUInt32 = 0 ∧
      ((lx[idx]'(Nat.lt_of_lt_of_le hIdx (Nat.min_le_left _ _))) >>> 32).toUInt32 &&&
        ((ly[idx]'(Nat.lt_of_lt_of_le hIdx (Nat.min_le_right _ _))) >>> 32).toUInt32 = 0 := by
    intro idx hIdx hGe1
    apply (u64_land_words_zero_iff _ _).mpr
    rw [naturalLimbs_getElem_toNat x idx (Nat.lt_of_lt_of_le hIdx (Nat.min_le_left _ _)),
      naturalLimbs_getElem_toNat y idx (Nat.lt_of_lt_of_le hIdx (Nat.min_le_right _ _)),
      nat_land_limb_div_mod]
    have hPow : 2 ^ 64 ≤ 2 ^ (64 * idx) := Nat.pow_le_pow_right (by decide) (by omega)
    have hLt : x &&& y < 2 ^ (64 * idx) :=
      Nat.lt_of_lt_of_le (by unfold maxImmediatePayload at hFits; omega) hPow
    rw [Nat.div_eq_of_lt hLt]; rfl
  -- Helper: WP for `landFinishProgram` given `last = expectedLast`
  let QBody := FirTalos.Correctness.FunctionBodyPost landFn arguments
    (fun final values => final = store ∧ values = .i32 resWord :: tail)
  have hWpFinish : ∀ (loc : Wasm.Locals) (Q : Wasm.Assertion host),
      Q (.Return store [.i32 resWord]) →
      loc.params.length = 2 → loc.locals.length = 11 →
      loc.get 0 = some (.i32 w0u) → loc.get 1 = some (.i32 w1u) →
      loc.get 6 = some (.i32 (UInt32.ofNat expectedLast)) →
      Wasm.wp m (landFinishProgram core.naturalLowIdx core.naturalHighIdx core.makeNaturalIdx allocTail)
        Q store { loc with values := [] } env := by
    intro loc Q hQ hPL hLL hL0 hL1 hL6
    unfold landFinishProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ loc with values := [] } : Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat expectedLast)) from hL6,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hZero : x &&& y = 0
    · have hEL : UInt32.ofNat expectedLast = 0 := by simp [expectedLast, hZero]
      have hRes1 : resWord = 1 := by simp [resWord, hZero, Word32.encodeImmediate]
      simp only [hEL, ↓reduceIte, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_ret_cons]
      rw [← hRes1]; exact hQ
    · have hEL : UInt32.ofNat expectedLast = 1 := by simp [expectedLast, hZero]
      simp only [hEL, ite_eq_right (by decide : ¬(1 : UInt32) = 0),
        ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
        List.nil_append, Wasm.wp_nil, Wasm.wp_localGet_cons,
        show ({ loc with values := [] } : Wasm.Locals).get 6 = some (.i32 1) from by rw [← hEL]; exact hL6,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
        List.nil_append, Wasm.wp_const_cons]
      obtain ⟨loc0, hS0⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
      have hL0' := FirTalos.Correctness.locals_lengths_of_set? hS0; dsimp only at hL0'
      have hU0 := FirTalos.Correctness.localUpdate_of_set? hS0
      simp only [Wasm.wp_localSet_cons, hS0]
      apply hWpParts 0 hCPos loc0 _ _ (by omega) (by omega)
        (by rw [hU0.2 (by decide : 0 ≠ 5), locals_get_with_values]; exact hL0)
        (by rw [hU0.2 (by decide : 1 ≠ 5), locals_get_with_values]; exact hL1)
        hU0.1
      intro locP hPLP hLLP _ hP7 hP8
      have hWords0 := u64_land_limb0_words hFits
      rw [hWords0.1] at hP7; rw [hWords0.2] at hP8
      simp only [List.append_eq, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ locP with values := [] } : Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat (x &&& y))) from hP7,
        show ({ locP with values := [.i32 (UInt32.ofNat (x &&& y))] } : Wasm.Locals).get 8 = some (.i32 0) from hP8]
      apply Wasm.wp_call_tw (core.makeNatural_immediate hFits (tail := []))
      intro fM vsM ⟨hfM, hvsM⟩; rw [hfM, hvsM]
      obtain ⟨l10, hS10⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { locP with values := [.i32 resWord] }) (value := .i32 resWord) (index := 10) (by dsimp only; omega)
      have hL10 := FirTalos.Correctness.locals_lengths_of_set? hS10; dsimp only at hL10
      obtain ⟨l11, hS11⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l10 with values := [.i32 (store.mem.read32 0)] }) (value := .i32 (store.mem.read32 0)) (index := 11) (by dsimp only; omega)
      have hL11 := FirTalos.Correctness.locals_lengths_of_set? hS11; dsimp only at hL11
      obtain ⟨l12, hS12⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l11 with values := [.i32 resWord] }) (value := .i32 resWord) (index := 12) (by dsimp only; omega)
      apply ResidentNat.wp_retypeRawObjectResultProgram hPagesPos (by decide) (by decide) hS10 hS11 hS12
      exact hQ
  -- Induction on remaining scan steps `rem = c - idx` for `landScanLoop`!
  have hWpLoop : ∀ (rem idx : Nat) (loc : Wasm.Locals),
      idx + rem = c →
      loc.params.length = 2 → loc.locals.length = 11 →
      loc.get 0 = some (.i32 w0u) → loc.get 1 = some (.i32 w1u) →
      loc.get 4 = some (.i32 (UInt32.ofNat c)) →
      loc.get 5 = some (.i32 (UInt32.ofNat idx)) →
      loc.get 6 = some (.i32 (UInt32.ofNat (if idx = 0 then 0 else expectedLast))) →
      Wasm.wp m (.loop 0 0 (landScanBodyProgram core.naturalLowIdx core.naturalHighIdx
          core.makeNaturalIdx allocTail) :: FirTalos.functionTerminal sm landActual)
        QBody store { loc with values := [] } env := by
    intro rem
    induction rem with
    | zero =>
      intro idx loc hSum hPL hLL hL0 hL1 hL4 hL5 hL6
      have hIdxC : idx = c := by omega
      subst hIdxC
      have hCNe0 : c ≠ 0 := by omega
      simp only [hCNe0, ↓reduceIte] at hL6
      apply FirTalos.MarkerLoop.wp_loop_round
      simp only [List.take_zero, List.drop_zero, List.nil_append, landScanBodyProgram,
        List.cons_append, Wasm.wp_localGet_cons,
        show ({ loc with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat c)) from hL5,
        show ({ loc with values := [.i32 (UInt32.ofNat c)] } : Wasm.Locals).get 4 =
          some (.i32 (UInt32.ofNat c)) from hL4,
        Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero, List.nil_append]
      exact hWpFinish loc _ hPost hPL hLL hL0 hL1 hL6
    | succ rem ih =>
      intro idx loc hSum hPL hLL hL0 hL1 hL4 hL5 hL6
      have hIdxLt : idx < c := by omega
      have hNe32 : UInt32.ofNat idx ≠ UInt32.ofNat c := by
        intro hEq
        have := congrArg UInt32.toNat hEq
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCLt32] at this
        omega
      apply FirTalos.MarkerLoop.wp_loop_round
      simp only [List.take_zero, List.drop_zero, List.nil_append, landScanBodyProgram,
        List.cons_append, Wasm.wp_localGet_cons,
        show ({ loc with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat idx)) from hL5,
        show ({ loc with values := [.i32 (UInt32.ofNat idx)] } : Wasm.Locals).get 4 =
          some (.i32 (UInt32.ofNat c)) from hL4,
        Wasm.wp_eq_cons, ite_eq_right hNe32]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
        List.nil_append, Wasm.wp_nil]
      apply hWpParts idx hIdxLt loc _ _ hPL hLL hL0 hL1 hL5
      intro locP hPLP hLLP hPOther hP7 hP8
      have hNextIdx : (1 : UInt32) + UInt32.ofNat idx = UInt32.ofNat (idx + 1) := by
        have hCLt2 : c < 2 ^ 32 := by simpa [UInt32.size] using hCLt32
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      -- Continue after the optional `last := index + 1` update
      have hAfterUpd : ∀ (locA : Wasm.Locals),
          locA.params.length = 2 → locA.locals.length = 11 →
          locA.get 0 = some (.i32 w0u) → locA.get 1 = some (.i32 w1u) →
          locA.get 4 = some (.i32 (UInt32.ofNat c)) →
          locA.get 5 = some (.i32 (UInt32.ofNat idx)) →
          locA.get 6 = some (.i32 (UInt32.ofNat expectedLast)) →
          Wasm.wp m [.localGet 5, .const 1, .add, .localSet 5, .br 0]
            (fun cont => match cont with
              | .Fallthrough st' s' => Wasm.wp m (FirTalos.functionTerminal sm landActual) QBody st' { s' with values := [] } env
              | .Break 0 st' s' =>
                Wasm.wp m (.loop 0 0 (landScanBodyProgram core.naturalLowIdx core.naturalHighIdx
                    core.makeNaturalIdx allocTail) :: FirTalos.functionTerminal sm landActual)
                  QBody st' { s' with values := [] } env
              | .Break (k + 1) st' s' => QBody (.Break k st' s')
              | other => QBody other)
            store { locA with values := [] } env := by
        intro locA hPLA hLLA hA0 hA1 hA4 hA5 hA6
        simp only [Wasm.wp_localGet_cons,
          show ({ locA with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat idx)) from hA5,
          Wasm.wp_const_cons, Wasm.wp_add_cons, hNextIdx]
        obtain ⟨locN, hSN⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { locA with values := [.i32 (UInt32.ofNat (idx + 1))] })
          (value := .i32 (UInt32.ofNat (idx + 1))) (index := 5) (by dsimp only; omega)
        have hLN := FirTalos.Correctness.locals_lengths_of_set? hSN; dsimp only at hLN
        have hUN := FirTalos.Correctness.localUpdate_of_set? hSN
        simp only [Wasm.wp_localSet_cons, hSN, Wasm.wp_br_cons]
        exact ih (idx + 1) locN (by omega) (by omega) (by omega)
          (by rw [hUN.2 (by decide : 0 ≠ 5), locals_get_with_values]; exact hA0)
          (by rw [hUN.2 (by decide : 1 ≠ 5), locals_get_with_values]; exact hA1)
          (by rw [hUN.2 (by decide : 4 ≠ 5), locals_get_with_values]; exact hA4)
          hUN.1
          (by rw [hUN.2 (by decide : 6 ≠ 5), locals_get_with_values]; simpa using hA6)
      simp only [Wasm.wp_localGet_cons,
        show ({ locP with values := [] } : Wasm.Locals).get 7 =
          some (.i32 ((lx[idx]'(by omega)).toUInt32 &&& (ly[idx]'(by omega)).toUInt32)) from hP7,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      have hP8' : ({ locP with values := [.i32 (if (lx[idx]'(by omega)).toUInt32 &&& (ly[idx]'(by omega)).toUInt32 = 0 then 1 else 0)] } :
          Wasm.Locals).get 8 =
          some (.i32 (((lx[idx]'(by omega)) >>> 32).toUInt32 &&& ((ly[idx]'(by omega)) >>> 32).toUInt32)) := hP8
      simp only [hP8', Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      cases idx with
      | zero =>
        have hW0 := u64_land_limb0_words hFits
        rw [hW0.1, hW0.2]
        by_cases hZ : x &&& y = 0
        · have hLoZ : UInt32.ofNat (x &&& y) = 0 := by simp [hZ]
          simp only [hLoZ, ↓reduceIte, show (1 : UInt32) &&& 1 = 1 from rfl,
            ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
            List.nil_append, Wasm.wp_nil]
          exact hAfterUpd locP hPLP hLLP
            (by rw [hPOther 0 (by decide) (by decide)]; exact hL0)
            (by rw [hPOther 1 (by decide) (by decide)]; exact hL1)
            (by rw [hPOther 4 (by decide) (by decide)]; exact hL4)
            (by rw [hPOther 5 (by decide) (by decide)]; exact hL5)
            (by rw [hPOther 6 (by decide) (by decide)]; simpa [expectedLast, hZ] using hL6)
        · have hLoNZ : UInt32.ofNat (x &&& y) ≠ 0 := by
            intro hEq
            have hTo := congrArg UInt32.toNat hEq
            have hLt32 : x &&& y < UInt32.size := by unfold maxImmediatePayload at hFits; simp [UInt32.size]; omega
            rw [UInt32.toNat_ofNat_of_lt' hLt32] at hTo
            exact hZ hTo
          simp only [ite_eq_right hLoNZ, ↓reduceIte, show (1 : UInt32) &&& 0 = 0 from rfl,
            ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
            List.nil_append]
          rw [Wasm.wp_localGet_cons,
            show ({ locP with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat 0)) from by
              rw [locals_get_with_values, hPOther 5 (by decide) (by decide)]; exact hL5]
          dsimp only
          rw [Wasm.wp_const_cons]; dsimp only
          rw [Wasm.wp_add_cons]; dsimp only
          rw [hNextIdx]
          obtain ⟨loc6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { locP with values := [.i32 (UInt32.ofNat 1)] })
            (value := .i32 (UInt32.ofNat 1)) (index := 6) (by dsimp only; omega)
          have hL6' := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6'
          have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
          rw [Wasm.wp_localSet_cons]; dsimp only
          rw [hS6]; dsimp only
          rw [Wasm.wp_nil]; dsimp only
          exact hAfterUpd loc6 (by omega) (by omega)
            (by rw [hU6.2 (by decide : 0 ≠ 6), locals_get_with_values, hPOther 0 (by decide) (by decide)]; exact hL0)
            (by rw [hU6.2 (by decide : 1 ≠ 6), locals_get_with_values, hPOther 1 (by decide) (by decide)]; exact hL1)
            (by rw [hU6.2 (by decide : 4 ≠ 6), locals_get_with_values, hPOther 4 (by decide) (by decide)]; exact hL4)
            (by rw [hU6.2 (by decide : 5 ≠ 6), locals_get_with_values, hPOther 5 (by decide) (by decide)]; exact hL5)
            (by simpa [expectedLast, hZ] using hU6.1)
      | succ k =>
        have hHZ := hHigherZero (k + 1) hIdxLt (by omega)
        rw [hHZ.1, hHZ.2]
        simp only [↓reduceIte, show (1 : UInt32) &&& 1 = 1 from rfl,
          ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
          List.nil_append, Wasm.wp_nil]
        exact hAfterUpd locP hPLP hLLP
          (by rw [hPOther 0 (by decide) (by decide)]; exact hL0)
          (by rw [hPOther 1 (by decide) (by decide)]; exact hL1)
          (by rw [hPOther 4 (by decide) (by decide)]; exact hL4)
          (by rw [hPOther 5 (by decide) (by decide)]; exact hL5)
          (by rw [hPOther 6 (by decide) (by decide)]; simpa using hL6)
  -- Execute the 18-instruction preamble and invoke `hWpLoop`!
  have hWpBody : Wasm.wp m (landProgram core.validateNaturalIdx core.naturalCountIdx
      core.naturalLowIdx core.naturalHighIdx core.makeNaturalIdx allocTail ++
      FirTalos.functionTerminal sm landActual)
      QBody store { entry with values := [] } env := by
    unfold landProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hG0]
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep0 (tail := []))
    intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from hG1]
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep1 (tail := []))
    intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hG0]
    apply Wasm.wp_call_tw (core.naturalCount hMem hRep0 (tail := []))
    intro f3 vs3 ⟨hf3, hvs3⟩; rw [hf3, hvs3]
    change Wasm.wp m (.localSet 2 :: _) _ store { entry with values := [.i32 (UInt32.ofNat cx)] } env
    obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { entry with values := [.i32 (UInt32.ofNat cx)] })
      (value := .i32 (UInt32.ofNat cx)) (index := 2) (by dsimp only; omega)
    have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
    have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
    simp only [Wasm.wp_localSet_cons, hS2, Wasm.wp_localGet_cons,
      show ({ l2 with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from by
        rw [locals_get_with_values, hU2.2 (by decide : 1 ≠ 2), locals_get_with_values]; exact hG1]
    apply Wasm.wp_call_tw (core.naturalCount hMem hRep1 (tail := []))
    intro f4 vs4 ⟨hf4, hvs4⟩; rw [hf4, hvs4]
    change Wasm.wp m (.localSet 3 :: _) _ store { l2 with values := [.i32 (UInt32.ofNat cy)] } env
    obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l2 with values := [.i32 (UInt32.ofNat cy)] })
      (value := .i32 (UInt32.ofNat cy)) (index := 3) (by dsimp only; omega)
    have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
    have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
    have h3_2 : ({ l3 with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt32.ofNat cx)) := by
      rw [locals_get_with_values, hU3.2 (by decide : 2 ≠ 3), locals_get_with_values]; exact hU2.1
    have h3_3 : ({ l3 with values := [.i32 (UInt32.ofNat cx)] } : Wasm.Locals).get 3 = some (.i32 (UInt32.ofNat cy)) := hU3.1
    simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_localGet_cons, h3_2, h3_3, Wasm.wp_ltU_cons]
    have hAfterMin : ∀ (l4 : Wasm.Locals),
        l4.params.length = 2 → l4.locals.length = 11 →
        l4.get 0 = some (.i32 w0u) → l4.get 1 = some (.i32 w1u) →
        l4.get 4 = some (.i32 (UInt32.ofNat c)) →
        Wasm.wp m ([.const 0, .localSet 5, .const 0, .localSet 6,
          .loop 0 0 (landScanBodyProgram core.naturalLowIdx core.naturalHighIdx
            core.makeNaturalIdx allocTail)] ++ FirTalos.functionTerminal sm landActual)
          QBody store { l4 with values := [] } env := by
      intro l4 hPL4 hLL4 h4_0 h4_1 h4_4
      simp only [List.cons_append, List.nil_append, Wasm.wp_const_cons]
      obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l4 with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
      have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
      have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
      obtain ⟨l6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l5 with values := [.i32 0] }) (value := .i32 0) (index := 6) (by dsimp only; omega)
      have hL6 := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6
      have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
      simp only [Wasm.wp_localSet_cons, hS5, Wasm.wp_const_cons, hS6]
      exact hWpLoop c 0 l6 (by omega) (by omega) (by omega)
        (by rw [hU6.2 (by decide : 0 ≠ 6), locals_get_with_values, hU5.2 (by decide : 0 ≠ 5), locals_get_with_values]; exact h4_0)
        (by rw [hU6.2 (by decide : 1 ≠ 6), locals_get_with_values, hU5.2 (by decide : 1 ≠ 5), locals_get_with_values]; exact h4_1)
        (by rw [hU6.2 (by decide : 4 ≠ 6), locals_get_with_values, hU5.2 (by decide : 4 ≠ 5), locals_get_with_values]; exact h4_4)
        (by rw [hU6.2 (by decide : 5 ≠ 6), locals_get_with_values]; exact hU5.1)
        (by simpa using hU6.1)
    apply Wasm.wp_iff_cons rfl
    by_cases hLt : cx < cy
    · have hLtU : UInt32.ofNat cx < UInt32.ofNat cy := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCxLt32, UInt32.toNat_ofNat_of_lt' hCyLt32]; exact hLt
      have hMin : c = cx := Nat.min_eq_left (by omega)
      simp only [ite_eq_left hLtU, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, h3_2]
      obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l3 with values := [.i32 (UInt32.ofNat cx)] })
        (value := .i32 (UInt32.ofNat cx)) (index := 4) (by dsimp only; omega)
      have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
      have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
      simp only [Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
      exact hAfterMin l4 (by omega) (by omega)
        (by rw [hU4.2 (by decide : 0 ≠ 4), locals_get_with_values, hU3.2 (by decide : 0 ≠ 3), locals_get_with_values,
              hU2.2 (by decide : 0 ≠ 2), locals_get_with_values]; exact hG0)
        (by rw [hU4.2 (by decide : 1 ≠ 4), locals_get_with_values, hU3.2 (by decide : 1 ≠ 3), locals_get_with_values,
              hU2.2 (by decide : 1 ≠ 2), locals_get_with_values]; exact hG1)
        (by rw [hMin]; exact hU4.1)
    · have hNLtU : ¬(UInt32.ofNat cx < UInt32.ofNat cy) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCxLt32, UInt32.toNat_ofNat_of_lt' hCyLt32]; exact hLt
      have hMin : c = cy := Nat.min_eq_right (by omega)
      simp only [ite_eq_right hNLtU, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        show ({ l3 with values := [] } : Wasm.Locals).get 3 = some (.i32 (UInt32.ofNat cy)) from hU3.1]
      obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l3 with values := [.i32 (UInt32.ofNat cy)] })
        (value := .i32 (UInt32.ofNat cy)) (index := 4) (by dsimp only; omega)
      have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
      have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
      simp only [Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
      exact hAfterMin l4 (by omega) (by omega)
        (by rw [hU4.2 (by decide : 0 ≠ 4), locals_get_with_values, hU3.2 (by decide : 0 ≠ 3), locals_get_with_values,
              hU2.2 (by decide : 0 ≠ 2), locals_get_with_values]; exact hG0)
        (by rw [hU4.2 (by decide : 1 ≠ 4), locals_get_with_values, hU3.2 (by decide : 1 ≠ 3), locals_get_with_values,
              hU2.2 (by decide : 1 ≠ 2), locals_get_with_values]; exact hG1)
        (by rw [hMin]; exact hU4.1)
  simpa [entry, arguments, resWord, QBody, Wasm.Function.toLocals] using hWpBody

/-- **Binary `ScalarHelperOperation` for `Nat.land` (arbitrary-limb inputs, immediate result):**
For ALL canonical arbitrary-limb `Natural` operands `x, y` whose bitwise AND fits in
`maxImmediatePayload` (including ALL immediate pairs and ALL mixed immediate/big-Nat pairs!),
the linked `ResidentNatArithmetic.landFunction` refines `natTable ``Nat.land` with zero
allocation, zero traps, and complete store preservation. -/
theorem natLand_immediate_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions natLog2Helpers)
    (hExt : OrdinaryExternalImport hosted l ``Nat.land) :
    ScalarHelperOperation art hosted
      (natBinaryDomTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod) ``Nat.land
        (fun x y => x &&& y ≤ maxImmediatePayload))
      ``Nat.land l ResidentNatArithmetic.landFunction := by
  refine natBinary_scalarHelperOperation
    (op := Nat.land)
    (P := fun x y => x &&& y ≤ maxImmediatePayload)
    rfl (fun _ _ h => h) hExt ?_
  intro rows decoded d i actual adapted same hAdapt hFunc t b w0 w1 x y tail hMemT hPagesPos hRep0 hRep1 hP
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨vnIdx, hVNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.validateNaturalName) same hAdapt (by decide)
  obtain ⟨ncIdx, hNCIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalCountName) same hAdapt (by decide)
  obtain ⟨nlIdx, hNLIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalLowName) same hAdapt (by decide)
  obtain ⟨nhIdx, hNHIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalHighName) same hAdapt (by decide)
  obtain ⟨mnIdx, hMNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨core, _, _, _, _, _⟩ := natCoreInstalled_of_kept d kept
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    hVNIdx hNCIdx hNLIdx hNHIdx hMNIdx
  exact terminatesWith_land_immediate (env := {}) core
    same hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFunc)
    hMemT hPagesPos hRep0 hRep1 hP

/-! ### Section 6B: `Nat.lor` non-allocating execution & `ScalarHelperOperation` -/

private theorem nat_lt_two_pow_of_testBit_false {n k : Nat}
    (h : ∀ i, k ≤ i → n.testBit i = false) : n < 2 ^ k := by
  have hMod : n = n % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp [hi]
    · simp [hi, h i (by omega)]
  rw [hMod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

private theorem nat_lor_le_maxImmediate_parts {x y : Nat}
    (h : x ||| y ≤ maxImmediatePayload) :
    x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload := by
  have hLt : x ||| y < 2 ^ 31 := by unfold maxImmediatePayload at h; omega
  have hBits : ∀ i, 31 ≤ i → x.testBit i = false ∧ y.testBit i = false := by
    intro i hi
    have hZ : (x ||| y).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt (Nat.pow_le_pow_right (by decide) hi))
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at hZ
    exact hZ
  have hx : x < 2 ^ 31 := nat_lt_two_pow_of_testBit_false (fun i hi => (hBits i hi).1)
  have hy : y < 2 ^ 31 := nat_lt_two_pow_of_testBit_false (fun i hi => (hBits i hi).2)
  unfold maxImmediatePayload; omega

private def lorPartsProgram (nlIdx nhIdx : Nat) : Wasm.Program := [
  .localGet 4, .localGet 2, .ltU,
  .iff 0 0 [.localGet 0, .localGet 4, .call nlIdx, .localSet 6] [.const 0, .localSet 6],
  .localGet 4, .localGet 3, .ltU,
  .iff 0 0 [.localGet 1, .localGet 4, .call nlIdx, .localSet 8] [.const 0, .localSet 8],
  .localGet 6, .localGet 8, .or, .localSet 10,
  .localGet 4, .localGet 2, .ltU,
  .iff 0 0 [.localGet 0, .localGet 4, .call nhIdx, .localSet 7] [.const 0, .localSet 7],
  .localGet 4, .localGet 3, .ltU,
  .iff 0 0 [.localGet 1, .localGet 4, .call nhIdx, .localSet 9] [.const 0, .localSet 9],
  .localGet 7, .localGet 9, .or, .localSet 11]

private def lorProgram (vnIdx ncIdx nlIdx nhIdx mnIdx : Nat) (allocTail : Wasm.Program) : Wasm.Program := [
  .localGet 0, .call vnIdx,
  .localGet 1, .call vnIdx,
  .localGet 0, .call ncIdx, .localSet 2,
  .localGet 1, .call ncIdx, .localSet 3,
  .localGet 2, .localGet 3, .gtU,
  .iff 0 0 [.localGet 2, .localSet 5] [.localGet 3, .localSet 5],
  .localGet 5, .const 1, .eq,
  .iff 0 0 ([.const 0, .localSet 4] ++ lorPartsProgram nlIdx nhIdx ++
    [.localGet 10, .localGet 11, .call mnIdx] ++
    ResidentNat.retypeRawObjectResultProgram 13 14 15) []] ++ allocTail

private theorem instructions_lorFunction {sm : Fir.Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {vnIdx ncIdx nlIdx nhIdx mnIdx : Nat}
    (same : Same ResidentNatArithmetic.lorFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hVN : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some vnIdx)
    (hNC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some ncIdx)
    (hNL : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some nlIdx)
    (hNH : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some nhIdx)
    (hMN : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mnIdx) :
    ∃ allocTail,
      FirTalos.instructions sm ResidentNatArithmetic.lorFunction []
        ResidentNatArithmetic.lorFunction.body =
      .ok (lorProgram vnIdx ncIdx nlIdx nhIdx mnIdx allocTail) := by
  unfold FirTalos.function at hAdapt
  obtain ⟨prog, hProg, _⟩ := except_bind_ok hAdapt
  rw [same.body, (instruction_eq_of_same (sm := sm) same).2 [] ResidentNatArithmetic.lorFunction.body] at hProg
  let f := ResidentNatArithmetic.lorFunction
  let pPre : List Fir.Wasm.Instruction := [
    .localGet ⟨`left⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet ⟨`right⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet ⟨`left⟩, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet ⟨`leftCount⟩,
    .localGet ⟨`right⟩, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet ⟨`rightCount⟩,
    .localGet ⟨`leftCount⟩, .localGet ⟨`rightCount⟩, .i32GtU,
    .ifElse [.localGet ⟨`leftCount⟩, .localSet ⟨`lastNonzero⟩]
      [.localGet ⟨`rightCount⟩, .localSet ⟨`lastNonzero⟩],
    .localGet ⟨`lastNonzero⟩, .i32Const .uint32 1, .i32Eq]
  let pArm1 : List Fir.Wasm.Instruction := [
    .i32Const .uint32 0, .localSet ⟨`indexValue⟩,
    .localGet ⟨`indexValue⟩, .localGet ⟨`leftCount⟩, .i32LtU,
    .ifElse [.localGet ⟨`left⟩, .localGet ⟨`indexValue⟩,
      .call (.declaration ResidentBigNumeric.naturalLowName), .localSet ⟨`leftLow⟩]
      [.i32Const .uint32 0, .localSet ⟨`leftLow⟩],
    .localGet ⟨`indexValue⟩, .localGet ⟨`rightCount⟩, .i32LtU,
    .ifElse [.localGet ⟨`right⟩, .localGet ⟨`indexValue⟩,
      .call (.declaration ResidentBigNumeric.naturalLowName), .localSet ⟨`rightLow⟩]
      [.i32Const .uint32 0, .localSet ⟨`rightLow⟩],
    .localGet ⟨`leftLow⟩, .localGet ⟨`rightLow⟩, .i32Or, .localSet ⟨`lowValue⟩]
  let pArm2 : List Fir.Wasm.Instruction := [
    .localGet ⟨`indexValue⟩, .localGet ⟨`leftCount⟩, .i32LtU,
    .ifElse [.localGet ⟨`left⟩, .localGet ⟨`indexValue⟩,
      .call (.declaration ResidentBigNumeric.naturalHighName), .localSet ⟨`leftHigh⟩]
      [.i32Const .uint32 0, .localSet ⟨`leftHigh⟩],
    .localGet ⟨`indexValue⟩, .localGet ⟨`rightCount⟩, .i32LtU,
    .ifElse [.localGet ⟨`right⟩, .localGet ⟨`indexValue⟩,
      .call (.declaration ResidentBigNumeric.naturalHighName), .localSet ⟨`rightHigh⟩]
      [.i32Const .uint32 0, .localSet ⟨`rightHigh⟩],
    .localGet ⟨`leftHigh⟩, .localGet ⟨`rightHigh⟩, .i32Or, .localSet ⟨`highValue⟩]
  let pArm3 : List Fir.Wasm.Instruction := [
    .localGet ⟨`lowValue⟩, .localGet ⟨`highValue⟩, .call (.declaration ResidentNumeric.makeNaturalName),
    .localSet ⟨`raw⟩, .i32Const .uint32 0, .i32Load .uint32 0, .localSet ⟨`savedScratch⟩,
    .i32Const .uint32 0, .localGet ⟨`raw⟩, .i32Store .uint32 0,
    .i32Const .uint32 0, .i32Load .tobject 0, .localSet ⟨`objectResult⟩,
    .i32Const .uint32 0, .localGet ⟨`savedScratch⟩, .i32Store .uint32 0,
    .localGet ⟨`objectResult⟩, .ret]
  have hBodyDecomp : ∃ srcAlloc,
      f.body = (pPre ++ [.ifElse (pArm1 ++ pArm2 ++ pArm3) []]) ++ srcAlloc :=
    ⟨_, rfl⟩
  obtain ⟨srcAlloc, hBodyEq⟩ := hBodyDecomp
  rw [hBodyEq] at hProg
  obtain ⟨_, allocTail, _, hAllocTail, _⟩ := instructions_append_inv hProg
  refine ⟨allocTail, ?_⟩
  have hPreOk : FirTalos.instructions sm f [] pPre =
      .ok [.localGet 0, .call vnIdx, .localGet 1, .call vnIdx,
        .localGet 0, .call ncIdx, .localSet 2,
        .localGet 1, .call ncIdx, .localSet 3,
        .localGet 2, .localGet 3, .gtU,
        .iff 0 0 [.localGet 2, .localSet 5] [.localGet 3, .localSet 5],
        .localGet 5, .const 1, .eq] := by
    simp only [pPre, f, ResidentNatArithmetic.lorFunction,
      FirTalos.instructions, FirTalos.instruction,
      hVN, hNC, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hArm1Ok : FirTalos.instructions sm f [none] pArm1 =
      .ok [.const 0, .localSet 4,
        .localGet 4, .localGet 2, .ltU,
        .iff 0 0 [.localGet 0, .localGet 4, .call nlIdx, .localSet 6] [.const 0, .localSet 6],
        .localGet 4, .localGet 3, .ltU,
        .iff 0 0 [.localGet 1, .localGet 4, .call nlIdx, .localSet 8] [.const 0, .localSet 8],
        .localGet 6, .localGet 8, .or, .localSet 10] := by
    simp only [pArm1, f, ResidentNatArithmetic.lorFunction,
      FirTalos.instructions, FirTalos.instruction,
      hNL, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hArm2Ok : FirTalos.instructions sm f [none] pArm2 =
      .ok [.localGet 4, .localGet 2, .ltU,
        .iff 0 0 [.localGet 0, .localGet 4, .call nhIdx, .localSet 7] [.const 0, .localSet 7],
        .localGet 4, .localGet 3, .ltU,
        .iff 0 0 [.localGet 1, .localGet 4, .call nhIdx, .localSet 9] [.const 0, .localSet 9],
        .localGet 7, .localGet 9, .or, .localSet 11] := by
    simp only [pArm2, f, ResidentNatArithmetic.lorFunction,
      FirTalos.instructions, FirTalos.instruction,
      hNH, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hArm3Ok : FirTalos.instructions sm f [none] pArm3 =
      .ok ([.localGet 10, .localGet 11, .call mnIdx] ++
        ResidentNat.retypeRawObjectResultProgram 13 14 15) := by
    simp only [pArm3, f, ResidentNatArithmetic.lorFunction, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      hMN, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hArmAll : FirTalos.instructions sm f [none] (pArm1 ++ pArm2 ++ pArm3) =
      .ok ([.const 0, .localSet 4] ++ lorPartsProgram nlIdx nhIdx ++
        [.localGet 10, .localGet 11, .call mnIdx] ++
        ResidentNat.retypeRawObjectResultProgram 13 14 15) := by
    have h12 := instructions_append_ok hArm1Ok hArm2Ok
    have h123 := instructions_append_ok h12 hArm3Ok
    simpa only [lorPartsProgram, List.cons_append, List.nil_append, List.append_assoc] using h123
  have hIfOk : FirTalos.instructions sm f [] [.ifElse (pArm1 ++ pArm2 ++ pArm3) []] =
      .ok [.iff 0 0 ([.const 0, .localSet 4] ++ lorPartsProgram nlIdx nhIdx ++
        [.localGet 10, .localGet 11, .call mnIdx] ++
        ResidentNat.retypeRawObjectResultProgram 13 14 15) []] := by
    simp only [FirTalos.instructions, FirTalos.instruction, hArmAll, Bind.bind, Except.bind,
      pure, Except.pure]
  rw [hBodyEq]
  have hHead := instructions_append_ok hPreOk hIfOk
  simpa only [lorProgram, List.cons_append, List.nil_append, List.append_assoc] using
    instructions_append_ok hHead hAllocTail

/-- Non-allocating execution of `ResidentNatArithmetic.lorFunction`:
for ALL canonical `NaturalRep` operands `x, y` whose bitwise OR fits in `maxImmediatePayload`
(equivalently, all immediate pairs `x, y ≤ maxImmediatePayload`), `lorFunction` returns
the canonical tagged `Word32.encodeImmediate (x ||| y)` with zero heap allocation and
complete store preservation. -/
theorem terminatesWith_lor_immediate {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {lorActual : Fir.Wasm.Function} {lorFn : Wasm.Function} {lorIdx : Nat}
    {t : MemoryState} {store : Wasm.Store host} {w0 w1 : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (hSame : Same ResidentNatArithmetic.lorFunction lorActual)
    (hAdapted : FirTalos.function sm lorActual = .ok lorFn)
    (hNotImp : m.imports[lorIdx]? = none)
    (hAt : m.funcs[lorIdx - m.imports.length]? = some lorFn)
    (hMem : ResidentMemoryRel t store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (hRep0 : NaturalRep t w0 x) (hRep1 : NaturalRep t w1 y)
    (hFits : x ||| y ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m lorIdx store
      ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x ||| y) hFits).value) :: tail) := by
  obtain ⟨allocTail, hIns⟩ := instructions_lorFunction hSame hAdapted
    core.validateNaturalFound core.naturalCountFound core.naturalLowFound
    core.naturalHighFound core.makeNaturalFound
  obtain ⟨hP, hL, hR, hB⟩ := function_decomp_of_same hSame hAdapted hIns
  obtain ⟨hxFits, hyFits⟩ := nat_lor_le_maxImmediate_parts hFits
  have hLx : naturalLimbs x = [UInt64.ofNat x] := NaturalRep.immediate_naturalLimbs hxFits
  have hLy : naturalLimbs y = [UInt64.ofNat y] := NaturalRep.immediate_naturalLimbs hyFits
  have hAtX0 : (naturalLimbs x)[0]? = some (UInt64.ofNat x) := by rw [hLx]; rfl
  have hAtY0 : (naturalLimbs y)[0]? = some (UInt64.ofNat y) := by rw [hLy]; rfl
  have hLoX : (UInt64.ofNat x).toUInt32 = UInt32.ofNat x := by
    apply UInt32.toNat_inj.mp
    have hx32 : x < UInt32.size := by unfold maxImmediatePayload at hxFits; simp [UInt32.size]; omega
    simp [UInt32.toNat_ofNat_of_lt' hx32]
  have hLoY : (UInt64.ofNat y).toUInt32 = UInt32.ofNat y := by
    apply UInt32.toNat_inj.mp
    have hy32 : y < UInt32.size := by unfold maxImmediatePayload at hyFits; simp [UInt32.size]; omega
    simp [UInt32.toNat_ofNat_of_lt' hy32]
  have hHiX : (UInt64.ofNat x >>> (32 : UInt64)).toUInt32 = 0 := by
    apply UInt32.toNat_inj.mp
    have hx32 : x < 2 ^ 32 := by unfold maxImmediatePayload at hxFits; omega
    have hx64 : x < UInt64.size := by unfold maxImmediatePayload at hxFits; simp [UInt64.size]; omega
    simp [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hx64,
      Nat.shiftRight_eq_div_pow]; omega
  have hHiY : (UInt64.ofNat y >>> (32 : UInt64)).toUInt32 = 0 := by
    apply UInt32.toNat_inj.mp
    have hy32 : y < 2 ^ 32 := by unfold maxImmediatePayload at hyFits; omega
    have hy64 : y < UInt64.size := by unfold maxImmediatePayload at hyFits; simp [UInt64.size]; omega
    simp [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hy64,
      Nat.shiftRight_eq_div_pow]; omega
  have hOrLo : UInt32.ofNat x ||| UInt32.ofNat y = UInt32.ofNat (x ||| y) := by
    apply UInt32.toNat_inj.mp
    have hx32 : x < UInt32.size := by unfold maxImmediatePayload at hxFits; simp [UInt32.size]; omega
    have hy32 : y < UInt32.size := by unfold maxImmediatePayload at hyFits; simp [UInt32.size]; omega
    have hxy32 : x ||| y < UInt32.size := by unfold maxImmediatePayload at hFits; simp [UInt32.size]; omega
    rw [UInt32.toNat_or, UInt32.toNat_ofNat_of_lt' hx32, UInt32.toNat_ofNat_of_lt' hy32,
      UInt32.toNat_ofNat_of_lt' hxy32]
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hAt
  rw [hB]
  let w0u := UInt32.ofNat w0.value
  let w1u := UInt32.ofNat w1.value
  let resWord : UInt32 := UInt32.ofNat (Word32.encodeImmediate (x ||| y) hFits).value
  let arguments := [.i32 w1u, .i32 w0u] ++ tail
  let entry := lorFn.toLocals (arguments.take lorFn.numParams).reverse
  have hPLen : entry.params.length = 2 := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatArithmetic.lorFunction]
  have hLLen : entry.locals.length = 14 := by
    simp [entry, Wasm.Function.toLocals, hL, ResidentNatArithmetic.lorFunction]
  have hG0 : entry.get 0 = some (.i32 w0u) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatArithmetic.lorFunction]
  have hG1 : entry.get 1 = some (.i32 w1u) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatArithmetic.lorFunction]
  have hWpBody : Wasm.wp m (lorProgram core.validateNaturalIdx core.naturalCountIdx
      core.naturalLowIdx core.naturalHighIdx core.makeNaturalIdx allocTail ++
      FirTalos.functionTerminal sm lorActual)
      (FirTalos.Correctness.FunctionBodyPost lorFn arguments
        (fun final values => final = store ∧ values = .i32 resWord :: tail))
      store { entry with values := [] } env := by
    unfold lorProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hG0]
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep0 (tail := []))
    intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from hG1]
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep1 (tail := []))
    intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hG0]
    apply Wasm.wp_call_tw (core.naturalCount hMem hRep0 (tail := []))
    intro f3 vs3 ⟨hf3, hvs3⟩; rw [hf3, hvs3, hLx, List.length_singleton]
    change Wasm.wp m (.localSet 2 :: _) _ store { entry with values := [.i32 1] } env
    obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { entry with values := [.i32 1] }) (value := .i32 1) (index := 2) (by dsimp only; omega)
    have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
    have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
    simp only [Wasm.wp_localSet_cons, hS2, Wasm.wp_localGet_cons,
      show ({ l2 with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from by
        rw [locals_get_with_values, hU2.2 (by decide : 1 ≠ 2), locals_get_with_values]; exact hG1]
    apply Wasm.wp_call_tw (core.naturalCount hMem hRep1 (tail := []))
    intro f4 vs4 ⟨hf4, hvs4⟩; rw [hf4, hvs4, hLy, List.length_singleton]
    change Wasm.wp m (.localSet 3 :: _) _ store { l2 with values := [.i32 1] } env
    obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l2 with values := [.i32 1] }) (value := .i32 1) (index := 3) (by dsimp only; omega)
    have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
    have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
    have h3_2 : ({ l3 with values := [] } : Wasm.Locals).get 2 = some (.i32 1) := by
      rw [locals_get_with_values, hU3.2 (by decide : 2 ≠ 3), locals_get_with_values]; exact hU2.1
    simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_localGet_cons, h3_2,
      show ({ l3 with values := [.i32 1] } : Wasm.Locals).get 3 = some (.i32 1) from hU3.1,
      Wasm.wp_gtU_cons, ite_eq_right (by decide : ¬(1 : UInt32) > 1)]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_localGet_cons,
      show ({ l3 with values := [] } : Wasm.Locals).get 3 = some (.i32 1) from hU3.1]
    obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l3 with values := [.i32 1] }) (value := .i32 1) (index := 5) (by dsimp only; omega)
    have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
    have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
    simp only [Wasm.wp_localSet_cons, hS5, Wasm.wp_nil,
      show ({ l5 with values := [] } : Wasm.Locals).get 5 = some (.i32 1) from hU5.1,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, lorPartsProgram, List.cons_append, Wasm.wp_const_cons]
    obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l5 with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
    have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
    have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
    have h4_0 : l4.get 0 = some (.i32 w0u) := by
      rw [hU4.2 (by decide : 0 ≠ 4), locals_get_with_values, hU5.2 (by decide : 0 ≠ 5),
        locals_get_with_values, hU3.2 (by decide : 0 ≠ 3), locals_get_with_values,
        hU2.2 (by decide : 0 ≠ 2), locals_get_with_values]; exact hG0
    have h4_1 : l4.get 1 = some (.i32 w1u) := by
      rw [hU4.2 (by decide : 1 ≠ 4), locals_get_with_values, hU5.2 (by decide : 1 ≠ 5),
        locals_get_with_values, hU3.2 (by decide : 1 ≠ 3), locals_get_with_values,
        hU2.2 (by decide : 1 ≠ 2), locals_get_with_values]; exact hG1
    have h4_2 : l4.get 2 = some (.i32 1) := by
      rw [hU4.2 (by decide : 2 ≠ 4), locals_get_with_values, hU5.2 (by decide : 2 ≠ 5),
        locals_get_with_values]; exact h3_2
    have h4_3 : l4.get 3 = some (.i32 1) := by
      rw [hU4.2 (by decide : 3 ≠ 4), locals_get_with_values, hU5.2 (by decide : 3 ≠ 5),
        locals_get_with_values]; exact hU3.1
    have h4_4 : l4.get 4 = some (.i32 0) := hU4.1
    -- leftLow := naturalLow(left, 0)
    simp only [Wasm.wp_localSet_cons, hS4, Wasm.wp_localGet_cons,
      show ({ l4 with values := [] } : Wasm.Locals).get 4 = some (.i32 0) from h4_4,
      show ({ l4 with values := [.i32 0] } : Wasm.Locals).get 2 = some (.i32 1) from h4_2,
      Wasm.wp_ltU_cons, ite_eq_left (by decide : (0 : UInt32) < 1)]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_localGet_cons,
      show ({ l4 with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from h4_0,
      show ({ l4 with values := [.i32 w0u] } : Wasm.Locals).get 4 = some (.i32 0) from h4_4]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep0 hAtX0 (tail := []))
    intro f6 vs6 ⟨hf6, hvs6⟩; rw [hf6, hvs6, hLoX]
    obtain ⟨l6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l4 with values := [.i32 (UInt32.ofNat x)] })
      (value := .i32 (UInt32.ofNat x)) (index := 6) (by dsimp only; omega)
    have hL6 := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6
    have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
    -- rightLow := naturalLow(right, 0)
    simp only [Wasm.wp_localSet_cons, hS6, Wasm.wp_nil,
      show ({ l6 with values := [] } : Wasm.Locals).get 4 = some (.i32 0) from by
        rw [locals_get_with_values, hU6.2 (by decide : 4 ≠ 6), locals_get_with_values]; exact h4_4,
      show ({ l6 with values := [.i32 0] } : Wasm.Locals).get 3 = some (.i32 1) from by
        rw [locals_get_with_values, hU6.2 (by decide : 3 ≠ 6), locals_get_with_values]; exact h4_3,
      Wasm.wp_ltU_cons, ite_eq_left (by decide : (0 : UInt32) < 1)]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_localGet_cons,
      show ({ l6 with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from by
        rw [locals_get_with_values, hU6.2 (by decide : 1 ≠ 6), locals_get_with_values]; exact h4_1,
      show ({ l6 with values := [.i32 w1u] } : Wasm.Locals).get 4 = some (.i32 0) from by
        rw [locals_get_with_values, hU6.2 (by decide : 4 ≠ 6), locals_get_with_values]; exact h4_4]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep1 hAtY0 (tail := []))
    intro f8 vs8 ⟨hf8, hvs8⟩; rw [hf8, hvs8, hLoY]
    obtain ⟨l8, hS8⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l6 with values := [.i32 (UInt32.ofNat y)] })
      (value := .i32 (UInt32.ofNat y)) (index := 8) (by dsimp only; omega)
    have hL8 := FirTalos.Correctness.locals_lengths_of_set? hS8; dsimp only at hL8
    have hU8 := FirTalos.Correctness.localUpdate_of_set? hS8
    -- low := leftLow ||| rightLow
    simp only [Wasm.wp_localSet_cons, hS8, Wasm.wp_nil, Wasm.wp_localGet_cons,
      show ({ l8 with values := [] } : Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat x)) from by
        rw [locals_get_with_values, hU8.2 (by decide : 6 ≠ 8), locals_get_with_values]; exact hU6.1,
      show ({ l8 with values := [.i32 (UInt32.ofNat x)] } : Wasm.Locals).get 8 = some (.i32 (UInt32.ofNat y)) from hU8.1,
      Wasm.wp_or_cons, hOrLo]
    obtain ⟨l10, hS10⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l8 with values := [.i32 (UInt32.ofNat (x ||| y))] })
      (value := .i32 (UInt32.ofNat (x ||| y))) (index := 10) (by dsimp only; omega)
    have hL10 := FirTalos.Correctness.locals_lengths_of_set? hS10; dsimp only at hL10
    have hU10 := FirTalos.Correctness.localUpdate_of_set? hS10
    -- leftHigh := naturalHigh(left, 0) = 0
    simp only [hS10,
      show ({ l10 with values := [] } : Wasm.Locals).get 4 = some (.i32 0) from by
        rw [locals_get_with_values, hU10.2 (by decide : 4 ≠ 10), locals_get_with_values,
          hU8.2 (by decide : 4 ≠ 8), locals_get_with_values, hU6.2 (by decide : 4 ≠ 6),
          locals_get_with_values]; exact h4_4,
      show ({ l10 with values := [.i32 0] } : Wasm.Locals).get 2 = some (.i32 1) from by
        rw [locals_get_with_values, hU10.2 (by decide : 2 ≠ 10), locals_get_with_values,
          hU8.2 (by decide : 2 ≠ 8), locals_get_with_values, hU6.2 (by decide : 2 ≠ 6),
          locals_get_with_values]; exact h4_2,
      Wasm.wp_ltU_cons, ite_eq_left (by decide : (0 : UInt32) < 1)]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_localGet_cons,
      show ({ l10 with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from by
        rw [locals_get_with_values, hU10.2 (by decide : 0 ≠ 10), locals_get_with_values,
          hU8.2 (by decide : 0 ≠ 8), locals_get_with_values, hU6.2 (by decide : 0 ≠ 6),
          locals_get_with_values]; exact h4_0,
      show ({ l10 with values := [.i32 w0u] } : Wasm.Locals).get 4 = some (.i32 0) from by
        rw [locals_get_with_values, hU10.2 (by decide : 4 ≠ 10), locals_get_with_values,
          hU8.2 (by decide : 4 ≠ 8), locals_get_with_values, hU6.2 (by decide : 4 ≠ 6),
          locals_get_with_values]; exact h4_4]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep0 hAtX0 (tail := []))
    intro f7 vs7 ⟨hf7, hvs7⟩; rw [hf7, hvs7, hHiX]
    obtain ⟨l7, hS7⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l10 with values := [.i32 0] }) (value := .i32 0) (index := 7) (by dsimp only; omega)
    have hL7 := FirTalos.Correctness.locals_lengths_of_set? hS7; dsimp only at hL7
    have hU7 := FirTalos.Correctness.localUpdate_of_set? hS7
    -- rightHigh := naturalHigh(right, 0) = 0
    simp only [Wasm.wp_localSet_cons, hS7, Wasm.wp_nil,
      show ({ l7 with values := [] } : Wasm.Locals).get 4 = some (.i32 0) from by
        rw [locals_get_with_values, hU7.2 (by decide : 4 ≠ 7), locals_get_with_values,
          hU10.2 (by decide : 4 ≠ 10), locals_get_with_values, hU8.2 (by decide : 4 ≠ 8),
          locals_get_with_values, hU6.2 (by decide : 4 ≠ 6), locals_get_with_values]; exact h4_4,
      show ({ l7 with values := [.i32 0] } : Wasm.Locals).get 3 = some (.i32 1) from by
        rw [locals_get_with_values, hU7.2 (by decide : 3 ≠ 7), locals_get_with_values,
          hU10.2 (by decide : 3 ≠ 10), locals_get_with_values, hU8.2 (by decide : 3 ≠ 8),
          locals_get_with_values, hU6.2 (by decide : 3 ≠ 6), locals_get_with_values]; exact h4_3,
      Wasm.wp_ltU_cons, ite_eq_left (by decide : (0 : UInt32) < 1)]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_localGet_cons,
      show ({ l7 with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from by
        rw [locals_get_with_values, hU7.2 (by decide : 1 ≠ 7), locals_get_with_values,
          hU10.2 (by decide : 1 ≠ 10), locals_get_with_values, hU8.2 (by decide : 1 ≠ 8),
          locals_get_with_values, hU6.2 (by decide : 1 ≠ 6), locals_get_with_values]; exact h4_1,
      show ({ l7 with values := [.i32 w1u] } : Wasm.Locals).get 4 = some (.i32 0) from by
        rw [locals_get_with_values, hU7.2 (by decide : 4 ≠ 7), locals_get_with_values,
          hU10.2 (by decide : 4 ≠ 10), locals_get_with_values, hU8.2 (by decide : 4 ≠ 8),
          locals_get_with_values, hU6.2 (by decide : 4 ≠ 6), locals_get_with_values]; exact h4_4]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep1 hAtY0 (tail := []))
    intro f9 vs9 ⟨hf9, hvs9⟩; rw [hf9, hvs9, hHiY]
    obtain ⟨l9, hS9⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l7 with values := [.i32 0] }) (value := .i32 0) (index := 9) (by dsimp only; omega)
    have hL9 := FirTalos.Correctness.locals_lengths_of_set? hS9; dsimp only at hL9
    have hU9 := FirTalos.Correctness.localUpdate_of_set? hS9
    -- high := 0 ||| 0 = 0
    simp only [Wasm.wp_localSet_cons, hS9, Wasm.wp_nil, Wasm.wp_localGet_cons,
      show ({ l9 with values := [] } : Wasm.Locals).get 7 = some (.i32 0) from by
        rw [locals_get_with_values, hU9.2 (by decide : 7 ≠ 9), locals_get_with_values]; exact hU7.1,
      show ({ l9 with values := [.i32 0] } : Wasm.Locals).get 9 = some (.i32 0) from hU9.1,
      Wasm.wp_or_cons, show (0 : UInt32) ||| 0 = 0 from rfl]
    obtain ⟨l11, hS11⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l9 with values := [.i32 0] }) (value := .i32 0) (index := 11) (by dsimp only; omega)
    have hL11 := FirTalos.Correctness.locals_lengths_of_set? hS11; dsimp only at hL11
    have hU11 := FirTalos.Correctness.localUpdate_of_set? hS11
    simp only [hS11,
      show ({ l11 with values := [] } : Wasm.Locals).get 10 = some (.i32 (UInt32.ofNat (x ||| y))) from by
        rw [locals_get_with_values, hU11.2 (by decide : 10 ≠ 11), locals_get_with_values,
          hU9.2 (by decide : 10 ≠ 9), locals_get_with_values, hU7.2 (by decide : 10 ≠ 7),
          locals_get_with_values]; exact hU10.1,
      show ({ l11 with values := [.i32 (UInt32.ofNat (x ||| y))] } : Wasm.Locals).get 11 = some (.i32 0) from hU11.1]
    apply Wasm.wp_call_tw (core.makeNatural_immediate hFits (tail := []))
    intro fM vsM ⟨hfM, hvsM⟩; rw [hfM, hvsM]
    obtain ⟨l13, hS13⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l11 with values := [.i32 resWord] }) (value := .i32 resWord) (index := 13) (by dsimp only; omega)
    have hL13 := FirTalos.Correctness.locals_lengths_of_set? hS13; dsimp only at hL13
    obtain ⟨l14, hS14⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l13 with values := [.i32 (store.mem.read32 0)] })
      (value := .i32 (store.mem.read32 0)) (index := 14) (by dsimp only; omega)
    have hL14 := FirTalos.Correctness.locals_lengths_of_set? hS14; dsimp only at hL14
    obtain ⟨l15, hS15⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l14 with values := [.i32 resWord] }) (value := .i32 resWord) (index := 15) (by dsimp only; omega)
    apply ResidentNat.wp_retypeRawObjectResultProgram hPagesPos (by decide) (by decide) hS13 hS14 hS15
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, resWord,
      Wasm.Function.numParams, hP, hR, ResidentNatArithmetic.lorFunction]
  simpa [entry, arguments, resWord, Wasm.Function.toLocals] using hWpBody

/-- **Binary `ScalarHelperOperation` for `Nat.lor` (all immediate pairs — zero allocation):**
For ALL canonical `Natural` operands `x, y` with `x ||| y ≤ maxImmediatePayload`,
the linked `ResidentNatArithmetic.lorFunction` refines `natTable ``Nat.lor` with zero
allocation, zero traps, and complete store preservation. -/
theorem natLor_immediate_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions natLog2Helpers)
    (hExt : OrdinaryExternalImport hosted l ``Nat.lor) :
    ScalarHelperOperation art hosted
      (natBinaryDomTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod) ``Nat.lor
        (fun x y => x ||| y ≤ maxImmediatePayload))
      ``Nat.lor l ResidentNatArithmetic.lorFunction := by
  refine natBinary_scalarHelperOperation
    (op := Nat.lor)
    (P := fun x y => x ||| y ≤ maxImmediatePayload)
    rfl (fun _ _ h => h) hExt ?_
  intro rows decoded d i actual adapted same hAdapt hFunc t b w0 w1 x y tail hMemT hPagesPos hRep0 hRep1 hP
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨vnIdx, hVNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.validateNaturalName) same hAdapt (by decide)
  obtain ⟨ncIdx, hNCIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalCountName) same hAdapt (by decide)
  obtain ⟨nlIdx, hNLIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalLowName) same hAdapt (by decide)
  obtain ⟨nhIdx, hNHIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalHighName) same hAdapt (by decide)
  obtain ⟨mnIdx, hMNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨core, _, _, _, _, _⟩ := natCoreInstalled_of_kept d kept
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    hVNIdx hNCIdx hNLIdx hNHIdx hMNIdx
  exact terminatesWith_lor_immediate (env := {}) core
    same hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFunc)
    hMemT hPagesPos hRep0 hRep1 hP

end NatBitwiseExec

/-! ## Section 7: `Nat.shiftRight` (Arbitrary-Limb) and `Nat.shiftLeft` (+ OOM Discrepancy Witness) -/

section NatShiftExec

open FirTalos.Concrete.ResidentBigNumeric

/-! ### Section 7A: `Nat.shiftRight` arbitrary-limb non-allocating execution & `ScalarHelperOperation` -/

private theorem nat_shiftRight_limb_div_mod (x w b : Nat) (hb : b < 64) :
    (if b = 0 then (x / 2 ^ (64 * w)) % 2 ^ 64
     else (((x / 2 ^ (64 * w)) % 2 ^ 64) >>> b) |||
          ((((x / 2 ^ (64 * (w + 1))) % 2 ^ 64) <<< (64 - b)) % 2 ^ 64)) =
    ((x >>> (64 * w + b)) % 2 ^ 64) := by
  by_cases h0 : b = 0
  · subst h0
    simp only [↓reduceIte, Nat.add_zero, Nat.shiftRight_eq_div_pow]
  · simp only [h0, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_shiftRight]
    by_cases h64 : i < 64
    · by_cases hLo : b + i < 64
      · have hGe : ¬(64 - b ≤ i) := by omega
        simp [h64, hLo, hGe, show b + i + 64 * w = 64 * w + b + i by omega]
      · have hGe : 64 - b ≤ i := by omega
        have hSub : i - (64 - b) < 64 := by omega
        simp [h64, hLo, hGe, hSub, show i - (64 - b) + 64 * (w + 1) = 64 * w + b + i by omega]
    · have hGe : ¬(b + i < 64) := by omega
      simp [h64, hGe]

private theorem u64_of_words_eq (v : UInt64) :
    (UInt64.ofNat (v >>> 32).toUInt32.toNat <<< (32 : UInt64)) |||
      UInt64.ofNat v.toUInt32.toNat = v := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hLoLt : v.toUInt32.toNat < UInt64.size := by
    have := v.toUInt32.toNat_lt; simp [UInt64.size] at this ⊢; omega
  have hHiLt : (v >>> 32).toUInt32.toNat < UInt64.size := by
    have := (v >>> 32).toUInt32.toNat_lt; simp [UInt64.size] at this ⊢; omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' hHiLt,
    UInt64.toNat_ofNat_of_lt' hLoLt, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h64 : i < 64
  · by_cases h32 : i < 32
    · have hN : ¬(32 ≤ i) := by omega
      simp [h64, h32, hN]
    · have hGe : 32 ≤ i := by omega
      have hSub : i - 32 < 32 := by omega
      simp [h64, h32, hGe, hSub, show i - 32 + 32 = i by omega]
  · have hV : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have h32 : ¬(i < 32) := by omega
    simp [h64, h32, hV]

private theorem naturalLimbs_top_pos (n : Nat) (hLen : 2 ≤ (naturalLimbs n).length) :
    2 ^ (64 * ((naturalLimbs n).length - 1)) ≤ n := by
  have hAux : ∀ (m : Nat), 2 ≤ (naturalLimbs m).length →
      2 ^ (64 * ((naturalLimbs m).length - 1)) ≤ m := by
    intro m
    refine Nat.strongRecOn m (fun m ih hL => ?_)
    rw [naturalLimbs.eq_def] at hL ⊢
    by_cases hLt : m < UInt64.size
    · simp only [dite_eq_left hLt, List.length_singleton] at hL; omega
    · simp only [dite_eq_right hLt, List.length_cons] at hL ⊢
      have hSz : UInt64.size = 2 ^ 64 := rfl
      have hSzPos : 0 < UInt64.size := by decide
      cases hRest : (naturalLimbs (m / UInt64.size)).length with
      | zero => exact absurd hRest (by have := naturalLimbs_len_pos (m / UInt64.size); omega)
      | succ r =>
        cases r with
        | zero =>
          simp only [Nat.add_sub_cancel]
          omega
        | succ r' =>
          have hDivLt : m / UInt64.size < m := Nat.div_lt_self (by omega) (by decide)
          have hRec := ih (m / UInt64.size) hDivLt (by omega)
          rw [hRest, Nat.add_sub_cancel] at hRec
          have hMul : 2 ^ 64 * 2 ^ (64 * (r' + 1)) ≤ 2 ^ 64 * (m / 2 ^ 64) :=
            Nat.mul_le_mul_left _ (by simpa [hSz] using hRec)
          have hDivLe : 2 ^ 64 * (m / 2 ^ 64) ≤ m := Nat.mul_div_le m (2 ^ 64)
          have hPowEq : 2 ^ (64 * (r' + 1 + 1)) = 2 ^ 64 * 2 ^ (64 * (r' + 1)) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [Nat.add_sub_cancel, hPowEq]
          exact Nat.le_trans hMul hDivLe
  exact hAux n hLen

private def loadLimb64Program (nlIdx nhIdx idxLoc dstLoc : Nat) : Wasm.Program := [
  .localGet 0, .localGet idxLoc, .call nhIdx, .extendUI32,
  .constI64 32, .shlI64,
  .localGet 0, .localGet idxLoc, .call nlIdx, .extendUI32,
  .orI64, .localSet dstLoc]

private def computeShiftedLimbProgram (nlIdx nhIdx : Nat) : Wasm.Program :=
  [.localGet 16, .localGet 12, .add, .localSet 17] ++
  loadLimb64Program nlIdx nhIdx 17 19 ++
  [.localGet 2, .const 63, .and, .localSet 14,
   .localGet 14, .eqz,
   .iff 0 0 [.localGet 19, .localSet 4]
     ([.constI64 0, .localSet 20,
       .localGet 17, .const 1, .add, .localSet 17,
       .localGet 17, .localGet 10, .ltU,
       .iff 0 0 (loadLimb64Program nlIdx nhIdx 17 20) [],
       .localGet 19, .localGet 14, .extendUI32, .shrUI64,
       .localGet 20, .const 64, .localGet 14, .sub, .extendUI32, .shlI64,
       .orI64, .localSet 4])]

private def shiftRightProgram (vnIdx ncIdx nlIdx nhIdx mnIdx : Nat)
    (allocTail : Wasm.Program) : Wasm.Program := [
  .localGet 0, .call vnIdx,
  .localGet 1, .call vnIdx,
  .localGet 0, .call ncIdx, .localSet 10,
  .localGet 1, .call ncIdx, .localSet 11,
  .localGet 11, .const 1, .gtU,
  .iff 0 0 [.const 1, .ret] [],
  .localGet 1, .const 0, .call nlIdx, .localSet 2,
  .localGet 1, .const 0, .call nhIdx, .localSet 3,
  .localGet 3, .const 6, .shrU, .localSet 13,
  .localGet 2, .const 6, .shrU,
  .localGet 3, .const 26, .shl, .or, .localSet 12,
  .localGet 13, .eqz,
  .iff 0 0 [] [.const 1, .ret],
  .localGet 12, .localGet 10, .geU,
  .iff 0 0 [.const 1, .ret] [],
  .localGet 10, .localGet 12, .sub, .localSet 15,
  .localGet 15, .const 1, .sub, .localSet 16] ++
  computeShiftedLimbProgram nlIdx nhIdx ++ [
  .localGet 4, .eqzI64,
  .iff 0 0 [.localGet 15, .const 1, .sub, .localSet 15] [],
  .localGet 15, .eqz,
  .iff 0 0 [.const 1, .ret] [],
  .localGet 15, .const 1, .eq,
  .iff 0 0 ([.const 0, .localSet 16] ++ computeShiftedLimbProgram nlIdx nhIdx ++ [
    .localGet 4, .wrapI64,
    .localGet 4, .constI64 32, .shrUI64, .wrapI64,
    .call mnIdx] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) []] ++ allocTail

private theorem instructions_shiftRightFunction {sm : Fir.Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {vnIdx ncIdx nlIdx nhIdx mnIdx : Nat}
    (same : Same ResidentNatShift.function actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hVN : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some vnIdx)
    (hNC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some ncIdx)
    (hNL : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some nlIdx)
    (hNH : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some nhIdx)
    (hMN : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mnIdx) :
    ∃ allocTail,
      FirTalos.instructions sm ResidentNatShift.function []
        ResidentNatShift.function.body =
      .ok (shiftRightProgram vnIdx ncIdx nlIdx nhIdx mnIdx allocTail) := by
  unfold FirTalos.function at hAdapt
  obtain ⟨prog, hProg, _⟩ := except_bind_ok hAdapt
  rw [same.body, (instruction_eq_of_same (sm := sm) same).2 [] ResidentNatShift.function.body] at hProg
  let f := ResidentNatShift.function
  let pLoad19 : List Fir.Wasm.Instruction := [
    .localGet ⟨`value⟩, .localGet ⟨`sourceIndex⟩, .call (.declaration ResidentBigNumeric.naturalHighName),
    .i64ExtendI32U .uint64, .i64Const .uint64 32, .i64Shl,
    .localGet ⟨`value⟩, .localGet ⟨`sourceIndex⟩, .call (.declaration ResidentBigNumeric.naturalLowName),
    .i64ExtendI32U .uint64, .i64Or, .localSet ⟨`value64⟩]
  let pLoad20 : List Fir.Wasm.Instruction := [
    .localGet ⟨`value⟩, .localGet ⟨`sourceIndex⟩, .call (.declaration ResidentBigNumeric.naturalHighName),
    .i64ExtendI32U .uint64, .i64Const .uint64 32, .i64Shl,
    .localGet ⟨`value⟩, .localGet ⟨`sourceIndex⟩, .call (.declaration ResidentBigNumeric.naturalLowName),
    .i64ExtendI32U .uint64, .i64Or, .localSet ⟨`next64⟩]
  let pComp : List Fir.Wasm.Instruction :=
    [.localGet ⟨`resultIndex⟩, .localGet ⟨`wholeLow⟩, .i32Add, .localSet ⟨`sourceIndex⟩] ++ pLoad19 ++
    [.localGet ⟨`countLow⟩, .i32Const .uint32 63, .i32And, .localSet ⟨`bitCount⟩,
     .localGet ⟨`bitCount⟩, .i32Eqz,
     .ifElse [.localGet ⟨`value64⟩, .localSet ⟨`shifted⟩]
       ([.i64Const .uint64 0, .localSet ⟨`next64⟩,
         .localGet ⟨`sourceIndex⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`sourceIndex⟩,
         .localGet ⟨`sourceIndex⟩, .localGet ⟨`limbCount⟩, .i32LtU,
         .ifElse pLoad20 [],
         .localGet ⟨`value64⟩, .localGet ⟨`bitCount⟩, .i64ExtendI32U .uint64, .i64ShrU,
         .localGet ⟨`next64⟩, .i32Const .uint32 64, .localGet ⟨`bitCount⟩, .i32Sub,
         .i64ExtendI32U .uint64, .i64Shl, .i64Or, .localSet ⟨`shifted⟩])]
  let pPre1 : List Fir.Wasm.Instruction := [
    .localGet ⟨`value⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet ⟨`count⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet ⟨`value⟩, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet ⟨`limbCount⟩,
    .localGet ⟨`count⟩, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet ⟨`countValue⟩,
    .localGet ⟨`countValue⟩, .i32Const .uint32 1, .i32GtU,
    .ifElse [.i32Const .tobject 1, .ret] [],
    .localGet ⟨`count⟩, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalLowName), .localSet ⟨`countLow⟩,
    .localGet ⟨`count⟩, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalHighName), .localSet ⟨`countHigh⟩]
  let pPre2 : List Fir.Wasm.Instruction := [
    .localGet ⟨`countHigh⟩, .i32Const .uint32 6, .i32ShrU, .localSet ⟨`wholeHigh⟩,
    .localGet ⟨`countLow⟩, .i32Const .uint32 6, .i32ShrU,
    .localGet ⟨`countHigh⟩, .i32Const .uint32 26, .i32Shl, .i32Or, .localSet ⟨`wholeLow⟩,
    .localGet ⟨`wholeHigh⟩, .i32Eqz,
    .ifElse [] [.i32Const .tobject 1, .ret],
    .localGet ⟨`wholeLow⟩, .localGet ⟨`limbCount⟩, .i32GeU,
    .ifElse [.i32Const .tobject 1, .ret] [],
    .localGet ⟨`limbCount⟩, .localGet ⟨`wholeLow⟩, .i32Sub, .localSet ⟨`resultCount⟩,
    .localGet ⟨`resultCount⟩, .i32Const .uint32 1, .i32Sub, .localSet ⟨`resultIndex⟩]
  let pRetype : List Fir.Wasm.Instruction := [
    .localGet ⟨`shifted⟩, .i32WrapI64 .uint32,
    .localGet ⟨`shifted⟩, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
    .call (.declaration ResidentNumeric.makeNaturalName),
    .localSet ⟨`raw⟩, .i32Const .uint32 0, .i32Load .uint32 0, .localSet ⟨`savedScratch⟩,
    .i32Const .uint32 0, .localGet ⟨`raw⟩, .i32Store .uint32 0,
    .i32Const .uint32 0, .i32Load .tobject 0, .localSet ⟨`result⟩,
    .i32Const .uint32 0, .localGet ⟨`savedScratch⟩, .i32Store .uint32 0,
    .localGet ⟨`result⟩, .ret]
  let pPost : List Fir.Wasm.Instruction := [
    .localGet ⟨`shifted⟩, .i64Eqz,
    .ifElse [.localGet ⟨`resultCount⟩, .i32Const .uint32 1, .i32Sub, .localSet ⟨`resultCount⟩] [],
    .localGet ⟨`resultCount⟩, .i32Eqz,
    .ifElse [.i32Const .tobject 1, .ret] [],
    .localGet ⟨`resultCount⟩, .i32Const .uint32 1, .i32Eq,
    .ifElse ([.i32Const .uint32 0, .localSet ⟨`resultIndex⟩] ++ pComp ++ pRetype) []]
  have hBodyDecomp : ∃ srcAlloc,
      f.body = (pPre1 ++ pPre2 ++ pComp ++ pPost) ++ srcAlloc := ⟨_, rfl⟩
  obtain ⟨srcAlloc, hBodyEq⟩ := hBodyDecomp
  rw [hBodyEq] at hProg
  obtain ⟨_, allocTail, _, hAllocTail, _⟩ := instructions_append_inv hProg
  refine ⟨allocTail, ?_⟩
  have hLoad19Ok : ∀ lbl, FirTalos.instructions sm f lbl pLoad19 =
      .ok (loadLimb64Program nlIdx nhIdx 17 19) := by
    intro lbl
    simp only [pLoad19, loadLimb64Program, f, ResidentNatShift.function,
      FirTalos.instructions, FirTalos.instruction,
      hNL, hNH, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hLoad20Ok : ∀ lbl, FirTalos.instructions sm f lbl pLoad20 =
      .ok (loadLimb64Program nlIdx nhIdx 17 20) := by
    intro lbl
    simp only [pLoad20, loadLimb64Program, f, ResidentNatShift.function,
      FirTalos.instructions, FirTalos.instruction,
      hNL, hNH, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hCompOk : ∀ lbl, FirTalos.instructions sm f lbl pComp =
      .ok (computeShiftedLimbProgram nlIdx nhIdx) := by
    intro lbl
    have hC1 : FirTalos.instructions sm f lbl
        [.localGet ⟨`resultIndex⟩, .localGet ⟨`wholeLow⟩, .i32Add, .localSet ⟨`sourceIndex⟩] =
        .ok [.localGet 16, .localGet 12, .add, .localSet 17] := by
      simp only [f, ResidentNatShift.function, FirTalos.instructions, FirTalos.instruction,
        Bind.bind, Except.bind, pure, Except.pure]; rfl
    have hElse1 : FirTalos.instructions sm f (none :: lbl)
        [.i64Const .uint64 0, .localSet ⟨`next64⟩,
         .localGet ⟨`sourceIndex⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`sourceIndex⟩,
         .localGet ⟨`sourceIndex⟩, .localGet ⟨`limbCount⟩, .i32LtU,
         .ifElse pLoad20 []] =
        .ok [.constI64 0, .localSet 20,
          .localGet 17, .const 1, .add, .localSet 17,
          .localGet 17, .localGet 10, .ltU,
          .iff 0 0 (loadLimb64Program nlIdx nhIdx 17 20) []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hLoad20Ok,
        Bind.bind, Except.bind, pure, Except.pure]
      simp only [f, ResidentNatShift.function]; rfl
    have hElse2 : FirTalos.instructions sm f (none :: lbl)
        [.localGet ⟨`value64⟩, .localGet ⟨`bitCount⟩, .i64ExtendI32U .uint64, .i64ShrU,
         .localGet ⟨`next64⟩, .i32Const .uint32 64, .localGet ⟨`bitCount⟩, .i32Sub,
         .i64ExtendI32U .uint64, .i64Shl, .i64Or, .localSet ⟨`shifted⟩] =
        .ok [.localGet 19, .localGet 14, .extendUI32, .shrUI64,
          .localGet 20, .const 64, .localGet 14, .sub, .extendUI32, .shlI64,
          .orI64, .localSet 4] := by
      simp only [f, ResidentNatShift.function, FirTalos.instructions, FirTalos.instruction,
        Bind.bind, Except.bind, pure, Except.pure]; rfl
    have hElseAll := instructions_append_ok hElse1 hElse2
    have hC3 : FirTalos.instructions sm f lbl
        [.localGet ⟨`countLow⟩, .i32Const .uint32 63, .i32And, .localSet ⟨`bitCount⟩,
         .localGet ⟨`bitCount⟩, .i32Eqz,
         .ifElse [.localGet ⟨`value64⟩, .localSet ⟨`shifted⟩]
           ([.i64Const .uint64 0, .localSet ⟨`next64⟩,
             .localGet ⟨`sourceIndex⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`sourceIndex⟩,
             .localGet ⟨`sourceIndex⟩, .localGet ⟨`limbCount⟩, .i32LtU,
             .ifElse pLoad20 []] ++
            [.localGet ⟨`value64⟩, .localGet ⟨`bitCount⟩, .i64ExtendI32U .uint64, .i64ShrU,
             .localGet ⟨`next64⟩, .i32Const .uint32 64, .localGet ⟨`bitCount⟩, .i32Sub,
             .i64ExtendI32U .uint64, .i64Shl, .i64Or, .localSet ⟨`shifted⟩])] =
        .ok [.localGet 2, .const 63, .and, .localSet 14,
          .localGet 14, .eqz,
          .iff 0 0 [.localGet 19, .localSet 4]
            ([.constI64 0, .localSet 20,
              .localGet 17, .const 1, .add, .localSet 17,
              .localGet 17, .localGet 10, .ltU,
              .iff 0 0 (loadLimb64Program nlIdx nhIdx 17 20) [],
              .localGet 19, .localGet 14, .extendUI32, .shrUI64,
              .localGet 20, .const 64, .localGet 14, .sub, .extendUI32, .shlI64,
              .orI64, .localSet 4])] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hElseAll,
        Bind.bind, Except.bind, pure, Except.pure]
      simp only [f, ResidentNatShift.function]; rfl
    have h12 := instructions_append_ok hC1 (hLoad19Ok lbl)
    simpa only [pComp, computeShiftedLimbProgram, List.cons_append, List.nil_append,
      List.append_assoc] using instructions_append_ok h12 hC3
  have hPre1Ok : FirTalos.instructions sm f [] pPre1 =
      .ok [.localGet 0, .call vnIdx, .localGet 1, .call vnIdx,
        .localGet 0, .call ncIdx, .localSet 10,
        .localGet 1, .call ncIdx, .localSet 11,
        .localGet 11, .const 1, .gtU,
        .iff 0 0 [.const 1, .ret] [],
        .localGet 1, .const 0, .call nlIdx, .localSet 2,
        .localGet 1, .const 0, .call nhIdx, .localSet 3] := by
    simp only [pPre1, f, ResidentNatShift.function,
      FirTalos.instructions, FirTalos.instruction,
      hVN, hNC, hNL, hNH, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hPre2Ok : FirTalos.instructions sm f [] pPre2 =
      .ok [.localGet 3, .const 6, .shrU, .localSet 13,
        .localGet 2, .const 6, .shrU,
        .localGet 3, .const 26, .shl, .or, .localSet 12,
        .localGet 13, .eqz,
        .iff 0 0 [] [.const 1, .ret],
        .localGet 12, .localGet 10, .geU,
        .iff 0 0 [.const 1, .ret] [],
        .localGet 10, .localGet 12, .sub, .localSet 15,
        .localGet 15, .const 1, .sub, .localSet 16] := by
    simp only [pPre2, f, ResidentNatShift.function,
      FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hRetypeOk : FirTalos.instructions sm f [none] pRetype =
      .ok ([.localGet 4, .wrapI64, .localGet 4, .constI64 32, .shrUI64, .wrapI64, .call mnIdx] ++
        ResidentNat.retypeRawObjectResultProgram 7 8 9) := by
    simp only [pRetype, ResidentNat.retypeRawObjectResultProgram, f, ResidentNatShift.function,
      FirTalos.instructions, FirTalos.instruction,
      hMN, Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hArm1Ok : FirTalos.instructions sm f [none]
      ([.i32Const .uint32 0, .localSet ⟨`resultIndex⟩] ++ pComp ++ pRetype) =
      .ok ([.const 0, .localSet 16] ++ computeShiftedLimbProgram nlIdx nhIdx ++
        [.localGet 4, .wrapI64, .localGet 4, .constI64 32, .shrUI64, .wrapI64, .call mnIdx] ++
        ResidentNat.retypeRawObjectResultProgram 7 8 9) := by
    have hZ : FirTalos.instructions sm f [none] [.i32Const .uint32 0, .localSet ⟨`resultIndex⟩] =
        .ok [.const 0, .localSet 16] := by
      simp only [f, ResidentNatShift.function, FirTalos.instructions, FirTalos.instruction,
        Bind.bind, Except.bind, pure, Except.pure]; rfl
    have h12 := instructions_append_ok hZ (hCompOk [none])
    simpa only [List.append_assoc] using instructions_append_ok h12 hRetypeOk
  have hPostOk : FirTalos.instructions sm f [] pPost =
      .ok [.localGet 4, .eqzI64,
        .iff 0 0 [.localGet 15, .const 1, .sub, .localSet 15] [],
        .localGet 15, .eqz,
        .iff 0 0 [.const 1, .ret] [],
        .localGet 15, .const 1, .eq,
        .iff 0 0 ([.const 0, .localSet 16] ++ computeShiftedLimbProgram nlIdx nhIdx ++ [
          .localGet 4, .wrapI64,
          .localGet 4, .constI64 32, .shrUI64, .wrapI64,
          .call mnIdx] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) []] := by
    simp only [pPost, FirTalos.instructions, FirTalos.instruction, hArm1Ok,
      Bind.bind, Except.bind, pure, Except.pure]
    simp only [f, ResidentNatShift.function]; rfl
  rw [hBodyEq]
  have h1 := instructions_append_ok hPre1Ok hPre2Ok
  have h2 := instructions_append_ok h1 (hCompOk [])
  have h3 := instructions_append_ok h2 hPostOk
  simpa only [shiftRightProgram, List.cons_append, List.nil_append, List.append_assoc] using
    instructions_append_ok h3 hAllocTail

/-- Arbitrary-limb non-allocating execution of `ResidentNatShift.function` (`Nat.shiftRight`):
for ANY canonical arbitrary-limb `NaturalRep` operands `x, y` whose right-shift fits in an
immediate (`x >>> y ≤ maxImmediatePayload` — covering ALL 4 zero-return guards AND the
1-limb immediate path with top-limb trimming, including ALL immediate `x` for ANY arbitrary-limb
`y`!), `ResidentNatShift.function` returns the canonical tagged `Word32.encodeImmediate (x >>> y)`
with zero heap allocation and complete store preservation. -/
theorem terminatesWith_shiftRight_immediate {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {srActual : Fir.Wasm.Function} {srFn : Wasm.Function} {srIdx : Nat}
    {t : MemoryState} {store : Wasm.Store host} {w0 w1 : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (hSame : Same ResidentNatShift.function srActual)
    (hAdapted : FirTalos.function sm srActual = .ok srFn)
    (hNotImp : m.imports[srIdx]? = none)
    (hAt : m.funcs[srIdx - m.imports.length]? = some srFn)
    (hMem : ResidentMemoryRel t store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (hRep0 : NaturalRep t w0 x) (hRep1 : NaturalRep t w1 y)
    (hFits : x >>> y ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m srIdx store
      ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x >>> y) hFits).value) :: tail) := by
  obtain ⟨allocTail, hIns⟩ := instructions_shiftRightFunction hSame hAdapted
    core.validateNaturalFound core.naturalCountFound core.naturalLowFound
    core.naturalHighFound core.makeNaturalFound
  obtain ⟨hP, hL, hR, hB⟩ := function_decomp_of_same hSame hAdapted hIns
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hAt
  rw [hB]
  let lx := naturalLimbs x
  let ly := naturalLimbs y
  let cx := lx.length
  let cy := ly.length
  have hCxPos : 0 < cx := naturalLimbs_len_pos x
  have hCyPos : 0 < cy := naturalLimbs_len_pos y
  have hCxLt32 : cx < UInt32.size := by
    dsimp only [cx, lx]
    cases hRep0 with
    | immediate hF _ => rw [NaturalRep.immediate_naturalLimbs hF, List.length_singleton]; decide
    | heap hdr hA => have := hdr.aux1.toNat_lt; rw [hA.limbCount] at this; exact this
  have hCyLt32 : cy < UInt32.size := by
    dsimp only [cy, ly]
    cases hRep1 with
    | immediate hF _ => rw [NaturalRep.immediate_naturalLimbs hF, List.length_singleton]; decide
    | heap hdr hA => have := hdr.aux1.toNat_lt; rw [hA.limbCount] at this; exact this
  let w0u := UInt32.ofNat w0.value
  let w1u := UInt32.ofNat w1.value
  let resWord : UInt32 := UInt32.ofNat (Word32.encodeImmediate (x >>> y) hFits).value
  let arguments := [.i32 w1u, .i32 w0u] ++ tail
  let entry := srFn.toLocals (arguments.take srFn.numParams).reverse
  have hPLen : entry.params.length = 2 := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatShift.function]
  have hLLen : entry.locals.length = 19 := by
    simp [entry, Wasm.Function.toLocals, hL, ResidentNatShift.function]
  have hG0 : entry.get 0 = some (.i32 w0u) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatShift.function]
  have hG1 : entry.get 1 = some (.i32 w1u) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hP,
      ResidentNatShift.function]
  let QBody := FirTalos.Correctness.FunctionBodyPost srFn arguments
    (fun final values => final = store ∧ values = .i32 resWord :: tail)
  have hPost : QBody (.Return store [.i32 resWord]) := by
    simp [QBody, FirTalos.Correctness.FunctionBodyPost, arguments, resWord,
      Wasm.Function.numParams, hP, hR, ResidentNatShift.function]
  have hZeroRet : x >>> y = 0 → QBody (.Return store [.i32 1]) := by
    intro hZ
    have hEq : resWord = 1 := by simp [resWord, hZ, Word32.encodeImmediate]
    rw [← hEq]; exact hPost
  -- Helper: `loadLimb64Program` loads `lx[srcIdx]` into `dstLoc`
  have hWpLoad64 : ∀ (srcIdx dstLoc : Nat) (hSrc : srcIdx < cx) (loc : Wasm.Locals)
      (rest : Wasm.Program) (Q : Wasm.Assertion host),
      loc.params.length = 2 → loc.locals.length = 19 → dstLoc < 21 →
      loc.get 0 = some (.i32 w0u) → loc.get 17 = some (.i32 (UInt32.ofNat srcIdx)) →
      (∀ (loc' : Wasm.Locals), loc'.params.length = 2 → loc'.locals.length = 19 →
        (∀ j, j ≠ dstLoc → loc'.get j = loc.get j) →
        loc'.get dstLoc = some (.i64 (lx[srcIdx]'(by omega))) →
        Wasm.wp m rest Q store { loc' with values := [] } env) →
      Wasm.wp m (loadLimb64Program core.naturalLowIdx core.naturalHighIdx 17 dstLoc ++ rest) Q store
        { loc with values := [] } env := by
    intro srcIdx dstLoc hSrc loc rest Q hPL hLL hDst hL0 hL17 hCont
    let v64 := lx[srcIdx]'(by omega)
    have hAt : (naturalLimbs x)[srcIdx]? = some v64 := List.getElem?_eq_getElem (by dsimp only [cx, lx] at hSrc; omega)
    unfold loadLimb64Program
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ loc with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hL0,
      show ({ loc with values := [.i32 w0u] } : Wasm.Locals).get 17 = some (.i32 (UInt32.ofNat srcIdx)) from hL17]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep0 hAt (tail := []))
    intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    simp only [Wasm.wp_extendUI32_cons, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
      show (32 % 64 : UInt64) = 32 from rfl, Wasm.wp_localGet_cons,
      show ({ loc with values := [.i64 (UInt64.ofNat (v64 >>> 32).toUInt32.toNat <<< 32)] } : Wasm.Locals).get 0 =
        some (.i32 w0u) from hL0,
      show ({ loc with values := [.i32 w0u, .i64 (UInt64.ofNat (v64 >>> 32).toUInt32.toNat <<< 32)] } : Wasm.Locals).get 17 =
        some (.i32 (UInt32.ofNat srcIdx)) from hL17]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep0 hAt
      (tail := [.i64 (UInt64.ofNat (v64 >>> 32).toUInt32.toNat <<< 32)]))
    intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
    simp only [Wasm.wp_extendUI32_cons, Wasm.wp_orI64_cons, u64_of_words_eq v64]
    obtain ⟨loc', hS⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { loc with values := [.i64 v64] }) (value := .i64 v64) (index := dstLoc) (by dsimp only; omega)
    have hL' := FirTalos.Correctness.locals_lengths_of_set? hS; dsimp only at hL'
    have hU := FirTalos.Correctness.localUpdate_of_set? hS
    simp only [Wasm.wp_localSet_cons, hS]
    exact hCont loc' (by omega) (by omega) (fun j hj => by rw [hU.2 hj, locals_get_with_values]) hU.1
  -- Begin executing `shiftRightProgram`: validate + counts
  have hWpBody : Wasm.wp m (shiftRightProgram core.validateNaturalIdx core.naturalCountIdx
      core.naturalLowIdx core.naturalHighIdx core.makeNaturalIdx allocTail ++
      FirTalos.functionTerminal sm srActual)
      QBody store { entry with values := [] } env := by
    unfold shiftRightProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hG0]
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep0 (tail := []))
    intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from hG1]
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep1 (tail := []))
    intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
    simp only [Wasm.wp_localGet_cons,
      show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 w0u) from hG0]
    apply Wasm.wp_call_tw (core.naturalCount hMem hRep0 (tail := []))
    intro f3 vs3 ⟨hf3, hvs3⟩; rw [hf3, hvs3]
    change Wasm.wp m (.localSet 10 :: _) _ store { entry with values := [.i32 (UInt32.ofNat cx)] } env
    obtain ⟨l10, hS10⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { entry with values := [.i32 (UInt32.ofNat cx)] })
      (value := .i32 (UInt32.ofNat cx)) (index := 10) (by dsimp only; omega)
    have hL10 := FirTalos.Correctness.locals_lengths_of_set? hS10; dsimp only at hL10
    have hU10 := FirTalos.Correctness.localUpdate_of_set? hS10
    simp only [Wasm.wp_localSet_cons, hS10, Wasm.wp_localGet_cons,
      show ({ l10 with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from by
        rw [locals_get_with_values, hU10.2 (by decide : 1 ≠ 10), locals_get_with_values]; exact hG1]
    apply Wasm.wp_call_tw (core.naturalCount hMem hRep1 (tail := []))
    intro f4 vs4 ⟨hf4, hvs4⟩; rw [hf4, hvs4]
    change Wasm.wp m (.localSet 11 :: _) _ store { l10 with values := [.i32 (UInt32.ofNat cy)] } env
    obtain ⟨l11, hS11⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l10 with values := [.i32 (UInt32.ofNat cy)] })
      (value := .i32 (UInt32.ofNat cy)) (index := 11) (by dsimp only; omega)
    have hL11 := FirTalos.Correctness.locals_lengths_of_set? hS11; dsimp only at hL11
    have hU11 := FirTalos.Correctness.localUpdate_of_set? hS11
    simp only [Wasm.wp_localSet_cons, hS11, Wasm.wp_localGet_cons,
      show ({ l11 with values := [] } : Wasm.Locals).get 11 = some (.i32 (UInt32.ofNat cy)) from hU11.1,
      Wasm.wp_const_cons, Wasm.wp_gtU_cons]
    apply Wasm.wp_iff_cons rfl
    -- Guard 1: cy > 1 → y ≥ 2^64 > 64 * cx → x >>> y = 0!
    by_cases hCyGt : 1 < cy
    · have hGtU : UInt32.ofNat cy > 1 := by
        rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCyLt32]; exact hCyGt
      have hYGe : 2 ^ 64 ≤ y := by
        have h := naturalLimbs_top_pos y (by dsimp only [cy, ly] at hCyGt; omega)
        have hGe1 : 1 ≤ (naturalLimbs y).length - 1 := by dsimp only [cy, ly] at hCyGt; omega
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h
      have hXDivZ : x >>> y = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        have hZero : x / 2 ^ (64 * cx) = 0 := naturalLimbs_div_eq_zero_of_ge x cx (Nat.le_refl _)
        have hCxLe : 64 * cx ≤ y := by
          have hCx32 : cx < 2 ^ 32 := by simpa [UInt32.size] using hCxLt32
          have : 64 * cx < 2 ^ 64 := by omega
          omega
        have hXLt : x < 2 ^ (64 * cx) := by
          by_contra hGe
          have hPos : 1 ≤ x / 2 ^ (64 * cx) := Nat.div_pos (Nat.le_of_not_lt hGe) (Nat.pow_pos (by decide))
          omega
        exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hXLt (Nat.pow_le_pow_right (by decide) hCxLe))
      simp only [ite_eq_left hGtU, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_ret_cons]
      exact hZeroRet hXDivZ
    · -- cy = 1, so y < 2^64 and ly = [UInt64.ofNat y]!
      have hCy1 : cy = 1 := by omega
      have hNGtU : ¬(UInt32.ofNat cy > 1) := by
        rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCyLt32]
        change ¬(1 < cy); omega
      have hYLt64 : y < 2 ^ 64 := by
        by_contra hGe
        have hDef := naturalLimbs.eq_def y
        have hN : ¬(y < UInt64.size) := by change ¬(y < 2 ^ 64); exact hGe
        rw [dite_eq_right hN] at hDef
        have hLen : cy = (naturalLimbs (y / UInt64.size)).length + 1 := by
          dsimp only [cy, ly]; rw [hDef, List.length_cons]
        have := naturalLimbs_len_pos (y / UInt64.size)
        omega
      have hAtY0 : (naturalLimbs y)[0]? = some (UInt64.ofNat y) := by
        have hDef := naturalLimbs.eq_def y
        have hLtS : y < UInt64.size := hYLt64
        rw [dite_eq_left hLtS] at hDef
        rw [hDef]; rfl
      let cLo : UInt32 := (UInt64.ofNat y).toUInt32
      let cHi : UInt32 := (UInt64.ofNat y >>> 32).toUInt32
      have hYDecomp : cHi.toNat * 2 ^ 32 + cLo.toNat = y := by
        have hLo : cLo.toNat = y % 2 ^ 32 := by
          simp only [cLo, UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hYLt64]
        have hHi : cHi.toNat = y / 2 ^ 32 := by
          simp only [cHi, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' hYLt64, show (32 : UInt64).toNat % 64 = 32 from rfl,
            Nat.shiftRight_eq_div_pow]
          have hDivLt : y / 2 ^ 32 < 2 ^ 32 := by
            apply Nat.div_lt_of_lt_mul
            have hEq : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
            omega
          exact Nat.mod_eq_of_lt hDivLt
        rw [hLo, hHi, Nat.mul_comm, Nat.div_add_mod]
      simp only [ite_eq_right hNGtU, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil, Wasm.wp_localGet_cons,
        show ({ l11 with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from by
          rw [locals_get_with_values, hU11.2 (by decide : 1 ≠ 11), locals_get_with_values,
            hU10.2 (by decide : 1 ≠ 10), locals_get_with_values]; exact hG1,
        Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep1 hAtY0 (tail := []))
      intro f5 vs5 ⟨hf5, hvs5⟩; rw [hf5, hvs5]
      change Wasm.wp m (.localSet 2 :: _) _ store { l11 with values := [.i32 cLo] } env
      obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l11 with values := [.i32 cLo] }) (value := .i32 cLo) (index := 2) (by dsimp only; omega)
      have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
      have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
      simp only [Wasm.wp_localSet_cons, hS2, Wasm.wp_localGet_cons,
        show ({ l2 with values := [] } : Wasm.Locals).get 1 = some (.i32 w1u) from by
          rw [locals_get_with_values, hU2.2 (by decide : 1 ≠ 2), locals_get_with_values,
            hU11.2 (by decide : 1 ≠ 11), locals_get_with_values, hU10.2 (by decide : 1 ≠ 10),
            locals_get_with_values]; exact hG1,
        Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep1 hAtY0 (tail := []))
      intro f6 vs6 ⟨hf6, hvs6⟩; rw [hf6, hvs6]
      change Wasm.wp m (.localSet 3 :: _) _ store { l2 with values := [.i32 cHi] } env
      obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l2 with values := [.i32 cHi] }) (value := .i32 cHi) (index := 3) (by dsimp only; omega)
      have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
      have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
      let wHi : UInt32 := cHi >>> 6
      let wLo : UInt32 := (cLo >>> 6) ||| (cHi <<< 26)
      simp only [Wasm.wp_localSet_cons, hS3]
      simp only [Wasm.wp_localGet_cons,
        show ({ l3 with values := [] } : Wasm.Locals).get 3 = some (.i32 cHi) from hU3.1,
        Wasm.wp_const_cons, Wasm.wp_shrU_cons, show (6 % 32 : UInt32) = 6 from rfl]
      change Wasm.wp m (.localSet 13 :: _) _ store { l3 with values := [.i32 wHi] } env
      obtain ⟨l13, hS13⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l3 with values := [.i32 wHi] }) (value := .i32 wHi) (index := 13) (by dsimp only; omega)
      have hL13 := FirTalos.Correctness.locals_lengths_of_set? hS13; dsimp only at hL13
      have hU13 := FirTalos.Correctness.localUpdate_of_set? hS13
      simp only [Wasm.wp_localSet_cons, hS13]
      simp only [Wasm.wp_localGet_cons,
        show ({ l13 with values := [] } : Wasm.Locals).get 2 = some (.i32 cLo) from by
          rw [locals_get_with_values, hU13.2 (by decide : 2 ≠ 13), locals_get_with_values,
            hU3.2 (by decide : 2 ≠ 3), locals_get_with_values]; exact hU2.1,
        Wasm.wp_const_cons, Wasm.wp_shrU_cons, show (6 % 32 : UInt32) = 6 from rfl,
        show ({ l13 with values := [.i32 (cLo >>> 6)] } : Wasm.Locals).get 3 = some (.i32 cHi) from by
          rw [locals_get_with_values, hU13.2 (by decide : 3 ≠ 13), locals_get_with_values]; exact hU3.1,
        Wasm.wp_shl_cons, show (26 % 32 : UInt32) = 26 from rfl, Wasm.wp_or_cons]
      change Wasm.wp m (.localSet 12 :: _) _ store { l13 with values := [.i32 wLo] } env
      obtain ⟨l12, hS12⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l13 with values := [.i32 wLo] }) (value := .i32 wLo) (index := 12) (by dsimp only; omega)
      have hL12 := FirTalos.Correctness.locals_lengths_of_set? hS12; dsimp only at hL12
      have hU12 := FirTalos.Correctness.localUpdate_of_set? hS12
      simp only [Wasm.wp_localSet_cons, hS12, Wasm.wp_localGet_cons,
        show ({ l12 with values := [] } : Wasm.Locals).get 13 = some (.i32 wHi) from by
          rw [locals_get_with_values, hU12.2 (by decide : 13 ≠ 12), locals_get_with_values]; exact hU13.1,
        Wasm.wp_eqz_cons]
      apply Wasm.wp_iff_cons rfl
      -- Guard 2: wholeHigh ≠ 0 → y ≥ 2^38 > 64 * cx → x >>> y = 0!
      by_cases hWHiZ : wHi = 0
      · -- wholeHigh = 0 → y / 64 = wLo.toNat < 2^32!
        have hWHiNat : cHi.toNat < 64 := by
          have h := congrArg UInt32.toNat hWHiZ
          simp only [wHi, UInt32.toNat_shiftRight, show (6 : UInt32).toNat % 32 = 6 from rfl,
            Nat.shiftRight_eq_div_pow, UInt32.toNat_zero] at h
          have : (2 : Nat) ^ 6 = 64 := rfl
          rw [this] at h
          exact (Nat.div_eq_zero_iff.mp h).resolve_left (by decide)
        have hWLoNat : wLo.toNat = y / 64 := by
          have hCLo : cLo.toNat < 2 ^ 32 := cLo.toNat_lt
          have hShr : (cLo >>> 6).toNat = cLo.toNat / 64 := by
            rw [UInt32.toNat_shiftRight, show (6 : UInt32).toNat % 32 = 6 from rfl, Nat.shiftRight_eq_div_pow]
          have hShl : (cHi <<< 26).toNat = cHi.toNat * 2 ^ 26 := by
            rw [UInt32.toNat_shiftLeft, show (26 : UInt32).toNat % 32 = 26 from rfl, Nat.shiftLeft_eq]
            exact Nat.mod_eq_of_lt (by omega)
          have hOr : (cLo >>> 6).toNat ||| (cHi <<< 26).toNat = cHi.toNat * 2 ^ 26 + cLo.toNat / 64 := by
            rw [hShr, hShl, Nat.or_comm]
            have h := nat_shiftLeft_or_of_lt (a := cHi.toNat) (b := cLo.toNat / 64) (k := 26) (by omega)
            rwa [Nat.shiftLeft_eq] at h
          rw [UInt32.toNat_or, hOr, ← hYDecomp]
          have hPow : (2 : Nat) ^ 32 = 2 ^ 26 * 64 := by decide
          rw [hPow, ← Nat.mul_assoc, Nat.mul_comm (cHi.toNat * 2 ^ 26) 64,
            Nat.mul_add_div (by decide : 0 < 64)]
        have hCLoMod : (cLo &&& 63).toNat = y % 64 := by
          have h63 : (63 : UInt32).toNat = 63 := rfl
          rw [UInt32.toNat_and, h63, show 63 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
            show (2 : Nat) ^ 6 = 64 from rfl, ← hYDecomp]
          have hPow : (2 : Nat) ^ 32 = 64 * 2 ^ 26 := by decide
          rw [hPow, Nat.mul_left_comm, Nat.mul_add_mod]
        have hYBit : 64 * wLo.toNat + (cLo &&& 63).toNat = y := by
          rw [hWLoNat, hCLoMod, Nat.div_add_mod]
        simp only [ite_eq_left hWHiZ, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
          List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil, Wasm.wp_localGet_cons,
          show ({ l12 with values := [] } : Wasm.Locals).get 12 = some (.i32 wLo) from hU12.1,
          show ({ l12 with values := [.i32 wLo] } : Wasm.Locals).get 10 = some (.i32 (UInt32.ofNat cx)) from by
            rw [locals_get_with_values, hU12.2 (by decide : 10 ≠ 12), locals_get_with_values,
              hU13.2 (by decide : 10 ≠ 13), locals_get_with_values, hU3.2 (by decide : 10 ≠ 3),
              locals_get_with_values, hU2.2 (by decide : 10 ≠ 2), locals_get_with_values,
              hU11.2 (by decide : 10 ≠ 11), locals_get_with_values]; exact hU10.1,
          Wasm.wp_geU_cons]
        apply Wasm.wp_iff_cons rfl
        -- Guard 3: wholeLow ≥ limbCount → x >>> y = 0!
        by_cases hGe : cx ≤ wLo.toNat
        · have hGeU : wLo ≥ UInt32.ofNat cx := by
            rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hCxLt32]; exact hGe
          have hXDivZ : x >>> y = 0 := by
            rw [Nat.shiftRight_eq_div_pow]
            have hZero : x / 2 ^ (64 * cx) = 0 := naturalLimbs_div_eq_zero_of_ge x cx (Nat.le_refl _)
            have hLe : 64 * cx ≤ y := by omega
            have hXLt : x < 2 ^ (64 * cx) := by
              by_contra hGE
              have hPos : 1 ≤ x / 2 ^ (64 * cx) := Nat.div_pos (Nat.le_of_not_lt hGE) (Nat.pow_pos (by decide))
              omega
            exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hXLt (Nat.pow_le_pow_right (by decide) hLe))
          simp only [ite_eq_left hGeU, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
            List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_ret_cons]
          exact hZeroRet hXDivZ
        · -- Core case: wLo.toNat < cx!
          have hWLt : wLo.toNat < cx := by omega
          have hNGeU : ¬(wLo ≥ UInt32.ofNat cx) := by
            rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hCxLt32]; omega
          -- Since `x >>> y ≤ maxImmediatePayload < 2^64`, `cx - wLo.toNat` is at most 2!
          let rCnt : Nat := cx - wLo.toNat
          have hRCntPos : 0 < rCnt := by omega
          have hRCntLe2 : rCnt ≤ 2 := by
            by_contra hGe3
            have hCxGe2 : 2 ≤ cx := by omega
            have hTop := naturalLimbs_top_pos x hCxGe2
            have hPow : 2 ^ (y + 64) ≤ 2 ^ (64 * (cx - 1)) := by
              apply Nat.pow_le_pow_right (by decide)
              have hModLt : (cLo &&& 63).toNat < 64 := by rw [hCLoMod]; exact Nat.mod_lt _ (by decide)
              omega
            have hXGe : 2 ^ (y + 64) ≤ x := Nat.le_trans hPow hTop
            have hShGe : 2 ^ 64 ≤ x >>> y := by
              rw [Nat.shiftRight_eq_div_pow]
              have hEq : 2 ^ (y + 64) = 2 ^ y * 2 ^ 64 := Nat.pow_add 2 y 64
              rw [hEq] at hXGe
              exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by rwa [Nat.mul_comm])
            unfold maxImmediatePayload at hFits; omega
          -- Helper: WP for `computeShiftedLimbProgram` at any valid `rIdx` with `rIdx + wLo.toNat < cx`!
          have hWpComp : ∀ (rIdx : Nat) (hR : rIdx + wLo.toNat < cx) (loc : Wasm.Locals)
              (rest : Wasm.Program) (Q : Wasm.Assertion host),
              loc.params.length = 2 → loc.locals.length = 19 →
              loc.get 0 = some (.i32 w0u) → loc.get 2 = some (.i32 cLo) →
              loc.get 10 = some (.i32 (UInt32.ofNat cx)) → loc.get 12 = some (.i32 wLo) →
              loc.get 16 = some (.i32 (UInt32.ofNat rIdx)) →
              (∀ (loc' : Wasm.Locals), loc'.params.length = 2 → loc'.locals.length = 19 →
                (∀ j, j ≠ 4 → j ≠ 14 → j ≠ 17 → j ≠ 19 → j ≠ 20 → loc'.get j = loc.get j) →
                loc'.get 4 = some (.i64 (UInt64.ofNat (((x >>> (64 * (rIdx + wLo.toNat) + (cLo &&& 63).toNat)) % 2 ^ 64)))) →
                Wasm.wp m rest Q store { loc' with values := [] } env) →
              Wasm.wp m (computeShiftedLimbProgram core.naturalLowIdx core.naturalHighIdx ++ rest)
                Q store { loc with values := [] } env := by
            intro rIdx hR loc rest Q hPL hLL hL0 hL2 hL10 hL12 hL16 hCont
            let src0 : Nat := rIdx + wLo.toNat
            have hAddSrc : wLo + UInt32.ofNat rIdx = UInt32.ofNat src0 := by
              have hCx32 : cx < 2 ^ 32 := by simpa [UInt32.size] using hCxLt32
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
                UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            unfold computeShiftedLimbProgram
            simp only [List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
              show ({ loc with values := [] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat rIdx)) from hL16,
              show ({ loc with values := [.i32 (UInt32.ofNat rIdx)] } : Wasm.Locals).get 12 = some (.i32 wLo) from hL12,
              Wasm.wp_add_cons, hAddSrc]
            obtain ⟨loc17, hS17⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { loc with values := [.i32 (UInt32.ofNat src0)] })
              (value := .i32 (UInt32.ofNat src0)) (index := 17) (by dsimp only; omega)
            have hL17 := FirTalos.Correctness.locals_lengths_of_set? hS17; dsimp only at hL17
            have hU17 := FirTalos.Correctness.localUpdate_of_set? hS17
            simp only [Wasm.wp_localSet_cons, hS17]
            apply hWpLoad64 src0 19 hR loc17 _ _ (by omega) (by omega) (by decide)
              (by rw [hU17.2 (by decide : 0 ≠ 17), locals_get_with_values]; exact hL0) hU17.1
            intro loc19 hPL19 hLL19 h19Other h19Val
            let b32 : UInt32 := cLo &&& 63
            have hBLt64 : b32.toNat < 64 := by dsimp only [b32]; rw [hCLoMod]; exact Nat.mod_lt _ (by decide)
            have hAnd63 : (63 : UInt32) &&& cLo = b32 := UInt32.and_comm _ _
            simp only [Wasm.wp_localGet_cons,
              show ({ loc19 with values := [] } : Wasm.Locals).get 2 = some (.i32 cLo) from by
                rw [locals_get_with_values, h19Other 2 (by decide), hU17.2 (by decide : 2 ≠ 17), locals_get_with_values]; exact hL2,
              Wasm.wp_const_cons, Wasm.wp_and_cons, hAnd63]
            obtain ⟨loc14, hS14⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { loc19 with values := [.i32 b32] }) (value := .i32 b32) (index := 14) (by dsimp only; omega)
            have hL14 := FirTalos.Correctness.locals_lengths_of_set? hS14; dsimp only at hL14
            have hU14 := FirTalos.Correctness.localUpdate_of_set? hS14
            simp only [Wasm.wp_localSet_cons, hS14, Wasm.wp_localGet_cons,
              show ({ loc14 with values := [] } : Wasm.Locals).get 14 = some (.i32 b32) from hU14.1,
              Wasm.wp_eqz_cons]
            apply Wasm.wp_iff_cons rfl
            by_cases hBZ : b32 = 0
            · have hBNat0 : b32.toNat = 0 := by rw [hBZ]; rfl
              have hLimbEq : lx[src0]'(by omega) =
                  UInt64.ofNat ((x >>> (64 * src0 + b32.toNat)) % 2 ^ 64) := by
                have hModLt : (x >>> (64 * src0 + b32.toNat)) % 2 ^ 64 < UInt64.size :=
                  Nat.mod_lt _ (by decide)
                apply UInt64.toNat_inj.mp
                rw [UInt64.toNat_ofNat_of_lt' hModLt,
                  naturalLimbs_getElem_toNat x src0 (by dsimp only [cx, lx] at hR; omega),
                  hBNat0, Nat.add_zero, Nat.shiftRight_eq_div_pow]
              simp only [ite_eq_left hBZ, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
                List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
                show ({ loc14 with values := [] } : Wasm.Locals).get 19 = some (.i64 (lx[src0]'(by omega))) from by
                  rw [locals_get_with_values, hU14.2 (by decide : 19 ≠ 14), locals_get_with_values]; exact h19Val]
              obtain ⟨loc4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
                (locals := { loc14 with values := [.i64 (lx[src0]'(by omega))] })
                (value := .i64 (lx[src0]'(by omega))) (index := 4) (by dsimp only; omega)
              have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
              have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
              simp only [Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
              refine hCont loc4 (by omega) (by omega) (fun j hj4 hj14 hj17 hj19 _ => ?_) (by rw [← hLimbEq]; exact hU4.1)
              rw [hU4.2 hj4, locals_get_with_values, hU14.2 hj14, locals_get_with_values,
                h19Other j hj19, hU17.2 hj17, locals_get_with_values]
            · have hBNatPos : b32.toNat ≠ 0 := fun h => hBZ (UInt32.toNat_inj.mp h)
              simp only [ite_eq_right hBZ, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
                List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_constI64_cons]
              obtain ⟨loc20a, hS20a⟩ := FirTalos.Correctness.locals_set?_exists
                (locals := { loc14 with values := [.i64 0] }) (value := .i64 0) (index := 20) (by dsimp only; omega)
              have hL20a := FirTalos.Correctness.locals_lengths_of_set? hS20a; dsimp only at hL20a
              have hU20a := FirTalos.Correctness.localUpdate_of_set? hS20a
              have hSrc1 : (1 : UInt32) + UInt32.ofNat src0 = UInt32.ofNat (src0 + 1) := by
                have hCx32 : cx < 2 ^ 32 := by simpa [UInt32.size] using hCxLt32
                apply UInt32.toNat_inj.mp
                rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
                  UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
                  Nat.mod_eq_of_lt (by omega)]
                omega
              rw [Wasm.wp_localSet_cons]; dsimp only; rw [hS20a]; dsimp only
              rw [Wasm.wp_localGet_cons,
                show ({ loc20a with values := [] } : Wasm.Locals).get 17 = some (.i32 (UInt32.ofNat src0)) from by
                  rw [locals_get_with_values, hU20a.2 (by decide : 17 ≠ 20), locals_get_with_values,
                    hU14.2 (by decide : 17 ≠ 14), locals_get_with_values, h19Other 17 (by decide)]; exact hU17.1]
              dsimp only
              rw [Wasm.wp_const_cons]; dsimp only
              rw [Wasm.wp_add_cons]; dsimp only
              rw [hSrc1]
              obtain ⟨loc17b, hS17b⟩ := FirTalos.Correctness.locals_set?_exists
                (locals := { loc20a with values := [.i32 (UInt32.ofNat (src0 + 1))] })
                (value := .i32 (UInt32.ofNat (src0 + 1))) (index := 17) (by dsimp only; omega)
              have hL17b := FirTalos.Correctness.locals_lengths_of_set? hS17b; dsimp only at hL17b
              have hU17b := FirTalos.Correctness.localUpdate_of_set? hS17b
              rw [Wasm.wp_localSet_cons]; dsimp only; rw [hS17b]; dsimp only
              rw [Wasm.wp_localGet_cons,
                show ({ loc17b with values := [] } : Wasm.Locals).get 17 = some (.i32 (UInt32.ofNat (src0 + 1))) from hU17b.1]
              dsimp only
              rw [Wasm.wp_localGet_cons,
                show ({ loc17b with values := [.i32 (UInt32.ofNat (src0 + 1))] } : Wasm.Locals).get 10 =
                  some (.i32 (UInt32.ofNat cx)) from by
                  rw [locals_get_with_values, hU17b.2 (by decide : 10 ≠ 17), locals_get_with_values,
                    hU20a.2 (by decide : 10 ≠ 20), locals_get_with_values, hU14.2 (by decide : 10 ≠ 14),
                    locals_get_with_values, h19Other 10 (by decide), hU17.2 (by decide : 10 ≠ 17),
                    locals_get_with_values]; exact hL10]
              dsimp only
              rw [Wasm.wp_ltU_cons]; dsimp only
              -- Continue after loading optional `next64` into local 20
              have hFinishShift : ∀ (nxt : UInt64) (locN : Wasm.Locals),
                  nxt.toNat = (x / 2 ^ (64 * (src0 + 1))) % 2 ^ 64 →
                  locN.params.length = 2 → locN.locals.length = 19 →
                  (∀ j, j ≠ 4 → j ≠ 14 → j ≠ 17 → j ≠ 19 → j ≠ 20 → locN.get j = loc.get j) →
                  locN.get 14 = some (.i32 b32) →
                  locN.get 19 = some (.i64 (lx[src0]'(by omega))) →
                  locN.get 20 = some (.i64 nxt) →
                  Wasm.wp m [.localGet 19, .localGet 14, .extendUI32, .shrUI64,
                      .localGet 20, .const 64, .localGet 14, .sub, .extendUI32, .shlI64,
                      .orI64, .localSet 4]
                    (fun cont => match cont with
                      | .Fallthrough st' s' => Wasm.wp m rest Q st' { s' with values := [] } env
                      | .Break 0 st' s' => Wasm.wp m rest Q st' { s' with values := [] } env
                      | .Break (k + 1) st' s' => Q (.Break k st' s')
                      | other => Q other)
                    store { locN with values := [] } env := by
                intro nxt locN hNxtNat hPLN hLLN hNOther hN14 hN19 hN20
                have hSub64 : (64 : UInt32) - b32 = UInt32.ofNat (64 - b32.toNat) := by
                  apply UInt32.toNat_inj.mp
                  rw [UInt32.toNat_sub_of_le 64 b32 (by rw [UInt32.le_iff_toNat_le]; change b32.toNat ≤ 64; omega),
                    UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; rfl
                have hComb :
                    ((lx[src0]'(by omega)) >>> (UInt64.ofNat b32.toNat % 64)) |||
                      (nxt <<< (UInt64.ofNat (UInt32.ofNat (64 - b32.toNat)).toNat % 64)) =
                    UInt64.ofNat ((x >>> (64 * src0 + b32.toNat)) % 2 ^ 64) := by
                  apply UInt64.toNat_inj.mp
                  have hMod64B : (UInt64.ofNat b32.toNat % 64).toNat % 64 = b32.toNat := by
                    have hLt64' : b32.toNat < UInt64.size := by simp [UInt64.size]; omega
                    rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' hLt64', show (64 : UInt64).toNat = 64 from rfl,
                      Nat.mod_eq_of_lt hBLt64, Nat.mod_eq_of_lt hBLt64]
                  have hSubLt64 : 64 - b32.toNat < 64 := by omega
                  have hSubLt32 : 64 - b32.toNat < UInt32.size := by simp [UInt32.size]; omega
                  have hMod64S : (UInt64.ofNat (UInt32.ofNat (64 - b32.toNat)).toNat % 64).toNat % 64 =
                      64 - b32.toNat := by
                    rw [UInt32.toNat_ofNat_of_lt' hSubLt32, UInt64.toNat_mod,
                      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                      show (64 : UInt64).toNat = 64 from rfl,
                      Nat.mod_eq_of_lt hSubLt64, Nat.mod_eq_of_lt hSubLt64]
                  have hModLt : (x >>> (64 * src0 + b32.toNat)) % 2 ^ 64 < UInt64.size :=
                    Nat.mod_lt _ (by decide)
                  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
                    hMod64B, hMod64S, UInt64.toNat_ofNat_of_lt' hModLt,
                    naturalLimbs_getElem_toNat x src0 (by dsimp only [cx, lx] at hR; omega), hNxtNat]
                  have hAr := nat_shiftRight_limb_div_mod x src0 b32.toNat hBLt64
                  simpa only [hBNatPos, ↓reduceIte] using hAr
                simp only [Wasm.wp_localGet_cons,
                  show ({ locN with values := [] } : Wasm.Locals).get 19 = some (.i64 (lx[src0]'(by omega))) from hN19,
                  show ({ locN with values := [.i64 (lx[src0]'(by omega))] } : Wasm.Locals).get 14 = some (.i32 b32) from hN14,
                  Wasm.wp_extendUI32_cons, Wasm.wp_shrUI64_cons,
                  show ({ locN with values := [.i64 ((lx[src0]'(by omega)) >>> (UInt64.ofNat b32.toNat % 64))] } : Wasm.Locals).get 20 =
                    some (.i64 nxt) from hN20,
                  Wasm.wp_const_cons,
                  show ({ locN with values := [.i32 64, .i64 nxt, .i64 ((lx[src0]'(by omega)) >>> (UInt64.ofNat b32.toNat % 64))] } : Wasm.Locals).get 14 =
                    some (.i32 b32) from hN14,
                  Wasm.wp_sub_cons, hSub64, Wasm.wp_shlI64_cons, Wasm.wp_orI64_cons, hComb]
                obtain ⟨loc4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
                  (locals := { locN with values := [.i64 (UInt64.ofNat ((x >>> (64 * src0 + b32.toNat)) % 2 ^ 64))] })
                  (value := .i64 (UInt64.ofNat ((x >>> (64 * src0 + b32.toNat)) % 2 ^ 64)))
                  (index := 4) (by dsimp only; omega)
                have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
                have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
                simp only [Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
                refine hCont loc4 (by omega) (by omega) (fun j hj4 hj14 hj17 hj19 hj20 => ?_) hU4.1
                rw [hU4.2 hj4, locals_get_with_values, hNOther j hj4 hj14 hj17 hj19 hj20]
              apply Wasm.wp_iff_cons rfl
              by_cases hNextIn : src0 + 1 < cx
              · have hLtU : UInt32.ofNat (src0 + 1) < UInt32.ofNat cx := by
                  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
                    UInt32.toNat_ofNat_of_lt' hCxLt32]; exact hNextIn
                simp only [ite_eq_left hLtU, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
                  List.take_zero, List.drop_zero, List.nil_append]
                have hW0_17b : loc17b.get 0 = some (.i32 w0u) := by
                  rw [hU17b.2 (by decide : 0 ≠ 17), locals_get_with_values,
                    hU20a.2 (by decide : 0 ≠ 20), locals_get_with_values,
                    hU14.2 (by decide : 0 ≠ 14), locals_get_with_values,
                    h19Other 0 (by decide), hU17.2 (by decide : 0 ≠ 17), locals_get_with_values]; exact hL0
                rw [← List.append_nil (loadLimb64Program core.naturalLowIdx core.naturalHighIdx 17 20)]
                apply hWpLoad64 (src0 + 1) 20 hNextIn loc17b [] _ (by omega) (by omega) (by decide)
                  hW0_17b hU17b.1
                intro loc20b hPL20b hLL20b h20bOther h20bVal
                simp only [Wasm.wp_nil]
                exact hFinishShift (lx[src0 + 1]'(by omega)) loc20b
                  (naturalLimbs_getElem_toNat x (src0 + 1) (by dsimp only [cx, lx] at hNextIn; omega))
                  hPL20b hLL20b (fun j hj4 hj14 hj17 hj19 hj20 => by
                    rw [h20bOther j hj20, hU17b.2 hj17, locals_get_with_values,
                      hU20a.2 hj20, locals_get_with_values, hU14.2 hj14, locals_get_with_values,
                      h19Other j hj19, hU17.2 hj17, locals_get_with_values])
                  (by rw [h20bOther 14 (by decide), hU17b.2 (by decide : 14 ≠ 17), locals_get_with_values,
                        hU20a.2 (by decide : 14 ≠ 20), locals_get_with_values]; exact hU14.1)
                  (by rw [h20bOther 19 (by decide), hU17b.2 (by decide : 19 ≠ 17), locals_get_with_values,
                        hU20a.2 (by decide : 19 ≠ 20), locals_get_with_values,
                        hU14.2 (by decide : 19 ≠ 14), locals_get_with_values]; exact h19Val)
                  h20bVal
              · have hNLtU : ¬(UInt32.ofNat (src0 + 1) < UInt32.ofNat cx) := by
                  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
                    UInt32.toNat_ofNat_of_lt' hCxLt32]; exact hNextIn
                simp only [ite_eq_right hNLtU, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
                  List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
                have hDivZ : (x / 2 ^ (64 * (src0 + 1))) % 2 ^ 64 = 0 := by
                  rw [naturalLimbs_div_eq_zero_of_ge x (src0 + 1) (by dsimp only [cx, lx] at hNextIn; omega)]; rfl
                exact hFinishShift 0 loc17b (by simpa using hDivZ.symm) (by omega) (by omega)
                  (fun j hj4 hj14 hj17 hj19 hj20 => by
                    rw [hU17b.2 hj17, locals_get_with_values, hU20a.2 hj20, locals_get_with_values,
                      hU14.2 hj14, locals_get_with_values, h19Other j hj19, hU17.2 hj17, locals_get_with_values])
                  (by rw [hU17b.2 (by decide : 14 ≠ 17), locals_get_with_values,
                        hU20a.2 (by decide : 14 ≠ 20), locals_get_with_values]; exact hU14.1)
                  (by rw [hU17b.2 (by decide : 19 ≠ 17), locals_get_with_values,
                        hU20a.2 (by decide : 19 ≠ 20), locals_get_with_values,
                        hU14.2 (by decide : 19 ≠ 14), locals_get_with_values]; exact h19Val)
                  (by rw [hU17b.2 (by decide : 20 ≠ 17), locals_get_with_values]; exact hU20a.1)
          -- Now execute `finishShift`: `rCnt := cx - wLo`, `rIdx := rCnt - 1`, `computeShiftedLimb`, trim, guard 4, 1-limb return!
          have hSubRCnt : UInt32.ofNat cx - wLo = UInt32.ofNat rCnt := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_sub_of_le (UInt32.ofNat cx) wLo (by
              rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hCxLt32]; omega),
              UInt32.toNat_ofNat_of_lt' hCxLt32, UInt32.toNat_ofNat_of_lt' (by omega)]
          have hSubRIdx : UInt32.ofNat rCnt - 1 = UInt32.ofNat (rCnt - 1) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_sub_of_le (UInt32.ofNat rCnt) 1 (by
              rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega)]; change 1 ≤ rCnt; omega),
              UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; rfl
          simp only [ite_eq_right hNGeU, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
            List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil, Wasm.wp_localGet_cons,
            show ({ l12 with values := [] } : Wasm.Locals).get 10 = some (.i32 (UInt32.ofNat cx)) from by
              rw [locals_get_with_values, hU12.2 (by decide : 10 ≠ 12), locals_get_with_values,
                hU13.2 (by decide : 10 ≠ 13), locals_get_with_values, hU3.2 (by decide : 10 ≠ 3),
                locals_get_with_values, hU2.2 (by decide : 10 ≠ 2), locals_get_with_values,
                hU11.2 (by decide : 10 ≠ 11), locals_get_with_values]; exact hU10.1,
            show ({ l12 with values := [.i32 (UInt32.ofNat cx)] } : Wasm.Locals).get 12 = some (.i32 wLo) from hU12.1,
            Wasm.wp_sub_cons, hSubRCnt]
          obtain ⟨l15, hS15⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { l12 with values := [.i32 (UInt32.ofNat rCnt)] })
            (value := .i32 (UInt32.ofNat rCnt)) (index := 15) (by dsimp only; omega)
          have hL15 := FirTalos.Correctness.locals_lengths_of_set? hS15; dsimp only at hL15
          have hU15 := FirTalos.Correctness.localUpdate_of_set? hS15
          simp only [Wasm.wp_localSet_cons, hS15, Wasm.wp_localGet_cons,
            show ({ l15 with values := [] } : Wasm.Locals).get 15 = some (.i32 (UInt32.ofNat rCnt)) from hU15.1,
            Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubRIdx]
          obtain ⟨l16, hS16⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { l15 with values := [.i32 (UInt32.ofNat (rCnt - 1))] })
            (value := .i32 (UInt32.ofNat (rCnt - 1))) (index := 16) (by dsimp only; omega)
          have hL16 := FirTalos.Correctness.locals_lengths_of_set? hS16; dsimp only at hL16
          have hU16 := FirTalos.Correctness.localUpdate_of_set? hS16
          simp only [hS16]
          have h16_0 : l16.get 0 = some (.i32 w0u) := by
            rw [hU16.2 (by decide : 0 ≠ 16), locals_get_with_values, hU15.2 (by decide : 0 ≠ 15),
              locals_get_with_values, hU12.2 (by decide : 0 ≠ 12), locals_get_with_values,
              hU13.2 (by decide : 0 ≠ 13), locals_get_with_values, hU3.2 (by decide : 0 ≠ 3),
              locals_get_with_values, hU2.2 (by decide : 0 ≠ 2), locals_get_with_values,
              hU11.2 (by decide : 0 ≠ 11), locals_get_with_values, hU10.2 (by decide : 0 ≠ 10),
              locals_get_with_values]; exact hG0
          have h16_2 : l16.get 2 = some (.i32 cLo) := by
            rw [hU16.2 (by decide : 2 ≠ 16), locals_get_with_values, hU15.2 (by decide : 2 ≠ 15),
              locals_get_with_values, hU12.2 (by decide : 2 ≠ 12), locals_get_with_values,
              hU13.2 (by decide : 2 ≠ 13), locals_get_with_values, hU3.2 (by decide : 2 ≠ 3),
              locals_get_with_values]; exact hU2.1
          have h16_10 : l16.get 10 = some (.i32 (UInt32.ofNat cx)) := by
            rw [hU16.2 (by decide : 10 ≠ 16), locals_get_with_values, hU15.2 (by decide : 10 ≠ 15),
              locals_get_with_values, hU12.2 (by decide : 10 ≠ 12), locals_get_with_values,
              hU13.2 (by decide : 10 ≠ 13), locals_get_with_values, hU3.2 (by decide : 10 ≠ 3),
              locals_get_with_values, hU2.2 (by decide : 10 ≠ 2), locals_get_with_values,
              hU11.2 (by decide : 10 ≠ 11), locals_get_with_values]; exact hU10.1
          have h16_12 : l16.get 12 = some (.i32 wLo) := by
            rw [hU16.2 (by decide : 12 ≠ 16), locals_get_with_values, hU15.2 (by decide : 12 ≠ 15),
              locals_get_with_values]; exact hU12.1
          have h16_15 : l16.get 15 = some (.i32 (UInt32.ofNat rCnt)) := by
            rw [hU16.2 (by decide : 15 ≠ 16), locals_get_with_values]; exact hU15.1
          apply hWpComp (rCnt - 1) (by omega) l16 _ _ (by omega) (by omega) h16_0 h16_2 h16_10 h16_12 hU16.1
          intro lTop hPLTop hLLTop hTopOther hTop4
          -- Helper for the 1-limb return path once `resultCount = 1`
          have hRetOne : ∀ (loc1 : Wasm.Locals),
              loc1.params.length = 2 → loc1.locals.length = 19 →
              loc1.get 0 = some (.i32 w0u) → loc1.get 2 = some (.i32 cLo) →
              loc1.get 10 = some (.i32 (UInt32.ofNat cx)) → loc1.get 12 = some (.i32 wLo) →
              loc1.get 15 = some (.i32 1) →
              Wasm.wp m ([.localGet 15, .eqz, .iff 0 0 [.const 1, .ret] [],
                .localGet 15, .const 1, .eq,
                .iff 0 0 ([.const 0, .localSet 16] ++ computeShiftedLimbProgram core.naturalLowIdx core.naturalHighIdx ++ [
                  .localGet 4, .wrapI64, .localGet 4, .constI64 32, .shrUI64, .wrapI64,
                  .call core.makeNaturalIdx] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) []] ++
                allocTail ++ FirTalos.functionTerminal sm srActual)
                QBody store { loc1 with values := [] } env := by
            intro loc1 hPL1 hLL1 h1_0 h1_2 h1_10 h1_12 h1_15
            simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
              show ({ loc1 with values := [] } : Wasm.Locals).get 15 = some (.i32 1) from h1_15,
              Wasm.wp_eqz_cons, ite_eq_right (by decide : ¬(1 : UInt32) = 0)]
            apply Wasm.wp_iff_cons rfl
            simp only [ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
              List.nil_append, Wasm.wp_nil, Wasm.wp_localGet_cons,
              show ({ loc1 with values := [] } : Wasm.Locals).get 15 = some (.i32 1) from h1_15,
              Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
            apply Wasm.wp_iff_cons rfl
            simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
              List.nil_append, List.append_assoc, List.cons_append, Wasm.wp_const_cons]
            obtain ⟨locZ, hSZ⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { loc1 with values := [.i32 0] }) (value := .i32 0) (index := 16) (by dsimp only; omega)
            have hLZ := FirTalos.Correctness.locals_lengths_of_set? hSZ; dsimp only at hLZ
            have hUZ := FirTalos.Correctness.localUpdate_of_set? hSZ
            simp only [Wasm.wp_localSet_cons, hSZ]
            apply hWpComp 0 (by omega) locZ _ _ (by omega) (by omega)
              (by rw [hUZ.2 (by decide : 0 ≠ 16), locals_get_with_values]; exact h1_0)
              (by rw [hUZ.2 (by decide : 2 ≠ 16), locals_get_with_values]; exact h1_2)
              (by rw [hUZ.2 (by decide : 10 ≠ 16), locals_get_with_values]; exact h1_10)
              (by rw [hUZ.2 (by decide : 12 ≠ 16), locals_get_with_values]; exact h1_12)
              hUZ.1
            intro locF hPLF hLLF _ hF4
            have hSh0 : 64 * (0 + wLo.toNat) + (cLo &&& 63).toNat = y := by simpa using hYBit
            have hModEq : (x >>> y) % 2 ^ 64 = x >>> y :=
              Nat.mod_eq_of_lt (by unfold maxImmediatePayload at hFits; omega)
            rw [hSh0, hModEq] at hF4
            have hLoR : UInt32.ofNat ((UInt64.ofNat (x >>> y)).toNat % 2 ^ 32) = UInt32.ofNat (x >>> y) := by
              have hL32 : x >>> y < 2 ^ 32 := by unfold maxImmediatePayload at hFits; omega
              have hL64 : x >>> y < UInt64.size := by unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
              rw [UInt64.toNat_ofNat_of_lt' hL64, Nat.mod_eq_of_lt hL32]
            have hHiR : UInt32.ofNat ((UInt64.ofNat (x >>> y) >>> (32 : UInt64)).toNat % 2 ^ 32) = 0 := by
              have hL32 : x >>> y < 2 ^ 32 := by unfold maxImmediatePayload at hFits; omega
              have hL64 : x >>> y < UInt64.size := by unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
              rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hL64,
                show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hL32]; rfl
            simp only [Wasm.wp_localGet_cons,
              show ({ locF with values := [] } : Wasm.Locals).get 4 = some (.i64 (UInt64.ofNat (x >>> y))) from hF4,
              Wasm.wp_wrapI64_cons, hLoR,
              show ({ locF with values := [.i32 (UInt32.ofNat (x >>> y))] } : Wasm.Locals).get 4 =
                some (.i64 (UInt64.ofNat (x >>> y))) from hF4,
              Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons,
              show (32 % 64 : UInt64) = 32 from rfl, hHiR]
            apply Wasm.wp_call_tw (core.makeNatural_immediate hFits (tail := []))
            intro fM vsM ⟨hfM, hvsM⟩; rw [hfM, hvsM]
            obtain ⟨l7, hS7⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { locF with values := [.i32 resWord] }) (value := .i32 resWord) (index := 7) (by dsimp only; omega)
            have hL7 := FirTalos.Correctness.locals_lengths_of_set? hS7; dsimp only at hL7
            obtain ⟨l8, hS8⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { l7 with values := [.i32 (store.mem.read32 0)] })
              (value := .i32 (store.mem.read32 0)) (index := 8) (by dsimp only; omega)
            have hL8 := FirTalos.Correctness.locals_lengths_of_set? hS8; dsimp only at hL8
            obtain ⟨l9, hS9⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { l8 with values := [.i32 resWord] }) (value := .i32 resWord) (index := 9) (by dsimp only; omega)
            apply ResidentNat.wp_retypeRawObjectResultProgram hPagesPos (by decide) (by decide) hS7 hS8 hS9
            exact hPost
          -- Split on `rCnt = 1` vs `rCnt = 2`!
          have hTopCases : rCnt = 1 ∨ rCnt = 2 := by omega
          rcases hTopCases with hR1 | hR2
          · -- rCnt = 1: top limb IS `x >>> y`!
            have hSh0 : 64 * (rCnt - 1 + wLo.toNat) + (cLo &&& 63).toNat = y := by rw [hR1]; simpa using hYBit
            have hModEq : (x >>> y) % 2 ^ 64 = x >>> y :=
              Nat.mod_eq_of_lt (by unfold maxImmediatePayload at hFits; omega)
            rw [hSh0, hModEq] at hTop4
            simp only [List.append_eq, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
              show ({ lTop with values := [] } : Wasm.Locals).get 4 = some (.i64 (UInt64.ofNat (x >>> y))) from hTop4,
              Wasm.wp_eqzI64_cons]
            apply Wasm.wp_iff_cons rfl
            by_cases hResZ : x >>> y = 0
            · have hU64Z : UInt64.ofNat (x >>> y) = 0 := by simp [hResZ]
              simp only [ite_eq_left hU64Z, ite_eq_left (by decide : (1 : UInt32) ≠ 0),
                List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
                show ({ lTop with values := [] } : Wasm.Locals).get 15 = some (.i32 1) from by
                  rw [locals_get_with_values, hTopOther 15 (by decide) (by decide) (by decide) (by decide) (by decide),
                    h16_15, hR1]; rfl,
                Wasm.wp_const_cons, Wasm.wp_sub_cons, show (1 : UInt32) - 1 = 0 from rfl]
              obtain ⟨l15z, hS15z⟩ := FirTalos.Correctness.locals_set?_exists
                (locals := { lTop with values := [.i32 0] }) (value := .i32 0) (index := 15) (by dsimp only; omega)
              have hU15z := FirTalos.Correctness.localUpdate_of_set? hS15z
              simp only [Wasm.wp_localSet_cons, hS15z, Wasm.wp_nil,
                show ({ l15z with values := [] } : Wasm.Locals).get 15 = some (.i32 0) from hU15z.1,
                Wasm.wp_eqz_cons, ↓reduceIte]
              apply Wasm.wp_iff_cons rfl
              simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
                List.nil_append, Wasm.wp_const_cons, Wasm.wp_ret_cons]
              exact hZeroRet hResZ
            · have hU64NZ : UInt64.ofNat (x >>> y) ≠ 0 := by
                intro hEq
                have hT := congrArg UInt64.toNat hEq
                have hL64 : x >>> y < UInt64.size := by unfold maxImmediatePayload at hFits; simp [UInt64.size]; omega
                rw [UInt64.toNat_ofNat_of_lt' hL64] at hT
                exact hResZ hT
              simp only [ite_eq_right hU64NZ, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
                List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
              exact hRetOne lTop hPLTop hLLTop
                (by rw [hTopOther 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_0)
                (by rw [hTopOther 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_2)
                (by rw [hTopOther 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_10)
                (by rw [hTopOther 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_12)
                (by rw [hTopOther 15 (by decide) (by decide) (by decide) (by decide) (by decide), h16_15, hR1]; rfl)
          · -- rCnt = 2: top limb is `(x >>> (y + 64)) % 2^64 = 0` (since `x >>> y < 2^64`), so `resultCount` trims to 1!
            have hTopZero : (x >>> (64 * (rCnt - 1 + wLo.toNat) + (cLo &&& 63).toNat)) % 2 ^ 64 = 0 := by
              have hExp : 64 * (rCnt - 1 + wLo.toNat) + (cLo &&& 63).toNat = y + 64 := by omega
              have hFitsDiv : x / 2 ^ y ≤ maxImmediatePayload := by rwa [← Nat.shiftRight_eq_div_pow]
              rw [hExp, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
                Nat.div_eq_of_lt (by unfold maxImmediatePayload at hFitsDiv; omega)]; rfl
            rw [hTopZero] at hTop4
            simp only [List.append_eq, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
              show ({ lTop with values := [] } : Wasm.Locals).get 4 = some (.i64 0) from hTop4,
              Wasm.wp_eqzI64_cons, ↓reduceIte]
            apply Wasm.wp_iff_cons rfl
            simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
              List.nil_append]
            rw [Wasm.wp_localGet_cons,
              show ({ lTop with values := [] } : Wasm.Locals).get 15 = some (.i32 2) from by
                rw [locals_get_with_values, hTopOther 15 (by decide) (by decide) (by decide) (by decide) (by decide),
                  h16_15, hR2]; rfl]
            dsimp only
            rw [Wasm.wp_const_cons]; dsimp only
            rw [Wasm.wp_sub_cons]; dsimp only
            rw [show (2 : UInt32) - 1 = 1 from rfl]
            obtain ⟨l15t, hS15t⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { lTop with values := [.i32 1] }) (value := .i32 1) (index := 15) (by dsimp only; omega)
            have hL15t := FirTalos.Correctness.locals_lengths_of_set? hS15t; dsimp only at hL15t
            have hU15t := FirTalos.Correctness.localUpdate_of_set? hS15t
            rw [Wasm.wp_localSet_cons]; dsimp only; rw [hS15t]; dsimp only
            rw [Wasm.wp_nil]; dsimp only
            exact hRetOne l15t (by omega) (by omega)
              (by rw [hU15t.2 (by decide : 0 ≠ 15), locals_get_with_values,
                    hTopOther 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_0)
              (by rw [hU15t.2 (by decide : 2 ≠ 15), locals_get_with_values,
                    hTopOther 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_2)
              (by rw [hU15t.2 (by decide : 10 ≠ 15), locals_get_with_values,
                    hTopOther 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_10)
              (by rw [hU15t.2 (by decide : 12 ≠ 15), locals_get_with_values,
                    hTopOther 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16_12)
              hU15t.1
      · -- wholeHigh ≠ 0 → cHi ≥ 64 → y ≥ 64 * 2^32 = 2^38 > 64 * cx → x >>> y = 0!
        have hWHiPos : 64 ≤ cHi.toNat := by
          by_contra hLt
          apply hWHiZ
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftRight, show (6 : UInt32).toNat % 32 = 6 from rfl,
            Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 6 = 64 from rfl, Nat.div_eq_of_lt (by omega)]; rfl
        have hYGe : 64 * 2 ^ 32 ≤ y := by
          have : 64 * 2 ^ 32 ≤ cHi.toNat * 2 ^ 32 := Nat.mul_le_mul_right _ hWHiPos
          omega
        have hXDivZ : x >>> y = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          have hZero : x / 2 ^ (64 * cx) = 0 := naturalLimbs_div_eq_zero_of_ge x cx (Nat.le_refl _)
          have hLe : 64 * cx ≤ y := by
            have : cx < 2 ^ 32 := by simpa [UInt32.size] using hCxLt32
            omega
          have hXLt : x < 2 ^ (64 * cx) := by
            by_contra hGE
            have hPos : 1 ≤ x / 2 ^ (64 * cx) := Nat.div_pos (Nat.le_of_not_lt hGE) (Nat.pow_pos (by decide))
            omega
          exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hXLt (Nat.pow_le_pow_right (by decide) hLe))
        simp only [ite_eq_right hWHiZ, ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0),
          List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_ret_cons]
        exact hZeroRet hXDivZ
  simpa [entry, arguments, resWord, QBody, Wasm.Function.toLocals] using hWpBody

/-- **Binary `ScalarHelperOperation` for `Nat.shiftRight` (arbitrary-limb inputs, immediate result):**
For ALL canonical arbitrary-limb `Natural` operands `x, y` with `x >>> y ≤ maxImmediatePayload`
(including ALL immediate `x` for ANY arbitrary-limb `y`, and ALL large `x` shifted down to
`< 2^31` or `0`), the linked `ResidentNatShift.function` refines `natTable ``Nat.shiftRight`
with zero allocation, zero traps, and complete store preservation. -/
theorem natShiftRight_immediate_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions natLog2Helpers)
    (hExt : OrdinaryExternalImport hosted l ``Nat.shiftRight) :
    ScalarHelperOperation art hosted
      (natBinaryDomTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod) ``Nat.shiftRight
        (fun x y => x >>> y ≤ maxImmediatePayload))
      ``Nat.shiftRight l ResidentNatShift.function := by
  refine natBinary_scalarHelperOperation
    (op := Nat.shiftRight)
    (P := fun x y => x >>> y ≤ maxImmediatePayload)
    rfl (fun _ _ h => h) hExt ?_
  intro rows decoded d i actual adapted same hAdapt hFunc t b w0 w1 x y tail hMemT hPagesPos hRep0 hRep1 hP
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨vnIdx, hVNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.validateNaturalName) same hAdapt (by decide)
  obtain ⟨ncIdx, hNCIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalCountName) same hAdapt (by decide)
  obtain ⟨nlIdx, hNLIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalLowName) same hAdapt (by decide)
  obtain ⟨nhIdx, hNHIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalHighName) same hAdapt (by decide)
  obtain ⟨mnIdx, hMNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨core, _, _, _, _, _⟩ := natCoreInstalled_of_kept d kept
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    (by simp [natLog2Helpers]) (by simp [natLog2Helpers]) (by simp [natLog2Helpers])
    hVNIdx hNCIdx hNLIdx hNHIdx hMNIdx
  exact terminatesWith_shiftRight_immediate (env := {}) core
    same hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFunc)
    hMemT hPagesPos hRep0 hRep1 hP

/-! ### Section 7B: `Nat.shiftLeft` Zero-Left Arbitrary-Shift & Zero-Shift Refinement -/

/-- Zero-left non-allocating execution of `ResidentNatArithmetic.shiftLeftFunction` on
`x = 0` and ANY canonical arbitrary-precision shift count `y` (`NaturalRep t w1 y`,
including `y = 2 ^ 35` and arbitrary multi-limb `Nat`s): validates both operands via
`ResidentBigNumeric.validateNaturalName` and returns immediate `0` (`Word32.encodeImmediate 0 _`)
with exact zero heap growth (`final = store`), closing
`FIR-BUG-wasm-none-nat-shiftleft-zero-oom`. -/
theorem terminatesWith_shiftLeft_zeroLeft {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {slActual : Fir.Wasm.Function} {slFn : Wasm.Function} {slIdx : Nat}
    {t : MemoryState} {store : Wasm.Store host} {w0 w1 : Word32} {y : Nat}
    {tail : List Wasm.Value}
    (hSlSame : Same ResidentNatArithmetic.shiftLeftFunction slActual)
    (hSlAdapted : FirTalos.function sm slActual = .ok slFn)
    (hSlNotImp : m.imports[slIdx]? = none)
    (hSlAt : m.funcs[slIdx - m.imports.length]? = some slFn)
    (hMem : ResidentMemoryRel t store.mem)
    (hw0 : w0 = Word32.encodeImmediate 0 (by decide))
    (hRep1 : NaturalRep t w1 y) :
    Wasm.TerminatesWith env m slIdx store
      ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (0 <<< y) (by simp)).value) :: tail) := by
  have hW0Eq : UInt32.ofNat w0.value = 1 := by rw [hw0]; decide
  have hSlIns : ∃ elseArm,
      FirTalos.instructions sm ResidentNatArithmetic.shiftLeftFunction []
        ResidentNatArithmetic.shiftLeftFunction.body =
      .ok [.localGet 0, .call core.validateNaturalIdx,
        .localGet 1, .call core.validateNaturalIdx,
        .localGet 0, .const 1, .eq,
        .iff 0 0 [.const 1, .ret] elseArm] := by
    have hAd := hSlAdapted
    unfold FirTalos.function at hAd
    obtain ⟨progS, hProgS, _⟩ := except_bind_ok hAd
    rw [hSlSame.body,
      (instruction_eq_of_same (sm := sm) hSlSame).2 [] ResidentNatArithmetic.shiftLeftFunction.body] at hProgS
    let fs := ResidentNatArithmetic.shiftLeftFunction
    have hSDecomp : ∃ sElse,
        fs.body = [.localGet ⟨`left⟩,
          .call (.declaration ResidentBigNumeric.validateNaturalName),
          .localGet ⟨`right⟩,
          .call (.declaration ResidentBigNumeric.validateNaturalName),
          .localGet ⟨`left⟩, .i32Const .tobject 1, .i32Eq,
          .ifElse [.i32Const .tobject 1, .ret] sElse] := ⟨_, rfl⟩
    obtain ⟨sElse, hSEq⟩ := hSDecomp
    rw [hSEq] at hProgS
    obtain ⟨_, hD7⟩ := instructions_drop_ok 7 hProgS
    dsimp only [List.drop] at hD7
    unfold FirTalos.instructions at hD7
    obtain ⟨_, hIfE, _⟩ := except_bind_ok hD7
    unfold FirTalos.instruction at hIfE
    obtain ⟨_, _, hElseB⟩ := except_bind_ok hIfE
    obtain ⟨elseArm, hElseArm, _⟩ := except_bind_ok hElseB
    refine ⟨elseArm, ?_⟩
    rw [hSEq]
    simp only [FirTalos.instructions, FirTalos.instruction, hElseArm, Bind.bind, Except.bind,
      pure, Except.pure]
    simp only [ResidentNatArithmetic.shiftLeftFunction, core.validateNaturalFound]; rfl
  obtain ⟨elseArm, hSIns⟩ := hSlIns
  obtain ⟨hSP, _, hSR, hSB⟩ := function_decomp_of_same hSlSame hSlAdapted hSIns
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hSlNotImp hSlAt
  rw [hSB]
  let arguments := [.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail
  let eS := slFn.toLocals (arguments.take slFn.numParams).reverse
  have hSG0 : eS.get 0 = some (.i32 (UInt32.ofNat w0.value)) := by
    simp [eS, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hSP,
      ResidentNatArithmetic.shiftLeftFunction]
  have hSG1 : eS.get 1 = some (.i32 (UInt32.ofNat w1.value)) := by
    simp [eS, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hSP,
      ResidentNatArithmetic.shiftLeftFunction]
  have hWpS : Wasm.wp m
      ([.localGet 0, .call core.validateNaturalIdx,
        .localGet 1, .call core.validateNaturalIdx,
        .localGet 0, .const 1, .eq,
        .iff 0 0 [.const 1, .ret] elseArm] ++ FirTalos.functionTerminal sm slActual)
      (FirTalos.Correctness.FunctionBodyPost slFn arguments
        (fun final values => final = store ∧
          values = .i32 (UInt32.ofNat (Word32.encodeImmediate (0 <<< y) (by simp)).value) :: tail))
      store { eS with values := [] } env := by
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ eS with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w0.value)) from hSG0]
    apply Wasm.wp_call_tw (core.validateNatural hMem (.immediate (by decide) hw0) (tail := []))
    intro f0 vs0 ⟨hf0, hvs0⟩; rw [hf0, hvs0]
    simp only [Wasm.wp_localGet_cons,
      show ({ eS with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat w1.value)) from hSG1]
    apply Wasm.wp_call_tw (core.validateNatural hMem hRep1 (tail := []))
    intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    simp only [Wasm.wp_localGet_cons,
      show ({ eS with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w0.value)) from hSG0,
      hW0Eq, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_const_cons, Wasm.wp_ret_cons]
    have hResW : (1 : UInt32) = UInt32.ofNat (Word32.encodeImmediate (0 <<< y) (by simp)).value := by
      simp [Word32.encodeImmediate]
    rw [hResW]
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams, hSP, hSR,
      ResidentNatArithmetic.shiftLeftFunction]
  simpa [eS, arguments, Wasm.Function.toLocals] using hWpS

/-- Zero-shift non-allocating execution of `ResidentNatArithmetic.shiftLeftFunction` on
immediate `x ≤ maxImmediatePayload` and `y = 0` (through `powFunction(5, 1) = 3`,
`mulFunction(w0, 3) = w0`, and immediate no-op `releaseLocal(3)`). -/
theorem terminatesWith_shiftLeft_zeroShift {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : Wasm.HostEnv host} (core : NatCoreInstalled sm m)
    {slActual powActual mulActual incActual : Fir.Wasm.Function}
    {slFn powFn mulFn incFn : Wasm.Function}
    {slIdx powIdx mulIdx incIdx : Nat}
    {t : MemoryState} {store : Wasm.Store host} {w0 w1 : Word32} {x : Nat}
    {tail : List Wasm.Value}
    (hSlSame : Same ResidentNatArithmetic.shiftLeftFunction slActual)
    (hSlAdapted : FirTalos.function sm slActual = .ok slFn)
    (hSlNotImp : m.imports[slIdx]? = none)
    (hSlAt : m.funcs[slIdx - m.imports.length]? = some slFn)
    (hPowFound : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.pow)) = some powIdx)
    (hPowSame : Same ResidentNatArithmetic.powFunction powActual)
    (hPowAdapted : FirTalos.function sm powActual = .ok powFn)
    (hPowNotImp : m.imports[powIdx]? = none)
    (hPowAt : m.funcs[powIdx - m.imports.length]? = some powFn)
    (hMulFound : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) = some mulIdx)
    (hMulSame : Same ResidentNatArithmetic.mulFunction mulActual)
    (hMulAdapted : FirTalos.function sm mulActual = .ok mulFn)
    (hMulNotImp : m.imports[mulIdx]? = none)
    (hMulAt : m.funcs[mulIdx - m.imports.length]? = some mulFn)
    (hIncFound : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hIncBody : incFn.params = [.i32] ∧ incFn.results = [] ∧
      ∃ heapArm, incFn.body = [.localGet 0, .const 1, .and, .iff 0 0 [.ret] heapArm] ++
        FirTalos.functionTerminal sm incActual)
    (hIncNotImp : m.imports[incIdx]? = none)
    (hIncAt : m.funcs[incIdx - m.imports.length]? = some incFn)
    (hMem : ResidentMemoryRel t store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (hx : x ≤ maxImmediatePayload)
    (hw0 : w0 = Word32.encodeImmediate x hx)
    (hw1 : w1 = Word32.encodeImmediate 0 (by decide)) :
    Wasm.TerminatesWith env m slIdx store
      ([.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail)
      (fun final values =>
        final = store ∧
        values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x <<< 0) (by simpa using hx)).value) :: tail) := by
  have hShiftEq : x <<< 0 = x := by simp
  have hW1Eq : UInt32.ofNat w1.value = 1 := by rw [hw1]; decide
  -- 1. `incrementOnce(5)` is an immediate no-op (low bit of 5 is 1)
  have hInc5 : Wasm.TerminatesWith env m incIdx store [.i32 5]
      (fun final values => final = store ∧ values = []) := by
    obtain ⟨hIP, hIR, heapArm, hIB⟩ := hIncBody
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at hIncNotImp hIncAt
    rw [hIB]
    let eI := incFn.toLocals (([Wasm.Value.i32 5]).take incFn.numParams).reverse
    have hIG0 : eI.get 0 = some (.i32 5) := by
      simp [eI, Wasm.Function.toLocals, Wasm.Function.numParams, hIP]
    have hWp : Wasm.wp m ([.localGet 0, .const 1, .and, .iff 0 0 [.ret] heapArm] ++
        FirTalos.functionTerminal sm incActual)
        (FirTalos.Correctness.FunctionBodyPost incFn [.i32 5]
          (fun final values => final = store ∧ values = []))
        store { eI with values := [] } env := by
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ eI with values := [] } : Wasm.Locals).get 0 = some (.i32 5) from hIG0,
        Wasm.wp_const_cons, Wasm.wp_and_cons, show (1 : UInt32) &&& 5 = 1 from rfl]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
        List.nil_append, Wasm.wp_ret_cons]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hIP, hIR]
    simpa [eI, Wasm.Function.toLocals] using hWp
  -- 2. `powFunction(5, 1) = 3` (0-bit exponent immediately takes `powFinish`)
  have hPow51 : Wasm.TerminatesWith env m powIdx store [.i32 1, .i32 5]
      (fun final values => final = store ∧ values = [.i32 3]) := by
    -- Extract the adapted body of `powFunction` with opaque `decTail` and `bitRest`
    have hPowIns : ∃ dec1 dec2 bitRest,
        FirTalos.instructions sm ResidentNatArithmetic.powFunction []
          ResidentNatArithmetic.powFunction.body =
        .ok [.localGet 0, .call core.validateNaturalIdx,
          .localGet 1, .call core.validateNaturalIdx,
          .localGet 1, .call core.naturalCountIdx, .localSet 2,
          .const 3, .localSet 7, .localGet 0, .localSet 8,
          .localGet 8, .call incIdx,
          .localGet 2, .localGet 2, .add, .localSet 3,
          .localGet 1, .localGet 2, .const 1, .sub, .call core.naturalHighIdx,
          .const 0, .eq,
          .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
          .const 0, .localSet 4,
          .loop 0 0 [.localGet 4, .localGet 3, .eq,
            .iff 0 0 ([.localGet 8, .const 1, .and, .iff 0 0 [] dec1, .localGet 7, .ret]) [],
            .localGet 4, .const 1, .and,
            .iff 0 0 [.localGet 1, .localGet 4, .const 1, .shrU, .call core.naturalHighIdx, .localSet 6]
              [.localGet 1, .localGet 4, .const 1, .shrU, .call core.naturalLowIdx, .localSet 6],
            .const 0, .localSet 5,
            .loop 0 0 ([.localGet 4, .const 1, .add, .localGet 3, .eq,
              .localGet 6, .const 0, .eq, .and,
              .iff 0 0 ([.localGet 8, .const 1, .and, .iff 0 0 [] dec2, .localGet 7, .ret]) []] ++ bitRest)]] := by
      have hAd := hPowAdapted
      unfold FirTalos.function at hAd
      obtain ⟨progP, hProgP, _⟩ := except_bind_ok hAd
      rw [hPowSame.body, (instruction_eq_of_same (sm := sm) hPowSame).2 [] ResidentNatArithmetic.powFunction.body] at hProgP
      let fp := ResidentNatArithmetic.powFunction
      let p1 : List Fir.Wasm.Instruction := [
        .localGet ⟨`left⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
        .localGet ⟨`right⟩, .call (.declaration ResidentBigNumeric.validateNaturalName),
        .localGet ⟨`right⟩, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet ⟨`rightCount⟩,
        .i32Const .tobject 3, .localSet ⟨`resultValue⟩,
        .localGet ⟨`left⟩, .localSet ⟨`factor⟩,
        .localGet ⟨`factor⟩, .call (.declaration ResidentReferenceCount.incrementOnceName),
        .localGet ⟨`rightCount⟩, .localGet ⟨`rightCount⟩, .i32Add, .localSet ⟨`partCount⟩,
        .localGet ⟨`right⟩, .localGet ⟨`rightCount⟩, .i32Const .uint32 1, .i32Sub,
        .call (.declaration ResidentBigNumeric.naturalHighName), .i32Const .uint32 0, .i32Eq,
        .ifElse [.localGet ⟨`partCount⟩, .i32Const .uint32 1, .i32Sub, .localSet ⟨`partCount⟩] [],
        .i32Const .uint32 0, .localSet ⟨`partIndex⟩]
      have hDecomp : ∃ sDec sBitRest,
          fp.body = p1 ++ [.loop ⟨`natPowPartLoop⟩
            [.localGet ⟨`partIndex⟩, .localGet ⟨`partCount⟩, .i32Eq,
              .ifElse ([.localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
                .localGet ⟨`resultValue⟩, .ret]) [],
              .localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32And,
              .ifElse [.localGet ⟨`right⟩, .localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32ShrU,
                .call (.declaration ResidentBigNumeric.naturalHighName), .localSet ⟨`word⟩]
                [.localGet ⟨`right⟩, .localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32ShrU,
                .call (.declaration ResidentBigNumeric.naturalLowName), .localSet ⟨`word⟩],
              .i32Const .uint32 0, .localSet ⟨`bitIndex⟩,
              .loop ⟨`natPowBitLoop⟩
                ([.localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32Add, .localGet ⟨`partCount⟩, .i32Eq,
                  .localGet ⟨`word⟩, .i32Const .uint32 0, .i32Eq, .i32And,
                  .ifElse ([.localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
                    .localGet ⟨`resultValue⟩, .ret]) []] ++ sBitRest)]] := ⟨_, _, rfl⟩
      obtain ⟨sDec, sBitRest, hPEq⟩ := hDecomp
      rw [hPEq] at hProgP
      obtain ⟨_, pLp, _, hLp, _⟩ := instructions_append_inv hProgP
      unfold FirTalos.instructions at hLp
      obtain ⟨_, hL1, _⟩ := except_bind_ok hLp
      unfold FirTalos.instruction at hL1
      obtain ⟨lp1, hLp1, _⟩ := except_bind_ok hL1
      obtain ⟨_, hD3⟩ := instructions_drop_ok 3 hLp1
      dsimp only [List.drop] at hD3
      unfold FirTalos.instructions at hD3
      obtain ⟨_, hIf1, hRest1⟩ := except_bind_ok hD3
      unfold FirTalos.instruction at hIf1
      obtain ⟨pFin1, hFin1, _⟩ := except_bind_ok hIf1
      obtain ⟨_, hFin1D⟩ := instructions_drop_ok 3 hFin1
      dsimp only [List.drop] at hFin1D
      unfold FirTalos.instructions at hFin1D
      obtain ⟨_, hIfDec1, _⟩ := except_bind_ok hFin1D
      unfold FirTalos.instruction at hIfDec1
      obtain ⟨_, _, hDec1B⟩ := except_bind_ok hIfDec1
      obtain ⟨dec1, hDec1, _⟩ := except_bind_ok hDec1B
      obtain ⟨pAfterIf1, hAfterIf1, _⟩ := except_bind_ok hRest1
      obtain ⟨_, hBitLp⟩ := instructions_drop_ok 6 hAfterIf1
      dsimp only [List.drop] at hBitLp
      unfold FirTalos.instructions at hBitLp
      obtain ⟨_, hBL, _⟩ := except_bind_ok hBitLp
      unfold FirTalos.instruction at hBL
      obtain ⟨bBody, hBBody, _⟩ := except_bind_ok hBL
      obtain ⟨pBH, bitRest, hBH, hBitRest, _⟩ := instructions_append_inv hBBody
      obtain ⟨_, hBD9⟩ := instructions_drop_ok 9 hBH
      dsimp only [List.drop] at hBD9
      unfold FirTalos.instructions at hBD9
      obtain ⟨_, hIf2, _⟩ := except_bind_ok hBD9
      unfold FirTalos.instruction at hIf2
      obtain ⟨pFin2, hFin2, _⟩ := except_bind_ok hIf2
      obtain ⟨_, hFin2D⟩ := instructions_drop_ok 3 hFin2
      dsimp only [List.drop] at hFin2D
      unfold FirTalos.instructions at hFin2D
      obtain ⟨_, hIfDec2, _⟩ := except_bind_ok hFin2D
      unfold FirTalos.instruction at hIfDec2
      obtain ⟨_, _, hDec2B⟩ := except_bind_ok hIfDec2
      obtain ⟨dec2, hDec2, _⟩ := except_bind_ok hDec2B
      refine ⟨dec1, dec2, bitRest, ?_⟩
      have hP1a : FirTalos.instructions sm fp [] (p1.take 13) =
          .ok [.localGet 0, .call core.validateNaturalIdx, .localGet 1, .call core.validateNaturalIdx,
            .localGet 1, .call core.naturalCountIdx, .localSet 2,
            .const 3, .localSet 7, .localGet 0, .localSet 8,
            .localGet 8, .call incIdx] := by
        simp only [p1, fp, ResidentNatArithmetic.powFunction, List.take,
          FirTalos.instructions, FirTalos.instruction,
          core.validateNaturalFound, core.naturalCountFound, hIncFound,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      have hP1b : FirTalos.instructions sm fp [] (p1.drop 13) =
          .ok [.localGet 2, .localGet 2, .add, .localSet 3,
            .localGet 1, .localGet 2, .const 1, .sub, .call core.naturalHighIdx,
            .const 0, .eq,
            .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
            .const 0, .localSet 4] := by
        simp only [p1, fp, ResidentNatArithmetic.powFunction, List.drop,
          FirTalos.instructions, FirTalos.instruction,
          core.naturalHighFound, Bind.bind, Except.bind, pure, Except.pure]; rfl
      have hP1Ok : FirTalos.instructions sm fp [] p1 =
          .ok [.localGet 0, .call core.validateNaturalIdx, .localGet 1, .call core.validateNaturalIdx,
            .localGet 1, .call core.naturalCountIdx, .localSet 2,
            .const 3, .localSet 7, .localGet 0, .localSet 8,
            .localGet 8, .call incIdx,
            .localGet 2, .localGet 2, .add, .localSet 3,
            .localGet 1, .localGet 2, .const 1, .sub, .call core.naturalHighIdx,
            .const 0, .eq,
            .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
            .const 0, .localSet 4] := by
        rw [← List.take_append_drop 13 p1]; exact instructions_append_ok hP1a hP1b
      have hFin1Ok : FirTalos.instructions sm fp [none, some ⟨`natPowPartLoop⟩]
          [.localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
            .localGet ⟨`resultValue⟩, .ret] =
          .ok [.localGet 8, .const 1, .and, .iff 0 0 [] dec1, .localGet 7, .ret] := by
        simp only [fp, FirTalos.instructions, FirTalos.instruction, hDec1, Bind.bind, Except.bind, pure, Except.pure]
        simp only [ResidentNatArithmetic.powFunction]; rfl
      have hFin2Ok : FirTalos.instructions sm fp [none, some ⟨`natPowBitLoop⟩, some ⟨`natPowPartLoop⟩]
          [.localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
            .localGet ⟨`resultValue⟩, .ret] =
          .ok [.localGet 8, .const 1, .and, .iff 0 0 [] dec2, .localGet 7, .ret] := by
        simp only [fp, FirTalos.instructions, FirTalos.instruction, hDec2, Bind.bind, Except.bind, pure, Except.pure]
        simp only [ResidentNatArithmetic.powFunction]; rfl
      have hBHOk : FirTalos.instructions sm fp [some ⟨`natPowBitLoop⟩, some ⟨`natPowPartLoop⟩]
          [.localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32Add, .localGet ⟨`partCount⟩, .i32Eq,
           .localGet ⟨`word⟩, .i32Const .uint32 0, .i32Eq, .i32And,
           .ifElse ([.localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
             .localGet ⟨`resultValue⟩, .ret]) []] =
          .ok [.localGet 4, .const 1, .add, .localGet 3, .eq,
            .localGet 6, .const 0, .eq, .and,
            .iff 0 0 [.localGet 8, .const 1, .and, .iff 0 0 [] dec2, .localGet 7, .ret] []] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hFin2Ok, Bind.bind, Except.bind, pure, Except.pure]
        simp only [fp, ResidentNatArithmetic.powFunction]; rfl
      have hBitBodyOk := instructions_append_ok hBHOk hBitRest
      have hPartBodyOk : FirTalos.instructions sm fp [some ⟨`natPowPartLoop⟩]
          [.localGet ⟨`partIndex⟩, .localGet ⟨`partCount⟩, .i32Eq,
            .ifElse ([.localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
              .localGet ⟨`resultValue⟩, .ret]) [],
            .localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32And,
            .ifElse [.localGet ⟨`right⟩, .localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32ShrU,
              .call (.declaration ResidentBigNumeric.naturalHighName), .localSet ⟨`word⟩]
              [.localGet ⟨`right⟩, .localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32ShrU,
              .call (.declaration ResidentBigNumeric.naturalLowName), .localSet ⟨`word⟩],
            .i32Const .uint32 0, .localSet ⟨`bitIndex⟩,
            .loop ⟨`natPowBitLoop⟩
              ([.localGet ⟨`partIndex⟩, .i32Const .uint32 1, .i32Add, .localGet ⟨`partCount⟩, .i32Eq,
                .localGet ⟨`word⟩, .i32Const .uint32 0, .i32Eq, .i32And,
                .ifElse ([.localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
                  .localGet ⟨`resultValue⟩, .ret]) []] ++ sBitRest)] =
          .ok [.localGet 4, .localGet 3, .eq,
            .iff 0 0 [.localGet 8, .const 1, .and, .iff 0 0 [] dec1, .localGet 7, .ret] [],
            .localGet 4, .const 1, .and,
            .iff 0 0 [.localGet 1, .localGet 4, .const 1, .shrU, .call core.naturalHighIdx, .localSet 6]
              [.localGet 1, .localGet 4, .const 1, .shrU, .call core.naturalLowIdx, .localSet 6],
            .const 0, .localSet 5,
            .loop 0 0 ([.localGet 4, .const 1, .add, .localGet 3, .eq,
              .localGet 6, .const 0, .eq, .and,
              .iff 0 0 [.localGet 8, .const 1, .and, .iff 0 0 [] dec2, .localGet 7, .ret] []] ++ bitRest)] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hFin1Ok, hBitBodyOk,
          Bind.bind, Except.bind, pure, Except.pure]
        simp only [fp, ResidentNatArithmetic.powFunction,
          core.naturalHighFound, core.naturalLowFound]; rfl
      rw [hPEq]
      apply instructions_append_ok hP1Ok
      simp only [FirTalos.instructions, FirTalos.instruction, hPartBodyOk,
        Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨dec1, dec2, bitRest, hPIns⟩ := hPowIns
    obtain ⟨hPP, hPL, hPR, hPB⟩ := function_decomp_of_same hPowSame hPowAdapted hPIns
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at hPowNotImp hPowAt
    rw [hPB]
    let eP := powFn.toLocals (([Wasm.Value.i32 1, .i32 5]).take powFn.numParams).reverse
    have hPPL : eP.params.length = 2 := by
      simp [eP, Wasm.Function.toLocals, Wasm.Function.numParams, hPP, ResidentNatArithmetic.powFunction]
    have hPLL : eP.locals.length = 8 := by
      simp [eP, Wasm.Function.toLocals, hPL, ResidentNatArithmetic.powFunction]
    have hPG0 : eP.get 0 = some (.i32 5) := by
      simp [eP, Wasm.Function.toLocals, Wasm.Function.numParams, hPP, ResidentNatArithmetic.powFunction]
    have hPG1 : eP.get 1 = some (.i32 1) := by
      simp [eP, Wasm.Function.toLocals, Wasm.Function.numParams, hPP, ResidentNatArithmetic.powFunction]
    have hRep2 : NaturalRep t (Word32.encodeImmediate 2 (by decide)) 2 := .immediate (by decide) rfl
    have hRep0' : NaturalRep t (Word32.encodeImmediate 0 (by decide)) 0 := .immediate (by decide) rfl
    have hAt0 : (naturalLimbs 0)[0]? = some 0 := by rw [NaturalRep.immediate_naturalLimbs (by decide)]; rfl
    have hWpP : Wasm.wp m
        ([.localGet 0, .call core.validateNaturalIdx,
          .localGet 1, .call core.validateNaturalIdx,
          .localGet 1, .call core.naturalCountIdx, .localSet 2,
          .const 3, .localSet 7, .localGet 0, .localSet 8,
          .localGet 8, .call incIdx,
          .localGet 2, .localGet 2, .add, .localSet 3,
          .localGet 1, .localGet 2, .const 1, .sub, .call core.naturalHighIdx,
          .const 0, .eq,
          .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
          .const 0, .localSet 4,
          .loop 0 0 [.localGet 4, .localGet 3, .eq,
            .iff 0 0 ([.localGet 8, .const 1, .and, .iff 0 0 [] dec1, .localGet 7, .ret]) [],
            .localGet 4, .const 1, .and,
            .iff 0 0 [.localGet 1, .localGet 4, .const 1, .shrU, .call core.naturalHighIdx, .localSet 6]
              [.localGet 1, .localGet 4, .const 1, .shrU, .call core.naturalLowIdx, .localSet 6],
            .const 0, .localSet 5,
            .loop 0 0 ([.localGet 4, .const 1, .add, .localGet 3, .eq,
              .localGet 6, .const 0, .eq, .and,
              .iff 0 0 ([.localGet 8, .const 1, .and, .iff 0 0 [] dec2, .localGet 7, .ret]) []] ++ bitRest)]] ++
          FirTalos.functionTerminal sm powActual)
        (FirTalos.Correctness.FunctionBodyPost powFn [.i32 1, .i32 5]
          (fun final values => final = store ∧ values = [.i32 3]))
        store { eP with values := [] } env := by
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ eP with values := [] } : Wasm.Locals).get 0 = some (.i32 5) from hPG0]
      apply Wasm.wp_call_tw (by simpa [Word32.encodeImmediate] using core.validateNatural hMem hRep2 (tail := []))
      intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
      simp only [Wasm.wp_localGet_cons,
        show ({ eP with values := [] } : Wasm.Locals).get 1 = some (.i32 1) from hPG1]
      apply Wasm.wp_call_tw (by simpa [Word32.encodeImmediate] using core.validateNatural hMem hRep0' (tail := []))
      intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
      simp only [Wasm.wp_localGet_cons,
        show ({ eP with values := [] } : Wasm.Locals).get 1 = some (.i32 1) from hPG1]
      apply Wasm.wp_call_tw (by simpa [Word32.encodeImmediate] using core.naturalCount hMem hRep0' (tail := []))
      intro f3 vs3 ⟨hf3, hvs3⟩; rw [hf3, hvs3, NaturalRep.immediate_naturalLimbs (by decide), List.length_singleton]
      change Wasm.wp m (.localSet 2 :: _) _ store { eP with values := [.i32 1] } env
      obtain ⟨p2, hSP2⟩ := FirTalos.Correctness.locals_set?_exists (locals := { eP with values := [.i32 1] }) (value := .i32 1) (index := 2) (by dsimp only; omega)
      have hLP2 := FirTalos.Correctness.locals_lengths_of_set? hSP2; dsimp only at hLP2
      have hUP2 := FirTalos.Correctness.localUpdate_of_set? hSP2
      obtain ⟨p7, hSP7⟩ := FirTalos.Correctness.locals_set?_exists (locals := { p2 with values := [.i32 3] }) (value := .i32 3) (index := 7) (by dsimp only; omega)
      have hLP7 := FirTalos.Correctness.locals_lengths_of_set? hSP7; dsimp only at hLP7
      have hUP7 := FirTalos.Correctness.localUpdate_of_set? hSP7
      obtain ⟨p8, hSP8⟩ := FirTalos.Correctness.locals_set?_exists (locals := { p7 with values := [.i32 5] }) (value := .i32 5) (index := 8) (by dsimp only; omega)
      have hLP8 := FirTalos.Correctness.locals_lengths_of_set? hSP8; dsimp only at hLP8
      have hUP8 := FirTalos.Correctness.localUpdate_of_set? hSP8
      simp only [Wasm.wp_localSet_cons, hSP2, Wasm.wp_const_cons, hSP7, Wasm.wp_localGet_cons,
        show ({ p7 with values := [] } : Wasm.Locals).get 0 = some (.i32 5) from by
          rw [locals_get_with_values, hUP7.2 (by decide : 0 ≠ 7), locals_get_with_values,
            hUP2.2 (by decide : 0 ≠ 2), locals_get_with_values]; exact hPG0,
        hSP8, show ({ p8 with values := [] } : Wasm.Locals).get 8 = some (.i32 5) from hUP8.1]
      apply Wasm.wp_call_tw hInc5
      intro f4 vs4 ⟨hf4, hvs4⟩; rw [hf4, hvs4]
      have h8_2 : p8.get 2 = some (.i32 1) := by
        rw [hUP8.2 (by decide : 2 ≠ 8), locals_get_with_values, hUP7.2 (by decide : 2 ≠ 7), locals_get_with_values]; exact hUP2.1
      have h8_1 : p8.get 1 = some (.i32 1) := by
        rw [hUP8.2 (by decide : 1 ≠ 8), locals_get_with_values, hUP7.2 (by decide : 1 ≠ 7), locals_get_with_values,
          hUP2.2 (by decide : 1 ≠ 2), locals_get_with_values]; exact hPG1
      simp only [Wasm.wp_localGet_cons, show ({ p8 with values := [] } : Wasm.Locals).get 2 = some (.i32 1) from h8_2,
        show ({ p8 with values := [.i32 1] } : Wasm.Locals).get 2 = some (.i32 1) from h8_2,
        Wasm.wp_add_cons, show (1 : UInt32) + 1 = 2 from rfl]
      obtain ⟨p3, hSP3⟩ := FirTalos.Correctness.locals_set?_exists (locals := { p8 with values := [.i32 2] }) (value := .i32 2) (index := 3) (by dsimp only; omega)
      have hLP3 := FirTalos.Correctness.locals_lengths_of_set? hSP3; dsimp only at hLP3
      have hUP3 := FirTalos.Correctness.localUpdate_of_set? hSP3
      simp only [Wasm.wp_localSet_cons, hSP3, Wasm.wp_localGet_cons,
        show ({ p3 with values := [] } : Wasm.Locals).get 1 = some (.i32 1) from by
          rw [locals_get_with_values, hUP3.2 (by decide : 1 ≠ 3), locals_get_with_values]; exact h8_1,
        show ({ p3 with values := [.i32 1] } : Wasm.Locals).get 2 = some (.i32 1) from by
          rw [locals_get_with_values, hUP3.2 (by decide : 2 ≠ 3), locals_get_with_values]; exact h8_2,
        Wasm.wp_const_cons, Wasm.wp_sub_cons, show (1 : UInt32) - 1 = 0 from rfl]
      apply Wasm.wp_call_tw (by simpa [Word32.encodeImmediate] using core.naturalLimb (part := .high) hMem hRep0' hAt0 (tail := []))
      intro f5 vs5 ⟨hf5, hvs5⟩; rw [hf5, hvs5]
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, show ({ p3 with values := [] } : Wasm.Locals).get 3 = some (.i32 2) from hUP3.1,
        Wasm.wp_const_cons, Wasm.wp_sub_cons, show (2 : UInt32) - 1 = 1 from rfl]
      obtain ⟨p3b, hSP3b⟩ := FirTalos.Correctness.locals_set?_exists (locals := { p3 with values := [.i32 1] }) (value := .i32 1) (index := 3) (by dsimp only; omega)
      have hLP3b := FirTalos.Correctness.locals_lengths_of_set? hSP3b; dsimp only at hLP3b
      have hUP3b := FirTalos.Correctness.localUpdate_of_set? hSP3b
      obtain ⟨p4, hSP4⟩ := FirTalos.Correctness.locals_set?_exists (locals := { p3b with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
      have hLP4 := FirTalos.Correctness.locals_lengths_of_set? hSP4; dsimp only at hLP4
      have hUP4 := FirTalos.Correctness.localUpdate_of_set? hSP4
      simp only [Wasm.wp_localSet_cons, hSP3b, Wasm.wp_nil, hSP4]
      apply FirTalos.MarkerLoop.wp_loop_round
      have h4_3 : p4.get 3 = some (.i32 1) := by rw [hUP4.2 (by decide : 3 ≠ 4), locals_get_with_values]; exact hUP3b.1
      have h4_1 : p4.get 1 = some (.i32 1) := by
        rw [hUP4.2 (by decide : 1 ≠ 4), locals_get_with_values, hUP3b.2 (by decide : 1 ≠ 3),
          locals_get_with_values, hUP3.2 (by decide : 1 ≠ 3), locals_get_with_values]; exact h8_1
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        show ({ p4 with values := [] } : Wasm.Locals).get 4 = some (.i32 0) from hUP4.1,
        show ({ p4 with values := [.i32 0] } : Wasm.Locals).get 3 = some (.i32 1) from h4_3,
        Wasm.wp_eq_cons, ite_eq_right (by decide : ¬(0 : UInt32) = 1)]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_nil, Wasm.wp_localGet_cons, show ({ p4 with values := [] } : Wasm.Locals).get 4 = some (.i32 0) from hUP4.1,
        Wasm.wp_const_cons, Wasm.wp_and_cons, show (1 : UInt32) &&& 0 = 0 from rfl]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, show ({ p4 with values := [] } : Wasm.Locals).get 1 = some (.i32 1) from h4_1,
        show ({ p4 with values := [.i32 1] } : Wasm.Locals).get 4 = some (.i32 0) from hUP4.1,
        Wasm.wp_const_cons, Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl, show (0 : UInt32) >>> 1 = 0 from rfl]
      apply Wasm.wp_call_tw (by simpa [Word32.encodeImmediate] using core.naturalLimb (part := .low) hMem hRep0' hAt0 (tail := []))
      intro f6 vs6 ⟨hf6, hvs6⟩; rw [hf6, hvs6]
      obtain ⟨p6, hSP6⟩ := FirTalos.Correctness.locals_set?_exists (locals := { p4 with values := [.i32 0] }) (value := .i32 0) (index := 6) (by dsimp only; omega)
      have hLP6 := FirTalos.Correctness.locals_lengths_of_set? hSP6; dsimp only at hLP6
      have hUP6 := FirTalos.Correctness.localUpdate_of_set? hSP6
      obtain ⟨p5, hSP5⟩ := FirTalos.Correctness.locals_set?_exists (locals := { p6 with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
      have hLP5 := FirTalos.Correctness.locals_lengths_of_set? hSP5; dsimp only at hLP5
      have hUP5 := FirTalos.Correctness.localUpdate_of_set? hSP5
      simp only [Wasm.wp_localSet_cons, hSP6, Wasm.wp_nil, hSP5]
      apply FirTalos.MarkerLoop.wp_loop_round
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        show ({ p5 with values := [] } : Wasm.Locals).get 4 = some (.i32 0) from by
          rw [locals_get_with_values, hUP5.2 (by decide : 4 ≠ 5), locals_get_with_values,
            hUP6.2 (by decide : 4 ≠ 6), locals_get_with_values]; exact hUP4.1,
        Wasm.wp_const_cons, Wasm.wp_add_cons, show (1 : UInt32) + 0 = 1 from rfl,
        show ({ p5 with values := [.i32 1] } : Wasm.Locals).get 3 = some (.i32 1) from by
          rw [locals_get_with_values, hUP5.2 (by decide : 3 ≠ 5), locals_get_with_values,
            hUP6.2 (by decide : 3 ≠ 6), locals_get_with_values]; exact h4_3,
        Wasm.wp_eq_cons, ↓reduceIte,
        show ({ p5 with values := [.i32 1] } : Wasm.Locals).get 6 = some (.i32 0) from by
          rw [locals_get_with_values, hUP5.2 (by decide : 6 ≠ 5), locals_get_with_values]; exact hUP6.1,
        Wasm.wp_and_cons, show (1 : UInt32) &&& 1 = 1 from rfl]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons,
        show ({ p5 with values := [] } : Wasm.Locals).get 8 = some (.i32 5) from by
          rw [locals_get_with_values, hUP5.2 (by decide : 8 ≠ 5), locals_get_with_values,
            hUP6.2 (by decide : 8 ≠ 6), locals_get_with_values, hUP4.2 (by decide : 8 ≠ 4),
            locals_get_with_values, hUP3b.2 (by decide : 8 ≠ 3), locals_get_with_values,
            hUP3.2 (by decide : 8 ≠ 3), locals_get_with_values]; exact hUP8.1,
        Wasm.wp_const_cons, Wasm.wp_and_cons, show (1 : UInt32) &&& 5 = 1 from rfl]
      apply Wasm.wp_iff_cons rfl
      simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_nil, Wasm.wp_localGet_cons,
        show ({ p5 with values := [] } : Wasm.Locals).get 7 = some (.i32 3) from by
          rw [locals_get_with_values, hUP5.2 (by decide : 7 ≠ 5), locals_get_with_values,
            hUP6.2 (by decide : 7 ≠ 6), locals_get_with_values, hUP4.2 (by decide : 7 ≠ 4),
            locals_get_with_values, hUP3b.2 (by decide : 7 ≠ 3), locals_get_with_values,
            hUP3.2 (by decide : 7 ≠ 3), locals_get_with_values, hUP8.2 (by decide : 7 ≠ 8),
            locals_get_with_values]; exact hUP7.1,
        Wasm.wp_ret_cons]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hPP, hPR,
        ResidentNatArithmetic.powFunction]
    simpa [eP, Wasm.Function.toLocals] using hWpP
  -- 3. `mulFunction(w0, 3) = w0` (immediate mul fast path)
  have hMulX1 : Wasm.TerminatesWith env m mulIdx store [.i32 3, .i32 (UInt32.ofNat w0.value)]
      (fun final values => final = store ∧ values = [.i32 (UInt32.ofNat w0.value)]) := by
    let fm := ResidentNatArithmetic.mulFunction
    have hMulDecomp : ∃ sFb,
        fm.body = ResidentBigNumeric.withImmediateNaturalPair fm.params[0]!.1 fm.params[1]!.1
          ([.localGet ⟨`left⟩, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64,
            .localGet ⟨`right⟩, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64,
            .i64Mul, .localSet ⟨`raw64⟩,
            .localGet ⟨`raw64⟩, .i32WrapI64 .uint32, .localSet ⟨`lowValue⟩,
            .localGet ⟨`raw64⟩, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32, .localSet ⟨`highValue⟩,
            .localGet ⟨`lowValue⟩, .localGet ⟨`highValue⟩, .call (.declaration ResidentNumeric.makeNaturalName),
            .localSet ⟨`raw⟩, .i32Const .uint32 0, .i32Load .uint32 0, .localSet ⟨`savedScratch⟩,
            .i32Const .uint32 0, .localGet ⟨`raw⟩, .i32Store .uint32 0,
            .i32Const .uint32 0, .i32Load .tobject 0, .localSet ⟨`objectResult⟩,
            .i32Const .uint32 0, .localGet ⟨`savedScratch⟩, .i32Store .uint32 0,
            .localGet ⟨`objectResult⟩, .ret]) sFb := ⟨_, rfl⟩
    obtain ⟨sFb, hMShape⟩ := hMulDecomp
    obtain ⟨tFb, hTFb⟩ := withImmediateNaturalPair_fallback_ok hMulSame hMulAdapted hMShape
    have hArmOk : FirTalos.instructions sm fm [none]
        ([.localGet ⟨`left⟩, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64,
          .localGet ⟨`right⟩, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64,
          .i64Mul, .localSet ⟨`raw64⟩,
          .localGet ⟨`raw64⟩, .i32WrapI64 .uint32, .localSet ⟨`lowValue⟩,
          .localGet ⟨`raw64⟩, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32, .localSet ⟨`highValue⟩] ++
         [.localGet ⟨`lowValue⟩, .localGet ⟨`highValue⟩, .call (.declaration ResidentNumeric.makeNaturalName),
          .localSet ⟨`raw⟩, .i32Const .uint32 0, .i32Load .uint32 0, .localSet ⟨`savedScratch⟩,
          .i32Const .uint32 0, .localGet ⟨`raw⟩, .i32Store .uint32 0,
          .i32Const .uint32 0, .i32Load .tobject 0, .localSet ⟨`objectResult⟩,
          .i32Const .uint32 0, .localGet ⟨`savedScratch⟩, .i32Store .uint32 0,
          .localGet ⟨`objectResult⟩, .ret]) =
        .ok ([.localGet 0, .const 1, .shrU, .extendUI32,
          .localGet 1, .const 1, .shrU, .extendUI32,
          .mulI64, .localSet 20,
          .localGet 20, .wrapI64, .localSet 12,
          .localGet 20, .constI64 32, .shrUI64, .wrapI64, .localSet 13,
          .localGet 12, .localGet 13, .call core.makeNaturalIdx] ++
          ResidentNat.retypeRawObjectResultProgram 19 21 22) := by
      have hA1 : FirTalos.instructions sm fm [none]
          [.localGet ⟨`left⟩, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64,
           .localGet ⟨`right⟩, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64,
           .i64Mul, .localSet ⟨`raw64⟩,
           .localGet ⟨`raw64⟩, .i32WrapI64 .uint32, .localSet ⟨`lowValue⟩,
           .localGet ⟨`raw64⟩, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32, .localSet ⟨`highValue⟩] =
          .ok [.localGet 0, .const 1, .shrU, .extendUI32,
            .localGet 1, .const 1, .shrU, .extendUI32,
            .mulI64, .localSet 20,
            .localGet 20, .wrapI64, .localSet 12,
            .localGet 20, .constI64 32, .shrUI64, .wrapI64, .localSet 13] := by
        simp only [fm, ResidentNatArithmetic.mulFunction, FirTalos.instructions, FirTalos.instruction,
          Bind.bind, Except.bind, pure, Except.pure]; rfl
      have hA2 : FirTalos.instructions sm fm [none]
          [.localGet ⟨`lowValue⟩, .localGet ⟨`highValue⟩, .call (.declaration ResidentNumeric.makeNaturalName),
           .localSet ⟨`raw⟩, .i32Const .uint32 0, .i32Load .uint32 0, .localSet ⟨`savedScratch⟩,
           .i32Const .uint32 0, .localGet ⟨`raw⟩, .i32Store .uint32 0,
           .i32Const .uint32 0, .i32Load .tobject 0, .localSet ⟨`objectResult⟩,
           .i32Const .uint32 0, .localGet ⟨`savedScratch⟩, .i32Store .uint32 0,
           .localGet ⟨`objectResult⟩, .ret] =
          .ok ([.localGet 12, .localGet 13, .call core.makeNaturalIdx] ++
            ResidentNat.retypeRawObjectResultProgram 19 21 22) := by
        simp only [fm, ResidentNatArithmetic.mulFunction, ResidentNat.retypeRawObjectResultProgram,
          FirTalos.instructions, FirTalos.instruction,
          core.makeNaturalFound, Bind.bind, Except.bind, pure, Except.pure]; rfl
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using instructions_append_ok hA1 hA2
    have hMIns : FirTalos.instructions sm fm [] fm.body =
        .ok (ResidentPrimitives.immediateNaturalPairDispatch 0 1
          ([.localGet 0, .const 1, .shrU, .extendUI32,
            .localGet 1, .const 1, .shrU, .extendUI32,
            .mulI64, .localSet 20,
            .localGet 20, .wrapI64, .localSet 12,
            .localGet 20, .constI64 32, .shrUI64, .wrapI64, .localSet 13,
            .localGet 12, .localGet 13, .call core.makeNaturalIdx] ++
            ResidentNat.retypeRawObjectResultProgram 19 21 22) tFb) := by
      rw [hMShape]
      exact ResidentPrimitives.instructions_withImmediateNaturalPair (leftIndex := 0) (rightIndex := 1)
        (by decide) (by decide) (by simpa only [List.cons_append, List.nil_append] using hArmOk) hTFb
    obtain ⟨hMP, hML, hMR, hMB⟩ := function_decomp_of_same hMulSame hMulAdapted hMIns
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at hMulNotImp hMulAt
    rw [hMB]
    let eM := mulFn.toLocals (([Wasm.Value.i32 3, .i32 (UInt32.ofNat w0.value)]).take mulFn.numParams).reverse
    have hMPL : eM.params.length = 2 := by
      simp [eM, Wasm.Function.toLocals, Wasm.Function.numParams, hMP, ResidentNatArithmetic.mulFunction]
    have hMLL : eM.locals.length = 21 := by
      simp [eM, Wasm.Function.toLocals, hML, ResidentNatArithmetic.mulFunction]
    have hMG0 : eM.get 0 = some (.i32 (UInt32.ofNat w0.value)) := by
      simp [eM, Wasm.Function.toLocals, Wasm.Function.numParams, hMP, ResidentNatArithmetic.mulFunction]
    have hMG1 : eM.get 1 = some (.i32 3) := by
      simp [eM, Wasm.Function.toLocals, Wasm.Function.numParams, hMP, ResidentNatArithmetic.mulFunction]
    have hPairM := immediateNaturalPairRel_of_fits hx (by decide : 1 ≤ maxImmediatePayload) hw0
      (show Word32.encodeImmediate 1 (by decide) = Word32.encodeImmediate 1 (by decide) from rfl)
    have hShr0 : UInt32.ofNat w0.value >>> 1 = UInt32.ofNat x := by rw [hw0]; exact NaturalRep.immediate_shr1 hx
    have hXToNat32 : (UInt32.ofNat x).toNat = x :=
      UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hx; simp [UInt32.size]; omega)
    have hLoX : UInt32.ofNat ((UInt64.ofNat x).toNat % 2 ^ 32) = UInt32.ofNat x := by
      have hL32 : x < 2 ^ 32 := by unfold maxImmediatePayload at hx; omega
      have hL64 : x < UInt64.size := by unfold maxImmediatePayload at hx; simp [UInt64.size]; omega
      rw [UInt64.toNat_ofNat_of_lt' hL64, Nat.mod_eq_of_lt hL32]
    have hHiX : UInt32.ofNat ((UInt64.ofNat x >>> (32 : UInt64)).toNat % 2 ^ 32) = 0 := by
      have hL32 : x < 2 ^ 32 := by unfold maxImmediatePayload at hx; omega
      have hL64 : x < UInt64.size := by unfold maxImmediatePayload at hx; simp [UInt64.size]; omega
      rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hL64,
        show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hL32]; rfl
    have hWpM : Wasm.wp m
        (ResidentPrimitives.immediateNaturalPairDispatch 0 1
          ([.localGet 0, .const 1, .shrU, .extendUI32,
            .localGet 1, .const 1, .shrU, .extendUI32,
            .mulI64, .localSet 20,
            .localGet 20, .wrapI64, .localSet 12,
            .localGet 20, .constI64 32, .shrUI64, .wrapI64, .localSet 13,
            .localGet 12, .localGet 13, .call core.makeNaturalIdx] ++
            ResidentNat.retypeRawObjectResultProgram 19 21 22) tFb ++
          FirTalos.functionTerminal sm mulActual)
        (FirTalos.Correctness.FunctionBodyPost mulFn
          [.i32 3, .i32 (UInt32.ofNat w0.value)]
          (fun final values => final = store ∧ values = [.i32 (UInt32.ofNat w0.value)]))
        store { eM with values := [] } env := by
      apply ResidentPrimitives.wp_immediateNaturalPairDispatch hPairM hMG0
        (by simpa [Word32.encodeImmediate] using hMG1)
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ eM with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w0.value)) from hMG0,
        Wasm.wp_const_cons, Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl, hShr0,
        Wasm.wp_extendUI32_cons, hXToNat32,
        show ({ eM with values := [.i64 (UInt64.ofNat x)] } : Wasm.Locals).get 1 = some (.i32 3) from hMG1,
        show (3 : UInt32) >>> 1 = 1 from rfl, show (1 : UInt32).toNat = 1 from rfl,
        Wasm.wp_mulI64_cons, show UInt64.ofNat 1 = 1 from rfl, UInt64.mul_one]
      obtain ⟨m20, hSM20⟩ := FirTalos.Correctness.locals_set?_exists (locals := { eM with values := [.i64 (UInt64.ofNat x)] }) (value := .i64 (UInt64.ofNat x)) (index := 20) (by dsimp only; omega)
      have hLM20 := FirTalos.Correctness.locals_lengths_of_set? hSM20; dsimp only at hLM20
      have hUM20 := FirTalos.Correctness.localUpdate_of_set? hSM20
      obtain ⟨m12, hSM12⟩ := FirTalos.Correctness.locals_set?_exists (locals := { m20 with values := [.i32 (UInt32.ofNat x)] }) (value := .i32 (UInt32.ofNat x)) (index := 12) (by dsimp only; omega)
      have hLM12 := FirTalos.Correctness.locals_lengths_of_set? hSM12; dsimp only at hLM12
      have hUM12 := FirTalos.Correctness.localUpdate_of_set? hSM12
      obtain ⟨m13, hSM13⟩ := FirTalos.Correctness.locals_set?_exists (locals := { m12 with values := [.i32 0] }) (value := .i32 0) (index := 13) (by dsimp only; omega)
      have hLM13 := FirTalos.Correctness.locals_lengths_of_set? hSM13; dsimp only at hLM13
      have hUM13 := FirTalos.Correctness.localUpdate_of_set? hSM13
      simp only [Wasm.wp_localSet_cons, hSM20, Wasm.wp_localGet_cons,
        show ({ m20 with values := [] } : Wasm.Locals).get 20 = some (.i64 (UInt64.ofNat x)) from hUM20.1,
        Wasm.wp_wrapI64_cons, hLoX, hSM12,
        show ({ m12 with values := [] } : Wasm.Locals).get 20 = some (.i64 (UInt64.ofNat x)) from by
          rw [locals_get_with_values, hUM12.2 (by decide : 20 ≠ 12), locals_get_with_values]; exact hUM20.1,
        Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 from rfl, hHiX, hSM13,
        show ({ m13 with values := [] } : Wasm.Locals).get 12 = some (.i32 (UInt32.ofNat x)) from by
          rw [locals_get_with_values, hUM13.2 (by decide : 12 ≠ 13), locals_get_with_values]; exact hUM12.1,
        show ({ m13 with values := [.i32 (UInt32.ofNat x)] } : Wasm.Locals).get 13 = some (.i32 0) from hUM13.1]
      apply Wasm.wp_call_tw (core.makeNatural_immediate hx (tail := []))
      intro fM vsM ⟨hfM, hvsM⟩; rw [hfM, hvsM, ← hw0]
      obtain ⟨m19, hSM19⟩ := FirTalos.Correctness.locals_set?_exists (locals := { m13 with values := [.i32 (UInt32.ofNat w0.value)] }) (value := .i32 (UInt32.ofNat w0.value)) (index := 19) (by dsimp only; omega)
      have hLM19 := FirTalos.Correctness.locals_lengths_of_set? hSM19; dsimp only at hLM19
      obtain ⟨m21, hSM21⟩ := FirTalos.Correctness.locals_set?_exists (locals := { m19 with values := [.i32 (store.mem.read32 0)] }) (value := .i32 (store.mem.read32 0)) (index := 21) (by dsimp only; omega)
      have hLM21 := FirTalos.Correctness.locals_lengths_of_set? hSM21; dsimp only at hLM21
      obtain ⟨m22, hSM22⟩ := FirTalos.Correctness.locals_set?_exists (locals := { m21 with values := [.i32 (UInt32.ofNat w0.value)] }) (value := .i32 (UInt32.ofNat w0.value)) (index := 22) (by dsimp only; omega)
      apply ResidentNat.wp_retypeRawObjectResultProgram hPagesPos (by decide) (by decide) hSM19 hSM21 hSM22
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hMP, hMR,
        ResidentNatArithmetic.mulFunction]
    simpa [eM, Wasm.Function.toLocals] using hWpM
  -- 4. Compose inside `shiftLeftFunction`!
  by_cases hx0 : x = 0
  · subst hx0
    exact terminatesWith_shiftLeft_zeroLeft core hSlSame hSlAdapted hSlNotImp hSlAt
      hMem hw0 (.immediate (by decide) hw1)
  have hW0Ne1 : UInt32.ofNat w0.value ≠ 1 := by
    intro hEq
    have hNat : (UInt32.ofNat w0.value).toNat = 1 := congrArg UInt32.toNat hEq
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hLt : w0.value < UInt32.size := by
      rw [hw0, Word32.encodeImmediate]; simp [UInt32.size]; omega
    rw [UInt32.toNat_ofNat_of_lt' hLt, hw0, Word32.encodeImmediate] at hNat
    dsimp only at hNat; omega
  have hSlIns : ∃ decTail,
      FirTalos.instructions sm ResidentNatArithmetic.shiftLeftFunction []
        ResidentNatArithmetic.shiftLeftFunction.body =
      .ok [.localGet 0, .call core.validateNaturalIdx,
        .localGet 1, .call core.validateNaturalIdx,
        .localGet 0, .const 1, .eq,
        .iff 0 0 [.const 1, .ret]
          [.const 5, .localGet 1, .call powIdx, .localSet 2,
           .localGet 0, .localGet 2, .call mulIdx, .localSet 3,
           .localGet 2, .const 1, .and, .iff 0 0 [] decTail,
           .localGet 3, .ret]] := by
    have hAd := hSlAdapted
    unfold FirTalos.function at hAd
    obtain ⟨progS, hProgS, _⟩ := except_bind_ok hAd
    rw [hSlSame.body, (instruction_eq_of_same (sm := sm) hSlSame).2 [] ResidentNatArithmetic.shiftLeftFunction.body] at hProgS
    let fs := ResidentNatArithmetic.shiftLeftFunction
    have hSDecomp : ∃ sDec,
        fs.body = [.localGet ⟨`left⟩,
          .call (.declaration ResidentBigNumeric.validateNaturalName),
          .localGet ⟨`right⟩,
          .call (.declaration ResidentBigNumeric.validateNaturalName),
          .localGet ⟨`left⟩, .i32Const .tobject 1, .i32Eq,
          .ifElse [.i32Const .tobject 1, .ret]
            [.i32Const .tobject 5, .localGet ⟨`right⟩,
              .call (.declaration (ResidentNatArithmetic.externalName `Nat.pow)), .localSet ⟨`factor⟩,
              .localGet ⟨`left⟩, .localGet ⟨`factor⟩,
              .call (.declaration (ResidentNatArithmetic.externalName `Nat.mul)), .localSet ⟨`resultValue⟩,
              .localGet ⟨`factor⟩, .i32Const .uint32 1, .i32And, .ifElse [] sDec,
              .localGet ⟨`resultValue⟩, .ret]] := ⟨_, rfl⟩
    obtain ⟨sDec, hSEq⟩ := hSDecomp
    rw [hSEq] at hProgS
    obtain ⟨_, hD7⟩ := instructions_drop_ok 7 hProgS
    dsimp only [List.drop] at hD7
    unfold FirTalos.instructions at hD7
    obtain ⟨_, hIfOuter, _⟩ := except_bind_ok hD7
    unfold FirTalos.instruction at hIfOuter
    obtain ⟨_, _, hElseOuter⟩ := except_bind_ok hIfOuter
    obtain ⟨_, hElseBodyOk, _⟩ := except_bind_ok hElseOuter
    obtain ⟨_, hD11⟩ := instructions_drop_ok 11 hElseBodyOk
    dsimp only [List.drop] at hD11
    unfold FirTalos.instructions at hD11
    obtain ⟨_, hIfD, _⟩ := except_bind_ok hD11
    unfold FirTalos.instruction at hIfD
    obtain ⟨_, _, hDecB⟩ := except_bind_ok hIfD
    obtain ⟨decTail, hDecTail, _⟩ := except_bind_ok hDecB
    refine ⟨decTail, ?_⟩
    rw [hSEq]
    simp only [FirTalos.instructions, FirTalos.instruction, hDecTail, Bind.bind, Except.bind, pure, Except.pure]
    simp only [ResidentNatArithmetic.shiftLeftFunction, core.validateNaturalFound, hPowFound, hMulFound]; rfl
  obtain ⟨decTail, hSIns⟩ := hSlIns
  obtain ⟨hSP, hSL, hSR, hSB⟩ := function_decomp_of_same hSlSame hSlAdapted hSIns
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hSlNotImp hSlAt
  rw [hSB]
  let arguments := [.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w0.value)] ++ tail
  let eS := slFn.toLocals (arguments.take slFn.numParams).reverse
  have hSPL : eS.params.length = 2 := by
    simp [eS, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hSP, ResidentNatArithmetic.shiftLeftFunction]
  have hSLL : eS.locals.length = 2 := by
    simp [eS, Wasm.Function.toLocals, hSL, ResidentNatArithmetic.shiftLeftFunction]
  have hSG0 : eS.get 0 = some (.i32 (UInt32.ofNat w0.value)) := by
    simp [eS, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hSP, ResidentNatArithmetic.shiftLeftFunction]
  have hSG1 : eS.get 1 = some (.i32 1) := by
    rw [← hW1Eq]
    simp [eS, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hSP, ResidentNatArithmetic.shiftLeftFunction]
  have hWpS : Wasm.wp m
      ([.localGet 0, .call core.validateNaturalIdx,
        .localGet 1, .call core.validateNaturalIdx,
        .localGet 0, .const 1, .eq,
        .iff 0 0 [.const 1, .ret]
          [.const 5, .localGet 1, .call powIdx, .localSet 2,
           .localGet 0, .localGet 2, .call mulIdx, .localSet 3,
           .localGet 2, .const 1, .and, .iff 0 0 [] decTail,
           .localGet 3, .ret]] ++ FirTalos.functionTerminal sm slActual)
      (FirTalos.Correctness.FunctionBodyPost slFn arguments
        (fun final values => final = store ∧
          values = .i32 (UInt32.ofNat (Word32.encodeImmediate (x <<< 0) (by simpa using hx)).value) :: tail))
      store { eS with values := [] } env := by
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show ({ eS with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w0.value)) from hSG0]
    apply Wasm.wp_call_tw (core.validateNatural hMem (.immediate hx hw0) (tail := []))
    intro fV0 vsV0 ⟨hfV0, hvsV0⟩; rw [hfV0, hvsV0]
    simp only [Wasm.wp_localGet_cons,
      show ({ eS with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat w1.value)) from by
        rw [hW1Eq]; exact hSG1]
    apply Wasm.wp_call_tw (core.validateNatural hMem (.immediate (by decide) hw1) (tail := []))
    intro fV1 vsV1 ⟨hfV1, hvsV1⟩; rw [hfV1, hvsV1]
    simp only [Wasm.wp_localGet_cons,
      show ({ eS with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w0.value)) from hSG0,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hW0Ne1]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_right (by decide : ¬(0 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
      show ({ eS with values := [.i32 5] } : Wasm.Locals).get 1 = some (.i32 1) from hSG1]
    apply Wasm.wp_call_tw hPow51
    intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
    obtain ⟨s2, hSS2⟩ := FirTalos.Correctness.locals_set?_exists (locals := { eS with values := [.i32 3] }) (value := .i32 3) (index := 2) (by dsimp only; omega)
    have hLS2 := FirTalos.Correctness.locals_lengths_of_set? hSS2; dsimp only at hLS2
    have hUS2 := FirTalos.Correctness.localUpdate_of_set? hSS2
    simp only [Wasm.wp_localSet_cons, hSS2, Wasm.wp_localGet_cons,
      show ({ s2 with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w0.value)) from by
        rw [locals_get_with_values, hUS2.2 (by decide : 0 ≠ 2), locals_get_with_values]; exact hSG0,
      show ({ s2 with values := [.i32 (UInt32.ofNat w0.value)] } : Wasm.Locals).get 2 = some (.i32 3) from hUS2.1]
    apply Wasm.wp_call_tw hMulX1
    intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
    obtain ⟨s3, hSS3⟩ := FirTalos.Correctness.locals_set?_exists (locals := { s2 with values := [.i32 (UInt32.ofNat w0.value)] }) (value := .i32 (UInt32.ofNat w0.value)) (index := 3) (by dsimp only; omega)
    have hLS3 := FirTalos.Correctness.locals_lengths_of_set? hSS3; dsimp only at hLS3
    have hUS3 := FirTalos.Correctness.localUpdate_of_set? hSS3
    simp only [Wasm.wp_localSet_cons, hSS3, Wasm.wp_localGet_cons,
      show ({ s3 with values := [] } : Wasm.Locals).get 2 = some (.i32 3) from by
        rw [locals_get_with_values, hUS3.2 (by decide : 2 ≠ 3), locals_get_with_values]; exact hUS2.1,
      Wasm.wp_const_cons, Wasm.wp_and_cons, show (1 : UInt32) &&& 3 = 1 from rfl]
    apply Wasm.wp_iff_cons rfl
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0), List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_nil, Wasm.wp_localGet_cons,
      show ({ s3 with values := [] } : Wasm.Locals).get 3 = some (.i32 (UInt32.ofNat w0.value)) from hUS3.1,
      Wasm.wp_ret_cons]
    have hResW : UInt32.ofNat w0.value = UInt32.ofNat (Word32.encodeImmediate (x <<< 0) (by simpa using hx)).value := by
      simp [hw0, Word32.encodeImmediate]
    rw [hResW]
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams, hSP, hSR,
      ResidentNatArithmetic.shiftLeftFunction]
  simpa [eS, arguments, Wasm.Function.toLocals] using hWpS

end NatShiftExec

end FirTalos.Binary.LinkerNatArith
