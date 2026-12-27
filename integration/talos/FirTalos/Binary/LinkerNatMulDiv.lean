import Batteries.Tactic.OpenPrivate
import Fir.Compiler.Contract
import Fir.Compiler.HeapHeadroom
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.PrimitiveTable
import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentNatArithmetic
import Fir.Wasm.Emit.ResidentNatMod
import Fir.Wasm.Emit.ResidentNatMultiplication
import FirTalos.Binary.ExternalNameArithmetic
import FirTalos.Binary.ExternalOracleBridge
import FirTalos.Binary.HelperStays
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerNatDecision
import FirTalos.Binary.MarkerLoop
import FirTalos.ConcreteResidentBigNumeric
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentNatMul

/-!
# Resident `Nat.mul`, `Nat.div`, `Nat.mod`, and `Nat.pow` binary linker proofs

Closes the final 4 primitives in `Fir.Compiler.Primitives.scalarPrimitives`
(`Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`), implemented by
`Fir.Wasm.Emit.ResidentNatArithmetic` and
`Fir.Wasm.Emit.ResidentNatMultiplication`:

1. **PrimitiveTable / `leafHost` semantics** (`NatMulDivOp`): exact bridge
   between `scalarPrimitives` / `leafTable` / `leafHost` and mathematical
   `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`.
2. **Resident linker installation & helper shipping**: `Free`, `Still`,
   `Settled`, `Has`, `Kept`, exact installation of all 7 helpers
   (`mulFunction`, `mulGenericFunction`, `divFunction`, `divGenericFunction`,
   `modFunction`, `modGenericFunction`, `powFunction`) by
   `.natArithmeticAvailable`, import removal, `.natModAvailable` no-op
   afterward, and survival through all later linker steps and dead-code pruning.
3. **Complete Talos Wasm execution refinement** (`Wasm.TerminatesWith`, `Wasm.wp`,
   and `Linking.Operation` on `Pinned ... HostedStoreRel`):
   - `Nat.mul`: `mulCallSiteRewrite` (fast + cold), `mulFunction` immediate
     (tagged + allocating via `makeNatural`), `smallMulBody` (complete 32-bit
     shift-add loop for all `x, y < 2^32`), and `mulGenericFunction` zero paths.
   - `Nat.mod`: `modCallSiteRewrite` (fast + cold), `modFunction` immediate
     (divisor zero + nonzero), `checkedModFallback` zero-divisor retain path,
     and `modGenericFunction` zero-dividend path.
   - `Nat.div`: `divFunction` zero-divisor (all canonical `x`), zero-dividend
     (all canonical `y`), and complete bit-by-bit long division loop
     (`divPartLoop` + `divLeadingLoop` + `divBitLoop`) for all two-immediate
     pairs `x, y ≤ 2^31 - 1`.
   - `Nat.pow`: `powFunction` zero-exponent (all canonical `x`) and complete
     binary exponentiation loop (`powPartLoop` + `powBitLoop`) for every
     immediate pair with `x ^ y ≤ 2^31 - 1` (plus `0 ^ y` and `1 ^ y`).
4. **Mechanized counterexamples** for wide-operand scratch allocation and
   borrowed-input aliasing (see
   `bugs/FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.md`):
   `Nat.mul (2^32) 2`, `Nat.div (2^31) (2^31)`, `Nat.mod (2^32) (2^31 + 1)`,
   `Nat.pow 2 33`, and `1 * 2^32` / `2^31 % 0` / `(2^32) ^ 1`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.NatMulDiv

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalOracleBridge
open FirTalos.Linking.NatDecision (NatWordRel)

/-! ## 1. `NatMulDivOp` catalog & `PrimitiveTable` / `leafHost` semantics -/

/-- Exact catalog of the final 4 `Nat` arithmetic primitives in `scalarPrimitives`. -/
inductive NatMulDivOp where
  | mul
  | div
  | mod
  | pow
  deriving DecidableEq, Repr

namespace NatMulDivOp

def declName : NatMulDivOp → Name
  | .mul => ``Nat.mul
  | .div => ``Nat.div
  | .mod => ``Nat.mod
  | .pow => ``Nat.pow

def helperName (op : NatMulDivOp) : Name :=
  ResidentNatArithmetic.externalName op.declName

def helperFn : NatMulDivOp → Fir.Wasm.Function
  | .mul => ResidentNatArithmetic.mulFunction
  | .div => ResidentNatArithmetic.divFunction
  | .mod => ResidentNatArithmetic.modFunction
  | .pow => ResidentNatArithmetic.powFunction

def specFn : NatMulDivOp → Nat → Nat → Nat
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod
  | .pow => Nat.pow

theorem helperFn_name (op : NatMulDivOp) : op.helperFn.name = op.helperName := by
  cases op <;> rfl

theorem declName_mem_externalDeclarations (op : NatMulDivOp) :
    op.declName ∈ ResidentNatArithmetic.externalDeclarations := by
  cases op <;> simp [declName, ResidentNatArithmetic.externalDeclarations]

theorem expectedSignature_eq (op : NatMulDivOp) :
    ResidentNatArithmetic.expectedSignature? op.declName =
      some { params := #[.tobject, .tobject], results := #[.tobject] } := by
  cases op <;> simp [declName, ResidentNatArithmetic.expectedSignature?,
    ResidentNatArithmetic.externalDeclarations]

/-- Exact agreement with `Fir.Compiler.Primitives.natTable` / `leafTable`. -/
theorem leafTable_eq (op : NatMulDivOp) :
    leafTable op.declName = some (fn2 op.specFn) := by
  cases op <;> rfl

/-- On any pair of `Nat` contents `(x, y)` whose result `op.specFn x y` fits in
the 31-bit tagged immediate range, `leafTable op.declName` produces a non-allocating
tagged `Content.tagged`. -/
theorem leafTable_immediate (op : NatMulDivOp) (x y : Nat)
    (hx : x ≤ WordSize.bits32.maxTaggedPayload)
    (hy : y ≤ WordSize.bits32.maxTaggedPayload)
    (hSmall : op.specFn x y ≤ WordSize.bits32.maxTaggedPayload) :
    (do (← leafTable op.declName) [.tagged x hx, .tagged y hy]) =
      some (.tagged (op.specFn x y) hSmall) := by
  rw [op.leafTable_eq]
  change some (Leaf.give (op.specFn x y)) = _
  exact congrArg some (dite_eq_left hSmall)

/-- On any pair of `Nat` contents `(x, y)` (immediate or heap) whose result
`op.specFn x y` fits in the tagged immediate range, `fn2 op.specFn` produces
`.tagged (op.specFn x y) hSmall`. -/
theorem fn2_immediate_any (op : NatMulDivOp) (c1 c2 : Content) (x y : Nat)
    (h1 : (∃ h, c1 = .tagged x h) ∨ c1 = .leaf (.natural x))
    (h2 : (∃ h, c2 = .tagged y h) ∨ c2 = .leaf (.natural y))
    (hSmall : op.specFn x y ≤ WordSize.bits32.maxTaggedPayload) :
    fn2 op.specFn [c1, c2] = some (.tagged (op.specFn x y) hSmall) := by
  rcases h1 with ⟨hx, rfl⟩ | rfl <;> rcases h2 with ⟨hy, rfl⟩ | rfl <;>
    exact congrArg some (dite_eq_left hSmall)

/-- On any pair of `Nat` contents `(x, y)` whose result exceeds
`maxTaggedPayload`, `fn2 op.specFn` produces `.leaf (.natural (op.specFn x y))`. -/
theorem fn2_heap_any (op : NatMulDivOp) (c1 c2 : Content) (x y : Nat)
    (h1 : (∃ h, c1 = .tagged x h) ∨ c1 = .leaf (.natural x))
    (h2 : (∃ h, c2 = .tagged y h) ∨ c2 = .leaf (.natural y))
    (hBig : ¬ op.specFn x y ≤ WordSize.bits32.maxTaggedPayload) :
    fn2 op.specFn [c1, c2] = some (.leaf (.natural (op.specFn x y))) := by
  rcases h1 with ⟨hx, rfl⟩ | rfl <;> rcases h2 with ⟨hy, rfl⟩ | rfl <;>
    exact congrArg some (dite_eq_right hBig)

/-- Every `NatMulDivOp` has `reservedBytes = 0` in `Contract`. -/
theorem reservedBytes_eq_zero (op : NatMulDivOp) (args : Array (Spec.ObservableValue .bits32)) :
    reservedBytes op.declName args = 0 := by
  cases op <;> simp [declName, reservedBytes, slotBytes]

end NatMulDivOp

/-! ## 2. Resident linker installation & helper shipping -/

section Shipping

open FirTalos.Linker (Free bind_ok prune_shape place regl)
open private applyStep applySteps from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic

/-- All 7 resident functions implementing `Nat.mul`, `Nat.div`, `Nat.mod`, and `Nat.pow`. -/
def natMulDivHelpers : List Fir.Wasm.Function := [
  ResidentNatArithmetic.mulGenericFunction,
  ResidentNatArithmetic.divGenericFunction,
  ResidentNatArithmetic.modGenericFunction,
  ResidentNatArithmetic.mulFunction,
  ResidentNatArithmetic.divFunction,
  ResidentNatArithmetic.modFunction,
  ResidentNatArithmetic.powFunction]

private theorem mapError_ok {ε δ α : Type} {f : ε → δ} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok value => simpa [Except.mapError] using h

private theorem bind_ok_except {ε α β : Type} {left : Except ε α} {next : α → Except ε β}
    {out : β} (ok : left >>= next = .ok out) :
    ∃ value, left = .ok value ∧ next value = .ok out := by
  cases left with
  | error e => simp [Bind.bind, Except.bind] at ok
  | ok value => exact ⟨value, rfl, by simpa [Bind.bind, Except.bind] using ok⟩

private theorem sliceFrom_copy_endPos (s : String.Slice) : (s.sliceFrom s.endPos).copy = "" := by
  have h1 : (s.sliceTo s.endPos).copy ++ (s.sliceFrom s.endPos).copy = s.copy := by simp
  have hTo : (s.sliceTo s.endPos).copy.utf8ByteSize = s.copy.utf8ByteSize := by
    have h0 := s.endPos.splits.offset_eq_rawEndPos
    have h1' : s.endPos.offset.byteIdx = s.utf8ByteSize := rfl
    have h2' : (s.sliceTo s.endPos).copy.utf8ByteSize = s.endPos.offset.byteIdx := by
      simp
    rw [h2', h1', String.Slice.utf8ByteSize_copy]
  have hZ : (s.sliceFrom s.endPos).copy.utf8ByteSize = 0 := by
    have hLen := congrArg String.utf8ByteSize h1
    simp only [String.utf8ByteSize_append, hTo] at hLen
    omega
  exact String.utf8ByteSize_eq_zero_iff.mp hZ

private theorem sliceFrom_copy_eq_of_splits {s : String.Slice} {p : s.Pos} {t₁ t₂ : String}
    (hSp : p.Splits t₁ t₂) : (s.sliceFrom p).copy = t₂ := by
  have h0 := p.splits
  have hEq1 := h0.eq_append
  have hEq2 := hSp.eq_append
  have hLen1 : (s.sliceTo p).copy.utf8ByteSize = t₁.utf8ByteSize := by
    have hR := h0.offset_eq_rawEndPos.symm.trans hSp.offset_eq_rawEndPos
    simpa [String.rawEndPos] using congrArg String.Pos.Raw.byteIdx hR
  have hConcat : (s.sliceTo p).copy ++ (s.sliceFrom p).copy = t₁ ++ t₂ := hEq1.symm.trans hEq2
  have hBytes := congrArg String.toByteArray hConcat
  simp only [String.toByteArray_append] at hBytes
  have hSz : (s.sliceTo p).copy.toByteArray.size = t₁.toByteArray.size := by
    simpa [String.size_toByteArray] using hLen1
  have hDrop := congrArg (fun ba : ByteArray => ba.extract (s.sliceTo p).copy.toByteArray.size ba.size) hBytes
  have hExt : ∀ (a b : ByteArray), (a ++ b).extract a.size (a ++ b).size = b := by
    intro a b
    apply ByteArray.ext
    apply Array.ext
    · simp [ByteArray.size_append]
    · intro i hi1 hi2
      simp only [ByteArray.data_extract, ByteArray.data_append, ByteArray.size,
        Array.getElem_extract, Array.getElem_append_right (Nat.le_add_right a.data.size i),
        Nat.add_sub_cancel_left]
  rw [hExt] at hDrop
  rw [hSz, hExt] at hDrop
  exact String.toByteArray_inj.mp hDrop

private theorem sliceFrom_copy_split (str : String) {p q : str.toSlice.Pos} (hLe : p ≤ q) :
    (str.toSlice.sliceFrom p).copy = (str.toSlice.slice! p q).copy ++ (str.toSlice.sliceFrom q).copy := by
  have hSlice : (str.toSlice.slice! p q).copy = (str.toSlice.slice p q hLe).copy := by
    simp [String.Slice.slice!, hLe]
  rw [hSlice]
  have h1 : (str.toSlice.sliceTo p).copy ++ (str.toSlice.sliceFrom p).copy = str := by simp
  have h2 : (str.toSlice.sliceTo q).copy ++ (str.toSlice.sliceFrom q).copy = str := by simp
  have h3 : (str.toSlice.sliceTo p).copy ++ (str.toSlice.slice p q hLe).copy = (str.toSlice.sliceTo q).copy := by
    apply String.toByteArray_inj.mp
    have hPQ : p.offset.byteIdx ≤ q.offset.byteIdx := hLe
    have hQ : q.offset.byteIdx ≤ str.toByteArray.data.size := by
      change q.offset.byteIdx ≤ str.toByteArray.size
      simpa [String.size_toByteArray] using q.isValidForSlice.le_utf8ByteSize
    have hP0 : str.toSlice.startInclusive.offset.byteIdx = 0 := rfl
    have hPS : p.str.offset.byteIdx = p.offset.byteIdx := by
      change str.toSlice.startInclusive.offset.byteIdx + p.offset.byteIdx = _; rw [hP0, Nat.zero_add]
    have hQS : q.str.offset.byteIdx = q.offset.byteIdx := by
      change str.toSlice.startInclusive.offset.byteIdx + q.offset.byteIdx = _; rw [hP0, Nat.zero_add]
    have hStrEq : str.toSlice.str = str := rfl
    apply ByteArray.ext
    apply Array.ext
    · simp only [String.toByteArray_append, String.Slice.toByteArray_copy,
        String.Slice.sliceTo, String.Slice.slice, ByteArray.data_append, ByteArray.data_extract,
        Array.size_append, Array.size_extract, hP0, hPS, hQS, hStrEq]
      omega
    · intro i hi1 hi2
      simp only [String.toByteArray_append, String.Slice.toByteArray_copy,
        String.Slice.sliceTo, String.Slice.slice, ByteArray.data_append, ByteArray.data_extract,
        Array.size_append, Array.size_extract, hP0, hPS, hQS, hStrEq] at hi1 hi2 ⊢
      by_cases hLt : i < p.offset.byteIdx
      · rw [Array.getElem_append_left (by simp only [Array.size_extract]; omega)]
        simp [Array.getElem_extract]
      · rw [Array.getElem_append_right (by simp only [Array.size_extract]; omega)]
        simp only [Array.getElem_extract, Array.size_extract]
        congr 1; omega
  have h4 : (str.toSlice.sliceTo p).copy ++ (str.toSlice.sliceFrom p).copy =
      (str.toSlice.sliceTo p).copy ++ ((str.toSlice.slice p q hLe).copy ++ (str.toSlice.sliceFrom q).copy) := by
    rw [← String.append_assoc, h3, h2, h1]
  apply String.toList_inj.mp
  have hL := congrArg String.toList h4
  simp only [String.toList_append] at hL ⊢
  exact List.append_cancel_left hL

/-- `s.replace "." "_"` preserves string length and every non-`'.'` character at
its exact index. -/
theorem replace_dot_char_eq (s : String) :
    (s.replace "." "_").toList.length = s.toList.length ∧
    ∀ (i : Nat) c, s.toList[i]? = some c → c ≠ '.' → (s.replace "." "_").toList[i]? = some c := by
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  have _ : String.Slice.Pattern.Model.LawfulToForwardSearcherModel ".".toSlice :=
    String.Slice.Pattern.Model.ForwardSliceSearcher.lawfulToForwardSearcherModel (by decide)
  have hValid : String.Slice.Pattern.Model.IsValidSearchFrom ".".toSlice s.toSlice.startPos
      (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList :=
    String.Slice.Pattern.Model.LawfulToForwardSearcherModel.isValidSearchFrom_toList
      (pat := ".".toSlice) s.toSlice
  let stepFn : String → String.Slice.Pattern.SearchStep s.toSlice → String := fun x x_1 =>
    match x, x_1 with
    | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
    | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop
  have hAppendSlice : ∀ (acc : String) (sl : String.Slice), acc ++ sl = acc ++ sl.copy := by
    intro acc sl; rfl
  have hUnder : (String.ToSlice.toSlice "_").copy = "_" := rfl
  have hFoldApp : ∀ (steps : List (String.Slice.Pattern.SearchStep s.toSlice)) (acc : String),
      steps.foldl stepFn acc = acc ++ steps.foldl stepFn "" := by
    intro steps
    induction steps with
    | nil => intro acc; simp
    | cons st rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, ih (stepFn "" st)]
      cases st <;> simp [stepFn, hAppendSlice, String.append_assoc]
  have hInd : ∀ {p : s.toSlice.Pos} {steps : List (String.Slice.Pattern.SearchStep s.toSlice)},
      String.Slice.Pattern.Model.IsValidSearchFrom ".".toSlice p steps →
      (steps.foldl stepFn "").toList.length = (s.toSlice.sliceFrom p).copy.toList.length ∧
      ∀ (i : Nat) c, (s.toSlice.sliceFrom p).copy.toList[i]? = some c → c ≠ '.' →
        (steps.foldl stepFn "").toList[i]? = some c := by
    intro p steps hV
    induction hV with
    | endPos =>
      simp
    | @matched steps startPos endPos hMatch hRest ih =>
      obtain ⟨t₁, t₂, hSp1, hSp2⟩ :=
        String.Slice.Pattern.Model.ForwardSliceSearcher.isLongestMatchAt_iff_splits.mp hMatch
      have hFromStart : (s.toSlice.sliceFrom startPos).copy = "." ++ t₂ :=
        sliceFrom_copy_eq_of_splits hSp1
      have hFromEnd : (s.toSlice.sliceFrom endPos).copy = t₂ :=
        sliceFrom_copy_eq_of_splits hSp2
      simp only [List.foldl_cons]
      rw [hFoldApp]
      have hSt : stepFn "" (.matched startPos endPos) = "_" := by
        dsimp only [stepFn]; rw [hAppendSlice, hUnder, String.empty_append]
      rw [hSt, hFromStart, String.toList_append, String.toList_append]
      rw [hFromEnd] at ih
      refine ⟨by simp [ih.1], ?_⟩
      intro i c hAt hNe
      cases i with
      | zero =>
        simp at hAt
        exact (hNe hAt.symm).elim
      | succ j =>
        simpa using ih.2 j c (by simpa using hAt) hNe
    | @mismatched steps startPos endPos hLt _ hRest ih =>
      have hLe : startPos ≤ endPos := show startPos.offset.byteIdx ≤ endPos.offset.byteIdx from
        Nat.le_of_lt hLt
      have hSplit := sliceFrom_copy_split s hLe
      simp only [List.foldl_cons]
      rw [hFoldApp]
      have hSt : stepFn "" (.rejected startPos endPos) = (s.toSlice.slice! startPos endPos).copy := by
        dsimp only [stepFn]; rw [hAppendSlice, String.empty_append]
      rw [hSt, hSplit, String.toList_append, String.toList_append]
      refine ⟨by simp [ih.1], ?_⟩
      intro i c hAt hNe
      by_cases hI : i < (s.toSlice.slice! startPos endPos).copy.toList.length
      · rw [List.getElem?_append_left hI] at hAt ⊢
        exact hAt
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hI)] at hAt ⊢
        exact ih.2 _ c hAt hNe
  have hRes := hInd hValid
  have hStart : (s.toSlice.sliceFrom s.toSlice.startPos).copy = s := by
    simp
  rw [hStart] at hRes
  have hFoldEq : ∀ (f : String → String.Slice.Pattern.SearchStep s.toSlice → String),
      (∀ acc st, f acc st = stepFn acc st) →
      (List.foldl f "" (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList).toList.length =
        s.toList.length ∧
      ∀ (i : Nat) c, s.toList[i]? = some c → c ≠ '.' →
        (List.foldl f "" (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList).toList[i]? = some c := by
    intro f hf
    have : f = stepFn := funext fun acc => funext fun st => hf acc st
    rw [this]; exact hRes
  exact hFoldEq _ fun acc st => by cases st <;> rfl

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape from Init.Data.ToString.Name

private theorem maybeEscape_id_eq (s : String) (hPos : 0 < s.utf8ByteSize)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (b : Bool) :
    Lean.Name.toStringWithSep.maybeEscape b s false = s := by
  have hSub : (s.toRawSubstring.drop 1).all Lean.isIdRest = true := by
    unfold Substring.Raw.all
    rw [String.Slice.all_bool_eq]
    exact hRest
  unfold Lean.Name.toStringWithSep.maybeEscape
  cases b
  · rfl
  · simp only [↓reduceIte, Lean.Name.escapePart, hPos, ↓reduceDIte, Bool.not_false,
      Lean.Name.needsNoEscape, hFirst, hSub, Bool.and_self, Bool.or_true, Option.getD_some]

private theorem name_toString_two (s1 s2 : String)
    (hPos1 : 0 < s1.utf8ByteSize) (hFirst1 : Lean.isIdFirst s1.front = true)
    (hRest1 : ((s1.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hPos2 : 0 < s2.utf8ByteSize) (hFirst2 : Lean.isIdFirst s2.front = true)
    (hRest2 : ((s2.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str .anonymous s1) s2).toString = s1 ++ "." ++ s2 := by
  unfold Lean.Name.toString Lean.Name.toStringWithToken
  have h1 : ∀ b, Lean.Name.toStringWithSep "." b (.str .anonymous s1) (fun _ => false) = s1 :=
    fun b => by
      unfold Lean.Name.toStringWithSep
      exact maybeEscape_id_eq s1 hPos1 hFirst1 hRest1 b
  have h2 : ∀ b, Lean.Name.toStringWithSep "." b (.str (.str .anonymous s1) s2) (fun _ => false) =
      s1 ++ "." ++ s2 := fun b => by
    conv_lhs => unfold Lean.Name.toStringWithSep
    simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte, h1,
      maybeEscape_id_eq s2 hPos2 hFirst2 hRest2 b]
  exact h2 _

private theorem name_toString_nat (s : String)
    (hPos : 0 < s.utf8ByteSize) (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str .anonymous "Nat") s).toString = "Nat." ++ s :=
  name_toString_two "Nat" s (by decide) (by decide) (by decide +kernel) hPos hFirst hRest

private theorem name_toString_int (s : String)
    (hPos : 0 < s.utf8ByteSize) (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str .anonymous "Int") s).toString = "Int." ++ s :=
  name_toString_two "Int" s (by decide) (by decide) (by decide +kernel) hPos hFirst hRest

private theorem name_toString_array (s : String)
    (hPos : 0 < s.utf8ByteSize) (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str .anonymous "Array") s).toString = "Array." ++ s :=
  name_toString_two "Array" s (by decide) (by decide) (by decide +kernel) hPos hFirst hRest

private theorem extName_char_at (d : Name) (s : String) (i : Nat) (c : Char)
    (hStr : d.toString = s) (hAt : s.toList[i]? = some c) (hNeDot : c ≠ '.') :
    ("fir_ext_" ++ d.toString.replace "." "_").toList[8 + i]? = some c := by
  have hLen : "fir_ext_".toList.length = 8 := rfl
  rw [hStr, String.toList_append, List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel_left]
  exact (replace_dot_char_eq s).2 i c hAt hNeDot

private theorem extName_str (d : Name) :
    ResidentNumeric.externalName d = .str .anonymous ("fir_ext_" ++ d.toString.replace "." "_") := rfl

private theorem arrExtName_str (d : Name) :
    ResidentArray.externalName d = .str .anonymous ("fir_ext_" ++ d.toString.replace "." "_") := rfl

private theorem simpleFir_isHelper_and_free (s : String) (c : Char)
    (hPref : "fir_".toList.isPrefixOf s.toList = true)
    (h4 : s.toList[4]? = some c) (hNeE : c ≠ 'e') (hNeH : c ≠ 'h') (hNeP : c ≠ 'p') :
    isHelper (Name.mkSimple s) = true ∧ Free (Name.mkSimple s) := by
  have hChar4 : ∀ d : Name, ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'e' := by
    intro d; rw [String.toList_append]; rfl
  have hNotNum : !(ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains
      (Name.mkSimple s) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hMem
    obtain ⟨y, hy, hEq⟩ := Array.contains_iff_exists_mem_beq.mp hMem
    obtain ⟨x, _, rfl⟩ := Array.mem_map.mp hy
    have hEqN := eq_of_beq hEq
    rw [extName_str] at hEqN
    injection hEqN with _ hStr
    have hC := hChar4 x
    rw [← hStr, h4] at hC
    exact hNeE (Option.some.inj hC)
  have hNeRew : Name.mkSimple s ≠ ResidentAllocator.rewindName := by
    intro hEq
    unfold ResidentAllocator.rewindName Name.mkSimple at hEq
    injection hEq with _ hStr
    rw [hStr] at h4; simp at h4; exact hNeH h4.symm
  have hNeBnd : Name.mkSimple s ≠ ResidentPanicReport.appendBoundsName := by
    intro hEq
    unfold ResidentPanicReport.appendBoundsName Name.mkSimple at hEq
    injection hEq with _ hStr
    rw [hStr] at h4; simp at h4; exact hNeP h4.symm
  have hNeArr : ∀ f ∈ ResidentArray.boundsFunctions none, f.name ≠ Name.mkSimple s := by
    intro f hf hEq
    have hList : (ResidentArray.boundsFunctions none).toList.map (·.name) =
        [ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!,
         ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!] := rfl
    have hIn : f.name ∈ (ResidentArray.boundsFunctions none).toList.map (·.name) :=
      List.mem_map_of_mem (Array.mem_toList_iff.mpr hf)
    rw [hList] at hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with h | h | h | h | h | h <;> (
      rw [h, arrExtName_str] at hEq
      injection hEq with _ hStr
      have hC : s.toList[4]? = some 'e' := by rw [← hStr, String.toList_append]; rfl
      rw [h4] at hC
      exact hNeE (Option.some.inj hC))
  exact ⟨by
      unfold isHelper
      rw [Bool.and_eq_true]
      exact ⟨hPref, by simpa [Name.mkSimple] using hNotNum⟩,
    hNeRew, hNeBnd, hNeArr⟩

private theorem natMulDiv_extName_isHelper_and_free (op : NatMulDivOp) :
    isHelper op.helperName = true ∧ Free op.helperName := by
  have hOpStr : op.declName.toString = match op with
      | .mul => "Nat.mul" | .div => "Nat.div" | .mod => "Nat.mod" | .pow => "Nat.pow" := by
    cases op
    · exact name_toString_nat "mul" (by decide) (by decide) (by decide +kernel)
    · exact name_toString_nat "div" (by decide) (by decide) (by decide +kernel)
    · exact name_toString_nat "mod" (by decide) (by decide) (by decide +kernel)
    · exact name_toString_nat "pow" (by decide) (by decide) (by decide +kernel)
  have hOpNameStr : op.helperName = .str .anonymous ("fir_ext_" ++ op.declName.toString.replace "." "_") := rfl
  have hChar4 : ("fir_ext_" ++ op.declName.toString.replace "." "_").toList[4]? = some 'e' := by
    rw [String.toList_append]; rfl
  have hChar8 : ("fir_ext_" ++ op.declName.toString.replace "." "_").toList[8]? = some 'N' :=
    extName_char_at op.declName _ 0 'N' hOpStr (by cases op <;> decide) (by decide)
  have hNumNotEq : ∀ x ∈ ResidentNumeric.externalDeclarations,
      ResidentNumeric.externalName x ≠ op.helperName := by
    intro x hx hEq
    have hx' : x ∈ ResidentNumeric.externalDeclarations.toList := Array.mem_toList_iff.mpr hx
    have hList : ResidentNumeric.externalDeclarations.toList =
        [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub, `Int.add,
         `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := rfl
    rw [hList] at hx'
    rw [extName_str, hOpNameStr] at hEq
    injection hEq with _ hStr
    have hSameChar : ∀ (i : Nat) c₁ c₂,
        ("fir_ext_" ++ x.toString.replace "." "_").toList[i]? = some c₁ →
        ("fir_ext_" ++ op.declName.toString.replace "." "_").toList[i]? = some c₂ →
        c₁ ≠ c₂ → False := by
      intro i c₁ c₂ h1 h2 hNe
      rw [hStr] at h1; rw [h1] at h2; exact hNe (Option.some.inj h2)
    have hIntNo : ∀ s, x = Name.str (Name.str .anonymous "Int") s →
        0 < s.utf8ByteSize → Lean.isIdFirst s.front = true →
        ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true → False := by
      intro s hX hP hF hR
      subst hX
      exact hSameChar 8 'I' 'N'
        (extName_char_at _ ("Int." ++ s) 0 'I' (name_toString_int s hP hF hR)
          (by rw [String.toList_append]; rfl) (by decide))
        hChar8 (by decide)
    have hNatChar : ∀ s (i : Nat) c₁ c₂, x = Name.str (Name.str .anonymous "Nat") s →
        0 < s.utf8ByteSize → Lean.isIdFirst s.front = true →
        ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
        ("Nat." ++ s).toList[i]? = some c₁ →
        (match op with | .mul => "Nat.mul" | .div => "Nat.div" | .mod => "Nat.mod" | .pow => "Nat.pow").toList[i]? = some c₂ →
        c₁ ≠ '.' → c₂ ≠ '.' → c₁ ≠ c₂ → False := by
      intro s i c₁ c₂ hX hP hF hR h1 h2 hNd1 hNd2 hNe
      subst hX
      exact hSameChar (8 + i) c₁ c₂
        (extName_char_at _ ("Nat." ++ s) i c₁ (name_toString_nat s hP hF hR) h1 hNd1)
        (extName_char_at _ _ i c₂ hOpStr h2 hNd2) hNe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hIntNo "ofNat" rfl (by decide) (by decide) (by decide +kernel)
    · exact hIntNo "decLt" rfl (by decide) (by decide) (by decide +kernel)
    · exact hIntNo "natAbs" rfl (by decide) (by decide) (by decide +kernel)
    · exact hIntNo "sub" rfl (by decide) (by decide) (by decide +kernel)
    · exact hNatChar "add" 4 'a' (match op with | .mul => 'm' | .div => 'd' | .mod => 'm' | .pow => 'p')
        rfl (by decide) (by decide) (by decide +kernel) (by decide) (by cases op <;> decide)
        (by decide) (by cases op <;> decide) (by cases op <;> decide)
    · cases op
      · exact hNatChar "decEq" 4 'd' 'm' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decEq" 5 'e' 'i' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decEq" 4 'd' 'm' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decEq" 4 'd' 'p' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hNatChar "sub" 4 's' (match op with | .mul => 'm' | .div => 'd' | .mod => 'm' | .pow => 'p')
        rfl (by decide) (by decide) (by decide +kernel) (by decide) (by cases op <;> decide)
        (by decide) (by cases op <;> decide) (by cases op <;> decide)
    · exact hIntNo "add" rfl (by decide) (by decide) (by decide +kernel)
    · cases op
      · exact hNatChar "decLt" 4 'd' 'm' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decLt" 5 'e' 'i' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decLt" 4 'd' 'm' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decLt" 4 'd' 'p' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    · cases op
      · exact hNatChar "decLe" 4 'd' 'm' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decLe" 5 'e' 'i' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decLe" 4 'd' 'm' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hNatChar "decLe" 4 'd' 'p' rfl (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hIntNo "negSucc" rfl (by decide) (by decide) (by decide +kernel)
    · exact hIntNo "neg" rfl (by decide) (by decide) (by decide +kernel)
    · exact hIntNo "decEq" rfl (by decide) (by decide) (by decide +kernel)
    · exact hIntNo "decLe" rfl (by decide) (by decide) (by decide +kernel)
  have hPref : "fir_".toList.isPrefixOf ("fir_ext_" ++ op.declName.toString.replace "." "_").toList = true := by
    rw [String.toList_append]; simp [List.isPrefixOf]
  have hNotNum : !(ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains
      op.helperName = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hMem
    obtain ⟨y, hy, hEq⟩ := Array.contains_iff_exists_mem_beq.mp hMem
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hy
    exact hNumNotEq x hx (eq_of_beq hEq).symm
  have hNeRew : op.helperName ≠ ResidentAllocator.rewindName := by
    intro hEq
    rw [hOpNameStr] at hEq
    unfold ResidentAllocator.rewindName at hEq
    injection hEq with _ hStr
    have h4 := hChar4
    rw [hStr] at h4; cases h4
  have hNeBnd : op.helperName ≠ ResidentPanicReport.appendBoundsName := by
    intro hEq
    rw [hOpNameStr] at hEq
    unfold ResidentPanicReport.appendBoundsName at hEq
    injection hEq with _ hStr
    have h4 := hChar4
    rw [hStr] at h4; cases h4
  have hNeArr : ∀ f ∈ ResidentArray.boundsFunctions none, f.name ≠ op.helperName := by
    intro f hf hEq
    have hList : (ResidentArray.boundsFunctions none).toList.map (·.name) =
        [ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!,
         ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!] := rfl
    have hIn : f.name ∈ (ResidentArray.boundsFunctions none).toList.map (·.name) :=
      List.mem_map_of_mem (Array.mem_toList_iff.mpr hf)
    rw [hList] at hIn
    have hArrChar : ∀ s, 0 < s.utf8ByteSize → Lean.isIdFirst s.front = true →
        ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
        ResidentArray.externalName (Name.str (Name.str .anonymous "Array") s) ≠ op.helperName := by
      intro s hP hF hR hE
      have hArrStr := name_toString_array s hP hF hR
      rw [arrExtName_str, hOpNameStr] at hE
      injection hE with _ hStr
      have hA8 := extName_char_at _ ("Array." ++ s) 0 'A' hArrStr
        (by rw [String.toList_append]; rfl) (by decide)
      have hN8 := hChar8
      rw [hStr] at hA8; rw [hA8] at hN8; cases hN8
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with h | h | h | h | h | h
    · exact hArrChar "get!InternalBorrowed" (by decide) (by decide) (by decide +kernel) (h ▸ hEq)
    · exact hArrChar "get!Internal" (by decide) (by decide) (by decide +kernel) (h ▸ hEq)
    · exact hArrChar "set!" (by decide) (by decide) (by decide +kernel) (h ▸ hEq)
    · exact hArrChar "get!InternalBorrowed" (by decide) (by decide) (by decide +kernel) (h ▸ hEq)
    · exact hArrChar "get!Internal" (by decide) (by decide) (by decide +kernel) (h ▸ hEq)
    · exact hArrChar "set!" (by decide) (by decide) (by decide +kernel) (h ▸ hEq)
  refine ⟨?_, hNeRew, hNeBnd, hNeArr⟩
  rw [hOpNameStr] at hNotNum ⊢
  unfold isHelper
  rw [Bool.and_eq_true]
  exact ⟨hPref, hNotNum⟩

/-- Every one of the 7 `Nat.{mul,div,mod,pow}` helpers is a linker helper (`isHelper = true`). -/
theorem natMulDivHelpers_isHelper : ∀ f ∈ natMulDivHelpers, isHelper f.name = true := by
  intro f hf
  simp only [natMulDivHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (simpleFir_isHelper_and_free "fir_nat_mul_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_nat_div_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_nat_mod_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (natMulDiv_extName_isHelper_and_free .mul).1
  · exact (natMulDiv_extName_isHelper_and_free .div).1
  · exact (natMulDiv_extName_isHelper_and_free .mod).1
  · exact (natMulDiv_extName_isHelper_and_free .pow).1

/-- Every one of the 7 helpers is `Free`. -/
theorem natMulDivHelpers_free : ∀ f ∈ natMulDivHelpers, Free f.name := by
  intro f hf
  simp only [natMulDivHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (simpleFir_isHelper_and_free "fir_nat_mul_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).2
  · exact (simpleFir_isHelper_and_free "fir_nat_div_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).2
  · exact (simpleFir_isHelper_and_free "fir_nat_mod_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).2
  · exact (natMulDiv_extName_isHelper_and_free .mul).2
  · exact (natMulDiv_extName_isHelper_and_free .div).2
  · exact (natMulDiv_extName_isHelper_and_free .mod).2
  · exact (natMulDiv_extName_isHelper_and_free .pow).2

/-- Every one of the 7 helpers has a non-empty body. -/
theorem natMulDivHelpers_nonempty : ∀ f ∈ natMulDivHelpers, f.body ≠ [] := by
  have hAll : natMulDivHelpers.all (fun f => !f.body.isEmpty) = true := by decide +kernel
  intro f hf
  have h := List.all_eq_true.mp hAll f hf
  cases hb : f.body <;> simp [hb] at h ⊢

private theorem bigExtName_isHelper (d : Name) :
    isHelper (ResidentBigNumeric.externalName d) = true := by
  have hEq : ResidentBigNumeric.externalName d =
      .str .anonymous ("fir_big_ext_" ++ d.toString.replace "." "_") := rfl
  rw [hEq]
  unfold isHelper
  rw [Bool.and_eq_true]
  refine ⟨by rw [String.toList_append]; simp [List.isPrefixOf], ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hMem
  obtain ⟨y, hy, hBEq⟩ := Array.contains_iff_exists_mem_beq.mp hMem
  obtain ⟨x, _, rfl⟩ := Array.mem_map.mp hy
  have hEqN := eq_of_beq hBEq
  rw [extName_str] at hEqN
  injection hEqN with _ hStr
  have h4b : ("fir_big_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'b' := by
    rw [String.toList_append]; rfl
  have h4e : ("fir_ext_" ++ x.toString.replace "." "_").toList[4]? = some 'e' := by
    rw [String.toList_append]; rfl
  rw [← hStr] at h4e; rw [h4e] at h4b; cases h4b

private theorem calls_nil {P : Name → Prop} : Calls P [] := by rw [Calls]; trivial

private theorem calls_cons {P : Name → Prop} {i : Fir.Wasm.Instruction}
    {is : List Fir.Wasm.Instruction} (h1 : CallsOne P i) (h2 : Calls P is) :
    Calls P (i :: is) := by rw [Calls]; exact ⟨h1, h2⟩

private theorem calls_append {P : Name → Prop} :
    ∀ {a b : List Fir.Wasm.Instruction}, Calls P a → Calls P b → Calls P (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ha, hb => by
    rw [Calls] at ha
    exact calls_cons ha.1 (calls_append ha.2 hb)

private theorem callsOne_block {P : Name → Prop} {l : FVarId} {b : List Fir.Wasm.Instruction}
    (hb : Calls P b) : CallsOne P (.block l b) := by rw [CallsOne]; exact hb

private theorem callsOne_loop {P : Name → Prop} {l : FVarId} {b : List Fir.Wasm.Instruction}
    (hb : Calls P b) : CallsOne P (.loop l b) := by rw [CallsOne]; exact hb

private theorem callsOne_ifElse {P : Name → Prop} {a b : List Fir.Wasm.Instruction}
    (ha : Calls P a) (hb : Calls P b) : CallsOne P (.ifElse a b) := by
  rw [CallsOne]; exact ⟨ha, hb⟩

private theorem callsOne_call_decl {P : Name → Prop} {n : Name} (hn : P n) :
    CallsOne P (.call (.declaration n)) := by rw [CallsOne]; exact hn

private theorem callsOne_other {P : Name → Prop} {i : Fir.Wasm.Instruction}
    (h : CallsOne P i) : CallsOne P i := h

private def collectCallsAcc (acc : List Name) : List Fir.Wasm.Instruction → List Name
  | [] => acc
  | i :: is => collectCallsAcc (collectCallsOneAcc acc i) is
where
  collectCallsOneAcc (acc : List Name) : Fir.Wasm.Instruction → List Name
    | .call (.declaration n) => n :: acc
    | .block _ b => collectCallsAcc acc b
    | .loop _ b => collectCallsAcc acc b
    | .ifElse a b => collectCallsAcc (collectCallsAcc acc a) b
    | _ => acc

private theorem mem_collectCallsAcc_of_mem {acc : List Name} {n : Name} :
    ∀ bs, n ∈ acc → n ∈ collectCallsAcc acc bs
  | [], h => h
  | i :: is, h => mem_collectCallsAcc_of_mem is (mem_one i h)
where
  mem_one (i : Fir.Wasm.Instruction) {acc : List Name} (h : n ∈ acc) :
      n ∈ collectCallsAcc.collectCallsOneAcc acc i := by
    cases i with
    | call t =>
      cases t with
      | declaration _ => exact List.mem_cons_of_mem _ h
      | runtime _ => exact h
    | block _ b => exact mem_collectCallsAcc_of_mem b h
    | loop _ b => exact mem_collectCallsAcc_of_mem b h
    | ifElse a b => exact mem_collectCallsAcc_of_mem b (mem_collectCallsAcc_of_mem a h)
    | _ => exact h

private def noRuntimeCalls : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => noRuntimeCallsOne i && noRuntimeCalls is
where
  noRuntimeCallsOne : Fir.Wasm.Instruction → Bool
    | .call (.runtime _) => false
    | .block _ b | .loop _ b => noRuntimeCalls b
    | .ifElse a b => noRuntimeCalls a && noRuntimeCalls b
    | _ => true

private theorem calls_of_collectAcc {P : Name → Prop} :
    ∀ bs (acc : List Name), noRuntimeCalls bs = true →
      (∀ n ∈ collectCallsAcc acc bs, P n) → Calls P bs
  | [], _, _, _ => calls_nil
  | i :: is, acc, hNr, hMem => by
    simp only [noRuntimeCalls, Bool.and_eq_true] at hNr
    exact calls_cons
      (callsOne_of_collectAcc i acc hNr.1 (fun n hn => hMem n (mem_collectCallsAcc_of_mem is hn)))
      (calls_of_collectAcc is (collectCallsAcc.collectCallsOneAcc acc i) hNr.2 hMem)
where
  callsOne_of_collectAcc (i : Fir.Wasm.Instruction) (acc : List Name)
      (hNr : noRuntimeCalls.noRuntimeCallsOne i = true)
      (hMem : ∀ n ∈ collectCallsAcc.collectCallsOneAcc acc i, P n) : CallsOne P i := by
    cases i with
    | call target =>
      cases target with
      | declaration n =>
        exact callsOne_call_decl (hMem n (by simp [collectCallsAcc.collectCallsOneAcc]))
      | runtime _ => simp [noRuntimeCalls.noRuntimeCallsOne] at hNr
    | block _ b => exact callsOne_block (calls_of_collectAcc b acc hNr hMem)
    | loop _ b => exact callsOne_loop (calls_of_collectAcc b acc hNr hMem)
    | ifElse a b =>
      simp only [noRuntimeCalls.noRuntimeCallsOne, Bool.and_eq_true] at hNr
      exact callsOne_ifElse
        (calls_of_collectAcc a acc hNr.1 (fun n hn => hMem n (mem_collectCallsAcc_of_mem b hn)))
        (calls_of_collectAcc b (collectCallsAcc acc a) hNr.2 hMem)
    | _ => simp [CallsOne]

/-- Helper: check that an instruction list contains no `.globalGet` / `.globalSet`. -/
private def noGlobals : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => noGlobalsOne i && noGlobals is
where
  noGlobalsOne : Fir.Wasm.Instruction → Bool
    | .globalGet _ _ | .globalSet _ _ => false
    | .block _ b | .loop _ b => noGlobals b
    | .ifElse a b => noGlobals a && noGlobals b
    | _ => true

private theorem still_of_noGlobals :
    ∀ bs, noGlobals bs = true → ∀ ρ, regl ρ bs = bs
  | [], _, _ => by unfold regl; rfl
  | i :: is, h, ρ => by
    simp only [noGlobals, Bool.and_eq_true] at h
    unfold regl
    simp only [stillOne_of_noGlobalsOne i h.1 ρ]
    congr 1
    exact still_of_noGlobals is h.2 ρ
where
  stillOne_of_noGlobalsOne (i : Fir.Wasm.Instruction) (h : noGlobals.noGlobalsOne i = true) :
      ∀ ρ, FirTalos.Linker.reglOne ρ i = i := by
    cases i with
    | globalGet _ _ => simp [noGlobals.noGlobalsOne] at h
    | globalSet _ _ => simp [noGlobals.noGlobalsOne] at h
    | block _ b => intro ρ; rw [FirTalos.Linker.reglOne, still_of_noGlobals b h]
    | loop _ b => intro ρ; rw [FirTalos.Linker.reglOne, still_of_noGlobals b h]
    | ifElse a b =>
      simp only [noGlobals.noGlobalsOne, Bool.and_eq_true] at h
      intro ρ; rw [FirTalos.Linker.reglOne, still_of_noGlobals a h.1, still_of_noGlobals b h.2]
    | _ => intro ρ; unfold FirTalos.Linker.reglOne; rfl

/-- None of the 7 `Nat.{mul,div,mod,pow}` helpers reference any global index
(`Still`), so dead-code pruning leaves their bodies verbatim (`regl ρ f.body = f.body`). -/
theorem natMulDivHelpers_still : ∀ f ∈ natMulDivHelpers, ∀ ρ, regl ρ f.body = f.body := by
  have hAll : natMulDivHelpers.all (fun f => noGlobals f.body) = true := by decide +kernel
  intro f hf ρ
  exact still_of_noGlobals f.body (List.all_eq_true.mp hAll f hf) ρ

private theorem helper_callee_isHelper : ∀ n,
    (n = ResidentNatArithmetic.mulGenericName ∨
     n = ResidentNatArithmetic.divGenericName ∨
     n = ResidentNatArithmetic.modGenericName ∨
     n = ResidentNatArithmetic.externalName `Nat.mul ∨
     n = ResidentNatArithmetic.externalName `Nat.pow ∨
     n = ResidentBigNumeric.validateNaturalName ∨
     n = ResidentBigNumeric.naturalCountName ∨
     n = ResidentBigNumeric.naturalLowName ∨
     n = ResidentBigNumeric.naturalHighName ∨
     n = ResidentBigNumeric.allocateName ∨
     n = ResidentBigNumeric.compareName ∨
     n = ResidentBigNumeric.externalName `Nat.add ∨
     n = ResidentBigNumeric.externalName `Nat.sub ∨
     n = ResidentNumeric.makeNaturalName ∨
     n = ResidentReferenceCount.incrementOnceName ∨
     n = ResidentRelease.decrementOnceName) →
    isHelper n = true := by
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact (simpleFir_isHelper_and_free "fir_nat_mul_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_nat_div_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_nat_mod_generic" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (natMulDiv_extName_isHelper_and_free .mul).1
  · exact (natMulDiv_extName_isHelper_and_free .pow).1
  · exact (simpleFir_isHelper_and_free "fir_big_numeric_validate_natural" 'b' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_big_numeric_natural_count" 'b' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_big_numeric_natural_low" 'b' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_big_numeric_natural_high" 'b' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_big_numeric_allocate" 'b' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_big_numeric_compare" 'b' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact bigExtName_isHelper `Nat.add
  · exact bigExtName_isHelper `Nat.sub
  · exact (simpleFir_isHelper_and_free "fir_numeric_make_natural" 'n' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_inc_once" 'i' (by decide) (by decide) (by decide) (by decide) (by decide)).1
  · exact (simpleFir_isHelper_and_free "fir_dec_once" 'd' (by decide) (by decide) (by decide) (by decide) (by decide)).1

set_option maxRecDepth 4096 in
/-- Every one of the 7 `Nat.{mul,div,mod,pow}` helpers is `Settled`:
distinct from `rewindName`, all calls target helper names (zero runtime ops),
and zero direct self-tail calls. -/
theorem natMulDivHelpers_settled : ∀ f ∈ natMulDivHelpers, Settled f := by
  have hTail : natMulDivHelpers.all (fun f => !containsDirectSelfTailCall f f.body) = true := by
    decide +kernel
  have hNr : natMulDivHelpers.all (fun f => noRuntimeCalls f.body) = true := by
    decide +kernel
  have hMulG : collectCallsAcc [] ResidentNatArithmetic.mulGenericFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentReferenceCount.incrementOnceName,
       ResidentReferenceCount.incrementOnceName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.allocateName,
       ResidentNumeric.makeNaturalName,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.allocateName,
       ResidentRelease.decrementOnceName].reverse := by decide +kernel
  have hDivG : collectCallsAcc [] ResidentNatArithmetic.divGenericFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalHighName,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalLowName,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.externalName `Nat.add,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.externalName `Nat.add,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.externalName `Nat.add,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.compareName,
       ResidentBigNumeric.externalName `Nat.sub,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.externalName `Nat.add,
       ResidentRelease.decrementOnceName].reverse := rfl
  have hModG : collectCallsAcc [] ResidentNatArithmetic.modGenericFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalLowName,
       ResidentBigNumeric.externalName `Nat.add,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.externalName `Nat.add,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.compareName,
       ResidentBigNumeric.externalName `Nat.sub,
       ResidentRelease.decrementOnceName].reverse := rfl
  have hMul : collectCallsAcc [] ResidentNatArithmetic.mulFunction.body =
      [ResidentNumeric.makeNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalLowName,
       ResidentBigNumeric.naturalLowName,
       ResidentNumeric.makeNaturalName,
       ResidentNatArithmetic.mulGenericName,
       ResidentNatArithmetic.mulGenericName].reverse := rfl
  have hDiv : collectCallsAcc [] ResidentNatArithmetic.divFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentNatArithmetic.divGenericName].reverse := rfl
  have hMod : collectCallsAcc [] ResidentNatArithmetic.modFunction.body =
      [ResidentNumeric.makeNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentReferenceCount.incrementOnceName,
       ResidentNatArithmetic.modGenericName].reverse := rfl
  have hPow : collectCallsAcc [] ResidentNatArithmetic.powFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.naturalCountName,
       ResidentReferenceCount.incrementOnceName,
       ResidentBigNumeric.naturalHighName,
       ResidentRelease.decrementOnceName,
       ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalLowName,
       ResidentRelease.decrementOnceName,
       ResidentNatArithmetic.externalName `Nat.mul,
       ResidentRelease.decrementOnceName,
       ResidentRelease.decrementOnceName,
       ResidentNatArithmetic.externalName `Nat.mul,
       ResidentRelease.decrementOnceName].reverse := rfl
  intro f hf
  have hTl : containsDirectSelfTailCall f f.body = false := by
    have := List.all_eq_true.mp hTail f hf; simpa using this
  have hN : noRuntimeCalls f.body = true := List.all_eq_true.mp hNr f hf
  refine ⟨(natMulDivHelpers_free f hf).1, calls_of_collectAcc f.body [] hN ?_, hTl⟩
  simp only [natMulDivHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro n hn; rw [hMulG, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hDivG, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hModG, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hMul, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hDiv, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hMod, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hPow, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

/-- Every single linker step preserves any `Settled` helper in `natMulDivHelpers`. -/
theorem step_keeps_natMulDivHelper {s : ResidentLinker.Step} {m out : Fir.Wasm.Module}
    {f g : Fir.Wasm.Function} (hf : f ∈ natMulDivHelpers)
    (hMem : g ∈ m.functions) (hSame : Same f g)
    (ok : applyStep false s m = .ok out) :
    ∃ h ∈ out.functions, Same f h := by
  have hStay := FirTalos.Binary.HelperStays.step s m out ok
  obtain ⟨h, hIn, hGH⟩ := hStay g hMem (hSame.settled (natMulDivHelpers_settled f hf))
  exact ⟨h, hIn, hSame.trans hGH⟩

/-- Any sequence of linker steps preserves any `Settled` helper in `natMulDivHelpers`. -/
theorem steps_keeps_natMulDivHelper {xs : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    {f g : Fir.Wasm.Function} (hf : f ∈ natMulDivHelpers)
    (hMem : g ∈ m.functions) (hSame : Same f g)
    (ok : applySteps false xs m = .ok out) :
    ∃ h ∈ out.functions, Same f h := by
  have hStay := FirTalos.Binary.HelperStays.steps xs m out ok
  obtain ⟨h, hIn, hGH⟩ := hStay g hMem (hSame.settled (natMulDivHelpers_settled f hf))
  exact ⟨h, hIn, hSame.trans hGH⟩

/-- `ResidentDeadCode.pruneToExports` keeps every reachable `natMulDivHelpers`
function with identical signature and body (via `natMulDivHelpers_still`). -/
theorem prune_keeps_natMulDivHelper {m out : Fir.Wasm.Module} {exports : Array Name}
    {f g h : Fir.Wasm.Function} (hf : f ∈ natMulDivHelpers)
    (hMem : g ∈ m.functions) (hSame : Same f g)
    (hReach : h ∈ out.functions) (hName : h.name = f.name)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    ∃ k ∈ out.functions, Same f k := by
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape ok
  generalize place names at_ old new _ = ρ at pruned
  have hReachL : h ∈ out.functions.toList := by simpa using hReach
  rw [pruned.functions] at hReachL
  obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hReachL
  have hAlive := (List.mem_filter.mp hMem').2
  refine ⟨{ g with body := regl ρ g.body }, ?_, hSame.name, hSame.params, hSame.results, hSame.locals, ?_⟩
  · have hInOut : { g with body := regl ρ g.body } ∈ out.functions.toList := by
      rw [pruned.functions]
      refine List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨by simpa using hMem, ?_⟩, rfl⟩
      rw [hSame.name, ← hName]; exact hAlive
    simpa using hInOut
  · rw [hSame.body, natMulDivHelpers_still f hf ρ]

/-- Unpack `ResidentNatArithmetic.internalizeAvailable m false = .ok out` when
`op.declName` is imported in `m`, yielding the exact `present` list, installed
helper functions, and removal of `op.declName` from `out.imports`. -/
theorem natArithmeticAvailable_installs_op (op : NatMulDivOp)
    {m out : Fir.Wasm.Module}
    (hImp : m.imports.any (·.declaration? == some op.declName) = true)
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    op.helperFn ∈ out.functions ∧
    out.imports.any (·.declaration? == some op.declName) = false ∧
    (op = .mul → ResidentNatArithmetic.mulGenericFunction ∈ out.functions) ∧
    (op = .div → ResidentNatArithmetic.divGenericFunction ∈ out.functions) ∧
    (op = .mod → ResidentNatArithmetic.modGenericFunction ∈ out.functions) ∧
    (op = .pow → ResidentNatArithmetic.mulFunction ∈ out.functions ∧
      ResidentNatArithmetic.mulGenericFunction ∈ out.functions) := by
  unfold applyStep at ok
  dsimp only at ok
  have run : ResidentNatArithmetic.internalizeAvailable m false = .ok out := mapError_ok ok
  unfold ResidentNatArithmetic.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at run
  | true =>
    simp only [hMem, ite_true] at run
    let present := ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
      m.imports.any (·.declaration? == some declaration)
    have hOpInPresent : op.declName ∈ present :=
      Array.mem_filter.mpr ⟨op.declName_mem_externalDeclarations, hImp⟩
    have hNotEmpty : present.isEmpty = false := by
      cases hE : present.isEmpty with
      | false => rfl
      | true =>
        have hSz : present.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hE
        obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hOpInPresent
        omega
    change (if present.isEmpty = true then pure m else _) = Except.ok out at run
    rw [hNotEmpty] at run
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, rest⟩ := bind_ok_except run
    obtain ⟨_, _, rest⟩ := bind_ok_except rest
    obtain ⟨_, _, rest⟩ := bind_ok_except rest
    obtain ⟨fs, _, finish⟩ := bind_ok_except rest
    cases finish
    have hPresentContains : (ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
        m.imports.any (·.declaration? == some declaration)).contains op.declName = true :=
      Array.contains_iff_mem.mpr hOpInPresent
    have hOpInExt : op.helperFn ∈ ResidentNatArithmetic.externalFunctions := by
      cases op <;> simp [NatMulDivOp.helperFn, ResidentNatArithmetic.externalFunctions]
    have hOpInBase : op.helperFn ∈ ResidentNatArithmetic.externalFunctions.filter (fun function =>
        present.any fun declaration => ResidentNatArithmetic.externalName declaration == function.name) := by
      refine Array.mem_filter.mpr ⟨hOpInExt, ?_⟩
      obtain ⟨idx, hIdx, hEq⟩ := Array.mem_iff_getElem.mp hOpInPresent
      refine Array.any_iff_exists.mpr ⟨idx, hIdx, Nat.zero_le _, hIdx, ?_⟩
      rw [hEq, op.helperFn_name]; exact beq_self_eq_true _
    have hPushMem : ∀ (base : Array Fir.Wasm.Function) (extra : Fir.Wasm.Function) (cond : Bool)
        (x : Fir.Wasm.Function), x ∈ base → x ∈ (if cond then base.push extra else base) := by
      intro base extra cond x hx
      split
      · exact Array.mem_push_of_mem _ hx
      · exact hx
    have hOpOut : op.helperFn ∈ (fs.map fun function =>
        { function with body := function.body.map (rewriteInstruction present) }) ++
        (ResidentNatArithmetic.internalFunctions.filter fun function =>
          (function.name == ResidentNatArithmetic.mulGenericName &&
              (present.contains `Nat.mul || present.contains `Nat.pow ||
                present.contains `Nat.shiftLeft || present.contains `Int.mul)) ||
            (function.name == ResidentNatArithmetic.divGenericName && present.contains `Nat.div) ||
            (function.name == ResidentNatArithmetic.modGenericName && present.contains `Nat.mod)) ++
        (if (present.contains `Nat.shiftLeft) &&
            !(if (present.contains `Nat.pow || present.contains `Nat.shiftLeft || present.contains `Int.mul) &&
                !(ResidentNatArithmetic.externalFunctions.filter fun function =>
                  present.any fun declaration =>
                    ResidentNatArithmetic.externalName declaration == function.name).any
                  (·.name == ResidentNatArithmetic.mulFunction.name) then
              (ResidentNatArithmetic.externalFunctions.filter fun function =>
                present.any fun declaration =>
                  ResidentNatArithmetic.externalName declaration == function.name).push
                ResidentNatArithmetic.mulFunction
             else
              ResidentNatArithmetic.externalFunctions.filter fun function =>
                present.any fun declaration =>
                  ResidentNatArithmetic.externalName declaration == function.name).any
              (·.name == ResidentNatArithmetic.powFunction.name) then
          (if (present.contains `Nat.pow || present.contains `Nat.shiftLeft || present.contains `Int.mul) &&
              !(ResidentNatArithmetic.externalFunctions.filter fun function =>
                present.any fun declaration =>
                  ResidentNatArithmetic.externalName declaration == function.name).any
                (·.name == ResidentNatArithmetic.mulFunction.name) then
            (ResidentNatArithmetic.externalFunctions.filter fun function =>
              present.any fun declaration =>
                ResidentNatArithmetic.externalName declaration == function.name).push
              ResidentNatArithmetic.mulFunction
           else
            ResidentNatArithmetic.externalFunctions.filter fun function =>
              present.any fun declaration =>
                ResidentNatArithmetic.externalName declaration == function.name).push
            ResidentNatArithmetic.powFunction
         else
          if (present.contains `Nat.pow || present.contains `Nat.shiftLeft || present.contains `Int.mul) &&
              !(ResidentNatArithmetic.externalFunctions.filter fun function =>
                present.any fun declaration =>
                  ResidentNatArithmetic.externalName declaration == function.name).any
                (·.name == ResidentNatArithmetic.mulFunction.name) then
            (ResidentNatArithmetic.externalFunctions.filter fun function =>
              present.any fun declaration =>
                ResidentNatArithmetic.externalName declaration == function.name).push
              ResidentNatArithmetic.mulFunction
          else
            ResidentNatArithmetic.externalFunctions.filter fun function =>
              present.any fun declaration =>
                ResidentNatArithmetic.externalName declaration == function.name) := by
      apply Array.mem_append_right
      exact hPushMem _ _ _ _ (hPushMem _ _ _ _ hOpInBase)
    have hNoImp : (m.imports.filter fun import_ =>
        match import_.declaration? with
        | some declaration => !present.contains declaration
        | none => true).any (·.declaration? == some op.declName) = false := by
      apply Bool.eq_false_iff.mpr
      intro hAny
      obtain ⟨idx, hIdx, _, _, hDeclEq⟩ := Array.any_iff_exists.mp hAny
      have hImpMem := Array.getElem_mem hIdx
      have hKeep := (Array.mem_filter.mp hImpMem).2
      have hSome : (m.imports.filter fun import_ =>
          match import_.declaration? with
          | some declaration => !present.contains declaration
          | none => true)[idx].declaration? = some op.declName := eq_of_beq hDeclEq
      rw [hSome] at hKeep
      change (!(ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
          m.imports.any (·.declaration? == some declaration)).contains op.declName) = true at hKeep
      rw [hPresentContains] at hKeep
      cases hKeep
    refine ⟨hOpOut, hNoImp, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      apply Array.mem_append_left
      apply Array.mem_append_right
      refine Array.mem_filter.mpr ⟨by simp [ResidentNatArithmetic.internalFunctions], ?_⟩
      simp only [NatMulDivOp.declName] at hPresentContains
      simp only [ResidentNatArithmetic.mulGenericFunction, ResidentNatArithmetic.mulGenericName,
        ResidentNatMultiplication.function, beq_self_eq_true, hPresentContains, Bool.true_or,
        Bool.and_self]
    · rintro rfl
      apply Array.mem_append_left
      apply Array.mem_append_right
      refine Array.mem_filter.mpr ⟨by simp [ResidentNatArithmetic.internalFunctions], ?_⟩
      simp only [NatMulDivOp.declName] at hPresentContains
      simp only [ResidentNatArithmetic.divGenericFunction, ResidentNatArithmetic.divGenericName,
        beq_self_eq_true, hPresentContains, Bool.and_self, Bool.or_true, Bool.true_or]
    · rintro rfl
      apply Array.mem_append_left
      apply Array.mem_append_right
      refine Array.mem_filter.mpr ⟨by simp [ResidentNatArithmetic.internalFunctions], ?_⟩
      simp only [NatMulDivOp.declName] at hPresentContains
      simp only [ResidentNatArithmetic.modGenericFunction, ResidentNatArithmetic.modGenericName,
        beq_self_eq_true, hPresentContains, Bool.and_self, Bool.or_true]
    · rintro rfl
      simp only [NatMulDivOp.declName] at hPresentContains
      constructor
      · apply Array.mem_append_right
        apply hPushMem
        by_cases hAlready : (ResidentNatArithmetic.externalFunctions.filter fun function =>
            (ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
              m.imports.any (·.declaration? == some declaration)).any fun declaration =>
              ResidentNatArithmetic.externalName declaration == function.name).any
            (·.name == ResidentNatArithmetic.mulFunction.name) = true
        · simp only [hPresentContains, Bool.true_or, hAlready, Bool.not_true, Bool.and_false]
          obtain ⟨idx, hIdx, _, _, hGName⟩ := Array.any_iff_exists.mp hAlready
          have hGMem := Array.getElem_mem hIdx
          have hGIn := (Array.mem_filter.mp hGMem).1
          set g := (ResidentNatArithmetic.externalFunctions.filter fun function =>
              (ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
                m.imports.any (·.declaration? == some declaration)).any fun declaration =>
                ResidentNatArithmetic.externalName declaration == function.name)[idx]
          have hNameEq : g.name = ResidentNatArithmetic.mulFunction.name := eq_of_beq hGName
          have hGEq : g = ResidentNatArithmetic.mulFunction := by
            have hList : g ∈ ResidentNatArithmetic.externalFunctions.toList :=
              Array.mem_toList_iff.mpr hGIn
            simp only [ResidentNatArithmetic.externalFunctions, List.mem_cons, List.not_mem_nil,
              or_false] at hList
            have hMulStr : (`Nat.mul).toString = "Nat.mul" :=
              name_toString_nat "mul" (by decide) (by decide) (by decide +kernel)
            have hSameC : ∀ d s (i : Nat) c₁ c₂, d.toString = s →
                ResidentNatArithmetic.externalName d = ResidentNatArithmetic.mulFunction.name →
                s.toList[i]? = some c₁ → ("Nat.mul").toList[i]? = some c₂ →
                c₁ ≠ '.' → c₂ ≠ '.' → c₁ ≠ c₂ → False := by
              intro d s i c₁ c₂ hDS hE h1 h2 hNd1 hNd2 hNe
              change ResidentNumeric.externalName d = ResidentNumeric.externalName `Nat.mul at hE
              rw [extName_str, extName_str] at hE
              injection hE with _ hStr
              have hC1 := extName_char_at d s i c₁ hDS h1 hNd1
              have hC2 := extName_char_at `Nat.mul "Nat.mul" i c₂ hMulStr h2 hNd2
              rw [hStr] at hC1; rw [hC1] at hC2; exact hNe (Option.some.inj hC2)
            rcases hList with h | h | h | h | h | h | h | h
            · exact h
            · rw [h] at hNameEq; exact (hSameC `Nat.pow "Nat.pow" 4 'p' 'm' (name_toString_nat "pow" (by decide) (by decide) (by decide +kernel)) hNameEq (by decide) (by decide) (by decide) (by decide) (by decide)).elim
            · rw [h] at hNameEq; exact (hSameC `Nat.land "Nat.land" 4 'l' 'm' (name_toString_nat "land" (by decide) (by decide) (by decide +kernel)) hNameEq (by decide) (by decide) (by decide) (by decide) (by decide)).elim
            · rw [h] at hNameEq; exact (hSameC `Nat.lor "Nat.lor" 4 'l' 'm' (name_toString_nat "lor" (by decide) (by decide) (by decide +kernel)) hNameEq (by decide) (by decide) (by decide) (by decide) (by decide)).elim
            · rw [h] at hNameEq; exact (hSameC `Nat.div "Nat.div" 4 'd' 'm' (name_toString_nat "div" (by decide) (by decide) (by decide +kernel)) hNameEq (by decide) (by decide) (by decide) (by decide) (by decide)).elim
            · rw [h] at hNameEq; exact (hSameC `Nat.mod "Nat.mod" 5 'o' 'u' (name_toString_nat "mod" (by decide) (by decide) (by decide +kernel)) hNameEq (by decide) (by decide) (by decide) (by decide) (by decide)).elim
            · rw [h] at hNameEq; exact (hSameC `Nat.shiftLeft "Nat.shiftLeft" 4 's' 'm' (name_toString_nat "shiftLeft" (by decide) (by decide) (by decide +kernel)) hNameEq (by decide) (by decide) (by decide) (by decide) (by decide)).elim
            · rw [h] at hNameEq; exact (hSameC `Int.mul "Int.mul" 0 'I' 'N' (name_toString_int "mul" (by decide) (by decide) (by decide +kernel)) hNameEq (by decide) (by decide) (by decide) (by decide) (by decide)).elim
          rwa [← hGEq]
        · have hF : (ResidentNatArithmetic.externalFunctions.filter fun function =>
              (ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
                m.imports.any (·.declaration? == some declaration)).any fun declaration =>
                ResidentNatArithmetic.externalName declaration == function.name).any
              (·.name == ResidentNatArithmetic.mulFunction.name) = false :=
            Bool.eq_false_iff.mpr hAlready
          simp only [hPresentContains, Bool.true_or, hF, Bool.not_false, Bool.and_true, ite_true]
          exact Array.mem_push_self ..
      · apply Array.mem_append_left
        apply Array.mem_append_right
        refine Array.mem_filter.mpr ⟨by simp [ResidentNatArithmetic.internalFunctions], ?_⟩
        simp only [ResidentNatArithmetic.mulGenericFunction, ResidentNatArithmetic.mulGenericName,
          ResidentNatMultiplication.function, beq_self_eq_true, hPresentContains, Bool.true_or,
          Bool.or_true, Bool.and_self]

/-- Once `.natArithmeticAvailable` removes `Nat.mod` from `imports`, the later
`.natModAvailable` step in `closedApplicationFamilySteps` is an exact no-op. -/
theorem natModAvailable_noop_of_no_import {m out : Fir.Wasm.Module}
    (hNoImp : m.imports.any (·.declaration? == some `Nat.mod) = false)
    (ok : applyStep false .natModAvailable m = .ok out) :
    out = m := by
  unfold applyStep at ok
  dsimp only at ok
  have run : ResidentNatMod.internalizeAvailable m false = .ok out := mapError_ok ok
  unfold ResidentNatMod.internalizeAvailable at run
  simp only [ResidentNatMod.declaration, hNoImp, Bool.false_eq_true, ite_false,
    pure, Except.pure, Except.ok.injEq] at run
  exact run.symm

end Shipping

/-! ## 3. Complete Talos Wasm execution refinement for `Nat.{mul,div,mod,pow}` -/

section Execution

open FirTalos.Linking.NatDecision (NatDecisionCoreInstalled CompareCoreInstalled
  terminatesWith_validateNatural terminatesWith_validateNatural_immediate
  terminatesWith_naturalCount terminatesWith_naturalLimb terminatesWith_naturalLimb_immediate
  terminatesWith_compare immediate_word_odd immediate_word_shr1 immediate_nat_limbs
  MagWordRel cmpCode)

open private incrementOnceFunction checkedImmediateBody heapBody objectParam oldCountLocal
  from Fir.Wasm.Emit.ResidentReferenceCount
open private callImmediateNaturalSum retypeKnownObjectResult immediateNaturalDifference
  checkedNaturalDifference retypeRawResult naturalArithmeticLocals objectResultLocals
  leftParam rightParam rawLocal savedScratchLocal objectResultLocal
  from Fir.Wasm.Emit.ResidentBigNumeric
open private immediateMulBody checkedMulBody callGenericMul immediateMod checkedModFallback
  callGenericDiv callGenericMod rightIsCanonicalZero validateInputs naturalCount naturalPart
  computePartCount addValues subValues compareValues releaseLocal incrementLocal
  replaceWithSum doubleLocal returnImmediate makeNaturalResult
  divFinish modFinish divLeadingBody divBitBody divPartBody genericDivBody genericDivStep
  powFinish replaceWithProduct powBitBody powPartBody
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private a b na nb count capacity raw out dead i j k x y carry sum cell
  returnOtherIfOne allocate initializePayload multiply
  from Fir.Wasm.Emit.ResidentNatMultiplication

/-- Canonical tagged-immediate `UInt32` encoding of a small natural `n`. -/
def encNat (n : Nat) : UInt32 := UInt32.ofNat (2 * n + 1)

private theorem maxImm_eq : maxImmediatePayload = 2147483647 := by decide
private theorem u32_size_eq : UInt32.size = 4294967296 := rfl
private theorem u64_size_eq : UInt64.size = 18446744073709551616 := rfl

theorem encNat_eq_encodeImmediate {n : Nat} (hn : n ≤ maxImmediatePayload) :
    encNat n = UInt32.ofNat (Word32.encodeImmediate n hn).value := by
  simp [encNat, Word32.encodeImmediate, Nat.mul_comm]

theorem encNat_odd {n : Nat} (hn : n ≤ maxImmediatePayload) :
    (1 : UInt32) &&& encNat n = 1 := by
  rw [encNat_eq_encodeImmediate hn]
  exact immediate_word_odd n hn

theorem encNat_and_one {n : Nat} (hn : n ≤ maxImmediatePayload) :
    encNat n &&& (1 : UInt32) = 1 := by
  rw [UInt32.and_comm]
  exact encNat_odd hn

theorem encNat_shr1 {n : Nat} (hn : n ≤ maxImmediatePayload) :
    encNat n >>> 1 = UInt32.ofNat n := by
  rw [encNat_eq_encodeImmediate hn]
  exact immediate_word_shr1 n hn

theorem encNat_shr1_mod32 {n : Nat} (hn : n ≤ maxImmediatePayload) :
    encNat n >>> ((1 : UInt32) % 32) = UInt32.ofNat n :=
  encNat_shr1 hn

theorem encNat_toNat {n : Nat} (hn : n ≤ maxImmediatePayload) :
    (encNat n).toNat = 2 * n + 1 := by
  unfold encNat
  have hLt : 2 * n + 1 < UInt32.size := by
    have hMax := maxImm_eq; have h32 := u32_size_eq; omega
  exact UInt32.toNat_ofNat_of_lt' hLt

theorem encNat_zero : encNat 0 = 1 := rfl
theorem encNat_one : encNat 1 = 3 := rfl

theorem encNat_eq_one_iff {n : Nat} (hn : n ≤ maxImmediatePayload) :
    encNat n = 1 ↔ n = 0 := by
  constructor
  · intro h
    have hN := congrArg UInt32.toNat h
    rw [encNat_toNat hn] at hN
    change 2 * n + 1 = 1 at hN
    omega
  · rintro rfl; rfl

theorem encNat_lt_iff {a b : Nat} (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload) :
    encNat a < encNat b ↔ a < b := by
  rw [UInt32.lt_iff_toNat_lt, encNat_toNat ha, encNat_toNat hb]
  omega

theorem encNat_sub_add_one {a b : Nat} (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload)
    (hGe : b ≤ a) :
    (1 : UInt32) + (encNat a - encNat b) = encNat (a - b) := by
  apply UInt32.toNat_inj.mp
  have hLe : encNat b ≤ encNat a := by
    rw [UInt32.le_iff_toNat_le, encNat_toNat ha, encNat_toNat hb]; omega
  have hSub : (encNat a - encNat b).toNat = 2 * (a - b) := by
    rw [UInt32.toNat_sub_of_le _ _ hLe, encNat_toNat ha, encNat_toNat hb]; omega
  have hSmall : a - b ≤ maxImmediatePayload := by omega
  have hLt : 1 + 2 * (a - b) < UInt32.size := by
    have hMax := maxImm_eq; have h32 := u32_size_eq; omega
  rw [UInt32.toNat_add, hSub, encNat_toNat hSmall]
  change (1 + 2 * (a - b)) % UInt32.size = 2 * (a - b) + 1
  rw [Nat.mod_eq_of_lt hLt]; omega

theorem NatWordRel.ofEnc {s : MemoryState} {n : Nat} (hn : n ≤ maxImmediatePayload) :
    NatWordRel s (encNat n) n := by
  rw [encNat_eq_encodeImmediate hn]
  exact NatWordRel.immediate n hn

private theorem ifTrue' {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ifFalse' {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- Decomposition of `FirTalos.instructions` over `++`. -/
theorem box_u64_eq_encNat {v : Nat} (hv : v ≤ maxImmediatePayload) :
    UInt32.ofNat ((UInt64.ofNat v <<< ((1 : UInt64) % 64) ||| 1).toNat % 2 ^ 32) = encNat v := by
  have hMax := maxImm_eq; have h32 := u32_size_eq; have h64 := u64_size_eq
  have hLt64 : v < UInt64.size := by omega
  have hShl : (UInt64.ofNat v <<< ((1 : UInt64) % 64)).toNat = 2 * v := by
    rw [show ((1 : UInt64) % 64) = 1 from rfl, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' hLt64]
    change (v <<< (1 % 64)) % UInt64.size = 2 * v
    rw [Nat.shiftLeft_eq]
    change (v * 2 ^ 1) % UInt64.size = 2 * v
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hOrNat : ∀ k : Nat, (2 * k) ||| 1 = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro idx
    cases idx with
    | zero =>
      simp only [Nat.testBit_zero]
      have h0 : (2 * k) % 2 = 0 := by omega
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      simp [h0, h1]
    | succ m =>
      rw [Nat.testBit_or]
      have hOne : (1 : Nat).testBit (m + 1) = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ≤ 2 ^ (m + 1) := by
          rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.pow_pos (by decide))
        have : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      rw [hOne, Bool.or_false]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have hDiv : (2 * k) / 2 = (2 * k + 1) / 2 := by omega
      rw [hDiv]
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_or, hShl]
  change (UInt32.ofNat (((2 * v) ||| 1) % 2 ^ 32)).toNat = (encNat v).toNat
  rw [hOrNat, Nat.mod_eq_of_lt (show 2 * v + 1 < 2 ^ 32 by omega),
    UInt32.toNat_ofNat_of_lt' (by omega), encNat_toNat hv]

private theorem instructions_append_ok {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {xs ys : List Fir.Wasm.Instruction} {out : Wasm.Program}
    (ok : FirTalos.instructions sm f labels (xs ++ ys) = .ok out) :
    ∃ px py, FirTalos.instructions sm f labels xs = .ok px ∧
      FirTalos.instructions sm f labels ys = .ok py ∧ out = px ++ py := by
  induction xs generalizing out with
  | nil => exact ⟨[], out, by simp [FirTalos.instructions, pure, Except.pure], ok, rfl⟩
  | cons x xs ih =>
    simp only [List.cons_append, FirTalos.instructions] at ok
    obtain ⟨px1, h1, rest⟩ := bind_ok_except ok
    obtain ⟨pxs, h2, hEq⟩ := bind_ok_except rest
    obtain ⟨pTail, py, hTail, hPy, rfl⟩ := ih h2
    simp only [pure, Except.pure, Except.ok.injEq] at hEq
    refine ⟨px1 :: pTail, py, ?_, hPy, ?_⟩
    · simp [FirTalos.instructions, h1, hTail, Bind.bind, Except.bind, pure, Except.pure]
    · rw [← hEq]; rfl

/-- Extract the adapted branches of a trailing `.ifElse` instruction from
successful `FirTalos.instructions` adaptation. -/
private theorem instructions_ifElse_singleton_ok {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {a b : List Fir.Wasm.Instruction} {out : Wasm.Program}
    (ok : FirTalos.instructions sm f labels [.ifElse a b] = .ok out) :
    ∃ pa pb, FirTalos.instructions sm f (none :: labels) a = .ok pa ∧
      FirTalos.instructions sm f (none :: labels) b = .ok pb ∧
      out = [.iff 0 0 pa pb] := by
  simp only [FirTalos.instructions, FirTalos.instruction] at ok
  obtain ⟨p1, h1, rest⟩ := bind_ok_except ok
  obtain ⟨pa, hA, r1⟩ := bind_ok_except h1
  obtain ⟨pb, hB, r2⟩ := bind_ok_except r1
  simp only [pure, Except.pure, Except.ok.injEq] at r2
  subst p1
  obtain ⟨pNil, hNil, hEq⟩ := bind_ok_except rest
  simp only [pure, Except.pure, Except.ok.injEq] at hNil hEq
  subst pNil
  exact ⟨pa, pb, hA, hB, by simpa using hEq.symm⟩

/-- Extract the adapted `elseSrc` branch from any successfully adapted function
whose body is `ResidentBigNumeric.withImmediateNaturalPair left right thenSrc elseSrc`. -/
private theorem withImmediateNaturalPair_else_ok {sm : Fir.Wasm.Module}
    {f : Fir.Wasm.Function} {tf : Wasm.Function}
    {left right : FVarId} {thenSrc elseSrc : List Fir.Wasm.Instruction}
    (adapted : FirTalos.function sm f = .ok tf)
    (shape : f.body = ResidentBigNumeric.withImmediateNaturalPair left right thenSrc elseSrc) :
    ∃ targetElse, FirTalos.instructions sm f [none] elseSrc = .ok targetElse := by
  unfold FirTalos.function at adapted
  obtain ⟨body, hBody, _⟩ := bind_ok_except adapted
  rw [shape] at hBody
  unfold ResidentBigNumeric.withImmediateNaturalPair at hBody
  obtain ⟨_, pIf, _, hIf, _⟩ := instructions_append_ok hBody
  obtain ⟨_, pb, _, hB, _⟩ := instructions_ifElse_singleton_ok hIf
  exact ⟨pb, hB⟩

/-- Bundled installation of the transitive helper closure needed to execute
`Nat.mul`, `Nat.div`, `Nat.mod`, and `Nat.pow` in a closed Talos module `n`
adapted from `sm : Fir.Wasm.Module`. Extends `NatDecisionCoreInstalled sm n`. -/
structure NatMulDivCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module)
    extends NatDecisionCoreInstalled sm n where
  makeNaturalIdx : Nat
  makeNaturalFn : Wasm.Function
  makeNaturalAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNaturalIdx
  makeNaturalAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeNaturalFn
  makeNaturalNotImport : n.imports[makeNaturalIdx]? = none
  makeNaturalInstalled : n.funcs[makeNaturalIdx - n.imports.length]? = some makeNaturalFn

  naturalSumIdx : Nat
  naturalSumFn : Wasm.Function
  naturalSumAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalSumName) = some naturalSumIdx
  naturalSumAdapted : FirTalos.function sm ResidentNumeric.naturalSumFunction = .ok naturalSumFn
  naturalSumNotImport : n.imports[naturalSumIdx]? = none
  naturalSumInstalled : n.funcs[naturalSumIdx - n.imports.length]? = some naturalSumFn

  natAddIdx : Nat
  natAddFn : Wasm.Function
  natAddAt : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.add)) = some natAddIdx
  natAddAdapted : FirTalos.function sm ResidentBigNumeric.natAddFunction = .ok natAddFn
  natAddNotImport : n.imports[natAddIdx]? = none
  natAddInstalled : n.funcs[natAddIdx - n.imports.length]? = some natAddFn

  natSubIdx : Nat
  natSubFn : Wasm.Function
  natSubAt : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.sub)) = some natSubIdx
  natSubAdapted : FirTalos.function sm ResidentBigNumeric.natSubFunction = .ok natSubFn
  natSubNotImport : n.imports[natSubIdx]? = none
  natSubInstalled : n.funcs[natSubIdx - n.imports.length]? = some natSubFn

  incOnceIdx : Nat
  incOnceFn : Wasm.Function
  incOnceAt : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incOnceIdx
  incOnceAdapted : FirTalos.function sm incrementOnceFunction = .ok incOnceFn
  incOnceNotImport : n.imports[incOnceIdx]? = none
  incOnceInstalled : n.funcs[incOnceIdx - n.imports.length]? = some incOnceFn

  decOnceIdx : Nat
  decOnceAt : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decOnceIdx

  mulGenericIdx : Nat
  mulGenericFn : Wasm.Function
  mulGenericAt : FirTalos.callIndex? sm (.declaration ResidentNatArithmetic.mulGenericName) = some mulGenericIdx
  mulGenericAdapted : FirTalos.function sm ResidentNatArithmetic.mulGenericFunction = .ok mulGenericFn
  mulGenericNotImport : n.imports[mulGenericIdx]? = none
  mulGenericInstalled : n.funcs[mulGenericIdx - n.imports.length]? = some mulGenericFn

  divGenericIdx : Nat
  divGenericFn : Wasm.Function
  divGenericAt : FirTalos.callIndex? sm (.declaration ResidentNatArithmetic.divGenericName) = some divGenericIdx
  divGenericAdapted : FirTalos.function sm ResidentNatArithmetic.divGenericFunction = .ok divGenericFn
  divGenericNotImport : n.imports[divGenericIdx]? = none
  divGenericInstalled : n.funcs[divGenericIdx - n.imports.length]? = some divGenericFn

  modGenericIdx : Nat
  modGenericFn : Wasm.Function
  modGenericAt : FirTalos.callIndex? sm (.declaration ResidentNatArithmetic.modGenericName) = some modGenericIdx
  modGenericAdapted : FirTalos.function sm ResidentNatArithmetic.modGenericFunction = .ok modGenericFn
  modGenericNotImport : n.imports[modGenericIdx]? = none
  modGenericInstalled : n.funcs[modGenericIdx - n.imports.length]? = some modGenericFn

  mulIdx : Nat
  mulFn : Wasm.Function
  mulAt : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) = some mulIdx
  mulAdapted : FirTalos.function sm ResidentNatArithmetic.mulFunction = .ok mulFn
  mulNotImport : n.imports[mulIdx]? = none
  mulInstalled : n.funcs[mulIdx - n.imports.length]? = some mulFn

  divIdx : Nat
  divFn : Wasm.Function
  divAt : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.div)) = some divIdx
  divAdapted : FirTalos.function sm ResidentNatArithmetic.divFunction = .ok divFn
  divNotImport : n.imports[divIdx]? = none
  divInstalled : n.funcs[divIdx - n.imports.length]? = some divFn

  modIdx : Nat
  modFn : Wasm.Function
  modAt : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mod)) = some modIdx
  modAdapted : FirTalos.function sm ResidentNatArithmetic.modFunction = .ok modFn
  modNotImport : n.imports[modIdx]? = none
  modInstalled : n.funcs[modIdx - n.imports.length]? = some modFn

  powIdx : Nat
  powFn : Wasm.Function
  powAt : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.pow)) = some powIdx
  powAdapted : FirTalos.function sm ResidentNatArithmetic.powFunction = .ok powFn
  powNotImport : n.imports[powIdx]? = none
  powInstalled : n.funcs[powIdx - n.imports.length]? = some powFn

def NatMulDivCoreInstalled.opIdx {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (core : NatMulDivCoreInstalled sm n) : NatMulDivOp → Nat
  | .mul => core.mulIdx
  | .div => core.divIdx
  | .mod => core.modIdx
  | .pow => core.powIdx

def NatMulDivCoreInstalled.opFn {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (core : NatMulDivCoreInstalled sm n) : NatMulDivOp → Wasm.Function
  | .mul => core.mulFn
  | .div => core.divFn
  | .mod => core.modFn
  | .pow => core.powFn

/-! ### 3a. Shared immediate sub-helpers (`incrementOnce`, `Nat.add`, `Nat.sub`) -/

/-- `fir_inc_once` on any tagged immediate word (`1 &&& word = 1`) is a no-op
that leaves the store completely unchanged. -/
theorem terminatesWith_incOnce_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {store : Wasm.Store host}
    {word : UInt32} {tail : List Value} (odd : (1 : UInt32) &&& word = 1) :
    TerminatesWith env n core.incOnceIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.incOnceAdapted
  have hElse : ∃ pElse, FirTalos.instructions sm incrementOnceFunction [none] (heapBody 1 true) = .ok pElse := by
    have had := core.incOnceAdapted
    unfold FirTalos.function at had
    obtain ⟨body, hB, _⟩ := bind_ok_except had
    change FirTalos.instructions sm incrementOnceFunction []
      ([.localGet ⟨`object⟩, .i32Const .uint32 1, .i32And] ++
        [.ifElse (checkedImmediateBody true) (heapBody 1 true)]) = .ok body at hB
    obtain ⟨_, pIf, _, hIf, _⟩ := instructions_append_ok hB
    obtain ⟨_, pb, _, hPb, _⟩ := instructions_ifElse_singleton_ok hIf
    exact ⟨pb, hPb⟩
  obtain ⟨pElse, hElse⟩ := hElse
  have hInstrs : FirTalos.instructions sm incrementOnceFunction [] incrementOnceFunction.body =
      .ok [.localGet 0, .const 1, .and, .iff 0 0 [.ret] pElse] := by
    have h0 : FirTalos.findFVar?
        [(objectParam, AbiKind.tobject), (oldCountLocal, AbiKind.uint32)]
        objectParam = some 0 := by decide
    have hElse' : FirTalos.instructions sm
        { name := ResidentReferenceCount.incrementOnceName
          params := #[(objectParam, AbiKind.tobject)]
          results := #[]
          locals := #[(oldCountLocal, AbiKind.uint32)]
          body := [.localGet objectParam, .i32Const .uint32 1, .i32And,
            .ifElse [.ret] (heapBody 1 true)] }
        [none] (heapBody 1 true) = .ok pElse := hElse
    simp [incrementOnceFunction, checkedImmediateBody, FirTalos.instructions, FirTalos.instruction,
      h0, hElse', Bind.bind, Except.bind, pure, Except.pure]
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.incOnceAdapted hInstrs
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.incOnceNotImport core.incOnceInstalled
  rw [hBody]
  have hP : core.incOnceFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : core.incOnceFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have hR : core.incOnceFn.results.length = 0 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [odd, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hP, hR, List.take_zero, List.nil_append,
    List.drop_succ_cons, List.drop_zero, and_self]

/-- `ResidentBigNumeric.natAddFunction` (`fir_big_ext_Nat_add`) on two tagged
immediate naturals whose sum fits in `maxImmediatePayload` returns `encNat (a + b)`
with store unchanged. -/
theorem terminatesWith_natAdd_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {store : Wasm.Store host}
    {a b : Nat} {tail : List Value} (hSum : a + b ≤ maxImmediatePayload) :
    TerminatesWith env n core.natAddIdx store
      (.i32 (encNat b) :: .i32 (encNat a) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (a + b)) :: tail) := by
  have ha : a ≤ maxImmediatePayload := by omega
  have hb : b ≤ maxImmediatePayload := by omega
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.natAddAdapted
  obtain ⟨pElse, hElse⟩ := withImmediateNaturalPair_else_ok core.natAddAdapted rfl
  let thenProg : Wasm.Program :=
    [.localGet 0, .const 1, .shrU, .const 0,
     .localGet 1, .const 1, .shrU, .const 0,
     .call core.naturalSumIdx, .extendUI32, .wrapI64, .ret]
  have hInstrs : FirTalos.instructions sm ResidentBigNumeric.natAddFunction []
      ResidentBigNumeric.natAddFunction.body =
      .ok (ResidentPrimitives.immediateNaturalPairDispatch 0 1 thenProg pElse) := by
    apply ResidentPrimitives.instructions_withImmediateNaturalPair (leftIndex := 0) (rightIndex := 1)
    · decide
    · decide
    · have h0 : FirTalos.findFVar?
          (ResidentBigNumeric.natAddFunction.params.toList ++
            ResidentBigNumeric.natAddFunction.locals.toList) leftParam = some 0 := by decide
      have h1 : FirTalos.findFVar?
          (ResidentBigNumeric.natAddFunction.params.toList ++
            ResidentBigNumeric.natAddFunction.locals.toList) rightParam = some 1 := by decide
      simp [callImmediateNaturalSum, ResidentBigNumeric.immediateNaturalPayload,
        retypeKnownObjectResult, thenProg, FirTalos.instructions, FirTalos.instruction,
        h0, h1, core.naturalSumAt, Bind.bind, Except.bind, pure, Except.pure]
    · exact hElse
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.natAddAdapted hInstrs
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.natAddNotImport core.natAddInstalled
  rw [hBody]
  have hP : core.natAddFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : core.natAddFn.locals.map Wasm.ValueType.zero = List.replicate 17 (.i32 0) := by
    rw [localsEq]; rfl
  have hR : core.natAddFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, ResidentPrimitives.immediateNaturalPairDispatch,
    ResidentPrimitives.immediateNaturalPairTest,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  have hOddA := encNat_odd ha
  have hOddB := encNat_odd hb
  have hAnd1 : ((1 : UInt32) &&& encNat b) &&& ((1 : UInt32) &&& encNat a) = 1 := by
    rw [hOddA, hOddB]; rfl
  rw [hAnd1, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  simp only [thenProg,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_shrU_cons]
  have hShrA := encNat_shr1_mod32 ha
  have hShrB := encNat_shr1_mod32 hb
  have hSumRun := ResidentNat.terminatesWith_naturalSumImmediate_of_adapted
    (env := env) (store := store) (tail := [])
    hSum core.naturalSumAdapted core.makeNaturalAt core.makeNaturalAdapted
    core.naturalSumNotImport core.naturalSumInstalled
    core.makeNaturalNotImport core.makeNaturalInstalled
  rw [hShrA, hShrB]
  apply Wasm.wp_call_tw (by simpa [List.append_nil] using hSumRun)
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, Wasm.wp_ret_cons,
    FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append]
  refine ⟨trivial, ?_⟩
  congr 2
  rw [← encNat_eq_encodeImmediate hSum]
  apply UInt32.toNat_inj.mp
  have hLt : (encNat (a + b)).toNat < UInt32.size := (encNat (a + b)).toBitVec.isLt
  have h32 := u32_size_eq; have h64 := u64_size_eq
  rw [UInt32.toNat_ofNat_of_lt' (by
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]; exact Nat.mod_lt _ (by decide))]
  rw [UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `ResidentBigNumeric.natSubFunction` (`fir_big_ext_Nat_sub`) on two tagged
immediate naturals returns `encNat (a - b)` with store unchanged (zero calls,
requires only `0 < store.mem.pages` for the address-0 scratch retype). -/
theorem terminatesWith_natSub_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {store : Wasm.Store host}
    {a b : Nat} {tail : List Value}
    (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload)
    (pagesPos : 0 < store.mem.pages) :
    TerminatesWith env n core.natSubIdx store
      (.i32 (encNat b) :: .i32 (encNat a) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (a - b)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.natSubAdapted
  obtain ⟨pElse, hElse⟩ := withImmediateNaturalPair_else_ok core.natSubAdapted rfl
  let thenProg : Wasm.Program :=
    [.localGet 0, .localGet 1, .ltU,
     .iff 0 0
       [.const 1, .localSet 2]
       [.localGet 0, .localGet 1, .sub, .const 1, .add, .localSet 2],
     .localGet 2] ++ ResidentNat.retypeRawObjectResultProgram 2 3 4
  have hInstrs : FirTalos.instructions sm ResidentBigNumeric.natSubFunction []
      ResidentBigNumeric.natSubFunction.body =
      .ok (ResidentPrimitives.immediateNaturalPairDispatch 0 1 thenProg pElse) := by
    apply ResidentPrimitives.instructions_withImmediateNaturalPair (leftIndex := 0) (rightIndex := 1)
    · decide
    · decide
    · have h0 : FirTalos.findFVar?
          (ResidentBigNumeric.natSubFunction.params.toList ++
            ResidentBigNumeric.natSubFunction.locals.toList) leftParam = some 0 := by decide
      have h1 : FirTalos.findFVar?
          (ResidentBigNumeric.natSubFunction.params.toList ++
            ResidentBigNumeric.natSubFunction.locals.toList) rightParam = some 1 := by decide
      have h2 : FirTalos.findFVar?
          (ResidentBigNumeric.natSubFunction.params.toList ++
            ResidentBigNumeric.natSubFunction.locals.toList) rawLocal = some 2 := by decide
      have h3 : FirTalos.findFVar?
          (ResidentBigNumeric.natSubFunction.params.toList ++
            ResidentBigNumeric.natSubFunction.locals.toList) savedScratchLocal = some 3 := by decide
      have h4 : FirTalos.findFVar?
          (ResidentBigNumeric.natSubFunction.params.toList ++
            ResidentBigNumeric.natSubFunction.locals.toList) objectResultLocal = some 4 := by decide
      simp [immediateNaturalDifference, retypeRawResult, ResidentNat.retypeRawObjectResultProgram,
        thenProg, FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4,
        Bind.bind, Except.bind, pure, Except.pure]
    · exact hElse
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.natSubAdapted hInstrs
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.natSubNotImport core.natSubInstalled
  rw [hBody]
  have hP : core.natSubFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : core.natSubFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
       .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : core.natSubFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, ResidentPrimitives.immediateNaturalPairDispatch,
    ResidentPrimitives.immediateNaturalPairTest,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  have hAnd1 : ((1 : UInt32) &&& encNat b) &&& ((1 : UInt32) &&& encNat a) = 1 := by
    rw [encNat_odd ha, encNat_odd hb]; rfl
  rw [hAnd1, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  have hAfterDiff : ∀ (Q : Wasm.Assertion host) (rawV : UInt32) (hRaw : rawV = encNat (a - b))
      (loc : Wasm.Locals),
      loc.values = [.i32 rawV] →
      loc.params.length + loc.locals.length = 19 →
      Q (.Return store [.i32 (encNat (a - b))]) →
      Wasm.wp n (ResidentNat.retypeRawObjectResultProgram 2 3 4) Q store loc env := by
    rintro Q rawV rfl loc hVals hLen hRet
    have hSetLen : ∀ {u u' : Wasm.Locals} {idx : Nat} {v : Value},
        u.set? idx v = some u' → u'.params.length + u'.locals.length = u.params.length + u.locals.length := by
      intro u u' idx v hS
      unfold Wasm.Locals.set? at hS
      split at hS
      · cases hS; simp
      · split at hS
        · cases hS; simp
        · cases hS
    obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { loc with values := [.i32 (encNat (a - b))] })
      (index := 2) (value := .i32 (encNat (a - b))) (by change 2 < loc.params.length + loc.locals.length; omega)
    have hL2Len : l2.params.length + l2.locals.length = 19 := by
      have := hSetLen hS2; simpa using this.trans hLen
    obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l2 with values := [.i32 (store.mem.read32 0)] })
      (index := 3) (value := .i32 (store.mem.read32 0)) (by change 3 < l2.params.length + l2.locals.length; omega)
    have hL3Len : l3.params.length + l3.locals.length = 19 := by
      have := hSetLen hS3; simpa using this.trans hL2Len
    obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l3 with values := [.i32 (encNat (a - b))] })
      (index := 4) (value := .i32 (encNat (a - b))) (by change 4 < l3.params.length + l3.locals.length; omega)
    have hLocEq : loc = { loc with values := [.i32 (encNat (a - b))] } := by
      cases loc; cases hVals; rfl
    rw [hLocEq]
    exact ResidentNat.wp_retypeRawObjectResultProgram (Q := Q)
      pagesPos (by decide) (by decide) hS2 hS3 hS4 hRet
  have hRetSub : FirTalos.Correctness.FunctionBodyPost core.natSubFn
      (.i32 (encNat b) :: .i32 (encNat a) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (a - b)) :: tail)
      (.Return store [.i32 (encNat (a - b))]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  simp only [thenProg, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hLt : a < b
  · have hLtU : encNat a < encNat b := (encNat_lt_iff ha hb).mpr hLt
    rw [ifTrue' hLtU, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, ↓reduceIte, List.set_cons_zero, Wasm.wp_nil, List.take_zero, List.drop_zero,
      List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero]
    exact hAfterDiff _ 1 (by rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hLt)]; rfl) _ rfl rfl hRetSub
  · have hNotLtU : ¬ encNat a < encNat b := fun h => hLt ((encNat_lt_iff ha hb).mp h)
    rw [ifFalse' hNotLtU, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_sub_cons, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_zero, Wasm.wp_nil,
      List.take_zero, List.drop_zero, List.nil_append]
    exact hAfterDiff _ _ (encNat_sub_add_one ha hb (Nat.le_of_not_lt hLt)) _ rfl rfl hRetSub

/-! ### 3b. `Nat.mul` (`mulFunction`, `mulGenericFunction`, and `mulCallSiteRewrite`) -/

/-- `ResidentNatArithmetic.mulFunction` (`fir_ext_Nat_mul`) on any two immediate
naturals whose product fits in `maxImmediatePayload` returns `encNat (x * y)`
with store unchanged. Automatically extracts the adapted fallback branch from
`core.mulAdapted` and delegates to `ConcreteResidentNatMul`. -/
theorem terminatesWith_mulFunction_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {store : Wasm.Store host}
    {x y : Nat} {tail : List Value}
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (hProd : x * y ≤ maxImmediatePayload)
    (pagesPos : 0 < store.mem.pages) :
    TerminatesWith env n core.mulIdx store
      (.i32 (encNat y) :: .i32 (encNat x) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (x * y)) :: tail) := by
  obtain ⟨srcFallback, hShape⟩ := ResidentNatMul.mulFunction_immediate_shape
  obtain ⟨tgtFallback, hFb⟩ := withImmediateNaturalPair_else_ok core.mulAdapted hShape
  have hX64 : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' (by
    have hMax := maxImm_eq; have h64 := u64_size_eq; omega)
  have hY64 : (UInt64.ofNat y).toNat = y := UInt64.toNat_ofNat_of_lt' (by
    have hMax := maxImm_eq; have h64 := u64_size_eq; omega)
  have hPair : ImmediateNaturalPairRel (Word32.encodeImmediate x hx) (Word32.encodeImmediate y hy)
      (.tagged (UInt64.ofNat x)) (.tagged (UInt64.ofNat y)) (UInt64.ofNat x) (UInt64.ofNat y) := {
    leftReferenceEq := rfl
    rightReferenceEq := rfl
    leftFits := by rw [hX64]; exact hx
    rightFits := by rw [hY64]; exact hy
    leftWordEq := by simp [hX64]
    rightWordEq := by simp [hY64] }
  have hProd64 : (UInt64.ofNat x).toNat * (UInt64.ofNat y).toNat ≤ maxImmediatePayload := by
    rw [hX64, hY64]; exact hProd
  have hRun := ResidentNatMul.terminatesWith_mulFunctionImmediate_tagged_of_adapted
    (env := env) (tail := tail)
    core.mulAdapted core.mulNotImport core.mulInstalled hShape core.makeNaturalAt hFb
    core.makeNaturalAdapted core.makeNaturalNotImport core.makeNaturalInstalled
    hPair hProd64 pagesPos
  have hResEq : ResidentNatMul.immediateProductWord hPair hProd64 = encNat (x * y) := by
    unfold ResidentNatMul.immediateProductWord
    rw [encNat_eq_encodeImmediate hProd]
    simp [hX64, hY64]
  rw [encNat_eq_encodeImmediate hx, encNat_eq_encodeImmediate hy]
  simpa [hResEq, List.cons_append, List.nil_append] using hRun

/-- `ResidentNatArithmetic.mulGenericFunction` (`fir_nat_mul_generic`) on ANY two
canonical naturals (immediate OR arbitrary-limb heap `BigNat`s!) where either
operand is zero returns `1` (`encNat 0`) with store completely unchanged. -/
theorem terminatesWith_mulGeneric_zero
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : NatWordRel s lw xv) (rRel : NatWordRel s rw yv)
    (hZero : xv = 0 ∨ yv = 0) :
    TerminatesWith env n core.mulGenericIdx store (.i32 rw :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 1 :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.mulGenericAdapted
  let mulGenPre : List Fir.Wasm.Instruction := [
    .localGet a, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet b, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet a, .i32Const .tobject 1, .i32Eq,
    .localGet b, .i32Const .tobject 1, .i32Eq, .i32Or,
    .ifElse [.i32Const .tobject 1, .ret] []]
  have hBodySplit : ∃ mulGenRest, ResidentNatArithmetic.mulGenericFunction.body =
      mulGenPre ++ mulGenRest := ⟨_, rfl⟩
  obtain ⟨mulGenRest, hSplit⟩ := hBodySplit
  have hTailOk : ∃ pRest, FirTalos.instructions sm ResidentNatArithmetic.mulGenericFunction []
      mulGenRest = .ok pRest := by
    have had := core.mulGenericAdapted
    unfold FirTalos.function at had
    obtain ⟨body, hB, _⟩ := bind_ok_except had
    rw [hSplit] at hB
    obtain ⟨_, pRest, _, hRest, _⟩ := instructions_append_ok hB
    exact ⟨pRest, hRest⟩
  obtain ⟨pRest, hRest⟩ := hTailOk
  have hInstrs : FirTalos.instructions sm ResidentNatArithmetic.mulGenericFunction []
      ResidentNatArithmetic.mulGenericFunction.body =
      .ok ([.localGet 0, .call core.validateNaturalIdx,
            .localGet 1, .call core.validateNaturalIdx,
            .localGet 0, .const 1, .eq,
            .localGet 1, .const 1, .eq, .or,
            .iff 0 0 [.const 1, .ret] []] ++ pRest) := by
    have h0 : FirTalos.findFVar?
        (ResidentNatArithmetic.mulGenericFunction.params.toList ++
          ResidentNatArithmetic.mulGenericFunction.locals.toList) a = some 0 := by decide
    have h1 : FirTalos.findFVar?
        (ResidentNatArithmetic.mulGenericFunction.params.toList ++
          ResidentNatArithmetic.mulGenericFunction.locals.toList) b = some 1 := by decide
    rw [hSplit]
    simp [mulGenPre, FirTalos.instructions, FirTalos.instruction, h0, h1,
      core.validateNaturalAt, hRest, Bind.bind, Except.bind, pure, Except.pure]
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.mulGenericAdapted hInstrs
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.mulGenericNotImport core.mulGenericInstalled
  rw [hBody]
  have hP : core.mulGenericFn.params.length = 2 := by rw [paramsEq]; rfl
  have hR : core.mulGenericFn.results.length = 1 := by rw [resultsEq]; rfl
  have hLoc0 : core.mulGenericFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
       .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i32 0] := by
    rw [localsEq]; rfl
  have hOrOne : (if lw = 1 then (1 : UInt32) else 0) ||| (if rw = 1 then 1 else 0) = 1 := by
    have hEq1 : ∀ {w : UInt32}, NatWordRel s w 0 → w = 1 := by
      intro w hw
      cases hw with
      | immediate _ _ => rfl
      | heap addr _ hdr adm =>
        have hZero := adm.topLimb
        have hLimbs : naturalLimbs 0 = [0] := immediate_nat_limbs 0 (Nat.zero_le _)
        have hLen : (naturalLimbs 0).length = 1 := by rw [hLimbs]; rfl
        rw [adm.limbCount, hLen] at hZero
        have hAt0 : (naturalLimbs 0)[0]? = some 0 := by rw [hLimbs]; rfl
        obtain ⟨top, hTop, hNe0, _⟩ := hZero
        rw [Nat.sub_self, hAt0] at hTop
        cases hTop; exact (hNe0 rfl).elim
    rcases hZero with rfl | rfl
    · have hl1 := hEq1 lRel
      rw [hl1, ifTrue' rfl]; by_cases h : rw = 1 <;> simp [h]
    · have hr1 := hEq1 rRel
      rw [hr1, ifTrue' rfl]; by_cases h : lw = 1 <;> simp [h]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hLoc0,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural core.toNatDecisionCoreInstalled memRel lRel)
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural core.toNatDecisionCoreInstalled memRel rRel)
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_or_cons]
  apply Wasm.wp_iff_cons rfl
  rw [hOrOne, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hP, hR, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, and_self]

/-- Adapted Talos program for `ResidentNatArithmetic.mulCallSiteRewrite` (inline
tagged-pair fast path for `Nat.mul`, falling back to `fallbackIdx = fir_ext_Nat_mul`). -/
def mulCallSiteProgram (fallbackIdx leftIdx rightIdx prodIdx resIdx : Nat) : Wasm.Program := [
  .localSet rightIdx,
  .localSet leftIdx,
  .localGet leftIdx, .const 1, .and,
  .localGet rightIdx, .const 1, .and,
  .and,
  .iff 0 0
    [.localGet leftIdx, .const 1, .shrU, .extendUI32,
     .localGet rightIdx, .const 1, .shrU, .extendUI32,
     .mulI64, .localSet prodIdx,
     .localGet prodIdx, .constI64 2147483648, .ltUI64,
     .iff 0 0
       [.localGet prodIdx, .constI64 1, .shlI64, .constI64 1, .orI64,
        .wrapI64, .localSet resIdx]
       [.localGet leftIdx, .localGet rightIdx, .call fallbackIdx, .localSet resIdx]]
    [.localGet leftIdx, .localGet rightIdx, .call fallbackIdx, .localSet resIdx],
  .localGet resIdx]

/-- The inline `Nat.mul` call-site fast path (`mulCallSiteProgram`) on any two
immediate naturals with `x * y ≤ maxImmediatePayload` computes `encNat (x * y)`
with **zero helper calls** and leaves the store completely unchanged. -/
theorem wp_mulCallSite_fast
    {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host} {Q : Wasm.Assertion host}
    {fallbackIdx leftIdx rightIdx prodIdx resIdx : Nat}
    {loc l1 l2 l3 l4 : Wasm.Locals} {x y : Nat} {tail : List Value}
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (hProd : x * y ≤ maxImmediatePayload)
    (hNeLR : leftIdx ≠ rightIdx) (hNeLP : leftIdx ≠ prodIdx) (hNeRP : rightIdx ≠ prodIdx)
    (hVals : loc.values = .i32 (encNat y) :: .i32 (encNat x) :: tail)
    (hSetR : loc.set? rightIdx (.i32 (encNat y)) = some l1)
    (hSetL : ({ l1 with values := .i32 (encNat x) :: tail }).set? leftIdx (.i32 (encNat x)) = some l2)
    (hSetP : ({ l2 with values := .i64 (UInt64.ofNat (x * y)) :: tail }).set? prodIdx
      (.i64 (UInt64.ofNat (x * y))) = some l3)
    (hSetRes : ({ l3 with values := .i32 (encNat (x * y)) :: tail }).set? resIdx
      (.i32 (encNat (x * y))) = some l4)
    (hPost : Q (.Fallthrough store { l4 with values := .i32 (encNat (x * y)) :: tail })) :
    Wasm.wp n (mulCallSiteProgram fallbackIdx leftIdx rightIdx prodIdx resIdx) Q store loc env := by
  have u1 := FirTalos.Correctness.localUpdate_of_set? hSetR
  have u2 := FirTalos.Correctness.localUpdate_of_set? hSetL
  have u3 := FirTalos.Correctness.localUpdate_of_set? hSetP
  have u4 := FirTalos.Correctness.localUpdate_of_set? hSetRes
  have hGetL2 : l2.get leftIdx = some (.i32 (encNat x)) := u2.1
  have hGetR2 : l2.get rightIdx = some (.i32 (encNat y)) := by
    rw [u2.2 hNeLR.symm]; exact u1.1
  have hGetP3 : l3.get prodIdx = some (.i64 (UInt64.ofNat (x * y))) := u3.1
  have hGetRes4 : l4.get resIdx = some (.i32 (encNat (x * y))) := u4.1
  have hLtX32 : x < UInt32.size := by have hMax := maxImm_eq; have h32 := u32_size_eq; omega
  have hLtY32 : y < UInt32.size := by have hMax := maxImm_eq; have h32 := u32_size_eq; omega
  have hLtP64 : x * y < UInt64.size := by have hMax := maxImm_eq; have h64 := u64_size_eq; omega
  have hMul64 : UInt64.ofNat (UInt32.ofNat x).toNat * UInt64.ofNat (UInt32.ofNat y).toNat =
      UInt64.ofNat (x * y) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, UInt32.toNat_ofNat_of_lt' hLtX32, UInt32.toNat_ofNat_of_lt' hLtY32,
      UInt64.toNat_ofNat_of_lt' (by have hMax := maxImm_eq; have h64 := u64_size_eq; omega),
      UInt64.toNat_ofNat_of_lt' (by have hMax := maxImm_eq; have h64 := u64_size_eq; omega),
      UInt64.toNat_ofNat_of_lt' hLtP64, Nat.mod_eq_of_lt hLtP64]
  have hLtBound : UInt64.ofNat (x * y) < (2147483648 : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hLtP64]
    have hMax := maxImm_eq
    change x * y < 2147483648; omega
  have hBox : UInt32.ofNat ((UInt64.ofNat (x * y) <<< ((1 : UInt64) % 64) ||| 1).toNat % 2 ^ 32) =
      encNat (x * y) :=
    box_u64_eq_encNat hProd
  have hGetWith : ∀ {u : Wasm.Locals} {idx : Nat} {vs : List Value},
      ({ u with values := vs } : Wasm.Locals).get idx = u.get idx := fun {_ _ _} => rfl
  have _ := hNeLP; have _ := hNeRP
  unfold mulCallSiteProgram
  cases loc with
  | mk ps ls vs =>
    simp only at hVals; subst hVals
    simp only [Wasm.wp_localSet_cons, hSetR, hSetL]
    simp only [Wasm.wp_localGet_cons, hGetWith, hGetL2, hGetR2, Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    have hAnd1 : ((1 : UInt32) &&& encNat y) &&& ((1 : UInt32) &&& encNat x) = 1 := by
      rw [encNat_odd hx, encNat_odd hy]; rfl
    rw [hAnd1, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hGetWith, hGetL2, hGetR2, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
      encNat_shr1_mod32 hx, encNat_shr1_mod32 hy, Wasm.wp_extendUI32_cons, Wasm.wp_mulI64_cons, hMul64,
      Wasm.wp_localSet_cons, hSetP]
    simp only [hGetP3, Wasm.wp_constI64_cons, Wasm.wp_ltUI64_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue' hLtBound, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hGetWith, hGetP3, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
      Wasm.wp_orI64_cons, Wasm.wp_wrapI64_cons, hBox, Wasm.wp_localSet_cons, hSetRes]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, hGetWith, hGetRes4]
    exact hPost

/-! ### 3c. `Nat.mod` (`modFunction`, `modGenericFunction`, and `modCallSiteRewrite`) -/

/-- `ResidentNatArithmetic.modFunction` (`fir_ext_Nat_mod`) on ALL pairs of
immediate naturals (`y = 0` AND `y > 0`) returns `encNat (x % y)` with store
unchanged. Automatically extracts the adapted fallback branch from `core.modAdapted`
and delegates to `ConcreteResidentNat.terminatesWith_modFunctionImmediate_of_adapted`. -/
theorem terminatesWith_modFunction_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {store : Wasm.Store host}
    {x y : Nat} {tail : List Value}
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (pagesPos : 0 < store.mem.pages) :
    TerminatesWith env n core.modIdx store
      (.i32 (encNat y) :: .i32 (encNat x) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (x % y)) :: tail) := by
  have hShape : ResidentNatArithmetic.modFunction.body =
      ResidentBigNumeric.withImmediateNaturalPair
        ResidentNatArithmetic.modFunction.params[0]!.1
        ResidentNatArithmetic.modFunction.params[1]!.1
        (ResidentNat.immediateModSource
          ResidentNatArithmetic.modFunction.params[0]!.1
          ResidentNatArithmetic.modFunction.params[1]!.1
          ResidentNatArithmetic.modFunction.locals[0]!.1
          ResidentNatArithmetic.modFunction.locals[1]!.1
          ResidentNatArithmetic.modFunction.locals[2]!.1)
        checkedModFallback := rfl
  obtain ⟨tgtFallback, hFb⟩ := withImmediateNaturalPair_else_ok core.modAdapted hShape
  have hLtX : x < UInt64.size := by have hMax := maxImm_eq; have h64 := u64_size_eq; omega
  have hLtY : y < UInt64.size := by have hMax := maxImm_eq; have h64 := u64_size_eq; omega
  have hX64 : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' hLtX
  have hY64 : (UInt64.ofNat y).toNat = y := UInt64.toNat_ofNat_of_lt' hLtY
  have hPair : ImmediateNaturalPairRel (Word32.encodeImmediate x hx) (Word32.encodeImmediate y hy)
      (.tagged (UInt64.ofNat x)) (.tagged (UInt64.ofNat y)) (UInt64.ofNat x) (UInt64.ofNat y) := {
    leftReferenceEq := rfl
    rightReferenceEq := rfl
    leftFits := by rw [hX64]; exact hx
    rightFits := by rw [hY64]; exact hy
    leftWordEq := by simp [hX64]
    rightWordEq := by simp [hY64] }
  have hRun := ResidentNat.terminatesWith_modFunctionImmediate_of_adapted
    (env := env) (tail := tail)
    core.modAdapted core.modNotImport core.modInstalled hShape core.makeNaturalAt hFb
    core.makeNaturalNotImport core.makeNaturalAdapted core.makeNaturalInstalled
    hPair pagesPos
  have hModFits : x % y ≤ maxImmediatePayload :=
    Nat.le_trans (Nat.mod_le x y) hx
  have hResEq : ResidentNat.immediateRemainderWord hPair = encNat (x % y) := by
    unfold ResidentNat.immediateRemainderWord
    rw [encNat_eq_encodeImmediate hModFits]
    simp [hX64, hY64]
  rw [encNat_eq_encodeImmediate hx, encNat_eq_encodeImmediate hy]
  simpa [hResEq, List.cons_append, List.nil_append] using hRun

/-- Adapted Talos program for `ResidentNatArithmetic.modCallSiteRewrite` (inline
tagged-pair fast path for `Nat.mod`, falling back to `fallbackIdx = fir_ext_Nat_mod`). -/
def modCallSiteProgram (fallbackIdx leftIdx rightIdx leftPayIdx rightPayIdx resIdx : Nat) :
    Wasm.Program := [
  .localSet rightIdx,
  .localSet leftIdx,
  .localGet leftIdx, .const 1, .and,
  .localGet rightIdx, .const 1, .and,
  .and,
  .iff 0 0
    [.localGet rightIdx, .const 1, .shrU, .localSet rightPayIdx,
     .localGet rightPayIdx, .eqz,
     .iff 0 0
       [.localGet leftIdx, .localSet resIdx]
       [.localGet leftIdx, .const 1, .shrU, .localSet leftPayIdx,
        .localGet leftPayIdx, .localGet rightPayIdx, .remU,
        .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64,
        .wrapI64, .localSet resIdx]]
    [.localGet leftIdx, .localGet rightIdx, .call fallbackIdx, .localSet resIdx],
  .localGet resIdx]

/-- The inline `Nat.mod` call-site fast path (`modCallSiteProgram`) on ANY two
immediate naturals (`y = 0` AND `y > 0`) computes `encNat (x % y)` with **zero
helper calls** and leaves the store completely unchanged. -/
theorem wp_modCallSite_fast
    {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host} {Q : Wasm.Assertion host}
    {fallbackIdx leftIdx rightIdx leftPayIdx rightPayIdx resIdx : Nat}
    {loc l1 l2 l3 l4 l5 : Wasm.Locals} {x y : Nat} {tail : List Value}
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (hNeLR : leftIdx ≠ rightIdx) (hNeLRP : leftIdx ≠ rightPayIdx)
    (hNeLPL : leftPayIdx ≠ rightPayIdx)
    (hVals : loc.values = .i32 (encNat y) :: .i32 (encNat x) :: tail)
    (hSetR : loc.set? rightIdx (.i32 (encNat y)) = some l1)
    (hSetL : ({ l1 with values := .i32 (encNat x) :: tail }).set? leftIdx (.i32 (encNat x)) = some l2)
    (hSetRP : ({ l2 with values := .i32 (UInt32.ofNat y) :: tail }).set? rightPayIdx (.i32 (UInt32.ofNat y)) = some l3)
    (hSetLP : y ≠ 0 → ({ l3 with values := .i32 (UInt32.ofNat x) :: tail }).set? leftPayIdx (.i32 (UInt32.ofNat x)) = some l4)
    (hSetResZ : y = 0 → ({ l3 with values := .i32 (encNat x) :: tail }).set? resIdx (.i32 (encNat x)) = some l5)
    (hSetResNZ : y ≠ 0 → ({ l4 with values := .i32 (encNat (x % y)) :: tail }).set? resIdx (.i32 (encNat (x % y))) = some l5)
    (hPost : Q (.Fallthrough store { l5 with values := .i32 (encNat (x % y)) :: tail })) :
    Wasm.wp n (modCallSiteProgram fallbackIdx leftIdx rightIdx leftPayIdx rightPayIdx resIdx) Q store loc env := by
  have u1 := FirTalos.Correctness.localUpdate_of_set? hSetR
  have u2 := FirTalos.Correctness.localUpdate_of_set? hSetL
  have u3 := FirTalos.Correctness.localUpdate_of_set? hSetRP
  have hGetL2 : l2.get leftIdx = some (.i32 (encNat x)) := u2.1
  have hGetR2 : l2.get rightIdx = some (.i32 (encNat y)) := by
    rw [u2.2 hNeLR.symm]; exact u1.1
  have hGetRP3 : l3.get rightPayIdx = some (.i32 (UInt32.ofNat y)) := u3.1
  have hGetL3 : l3.get leftIdx = some (.i32 (encNat x)) := by
    rw [u3.2 hNeLRP]; exact hGetL2
  have hLtX32 : x < UInt32.size := by have hMax := maxImm_eq; have h32 := u32_size_eq; omega
  have hLtY32 : y < UInt32.size := by have hMax := maxImm_eq; have h32 := u32_size_eq; omega
  have hGetWith : ∀ {u : Wasm.Locals} {idx : Nat} {vs : List Value},
      ({ u with values := vs } : Wasm.Locals).get idx = u.get idx := fun {_ _ _} => rfl
  unfold modCallSiteProgram
  cases loc with
  | mk ps ls vs =>
    simp only at hVals; subst hVals
    simp only [Wasm.wp_localSet_cons, hSetR, hSetL]
    simp only [Wasm.wp_localGet_cons, hGetWith, hGetL2, hGetR2, Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    have hAnd1 : ((1 : UInt32) &&& encNat y) &&& ((1 : UInt32) &&& encNat x) = 1 := by
      rw [encNat_odd hx, encNat_odd hy]; rfl
    rw [hAnd1, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hGetWith, hGetR2, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
      encNat_shr1_mod32 hy, Wasm.wp_localSet_cons, hSetRP]
    simp only [hGetRP3, Wasm.wp_eqz_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hy0 : y = 0
    · subst hy0
      rw [ifTrue' (by decide : UInt32.ofNat 0 = 0), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      have hRes := hSetResZ rfl
      have u5 := FirTalos.Correctness.localUpdate_of_set? hRes
      simp only [Wasm.wp_localGet_cons, hGetWith, hGetL3, Wasm.wp_localSet_cons, hRes,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, u5.1]
      simpa [Nat.mod_zero] using hPost
    · have hNe0 : UInt32.ofNat y ≠ 0 := by
        intro h; apply hy0
        have hN := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' hLtY32] at hN; exact hN
      rw [ifFalse' hNe0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hLP := hSetLP hy0
      have u4 := FirTalos.Correctness.localUpdate_of_set? hLP
      have hGetRP4 : l4.get rightPayIdx = some (.i32 (UInt32.ofNat y)) := by
        rw [u4.2 hNeLPL.symm]; exact hGetRP3
      have hRemEq : UInt32.ofNat x % UInt32.ofNat y = UInt32.ofNat (x % y) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_mod, UInt32.toNat_ofNat_of_lt' hLtX32, UInt32.toNat_ofNat_of_lt' hLtY32,
          UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.mod_le x y) hLtX32)]
      have hModFits : x % y ≤ maxImmediatePayload := Nat.le_trans (Nat.mod_le x y) hx
      have hBox : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat (x % y)).toNat <<< ((1 : UInt64) % 64) ||| 1).toNat % 2 ^ 32) =
          encNat (x % y) := by
        rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.mod_le x y) hLtX32)]
        exact box_u64_eq_encNat hModFits
      have hRes := hSetResNZ hy0
      have u5 := FirTalos.Correctness.localUpdate_of_set? hRes
      simp only [Wasm.wp_localGet_cons, hGetWith, hGetL3, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
        encNat_shr1_mod32 hx, Wasm.wp_localSet_cons, hLP]
      simp only [hGetWith, u4.1, hGetRP4, Wasm.wp_remU_cons, hNe0, ↓reduceIte,
        hRemEq, Wasm.wp_extendUI32_cons, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
        Wasm.wp_orI64_cons, Wasm.wp_wrapI64_cons, hBox, Wasm.wp_localSet_cons, hRes,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, u5.1]
      exact hPost

end Execution

/-! ### 3d & 3e. Complete loop execution proofs for `Nat.div` and `Nat.pow` -/

section ExecutionDivPow

open FirTalos.Linking.NatDecision (NatDecisionCoreInstalled CompareCoreInstalled
  terminatesWith_validateNatural terminatesWith_validateNatural_immediate
  terminatesWith_naturalCount terminatesWith_naturalLimb terminatesWith_naturalLimb_immediate
  terminatesWith_compare immediate_word_odd immediate_word_shr1 immediate_nat_limbs
  MagWordRel cmpCode)

open private checkedDecrementLocalCalls from Fir.Wasm.Emit.ResidentRelease

open private leftParam rightParam resultParam leftCountLocal rightCountLocal
  partCountLocal partIndexLocal bitIndexLocal wordLocal maskLocal
  remainderLocal quotientLocal temporaryLocal comparisonLocal resultLocal factorLocal
  divPartLoop divLeadingLoop divBitLoop powPartLoop powBitLoop
  validateInputs naturalCount naturalPart computePartCount addValues subValues compareValues
  releaseLocal incrementLocal replaceWithSum doubleLocal returnImmediate
  callGenericDiv rightIsCanonicalZero divFinish divLeadingBody divBitBody divPartBody
  genericDivBody genericDivStep powFinish replaceWithProduct powBitBody powPartBody
  from Fir.Wasm.Emit.ResidentNatArithmetic

/-- Bit-mask arithmetic: for `k ≤ 31` and `x < 2^32`, `(UInt32.ofNat x &&& UInt32.ofNat (2^k)) = 0`
iff `(x / 2^k) % 2 = 0`. -/
private theorem u32_and_pow2_eq_zero_iff {x k : Nat} (hx : x < UInt32.size) (hk : k < 32) :
    (UInt32.ofNat x &&& UInt32.ofNat (2 ^ k) = 0) ↔ (x / 2 ^ k) % 2 = 0 := by
  have hPowLt : 2 ^ k < UInt32.size := by
    have h32 := u32_size_eq
    have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hAndToNat : (UInt32.ofNat x &&& UInt32.ofNat (2 ^ k)).toNat = x &&& (2 ^ k) := by
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hx, UInt32.toNat_ofNat_of_lt' hPowLt]
  have hBit : x &&& (2 ^ k) = if (x / 2 ^ k) % 2 = 1 then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hEq : k = i
    · subst hEq
      simp only [decide_true, Bool.and_true]
      have hTb : x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rfl
      by_cases hOdd : (x / 2 ^ k) % 2 = 1
      · simp [hTb, hOdd]
      · simp [hTb, hOdd]
    · simp only [decide_eq_false hEq, Bool.and_false]
      split
      · simp [Nat.testBit_two_pow, decide_eq_false hEq]
      · simp
  constructor
  · intro h
    have h0 := congrArg UInt32.toNat h
    rw [hAndToNat, hBit] at h0
    change (if (x / 2 ^ k) % 2 = 1 then 2 ^ k else 0) = 0 at h0
    have hPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    by_cases h1 : (x / 2 ^ k) % 2 = 1
    · rw [ifTrue' h1] at h0; omega
    · omega
  · intro h0
    apply UInt32.toNat_inj.mp
    rw [hAndToNat, hBit]
    have hNe1 : (x / 2 ^ k) % 2 ≠ 1 := by omega
    rw [ifFalse' hNe1]; rfl

private theorem u32_pow2_ne_zero {k : Nat} (hk : k < 32) : UInt32.ofNat (2 ^ k) ≠ 0 := by
  intro h
  have h32 := u32_size_eq
  have hPowLt : 2 ^ k < UInt32.size := by
    have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hN := congrArg UInt32.toNat h
  rw [UInt32.toNat_ofNat_of_lt' hPowLt] at hN
  have : 0 < 2 ^ k := Nat.pow_pos (by decide)
  change 2 ^ k = 0 at hN; omega

private theorem u32_pow2_shr1 {k : Nat} (hk : k < 31) :
    UInt32.ofNat (2 ^ (k + 1)) >>> ((1 : UInt32) % 32) = UInt32.ofNat (2 ^ k) := by
  apply UInt32.toNat_inj.mp
  have h32 := u32_size_eq
  have hLt1 : 2 ^ (k + 1) < UInt32.size := by
    have : 2 ^ (k + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hLt0 : 2 ^ k < UInt32.size := by
    have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [show ((1 : UInt32) % 32) = 1 from rfl, UInt32.toNat_shiftRight,
    UInt32.toNat_ofNat_of_lt' hLt1, UInt32.toNat_ofNat_of_lt' hLt0]
  change (2 ^ (k + 1)) >>> (1 % 32) = 2 ^ k
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ]
  simp

private theorem u32_one_shr1 : (UInt32.ofNat (2 ^ 0)) >>> ((1 : UInt32) % 32) = 0 := by decide

/-- Helper for `checkedDecrementLocal idx` when local `idx` holds an immediate
tagged word `encNat v`: takes the empty `[]` branch with zero calls. -/
private def decCheckedProg (idx decOnceIdx : Nat) : Wasm.Program :=
  [.localGet idx, .const 1, .and, .iff 0 0 []
    [.localGet idx, .const 0, .eq, .iff 0 0 [] [.localGet idx, .const 1, .call decOnceIdx]]]

private theorem wp_decChecked_immediate
    {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host} {Q : Wasm.Assertion host}
    {idx decOnceIdx : Nat} {loc : Wasm.Locals} {v : Nat} {rest : Wasm.Program}
    (hv : v ≤ maxImmediatePayload)
    (hGet : loc.get idx = some (.i32 (encNat v)))
    (hCont : Wasm.wp n rest Q store loc env) :
    Wasm.wp n (decCheckedProg idx decOnceIdx ++ rest) Q store loc env := by
  unfold decCheckedProg
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGet,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [encNat_odd hv, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  exact hCont

/-! ### 3d. `Nat.div` (`divFunction` + `divGenericFunction`) -/

/-- Talos program for `ResidentNatArithmetic.divFunction`. -/
private def divProgram (valIdx divGenIdx : Nat) : Wasm.Program := [
  .localGet 0, .call valIdx,
  .localGet 1, .call valIdx,
  .localGet 1, .const 1, .eq,
  .iff 0 0 [.const 1, .ret] [.localGet 0, .localGet 1, .call divGenIdx, .ret]]

private theorem instructions_divFunction {sm : Fir.Wasm.Module} {valIdx divGenIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valIdx)
    (hDivG : FirTalos.callIndex? sm (.declaration ResidentNatArithmetic.divGenericName) = some divGenIdx) :
    FirTalos.instructions sm ResidentNatArithmetic.divFunction []
      ResidentNatArithmetic.divFunction.body = .ok (divProgram valIdx divGenIdx) := by
  have h0 : FirTalos.findFVar?
      [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar?
      [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject)] rightParam = some 1 := by decide
  simp [ResidentNatArithmetic.divFunction, validateInputs, rightIsCanonicalZero,
    returnImmediate, callGenericDiv, divProgram, FirTalos.instructions, FirTalos.instruction,
    h0, h1, hVal, hDivG, Bind.bind, Except.bind, pure, Except.pure]

/-- `ResidentNatArithmetic.divFunction` (`fir_ext_Nat_div`) on ANY canonical
dividend `NatWordRel s lw x` (immediate OR arbitrary-limb heap `BigNat`!) with
zero divisor (`1 = encNat 0`) returns `1` (`encNat 0`) with store unchanged. -/
theorem terminatesWith_divFunction_zeroDivisor
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {lw : UInt32} {xv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (lRel : NatWordRel s lw xv) :
    TerminatesWith env n core.divIdx store (.i32 1 :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 1 :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.divAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.divAdapted
    (instructions_divFunction core.validateNaturalAt core.divGenericAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.divNotImport core.divInstalled
  rw [hBody]
  have hP : core.divFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : core.divFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : core.divFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, divProgram, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural core.toNatDecisionCoreInstalled memRel lRel)
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (by decide))
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hP, hR, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, and_self]

/-- Adapted Talos program for `divGenericFunction` (`fir_nat_div_generic`).
Local indices: `0=left`, `1=right`, `2=leftCount`, `3=partCount`, `4=partIndex`,
`5=word`, `6=mask`, `7=remainder`, `8=quotient`, `9=one(3)`, `10=temp`, `11=cmp`. -/
private def divFinishProg (decIdx : Nat) : Wasm.Program :=
  decCheckedProg 7 decIdx ++ [.localGet 8, .ret]

private def divLeadingProg (decIdx : Nat) : Wasm.Program := [
  .localGet 5, .localGet 6, .and, .const 0, .eq,
  .iff 0 0
    ([.localGet 6, .const 1, .shrU, .localSet 6,
      .localGet 6, .const 0, .eq,
      .iff 0 0 (divFinishProg decIdx) [],
      .br 1])
    []]

private def divStepProg (addIdx subIdx cmpIdx decIdx : Nat) : Wasm.Program :=
  [.localGet 7, .localGet 7, .call addIdx, .localSet 10] ++
  decCheckedProg 7 decIdx ++
  [.localGet 10, .localSet 7,
   .localGet 5, .localGet 6, .and, .const 0, .eq,
   .iff 0 0 []
     ([.localGet 7, .localGet 9, .call addIdx, .localSet 10] ++
      decCheckedProg 7 decIdx ++
      [.localGet 10, .localSet 7]),
   .localGet 8, .localGet 8, .call addIdx, .localSet 10] ++
  decCheckedProg 8 decIdx ++
  [.localGet 10, .localSet 8,
   .localGet 7, .const 0, .localGet 1, .const 0, .call cmpIdx, .localSet 11,
   .localGet 11, .const 1, .eq,
   .iff 0 0 []
     ([.localGet 7, .localGet 1, .call subIdx, .localSet 10] ++
      decCheckedProg 7 decIdx ++
      [.localGet 10, .localSet 7,
       .localGet 8, .localGet 9, .call addIdx, .localSet 10] ++
      decCheckedProg 8 decIdx ++
      [.localGet 10, .localSet 8]),
   .localGet 6, .const 1, .shrU, .localSet 6]

private def divBitProg (addIdx subIdx cmpIdx decIdx : Nat) : Wasm.Program :=
  [.localGet 6, .const 0, .eq, .iff 0 0 [.br 2] []] ++
  divStepProg addIdx subIdx cmpIdx decIdx ++ [.br 0]

private def divPartProg (lowIdx highIdx addIdx subIdx cmpIdx decIdx : Nat) : Wasm.Program :=
  [.localGet 4, .const 0, .eq, .iff 0 0 (divFinishProg decIdx) [],
   .localGet 4, .const 1, .sub, .localSet 4,
   .localGet 4, .const 1, .and,
   .iff 0 0
     [.localGet 0, .localGet 4, .const 1, .shrU, .call highIdx, .localSet 5]
     [.localGet 0, .localGet 4, .const 1, .shrU, .call lowIdx, .localSet 5],
   .const 2147483648, .localSet 6,
   .localGet 4, .const 1, .add, .localGet 3, .eq,
   .iff 0 0 [.loop 0 0 (divLeadingProg decIdx)] [],
   .loop 0 0 (divBitProg addIdx subIdx cmpIdx decIdx)]

private def divGenericProgram (valIdx cntIdx lowIdx highIdx addIdx subIdx cmpIdx decIdx : Nat) :
    Wasm.Program := [
  .localGet 0, .call valIdx,
  .localGet 1, .call valIdx,
  .localGet 0, .call cntIdx, .localSet 2,
  .const 1, .localSet 7,
  .const 1, .localSet 8,
  .const 3, .localSet 9,
  .localGet 2, .localGet 2, .add, .localSet 3,
  .localGet 0, .localGet 2, .const 1, .sub, .call highIdx, .const 0, .eq,
  .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
  .localGet 3, .localSet 4,
  .loop 0 0 (divPartProg lowIdx highIdx addIdx subIdx cmpIdx decIdx)]

private theorem instructions_append {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {xs ys : List Fir.Wasm.Instruction} {px py : Wasm.Program}
    (hx : FirTalos.instructions sm f labels xs = .ok px)
    (hy : FirTalos.instructions sm f labels ys = .ok py) :
    FirTalos.instructions sm f labels (xs ++ ys) = .ok (px ++ py) := by
  induction xs generalizing px with
  | nil =>
    simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hx
    subst px; exact hy
  | cons x xs ih =>
    simp only [FirTalos.instructions] at hx
    obtain ⟨px1, h1, rest⟩ := bind_ok_except hx
    obtain ⟨pxs, h2, hEq⟩ := bind_ok_except rest
    simp only [pure, Except.pure, Except.ok.injEq] at hEq
    subst px
    simp only [List.cons_append, FirTalos.instructions, h1, ih h2,
      Bind.bind, Except.bind, pure, Except.pure]

private theorem instructions_ifElse_cons {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {a b rest : List Fir.Wasm.Instruction}
    {pa pb prest : Wasm.Program}
    (ha : FirTalos.instructions sm f (none :: labels) a = .ok pa)
    (hb : FirTalos.instructions sm f (none :: labels) b = .ok pb)
    (hr : FirTalos.instructions sm f labels rest = .ok prest) :
    FirTalos.instructions sm f labels (.ifElse a b :: rest) =
      .ok (.iff 0 0 pa pb :: prest) := by
  simp only [FirTalos.instructions, FirTalos.instruction, ha, hb, hr,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem instructions_loop_singleton {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {lbl : FVarId} {body : List Fir.Wasm.Instruction}
    {pbody : Wasm.Program}
    (hb : FirTalos.instructions sm f (some lbl :: labels) body = .ok pbody) :
    FirTalos.instructions sm f labels [.loop lbl body] = .ok [.loop 0 0 pbody] := by
  simp only [FirTalos.instructions, FirTalos.instruction, hb,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem instructions_divGenericFunction {sm : Fir.Wasm.Module}
    {valIdx cntIdx lowIdx highIdx addIdx subIdx cmpIdx decIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some cntIdx)
    (hLow : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some lowIdx)
    (hHigh : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some highIdx)
    (hAdd : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.add)) = some addIdx)
    (hSub : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.sub)) = some subIdx)
    (hCmp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareName) = some cmpIdx)
    (hDec : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx) :
    FirTalos.instructions sm ResidentNatArithmetic.divGenericFunction []
      ResidentNatArithmetic.divGenericFunction.body =
      .ok (divGenericProgram valIdx cntIdx lowIdx highIdx addIdx subIdx cmpIdx decIdx) := by
  let f := ResidentNatArithmetic.divGenericFunction
  have h0  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftParam = some 0 := by decide
  have h1  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightParam = some 1 := by decide
  have h2  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftCountLocal = some 2 := by decide
  have h3  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) partCountLocal = some 3 := by decide
  have h4  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) partIndexLocal = some 4 := by decide
  have h5  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) wordLocal = some 5 := by decide
  have h6  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) maskLocal = some 6 := by decide
  have h7  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) remainderLocal = some 7 := by decide
  have h8  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) quotientLocal = some 8 := by decide
  have h9  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) resultParam = some 9 := by decide
  have h10 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) temporaryLocal = some 10 := by decide
  have h11 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) comparisonLocal = some 11 := by decide
  have hL0 : FirTalos.findLabel? [none, some divLeadingLoop, none, some divPartLoop] divLeadingLoop = some 1 := by decide
  have hL1 : FirTalos.findLabel? [none, some divBitLoop, some divPartLoop] divPartLoop = some 2 := by decide
  have hL2 : FirTalos.findLabel? [some divBitLoop, some divPartLoop] divBitLoop = some 0 := by decide
  have hDecRem : ∀ ls, FirTalos.instructions sm f ls (releaseLocal remainderLocal) =
      .ok (decCheckedProg 7 decIdx) := fun ls => by
    simp only [releaseLocal, ResidentRelease.checkedDecrementLocal, checkedDecrementLocalCalls,
      ResidentRelease.equalsConst, decCheckedProg, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h7, hDec,
      Bind.bind, Except.bind, pure, Except.pure]
  have hDecQuot : ∀ ls, FirTalos.instructions sm f ls (releaseLocal quotientLocal) =
      .ok (decCheckedProg 8 decIdx) := fun ls => by
    simp only [releaseLocal, ResidentRelease.checkedDecrementLocal, checkedDecrementLocalCalls,
      ResidentRelease.equalsConst, decCheckedProg, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h8, hDec,
      Bind.bind, Except.bind, pure, Except.pure]
  have hFin : ∀ ls, FirTalos.instructions sm f ls divFinish = .ok (divFinishProg decIdx) := fun ls => by
    unfold divFinish divFinishProg
    refine instructions_append (hDecRem ls) ?_
    simp only [FirTalos.instructions, FirTalos.instruction, h8,
      Bind.bind, Except.bind, pure, Except.pure]
  have hLead : FirTalos.instructions sm f [some divLeadingLoop, none, some divPartLoop]
      (divLeadingBody divFinish) = .ok (divLeadingProg decIdx) := by
    have hInner : FirTalos.instructions sm f [none, some divLeadingLoop, none, some divPartLoop]
        [.localGet maskLocal, .i32Const .uint32 1, .i32ShrU, .localSet maskLocal,
         .localGet maskLocal, .i32Const .uint32 0, .i32Eq,
         .ifElse divFinish [], .br divLeadingLoop] =
        .ok [.localGet 6, .const 1, .shrU, .localSet 6,
             .localGet 6, .const 0, .eq,
             .iff 0 0 (divFinishProg decIdx) [], .br 1] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h6, hFin, hL0,
        Bind.bind, Except.bind, pure, Except.pure]
    simp only [divLeadingBody, divLeadingProg, FirTalos.instructions, FirTalos.instruction,
      h5, h6, hInner, Bind.bind, Except.bind, pure, Except.pure]
  have hDoubleRem : ∀ ls, FirTalos.instructions sm f ls (doubleLocal remainderLocal) =
      .ok ([.localGet 7, .localGet 7, .call addIdx, .localSet 10] ++ decCheckedProg 7 decIdx ++
        [.localGet 10, .localSet 7]) := fun ls => by
    unfold doubleLocal replaceWithSum addValues
    refine instructions_append (instructions_append ?_ (hDecRem ls)) ?_
    · simp only [FirTalos.instructions, FirTalos.instruction, h7, h10, hAdd,
        Bind.bind, Except.bind, pure, Except.pure]
    · simp only [FirTalos.instructions, FirTalos.instruction, h10, h7,
        Bind.bind, Except.bind, pure, Except.pure]
  have hAddRemOne : ∀ ls, FirTalos.instructions sm f ls (replaceWithSum remainderLocal resultParam) =
      .ok ([.localGet 7, .localGet 9, .call addIdx, .localSet 10] ++ decCheckedProg 7 decIdx ++
        [.localGet 10, .localSet 7]) := fun ls => by
    unfold replaceWithSum addValues
    refine instructions_append (instructions_append ?_ (hDecRem ls)) ?_
    · simp only [FirTalos.instructions, FirTalos.instruction, h7, h9, h10, hAdd,
        Bind.bind, Except.bind, pure, Except.pure]
    · simp only [FirTalos.instructions, FirTalos.instruction, h10, h7,
        Bind.bind, Except.bind, pure, Except.pure]
  have hDoubleQuot : ∀ ls, FirTalos.instructions sm f ls (doubleLocal quotientLocal) =
      .ok ([.localGet 8, .localGet 8, .call addIdx, .localSet 10] ++ decCheckedProg 8 decIdx ++
        [.localGet 10, .localSet 8]) := fun ls => by
    unfold doubleLocal replaceWithSum addValues
    refine instructions_append (instructions_append ?_ (hDecQuot ls)) ?_
    · simp only [FirTalos.instructions, FirTalos.instruction, h8, h10, hAdd,
        Bind.bind, Except.bind, pure, Except.pure]
    · simp only [FirTalos.instructions, FirTalos.instruction, h10, h8,
        Bind.bind, Except.bind, pure, Except.pure]
  have hAddQuotOne : ∀ ls, FirTalos.instructions sm f ls (replaceWithSum quotientLocal resultParam) =
      .ok ([.localGet 8, .localGet 9, .call addIdx, .localSet 10] ++ decCheckedProg 8 decIdx ++
        [.localGet 10, .localSet 8]) := fun ls => by
    unfold replaceWithSum addValues
    refine instructions_append (instructions_append ?_ (hDecQuot ls)) ?_
    · simp only [FirTalos.instructions, FirTalos.instruction, h8, h9, h10, hAdd,
        Bind.bind, Except.bind, pure, Except.pure]
    · simp only [FirTalos.instructions, FirTalos.instruction, h10, h8,
        Bind.bind, Except.bind, pure, Except.pure]
  have hSubElse : ∀ ls, FirTalos.instructions sm f ls
      (subValues remainderLocal rightParam temporaryLocal ++ releaseLocal remainderLocal ++
        [.localGet temporaryLocal, .localSet remainderLocal] ++
        replaceWithSum quotientLocal resultParam) =
      .ok ([.localGet 7, .localGet 1, .call subIdx, .localSet 10] ++ decCheckedProg 7 decIdx ++
        [.localGet 10, .localSet 7, .localGet 8, .localGet 9, .call addIdx, .localSet 10] ++
        decCheckedProg 8 decIdx ++ [.localGet 10, .localSet 8]) := fun ls => by
    have hS : FirTalos.instructions sm f ls (subValues remainderLocal rightParam temporaryLocal) =
        .ok [.localGet 7, .localGet 1, .call subIdx, .localSet 10] := by
      simp only [subValues, FirTalos.instructions, FirTalos.instruction, h7, h1, h10, hSub,
        Bind.bind, Except.bind, pure, Except.pure]
    have hSet : FirTalos.instructions sm f ls [.localGet temporaryLocal, .localSet remainderLocal] =
        .ok [.localGet 10, .localSet 7] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h10, h7,
        Bind.bind, Except.bind, pure, Except.pure]
    simpa [List.append_assoc] using
      instructions_append (instructions_append (instructions_append hS (hDecRem ls)) hSet) (hAddQuotOne ls)
  have hStep : FirTalos.instructions sm f [some divBitLoop, some divPartLoop] (genericDivStep true) =
      .ok (divStepProg addIdx subIdx cmpIdx decIdx) := by
    unfold genericDivStep
    simp only [↓reduceIte]
    have hMid1 : FirTalos.instructions sm f [some divBitLoop, some divPartLoop]
        [.localGet wordLocal, .localGet maskLocal, .i32And, .i32Const .uint32 0, .i32Eq,
         .ifElse [] (replaceWithSum remainderLocal resultParam)] =
        .ok [.localGet 5, .localGet 6, .and, .const 0, .eq,
             .iff 0 0 [] ([.localGet 7, .localGet 9, .call addIdx, .localSet 10] ++
               decCheckedProg 7 decIdx ++ [.localGet 10, .localSet 7])] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h5, h6, hAddRemOne,
        Bind.bind, Except.bind, pure, Except.pure]
    have hCmpI : FirTalos.instructions sm f [some divBitLoop, some divPartLoop]
        (compareValues remainderLocal rightParam comparisonLocal) =
        .ok [.localGet 7, .const 0, .localGet 1, .const 0, .call cmpIdx, .localSet 11] := by
      simp only [compareValues, FirTalos.instructions, FirTalos.instruction, h7, h1, h11, hCmp,
        Bind.bind, Except.bind, pure, Except.pure]
    have hCmpIf : FirTalos.instructions sm f [some divBitLoop, some divPartLoop]
        [.localGet comparisonLocal, .i32Const .uint32 1, .i32Eq,
         .ifElse [] (subValues remainderLocal rightParam temporaryLocal ++
           releaseLocal remainderLocal ++ [.localGet temporaryLocal, .localSet remainderLocal] ++
           replaceWithSum quotientLocal resultParam)] =
        .ok [.localGet 11, .const 1, .eq,
             .iff 0 0 [] ([.localGet 7, .localGet 1, .call subIdx, .localSet 10] ++
               decCheckedProg 7 decIdx ++
               [.localGet 10, .localSet 7, .localGet 8, .localGet 9, .call addIdx, .localSet 10] ++
               decCheckedProg 8 decIdx ++ [.localGet 10, .localSet 8])] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h11, hSubElse,
        Bind.bind, Except.bind, pure, Except.pure]
    have hShr : FirTalos.instructions sm f [some divBitLoop, some divPartLoop]
        [.localGet maskLocal, .i32Const .uint32 1, .i32ShrU, .localSet maskLocal] =
        .ok [.localGet 6, .const 1, .shrU, .localSet 6] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h6,
        Bind.bind, Except.bind, pure, Except.pure]
    simpa [divStepProg, List.append_assoc] using
      instructions_append
        (instructions_append
          (instructions_append
            (instructions_append (instructions_append (hDoubleRem _) hMid1) (hDoubleQuot _))
            hCmpI) hCmpIf) hShr
  have hBit : FirTalos.instructions sm f [some divBitLoop, some divPartLoop] (divBitBody true) =
      .ok (divBitProg addIdx subIdx cmpIdx decIdx) := by
    unfold divBitBody divBitProg
    have hPre : FirTalos.instructions sm f [some divBitLoop, some divPartLoop]
        [.localGet maskLocal, .i32Const .uint32 0, .i32Eq, .ifElse [.br divPartLoop] []] =
        .ok [.localGet 6, .const 0, .eq, .iff 0 0 [.br 2] []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h6, hL1,
        Bind.bind, Except.bind, pure, Except.pure]
    have hBr : FirTalos.instructions sm f [some divBitLoop, some divPartLoop] [.br divBitLoop] =
        .ok [.br 0] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hL2,
        Bind.bind, Except.bind, pure, Except.pure]
    exact instructions_append (instructions_append hPre hStep) hBr
  have hPart : FirTalos.instructions sm f [some divPartLoop] (divPartBody true divFinish) =
      .ok (divPartProg lowIdx highIdx addIdx subIdx cmpIdx decIdx) := by
    unfold divPartBody
    have hP1 : FirTalos.instructions sm f [some divPartLoop]
        [.localGet partIndexLocal, .i32Const .uint32 0, .i32Eq, .ifElse divFinish [],
         .localGet partIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet partIndexLocal] =
        .ok [.localGet 4, .const 0, .eq, .iff 0 0 (divFinishProg decIdx) [],
             .localGet 4, .const 1, .sub, .localSet 4] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h4, hFin,
        Bind.bind, Except.bind, pure, Except.pure]
    have hP2 : FirTalos.instructions sm f [some divPartLoop]
        (naturalPart leftParam partIndexLocal wordLocal) =
        .ok [.localGet 4, .const 1, .and,
             .iff 0 0
               [.localGet 0, .localGet 4, .const 1, .shrU, .call highIdx, .localSet 5]
               [.localGet 0, .localGet 4, .const 1, .shrU, .call lowIdx, .localSet 5]] := by
      simp only [naturalPart, FirTalos.instructions, FirTalos.instruction, h4, h0, h5, hHigh, hLow,
        Bind.bind, Except.bind, pure, Except.pure]
    have hP3 : FirTalos.instructions sm f [some divPartLoop]
        [.i32Const .uint32 2147483648, .localSet maskLocal,
         .localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localGet partCountLocal, .i32Eq,
         .ifElse [.loop divLeadingLoop (divLeadingBody divFinish)] [],
         .loop divBitLoop (divBitBody true)] =
        .ok [.const 2147483648, .localSet 6,
             .localGet 4, .const 1, .add, .localGet 3, .eq,
             .iff 0 0 [.loop 0 0 (divLeadingProg decIdx)] [],
             .loop 0 0 (divBitProg addIdx subIdx cmpIdx decIdx)] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h6, h4, h3, hLead, hBit,
        Bind.bind, Except.bind, pure, Except.pure]
    simpa [divPartProg] using instructions_append (instructions_append hP1 hP2) hP3
  have hPre1 : FirTalos.instructions sm f []
      (validateInputs ++ naturalCount leftParam leftCountLocal) =
      .ok [.localGet 0, .call valIdx, .localGet 1, .call valIdx,
           .localGet 0, .call cntIdx, .localSet 2] := by
    simp only [validateInputs, naturalCount, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h2, hVal, hCnt,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPre2 : FirTalos.instructions sm f []
      ([.i32Const .tobject 1, .localSet remainderLocal,
        .i32Const .tobject 1, .localSet quotientLocal,
        .i32Const .tobject 3, .localSet resultParam] ++
       computePartCount leftParam leftCountLocal ++
       [.localGet partCountLocal, .localSet partIndexLocal]) =
      .ok [.const 1, .localSet 7, .const 1, .localSet 8, .const 3, .localSet 9,
           .localGet 2, .localGet 2, .add, .localSet 3,
           .localGet 0, .localGet 2, .const 1, .sub, .call highIdx, .const 0, .eq,
           .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
           .localGet 3, .localSet 4] := by
    simp only [computePartCount, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h7, h8, h9, h2, h3, h0, h4, hHigh,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBodyEq : f.body =
      (validateInputs ++ naturalCount leftParam leftCountLocal) ++
      ([.i32Const .tobject 1, .localSet remainderLocal,
        .i32Const .tobject 1, .localSet quotientLocal,
        .i32Const .tobject 3, .localSet resultParam] ++
       computePartCount leftParam leftCountLocal ++
       [.localGet partCountLocal, .localSet partIndexLocal]) ++
      [.loop divPartLoop (divPartBody true divFinish)] := by
    simp [f, ResidentNatArithmetic.divGenericFunction, genericDivBody, List.append_assoc]
  change FirTalos.instructions sm f [] f.body = _
  rw [hBodyEq]
  simpa [divGenericProgram] using
    instructions_append (instructions_append hPre1 hPre2) (instructions_loop_singleton hPart)

private theorem wp_loop_round_unfold {host : Type} {n : Wasm.Module}
    {body body' rest : Wasm.Program}
    {Q : Wasm.Assertion host} {st : Wasm.Store host} {l : Wasm.Locals} {env : Wasm.HostEnv host}
    (hVals : l.values = [])
    (hEq : body = body')
    (hBody : Wasm.wp n body'
      (fun c => match c with
        | .Fallthrough st' s' =>
            Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ [] } env
        | .Break 0 st' s' =>
            Wasm.wp n (.loop 0 0 body :: rest) Q st' { s' with values := s'.values.take 0 ++ [] } env
        | .Break (k + 1) st' s' => Q (.Break k st' s')
        | other => Q other)
      st l env) :
    Wasm.wp n (.loop 0 0 body :: rest) Q st l env := by
  subst hEq
  cases l with
  | mk ps ls vs =>
    simp only at hVals; subst hVals
    exact FirTalos.MarkerLoop.wp_loop_round hBody

private theorem divBitProg_unfold (addIdx subIdx cmpIdx decIdx : Nat) :
    divBitProg addIdx subIdx cmpIdx decIdx =
    .localGet 6 :: .const 0 :: .eq :: .iff 0 0 [.br 2] [] ::
    .localGet 7 :: .localGet 7 :: .call addIdx :: .localSet 10 ::
    (decCheckedProg 7 decIdx ++
      (.localGet 10 :: .localSet 7 ::
       .localGet 5 :: .localGet 6 :: .and :: .const 0 :: .eq ::
       .iff 0 0 []
         (.localGet 7 :: .localGet 9 :: .call addIdx :: .localSet 10 ::
          (decCheckedProg 7 decIdx ++ [.localGet 10, .localSet 7])) ::
       ([.localGet 8, .localGet 8, .call addIdx, .localSet 10] ++
        decCheckedProg 8 decIdx ++
        [.localGet 10, .localSet 8,
         .localGet 7, .const 0, .localGet 1, .const 0, .call cmpIdx, .localSet 11,
         .localGet 11, .const 1, .eq,
         .iff 0 0 []
           ([.localGet 7, .localGet 1, .call subIdx, .localSet 10] ++
            decCheckedProg 7 decIdx ++
            [.localGet 10, .localSet 7,
             .localGet 8, .localGet 9, .call addIdx, .localSet 10] ++
            decCheckedProg 8 decIdx ++
            [.localGet 10, .localSet 8]),
         .localGet 6, .const 1, .shrU, .localSet 6, .br 0]))) := by
  simp only [divBitProg, divStepProg, List.cons_append, List.nil_append, List.append_assoc]

private theorem divLeadingProg_unfold (decIdx : Nat) :
    divLeadingProg decIdx =
    .localGet 5 :: .localGet 6 :: .and :: .const 0 :: .eq ::
    .iff 0 0
      [.localGet 6, .const 1, .shrU, .localSet 6,
       .localGet 6, .const 0, .eq,
       .iff 0 0 (divFinishProg decIdx) [],
       .br 1]
      [] :: [] := rfl

private theorem divPartProg_unfold (lowIdx highIdx addIdx subIdx cmpIdx decIdx : Nat) :
    divPartProg lowIdx highIdx addIdx subIdx cmpIdx decIdx =
    .localGet 4 :: .const 0 :: .eq :: .iff 0 0 (divFinishProg decIdx) [] ::
    .localGet 4 :: .const 1 :: .sub :: .localSet 4 ::
    .localGet 4 :: .const 1 :: .and ::
    .iff 0 0
      [.localGet 0, .localGet 4, .const 1, .shrU, .call highIdx, .localSet 5]
      [.localGet 0, .localGet 4, .const 1, .shrU, .call lowIdx, .localSet 5] ::
    .const 2147483648 :: .localSet 6 ::
    .localGet 4 :: .const 1 :: .add :: .localGet 3 :: .eq ::
    .iff 0 0 [.loop 0 0 (divLeadingProg decIdx)] [] ::
    .loop 0 0 (divBitProg addIdx subIdx cmpIdx decIdx) :: [] := rfl

/-- Complete non-allocating correctness proof for `ResidentNatArithmetic.divGenericFunction`
(`fir_nat_div_generic`) on ALL two-immediate pairs `x, y ≤ maxImmediatePayload`
with `y > 0` and `0 < store.mem.pages`: runs `divPartLoop`, `divLeadingLoop`, and
`divBitLoop` with exact bit-by-bit Euclidean invariant and leaves `store` unchanged. -/
theorem terminatesWith_divGeneric_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hx : xv ≤ maxImmediatePayload) (hy : yv ≤ maxImmediatePayload)
    (hyPos : 0 < yv) (pagesPos : 0 < store.mem.pages) :
    TerminatesWith env n core.divGenericIdx store
      (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (xv / yv)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.divGenericAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.divGenericAdapted
    (instructions_divGenericFunction core.validateNaturalAt core.naturalCountAt
      core.naturalLowAt core.naturalHighAt core.natAddAt core.natSubAt
      core.compareAt core.decOnceAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.divGenericNotImport core.divGenericInstalled
  rw [hBody]
  have hP : core.divGenericFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : core.divGenericFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : core.divGenericFn.results.length = 1 := by rw [resultsEq]; rfl
  let post : Wasm.Assertion host :=
    FirTalos.Correctness.FunctionBodyPost core.divGenericFn
      (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (xv / yv)) :: tail)
  have hRetPost : ∀ (q : Nat), q = xv / yv → post (.Return store [.i32 (encNat q)]) := by
    rintro q rfl
    simp [post, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  have hMax := maxImm_eq; have h32 := u32_size_eq
  have hXlt32 : xv < UInt32.size := by omega
  let mkLoc : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Wasm.Locals :=
    fun partIdx maskV remV quotV tmpV cmpV wordV => {
      params := [.i32 (encNat xv), .i32 (encNat yv)]
      locals := [.i32 1, .i32 1, .i32 partIdx, .i32 wordV, .i32 maskV,
                 .i32 remV, .i32 quotV, .i32 3, .i32 tmpV, .i32 cmpV]
      values := [] }
  let partLoopProg : Wasm.Program :=
    .loop 0 0 (divPartProg core.naturalLowIdx core.naturalHighIdx
      core.natAddIdx core.natSubIdx core.compareIdx core.decOnceIdx) ::
    FirTalos.functionTerminal sm ResidentNatArithmetic.divGenericFunction
  have hPartExit : ∀ (r : Nat) (hr : r ≤ maxImmediatePayload) (maskV tmpV cmpV wordV : UInt32),
      Wasm.wp n partLoopProg post store
        (mkLoc 0 maskV (encNat r) (encNat (xv / yv)) tmpV cmpV wordV) env := by
    intro r hr maskV tmpV cmpV wordV
    apply wp_loop_round_unfold rfl (divPartProg_unfold core.naturalLowIdx core.naturalHighIdx
      core.natAddIdx core.natSubIdx core.compareIdx core.decOnceIdx)
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, mkLoc, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    unfold divFinishProg
    apply wp_decChecked_immediate hr (by simp [Wasm.Locals.get])
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ret_cons]
    exact hRetPost (xv / yv) rfl
  have hBitLoop : ∀ (Qbit : Wasm.Assertion host),
      (∀ (r : Nat) (hr : r ≤ maxImmediatePayload) (tmpV cmpV : UInt32),
        Qbit (.Break 0 store (mkLoc 0 0 (encNat r) (encNat (xv / yv)) tmpV cmpV (UInt32.ofNat xv)))) →
      ∀ (k : Nat) (hk : k ≤ 32) (tmpV cmpV : UInt32),
      let maskV : UInt32 := if k = 0 then 0 else UInt32.ofNat (2 ^ (k - 1))
      let q : Nat := (xv / 2 ^ k) / yv
      let r : Nat := (xv / 2 ^ k) % yv
      Wasm.wp n
        [.loop 0 0 (divBitProg core.natAddIdx core.natSubIdx core.compareIdx core.decOnceIdx)]
        Qbit
        store (mkLoc 0 maskV (encNat r) (encNat q) tmpV cmpV (UInt32.ofNat xv)) env := by
    intro Qbit hQexit k
    induction k with
    | zero =>
      intro _ tmpV cmpV
      apply wp_loop_round_unfold rfl (divBitProg_unfold core.natAddIdx core.natSubIdx core.compareIdx core.decOnceIdx)
      simp only [↓reduceIte,
        Wasm.wp_localGet_cons, Wasm.Locals.get, mkLoc, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_br_cons, List.take_zero, List.nil_append]
      have hRle : xv % yv ≤ maxImmediatePayload := Nat.le_trans (Nat.mod_le xv yv) hx
      simpa only [Nat.pow_zero, Nat.div_one, mkLoc] using hQexit (xv % yv) hRle tmpV cmpV
    | succ m ih =>
      intro hk tmpV cmpV
      dsimp only
      have hmLt32 : m < 32 := by omega
      have hMaskNe0 : UInt32.ofNat (2 ^ m) ≠ 0 := u32_pow2_ne_zero hmLt32
      set q := (xv / 2 ^ (m + 1)) / yv
      set r := (xv / 2 ^ (m + 1)) % yv
      have hDivSplit : xv / 2 ^ m = 2 * (xv / 2 ^ (m + 1)) + (xv / 2 ^ m) % 2 := by
        have hEq : xv / 2 ^ (m + 1) = (xv / 2 ^ m) / 2 := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hEq]; omega
      have hXdivLe : xv / 2 ^ m ≤ maxImmediatePayload :=
        Nat.le_trans (Nat.div_le_self xv (2 ^ m)) hx
      have hRleDiv : r ≤ xv / 2 ^ (m + 1) := Nat.mod_le _ _
      have hQleDiv : q ≤ xv / 2 ^ (m + 1) := Nat.div_le_self _ _
      have h2rFits : r + r ≤ maxImmediatePayload := by omega
      have h2qFits : q + q ≤ maxImmediatePayload := by omega
      have hRfits : r ≤ maxImmediatePayload := by omega
      have hQfits : q ≤ maxImmediatePayload := by omega
      apply wp_loop_round_unfold rfl (divBitProg_unfold core.natAddIdx core.natSubIdx core.compareIdx core.decOnceIdx)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Wasm.wp_localGet_cons, Wasm.Locals.get, mkLoc, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' hMaskNe0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_call_tw (terminatesWith_natAdd_immediate core h2rFits)
      rintro store _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.set_cons_succ, List.set_cons_zero]
      apply wp_decChecked_immediate hRfits (by simp [Wasm.Locals.get])
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
        Wasm.wp_and_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      set bit : Nat := if (xv / 2 ^ m) % 2 = 0 then 0 else 1
      have hBitEq : (xv / 2 ^ m) % 2 = bit := by dsimp [bit]; split <;> omega
      have hRem1Fits : (r + r) + bit ≤ maxImmediatePayload := by rw [← hBitEq]; omega
      have hAfterBit : ∀ (Qloop : Wasm.Assertion host) (tmp1 : UInt32),
          (∀ (tmp' cmp' : UInt32),
            Qloop (.Break 0 store
              (mkLoc 0 (if m = 0 then 0 else UInt32.ofNat (2 ^ (m - 1)))
                (encNat ((xv / 2 ^ m) % yv)) (encNat ((xv / 2 ^ m) / yv)) tmp' cmp' (UInt32.ofNat xv)))) →
          Wasm.wp n
            ([.localGet 8, .localGet 8, .call core.natAddIdx, .localSet 10] ++
              decCheckedProg 8 core.decOnceIdx ++
              [.localGet 10, .localSet 8,
               .localGet 7, .const 0, .localGet 1, .const 0, .call core.compareIdx, .localSet 11,
               .localGet 11, .const 1, .eq,
               .iff 0 0 []
                 ([.localGet 7, .localGet 1, .call core.natSubIdx, .localSet 10] ++
                  decCheckedProg 7 core.decOnceIdx ++
                  [.localGet 10, .localSet 7,
                   .localGet 8, .localGet 9, .call core.natAddIdx, .localSet 10] ++
                  decCheckedProg 8 core.decOnceIdx ++
                  [.localGet 10, .localSet 8]),
               .localGet 6, .const 1, .shrU, .localSet 6, .br 0])
            Qloop
            store (mkLoc 0 (UInt32.ofNat (2 ^ m)) (encNat ((r + r) + bit)) (encNat q) tmp1 cmpV (UInt32.ofNat xv)) env := by
        intro Qloop tmp1 hQbr0
        simp only [List.cons_append, List.nil_append, List.append_assoc,
          Wasm.wp_localGet_cons, Wasm.Locals.get,
          mkLoc, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
          Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_call_tw (terminatesWith_natAdd_immediate core h2qFits)
        rintro store _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.set_cons_succ, List.set_cons_zero]
        apply wp_decChecked_immediate hQfits (by simp [Wasm.Locals.get])
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
          Wasm.wp_const_cons]
        apply Wasm.wp_call_tw
          (terminatesWith_compare core.toCompareCoreInstalled memRel
            (MagWordRel.ofNat (NatWordRel.ofEnc hRem1Fits))
            (MagWordRel.ofNat (NatWordRel.ofEnc hy)))
        rintro store _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.set_cons_succ, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        have hEuc : xv / 2 ^ m = yv * (q + q) + ((r + r) + bit) := by
          have hDivMod := (Nat.div_add_mod (xv / 2 ^ (m + 1)) yv).symm
          have hDM : xv / 2 ^ (m + 1) = yv * q + r := by
            dsimp [q, r]; exact hDivMod
          rw [hDivSplit, hBitEq, hDM]; ring
        have hMaskShr : UInt32.ofNat (2 ^ m) >>> ((1 : UInt32) % 32) =
            (if m = 0 then 0 else UInt32.ofNat (2 ^ (m - 1))) := by
          cases m with
          | zero => exact u32_one_shr1
          | succ m' => exact u32_pow2_shr1 (by omega)
        apply Wasm.wp_iff_cons rfl
        by_cases hLtY : (r + r) + bit < yv
        · have hCmp1 : cmpCode ((r + r) + bit) yv = 1 := by
            unfold cmpCode
            rw [ifFalse' (by omega), ifTrue' hLtY]
          rw [hCmp1, ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            Wasm.wp_const_cons, Wasm.wp_shrU_cons, hMaskShr,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
            Wasm.wp_br_cons]
          have hNewQ : (xv / 2 ^ m) / yv = q + q := by
            rw [hEuc, Nat.mul_add_div hyPos, Nat.div_eq_of_lt hLtY, Nat.add_zero]
          have hNewR : (xv / 2 ^ m) % yv = (r + r) + bit := by
            rw [hEuc, Nat.mul_add_mod, Nat.mod_eq_of_lt hLtY]
          simpa only [mkLoc, hNewQ, hNewR] using hQbr0 (encNat (q + q)) 1
        · have hGeY : yv ≤ (r + r) + bit := Nat.le_of_not_lt hLtY
          have hCmpNe1 : cmpCode ((r + r) + bit) yv ≠ 1 := by
            unfold cmpCode
            by_cases hEq : (r + r) + bit = yv
            · rw [ifTrue' hEq]; decide
            · rw [ifFalse' hEq, ifFalse' hLtY]; decide
          rw [ifFalse' hCmpNe1, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_call_tw (terminatesWith_natSub_immediate core hRem1Fits hy pagesPos)
          rintro store _ ⟨rfl, rfl⟩
          simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.set_cons_succ, List.set_cons_zero]
          apply wp_decChecked_immediate hRem1Fits (by simp [Wasm.Locals.get])
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero]
          have hRltY : r < yv := Nat.mod_lt _ hyPos
          have hRem2Lt : (r + r) + bit - yv < yv := by omega
          have hEuc2 : xv / 2 ^ m = yv * ((q + q) + 1) + ((r + r) + bit - yv) := by
            rw [hEuc]; rw [Nat.mul_add yv (q + q) 1, Nat.mul_one]; omega
          have hNewQ : (xv / 2 ^ m) / yv = (q + q) + 1 := by
            rw [hEuc2, Nat.mul_add_div hyPos, Nat.div_eq_of_lt hRem2Lt, Nat.add_zero]
          have hNewR : (xv / 2 ^ m) % yv = (r + r) + bit - yv := by
            rw [hEuc2, Nat.mul_add_mod, Nat.mod_eq_of_lt hRem2Lt]
          have h2q1Fits : (q + q) + 1 ≤ maxImmediatePayload := by
            rw [← hNewQ]; exact Nat.le_trans (Nat.div_le_self _ _) hXdivLe
          apply Wasm.wp_call_tw (terminatesWith_natAdd_immediate core (a := q + q) (b := 1) h2q1Fits)
          rintro store _ ⟨rfl, rfl⟩
          simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.set_cons_succ, List.set_cons_zero]
          apply wp_decChecked_immediate h2qFits (by simp [Wasm.Locals.get])
          simp only [List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
            Wasm.wp_nil, List.take_zero, List.drop_zero,
            Wasm.wp_const_cons, Wasm.wp_shrU_cons, hMaskShr, Wasm.wp_br_cons]
          simpa only [mkLoc, hNewQ, hNewR] using hQbr0 (encNat ((q + q) + 1)) (cmpCode ((r + r) + bit) yv)
      apply Wasm.wp_iff_cons rfl
      by_cases hBit0 : (xv / 2 ^ m) % 2 = 0
      · have hAnd0 : UInt32.ofNat (2 ^ m) &&& UInt32.ofNat xv = 0 := by
          rw [UInt32.and_comm]; exact (u32_and_pow2_eq_zero_iff hXlt32 hmLt32).mpr hBit0
        rw [hAnd0, ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        have hBitEq0 : bit = 0 := by dsimp [bit]; simp [hBit0]
        simpa only [mkLoc, hBitEq0, Nat.add_zero] using
          hAfterBit _ (encNat (r + r)) (fun tmp' cmp' => by
            simpa only [List.take_zero, List.nil_append] using ih (by omega) tmp' cmp')
      · have hAndNe0 : UInt32.ofNat (2 ^ m) &&& UInt32.ofNat xv ≠ 0 := by
          rw [UInt32.and_comm]; intro h; exact hBit0 ((u32_and_pow2_eq_zero_iff hXlt32 hmLt32).mp h)
        rw [ifFalse' hAndNe0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
          Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        have hBitEq1 : bit = 1 := by dsimp [bit]; simp [hBit0]
        have hRem1Fits' : (r + r) + 1 ≤ maxImmediatePayload := by rw [← hBitEq1]; exact hRem1Fits
        apply Wasm.wp_call_tw (terminatesWith_natAdd_immediate core (a := r + r) (b := 1) hRem1Fits')
        rintro store _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.set_cons_succ, List.set_cons_zero]
        apply wp_decChecked_immediate h2rFits (by simp [Wasm.Locals.get])
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        simpa only [mkLoc, hBitEq1] using
          hAfterBit _ (encNat ((r + r) + 1)) (fun tmp' cmp' => by
            simpa only [List.take_zero, List.nil_append] using ih (by omega) tmp' cmp')
  have hLeadLoop : ∀ (Qlead : Wasm.Assertion host),
      (xv = 0 → Qlead (.Return store [.i32 (encNat 0)])) →
      (∀ (m : Nat), m < 32 → xv < 2 ^ (m + 1) →
        Qlead (.Fallthrough store (mkLoc 0 (UInt32.ofNat (2 ^ m)) (encNat 0) (encNat 0) 0 0 (UInt32.ofNat xv)))) →
      ∀ (k : Nat) (hkPos : 1 ≤ k) (hkLe : k ≤ 32) (hXlt : xv < 2 ^ k),
      Wasm.wp n [.loop 0 0 (divLeadingProg core.decOnceIdx)]
        Qlead
        store (mkLoc 0 (UInt32.ofNat (2 ^ (k - 1))) (encNat 0) (encNat 0) 0 0 (UInt32.ofNat xv)) env := by
    intro Qlead hQret0 hQfall k
    induction k with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hkLe hXlt
      have hmLt32 : m < 32 := by omega
      apply wp_loop_round_unfold rfl (divLeadingProg_unfold core.decOnceIdx)
      simp only [Nat.add_sub_cancel,
        Wasm.wp_localGet_cons, Wasm.Locals.get, mkLoc, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_and_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hBit0 : (xv / 2 ^ m) % 2 = 0
      · have hAnd0 : UInt32.ofNat (2 ^ m) &&& UInt32.ofNat xv = 0 := by
          rw [UInt32.and_comm]; exact (u32_and_pow2_eq_zero_iff hXlt32 hmLt32).mpr hBit0
        have hXltM : xv < 2 ^ m := by
          have hDivLt2 : xv / 2 ^ m < 2 :=
            (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by
              rw [Nat.mul_comm, ← Nat.pow_succ]; exact hXlt)
          have hDiv0 : xv / 2 ^ m = 0 := by
            match h : xv / 2 ^ m with
            | 0 => rfl
            | 1 => rw [h] at hBit0; simp at hBit0
            | _ + 2 => omega
          exact (Nat.div_eq_zero_iff.mp hDiv0).resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))
        rw [hAnd0, ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_shrU_cons]
        cases m with
        | zero =>
          have hX0 : xv = 0 := by simpa using hXltM
          rw [u32_one_shr1]
          simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.set_cons_succ, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          unfold divFinishProg
          apply wp_decChecked_immediate (Nat.zero_le _) (by simp [Wasm.Locals.get])
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ret_cons]
          exact hQret0 hX0
        | succ m' =>
          have hShr := u32_pow2_shr1 (k := m') (by omega)
          have hNe0 : UInt32.ofNat (2 ^ m') ≠ 0 := u32_pow2_ne_zero (by omega)
          rw [hShr]
          simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.set_cons_succ, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ifFalse' hNe0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_br_cons]
          simpa only [mkLoc, Nat.add_sub_cancel] using ih (by omega) (by omega) hXltM
      · have hAndNe0 : UInt32.ofNat (2 ^ m) &&& UInt32.ofNat xv ≠ 0 := by
          rw [UInt32.and_comm]; intro h; exact hBit0 ((u32_and_pow2_eq_zero_iff hXlt32 hmLt32).mp h)
        rw [ifFalse' hAndNe0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        exact hQfall m hmLt32 hXlt
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, divGenericProgram,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hx))
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hy))
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (terminatesWith_naturalCount core.toCompareCoreInstalled memRel (NatWordRel.ofEnc hx))
  rintro store _ ⟨rfl, rfl⟩
  have hLen1 : (naturalLimbs xv).length = 1 := by rw [immediate_nat_limbs xv hx]; rfl
  rw [hLen1, show UInt32.ofNat 1 = 1 from rfl]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, Wasm.wp_add_cons, Wasm.wp_sub_cons]
  rw [show (1 : UInt32) + 1 = 2 from rfl, show (1 : UInt32) - 1 = 0 from rfl]
  have hHigh0 := terminatesWith_naturalLimb_immediate (env := env) (store := store) (tail := [])
    core.toCompareCoreInstalled hx (part := .high) (idx := 0) rfl
  rw [← encNat_eq_encodeImmediate hx] at hHigh0
  apply Wasm.wp_call_tw hHigh0
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  simp only [↓reduceIte]
  rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_sub_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  rw [show (2 : UInt32) - 1 = 1 from rfl]
  apply wp_loop_round_unfold rfl (divPartProg_unfold core.naturalLowIdx core.naturalHighIdx
    core.natAddIdx core.natSubIdx core.compareIdx core.decOnceIdx)
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse' (by decide : (1 : UInt32) ≠ 0), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_sub_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_and_cons]
  rw [show (1 : UInt32) - 1 = 0 from rfl]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse' (by decide : ¬ (1 &&& (0 : UInt32)) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_shrU_cons]
  have hShr0 : (0 : UInt32) >>> ((1 : UInt32) % 32) = 0 := rfl
  rw [hShr0]
  have hLow0 := terminatesWith_naturalLimb_immediate (env := env) (store := store) (tail := [])
    core.toCompareCoreInstalled hx (part := .low) (idx := 0) rfl
  rw [← encNat_eq_encodeImmediate hx] at hLow0
  apply Wasm.wp_call_tw hLow0
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, Wasm.wp_nil, List.take_zero, List.drop_zero,
    List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_add_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue' (by decide : (1 + (0 : UInt32)) = 1), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  have hXlt232 : xv < 2 ^ 32 := by omega
  rw [show (2147483648 : UInt32) = UInt32.ofNat (2 ^ (32 - 1)) from rfl,
    show (1 : UInt32) = encNat 0 from rfl]
  apply hLeadLoop _ _ _ 32 (by decide) (by decide) hXlt232
  · intro hX0; exact hRetPost 0 (by simp [hX0])
  · intro m hmLt hXltM
    have hDiv0 : xv / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt hXltM
    have hQ0 : (xv / 2 ^ (m + 1)) / yv = 0 := by simp [hDiv0]
    have hR0 : (xv / 2 ^ (m + 1)) % yv = 0 := by simp [hDiv0]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hLocEq :
        mkLoc 0 (UInt32.ofNat (2 ^ m)) (encNat 0) (encNat 0) 0 0 (UInt32.ofNat xv) =
        mkLoc 0 (if m + 1 = 0 then 0 else UInt32.ofNat (2 ^ (m + 1 - 1)))
          (encNat ((xv / 2 ^ (m + 1)) % yv)) (encNat ((xv / 2 ^ (m + 1)) / yv))
          0 0 (UInt32.ofNat xv) := by
      simp only [hQ0, hR0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    change Wasm.wp n _ _ store (mkLoc 0 (UInt32.ofNat (2 ^ m)) (encNat 0) (encNat 0) 0 0 (UInt32.ofNat xv)) env
    rw [hLocEq]
    apply hBitLoop _ _ (m + 1) (by omega) 0 0
    intro r hr tmpV cmpV
    simpa only [List.take_zero, List.nil_append] using
      hPartExit r hr 0 tmpV cmpV (UInt32.ofNat xv)

/-- Unified non-allocating theorem for `ResidentNatArithmetic.divFunction`
(`fir_ext_Nat_div`) on ALL two-immediate pairs `x, y ≤ maxImmediatePayload`
(both `y = 0` AND `y > 0`) with `0 < store.mem.pages`: returns `encNat (x / y)`
with store completely unchanged! -/
theorem terminatesWith_divFunction_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hx : xv ≤ maxImmediatePayload) (hy : yv ≤ maxImmediatePayload)
    (pagesPos : 0 < store.mem.pages) :
    TerminatesWith env n core.divIdx store
      (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (xv / yv)) :: tail) := by
  by_cases hy0 : yv = 0
  · subst hy0
    simpa [encNat_zero, Nat.div_zero] using
      terminatesWith_divFunction_zeroDivisor core memRel (NatWordRel.ofEnc hx)
  · have hyPos : 0 < yv := Nat.pos_of_ne_zero hy0
    have hNe1 : encNat yv ≠ 1 := fun h => hy0 ((encNat_eq_one_iff hy).mp h)
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature core.divAdapted
    have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.divAdapted
      (instructions_divFunction core.validateNaturalAt core.divGenericAt)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.divNotImport core.divInstalled
    rw [hBody]
    have hP : core.divFn.params.length = 2 := by rw [paramsEq]; rfl
    have hL : core.divFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
    have hR : core.divFn.results.length = 1 := by rw [resultsEq]; rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, divProgram, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hx))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hy))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse' hNe1, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_call_tw (terminatesWith_divGeneric_immediate core memRel hx hy hyPos pagesPos)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
      Wasm.Function.numParams, hP, hR, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, and_self]

/-! ### 3e. `Nat.pow` (`powFunction`) -/

/-- Adapted Talos program for `ResidentNatArithmetic.powFunction` (`fir_ext_Nat_pow`).
Local indices: `0=left`, `1=right`, `2=rightCount`, `3=partCount`, `4=partIndex`,
`5=bitIndex`, `6=word`, `7=result`, `8=factor`, `9=temporary`. -/
private def powFinishProg (decIdx : Nat) : Wasm.Program :=
  decCheckedProg 8 decIdx ++ [.localGet 7, .ret]

private def powBitProg (mulIdx decIdx : Nat) : Wasm.Program :=
  [.localGet 4, .const 1, .add, .localGet 3, .eq,
   .localGet 6, .const 0, .eq, .and,
   .iff 0 0 (powFinishProg decIdx) [],
   .localGet 5, .const 32, .eq,
   .iff 0 0 [.localGet 4, .const 1, .add, .localSet 4, .br 2] [],
   .localGet 6, .const 1, .and,
   .iff 0 0
     ([.localGet 7, .localGet 8, .call mulIdx, .localSet 9] ++
      decCheckedProg 7 decIdx ++
      [.localGet 9, .localSet 7]) [],
   .localGet 6, .const 1, .shrU, .localSet 6,
   .localGet 4, .const 1, .add, .localGet 3, .eq,
   .localGet 6, .const 0, .eq, .and,
   .iff 0 0 (powFinishProg decIdx) [],
   .localGet 8, .localGet 8, .call mulIdx, .localSet 9] ++
  decCheckedProg 8 decIdx ++
  [.localGet 9, .localSet 8,
   .localGet 5, .const 1, .add, .localSet 5,
   .br 0]

private def powPartProg (lowIdx highIdx mulIdx decIdx : Nat) : Wasm.Program :=
  [.localGet 4, .localGet 3, .eq, .iff 0 0 (powFinishProg decIdx) [],
   .localGet 4, .const 1, .and,
   .iff 0 0
     [.localGet 1, .localGet 4, .const 1, .shrU, .call highIdx, .localSet 6]
     [.localGet 1, .localGet 4, .const 1, .shrU, .call lowIdx, .localSet 6],
   .const 0, .localSet 5,
   .loop 0 0 (powBitProg mulIdx decIdx)]

private def powProgram (valIdx cntIdx incIdx lowIdx highIdx mulIdx decIdx : Nat) :
    Wasm.Program := [
  .localGet 0, .call valIdx,
  .localGet 1, .call valIdx,
  .localGet 1, .call cntIdx, .localSet 2,
  .const 3, .localSet 7,
  .localGet 0, .localSet 8,
  .localGet 8, .call incIdx,
  .localGet 2, .localGet 2, .add, .localSet 3,
  .localGet 1, .localGet 2, .const 1, .sub, .call highIdx, .const 0, .eq,
  .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
  .const 0, .localSet 4,
  .loop 0 0 (powPartProg lowIdx highIdx mulIdx decIdx)]

private theorem instructions_powFunction {sm : Fir.Wasm.Module}
    {valIdx cntIdx incIdx lowIdx highIdx mulIdx decIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some cntIdx)
    (hInc : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hLow : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some lowIdx)
    (hHigh : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some highIdx)
    (hMul : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) = some mulIdx)
    (hDec : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx) :
    FirTalos.instructions sm ResidentNatArithmetic.powFunction []
      ResidentNatArithmetic.powFunction.body =
      .ok (powProgram valIdx cntIdx incIdx lowIdx highIdx mulIdx decIdx) := by
  let f := ResidentNatArithmetic.powFunction
  have h0 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightCountLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) partCountLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) partIndexLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) bitIndexLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) wordLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) resultLocal = some 7 := by decide
  have h8 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) factorLocal = some 8 := by decide
  have h9 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) temporaryLocal = some 9 := by decide
  have hL0 : FirTalos.findLabel? [none, some powBitLoop, some powPartLoop] powPartLoop = some 2 := by decide
  have hL1 : FirTalos.findLabel? [some powBitLoop, some powPartLoop] powBitLoop = some 0 := by decide
  have hDecRes : ∀ ls, FirTalos.instructions sm f ls (releaseLocal resultLocal) =
      .ok (decCheckedProg 7 decIdx) := fun ls => by
    simp only [releaseLocal, ResidentRelease.checkedDecrementLocal, checkedDecrementLocalCalls,
      ResidentRelease.equalsConst, decCheckedProg, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h7, hDec,
      Bind.bind, Except.bind, pure, Except.pure]
  have hDecFac : ∀ ls, FirTalos.instructions sm f ls (releaseLocal factorLocal) =
      .ok (decCheckedProg 8 decIdx) := fun ls => by
    simp only [releaseLocal, ResidentRelease.checkedDecrementLocal, checkedDecrementLocalCalls,
      ResidentRelease.equalsConst, decCheckedProg, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h8, hDec,
      Bind.bind, Except.bind, pure, Except.pure]
  have hFin : ∀ ls, FirTalos.instructions sm f ls powFinish = .ok (powFinishProg decIdx) := fun ls => by
    unfold powFinish powFinishProg
    refine instructions_append (hDecFac ls) ?_
    simp only [FirTalos.instructions, FirTalos.instruction, h7,
      Bind.bind, Except.bind, pure, Except.pure]
  have hRepProd : ∀ ls, FirTalos.instructions sm f ls (replaceWithProduct resultLocal factorLocal) =
      .ok ([.localGet 7, .localGet 8, .call mulIdx, .localSet 9] ++ decCheckedProg 7 decIdx ++
        [.localGet 9, .localSet 7]) := fun ls => by
    unfold replaceWithProduct
    refine instructions_append (instructions_append ?_ (hDecRes ls)) ?_
    · simp only [FirTalos.instructions, FirTalos.instruction, h7, h8, h9, hMul,
        Bind.bind, Except.bind, pure, Except.pure]
    · simp only [FirTalos.instructions, FirTalos.instruction, h9, h7,
        Bind.bind, Except.bind, pure, Except.pure]
  have hBit : FirTalos.instructions sm f [some powBitLoop, some powPartLoop] powBitBody =
      .ok (powBitProg mulIdx decIdx) := by
    have hB1 : FirTalos.instructions sm f [some powBitLoop, some powPartLoop]
        [.localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localGet partCountLocal, .i32Eq,
         .localGet wordLocal, .i32Const .uint32 0, .i32Eq, .i32And,
         .ifElse powFinish [],
         .localGet bitIndexLocal, .i32Const .uint32 32, .i32Eq,
         .ifElse [.localGet partIndexLocal, .i32Const .uint32 1, .i32Add,
           .localSet partIndexLocal, .br powPartLoop] [],
         .localGet wordLocal, .i32Const .uint32 1, .i32And,
         .ifElse (replaceWithProduct resultLocal factorLocal) [],
         .localGet wordLocal, .i32Const .uint32 1, .i32ShrU, .localSet wordLocal,
         .localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localGet partCountLocal, .i32Eq,
         .localGet wordLocal, .i32Const .uint32 0, .i32Eq, .i32And,
         .ifElse powFinish [],
         .localGet factorLocal, .localGet factorLocal,
         .call (.declaration (ResidentNatArithmetic.externalName `Nat.mul)),
         .localSet temporaryLocal] =
        .ok [.localGet 4, .const 1, .add, .localGet 3, .eq,
             .localGet 6, .const 0, .eq, .and, .iff 0 0 (powFinishProg decIdx) [],
             .localGet 5, .const 32, .eq,
             .iff 0 0 [.localGet 4, .const 1, .add, .localSet 4, .br 2] [],
             .localGet 6, .const 1, .and,
             .iff 0 0 ([.localGet 7, .localGet 8, .call mulIdx, .localSet 9] ++
               decCheckedProg 7 decIdx ++ [.localGet 9, .localSet 7]) [],
             .localGet 6, .const 1, .shrU, .localSet 6,
             .localGet 4, .const 1, .add, .localGet 3, .eq,
             .localGet 6, .const 0, .eq, .and, .iff 0 0 (powFinishProg decIdx) [],
             .localGet 8, .localGet 8, .call mulIdx, .localSet 9] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h4, h3, h6, h5, h8, h9,
        hFin, hL0, hRepProd, hMul, Bind.bind, Except.bind, pure, Except.pure]
    have hB2 : FirTalos.instructions sm f [some powBitLoop, some powPartLoop]
        [.localGet temporaryLocal, .localSet factorLocal,
         .localGet bitIndexLocal, .i32Const .uint32 1, .i32Add, .localSet bitIndexLocal,
         .br powBitLoop] =
        .ok [.localGet 9, .localSet 8, .localGet 5, .const 1, .add, .localSet 5, .br 0] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h9, h8, h5, hL1,
        Bind.bind, Except.bind, pure, Except.pure]
    unfold powBitBody powBitProg
    exact instructions_append (instructions_append hB1 (hDecFac _)) hB2
  have hPart : FirTalos.instructions sm f [some powPartLoop] powPartBody =
      .ok (powPartProg lowIdx highIdx mulIdx decIdx) := by
    unfold powPartBody
    have hP1 : FirTalos.instructions sm f [some powPartLoop]
        [.localGet partIndexLocal, .localGet partCountLocal, .i32Eq, .ifElse powFinish []] =
        .ok [.localGet 4, .localGet 3, .eq, .iff 0 0 (powFinishProg decIdx) []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h4, h3, hFin,
        Bind.bind, Except.bind, pure, Except.pure]
    have hP2 : FirTalos.instructions sm f [some powPartLoop]
        (naturalPart rightParam partIndexLocal wordLocal) =
        .ok [.localGet 4, .const 1, .and,
             .iff 0 0
               [.localGet 1, .localGet 4, .const 1, .shrU, .call highIdx, .localSet 6]
               [.localGet 1, .localGet 4, .const 1, .shrU, .call lowIdx, .localSet 6]] := by
      simp only [naturalPart, FirTalos.instructions, FirTalos.instruction, h4, h1, h6, hHigh, hLow,
        Bind.bind, Except.bind, pure, Except.pure]
    have hP3 : FirTalos.instructions sm f [some powPartLoop]
        [.i32Const .uint32 0, .localSet bitIndexLocal, .loop powBitLoop powBitBody] =
        .ok [.const 0, .localSet 5, .loop 0 0 (powBitProg mulIdx decIdx)] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h5, hBit,
        Bind.bind, Except.bind, pure, Except.pure]
    simpa [powPartProg] using instructions_append (instructions_append hP1 hP2) hP3
  have hPre1 : FirTalos.instructions sm f []
      (validateInputs ++ naturalCount rightParam rightCountLocal ++
        [.i32Const .tobject 3, .localSet resultLocal,
         .localGet leftParam, .localSet factorLocal] ++ incrementLocal factorLocal) =
      .ok [.localGet 0, .call valIdx, .localGet 1, .call valIdx,
           .localGet 1, .call cntIdx, .localSet 2,
           .const 3, .localSet 7, .localGet 0, .localSet 8, .localGet 8, .call incIdx] := by
    simp only [validateInputs, naturalCount, incrementLocal, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h7, h8, hVal, hCnt, hInc,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPre2 : FirTalos.instructions sm f []
      (computePartCount rightParam rightCountLocal ++ [.i32Const .uint32 0, .localSet partIndexLocal]) =
      .ok [.localGet 2, .localGet 2, .add, .localSet 3,
           .localGet 1, .localGet 2, .const 1, .sub, .call highIdx, .const 0, .eq,
           .iff 0 0 [.localGet 3, .const 1, .sub, .localSet 3] [],
           .const 0, .localSet 4] := by
    simp only [computePartCount, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h2, h3, h1, h4, hHigh,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBodyEq : f.body =
      (validateInputs ++ naturalCount rightParam rightCountLocal ++
        [.i32Const .tobject 3, .localSet resultLocal,
         .localGet leftParam, .localSet factorLocal] ++ incrementLocal factorLocal) ++
      (computePartCount rightParam rightCountLocal ++ [.i32Const .uint32 0, .localSet partIndexLocal]) ++
      [.loop powPartLoop powPartBody] := by
    simp [f, ResidentNatArithmetic.powFunction, List.append_assoc]
  change FirTalos.instructions sm f [] f.body = _
  rw [hBodyEq]
  simpa [powProgram] using
    instructions_append (instructions_append hPre1 hPre2) (instructions_loop_singleton hPart)

private theorem powBitProg_unfold (mulIdx decIdx : Nat) :
    powBitProg mulIdx decIdx =
    .localGet 4 :: .const 1 :: .add :: .localGet 3 :: .eq ::
    .localGet 6 :: .const 0 :: .eq :: .and ::
    .iff 0 0 (powFinishProg decIdx) [] ::
    .localGet 5 :: .const 32 :: .eq ::
    .iff 0 0 [.localGet 4, .const 1, .add, .localSet 4, .br 2] [] ::
    .localGet 6 :: .const 1 :: .and ::
    .iff 0 0
      ([.localGet 7, .localGet 8, .call mulIdx, .localSet 9] ++
       decCheckedProg 7 decIdx ++ [.localGet 9, .localSet 7]) [] ::
    ([.localGet 6, .const 1, .shrU, .localSet 6,
      .localGet 4, .const 1, .add, .localGet 3, .eq,
      .localGet 6, .const 0, .eq, .and,
      .iff 0 0 (powFinishProg decIdx) [],
      .localGet 8, .localGet 8, .call mulIdx, .localSet 9] ++
     decCheckedProg 8 decIdx ++
     [.localGet 9, .localSet 8,
      .localGet 5, .const 1, .add, .localSet 5, .br 0]) := by
  simp only [powBitProg, List.cons_append, List.nil_append]

private theorem powPartProg_unfold (lowIdx highIdx mulIdx decIdx : Nat) :
    powPartProg lowIdx highIdx mulIdx decIdx =
    .localGet 4 :: .localGet 3 :: .eq :: .iff 0 0 (powFinishProg decIdx) [] ::
    .localGet 4 :: .const 1 :: .and ::
    .iff 0 0
      [.localGet 1, .localGet 4, .const 1, .shrU, .call highIdx, .localSet 6]
      [.localGet 1, .localGet 4, .const 1, .shrU, .call lowIdx, .localSet 6] ::
    .const 0 :: .localSet 5 ::
    .loop 0 0 (powBitProg mulIdx decIdx) :: [] := rfl

/-- Complete non-allocating binary exponentiation proof for `ResidentNatArithmetic.powFunction`
(`fir_ext_Nat_pow`) on EVERY immediate pair `x, y ≤ maxImmediatePayload` whose
power fits in `maxImmediatePayload` (`x ^ y ≤ maxImmediatePayload`, including
`x ^ 0 = 1`, `0 ^ y`, `1 ^ y`, and all general small powers), with `0 < store.mem.pages`.
Proves the early-exit check before final squaring ensures zero intermediate
allocations and leaves `store` completely unchanged. -/
theorem terminatesWith_powFunction_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hx : xv ≤ maxImmediatePayload) (hy : yv ≤ maxImmediatePayload)
    (hPow : xv ^ yv ≤ maxImmediatePayload) (pagesPos : 0 < store.mem.pages) :
    TerminatesWith env n core.powIdx store
      (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (xv ^ yv)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.powAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.powAdapted
    (instructions_powFunction core.validateNaturalAt core.naturalCountAt core.incOnceAt
      core.naturalLowAt core.naturalHighAt core.mulAt core.decOnceAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.powNotImport core.powInstalled
  rw [hBody]
  have hP : core.powFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : core.powFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : core.powFn.results.length = 1 := by rw [resultsEq]; rfl
  let post : Wasm.Assertion host :=
    FirTalos.Correctness.FunctionBodyPost core.powFn
      (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (xv ^ yv)) :: tail)
  have hRetPost : ∀ (r : Nat), r = xv ^ yv → post (.Return store [.i32 (encNat r)]) := by
    rintro r rfl
    simp [post, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  have hMax := maxImm_eq; have h32 := u32_size_eq; have h64 := u64_size_eq
  let mkLoc : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Wasm.Locals :=
    fun bitIdx wordV resV facV tmpV => {
      params := [.i32 (encNat xv), .i32 (encNat yv)]
      locals := [.i32 1, .i32 1, .i32 0, .i32 bitIdx, .i32 wordV, .i32 resV, .i32 facV, .i32 tmpV]
      values := [] }
  have hBitLoop : ∀ (Qbit : Wasm.Assertion host),
      (∀ (r : Nat), r = xv ^ yv → Qbit (.Return store [.i32 (encNat r)])) →
      ∀ (w : Nat) (b res fac : Nat) (tmpV : UInt32),
      b ≤ 32 → w < 2 ^ (32 - b) →
      res ≤ maxImmediatePayload → fac ≤ maxImmediatePayload →
      res * fac ^ w = xv ^ yv →
      (fac = 0 ∨ 1 ≤ res) →
      Wasm.wp n [.loop 0 0 (powBitProg core.mulIdx core.decOnceIdx)]
        Qbit
        store (mkLoc (UInt32.ofNat b) (UInt32.ofNat w) (encNat res) (encNat fac) tmpV) env := by
    intro Qbit hQret w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro b res fac tmpV hb hWlt hResFits hFacFits hInv hPosOrZero
      have hWlt32 : w < UInt32.size := by
        have : 2 ^ (32 - b) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      apply wp_loop_round_unfold rfl (powBitProg_unfold core.mulIdx core.decOnceIdx)
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, mkLoc, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hw0 : w = 0
      · subst hw0
        have hInv0 : res = xv ^ yv := by simpa using hInv
        rw [ifTrue' (by decide : (1 + (0 : UInt32)) = 1), ifTrue' (by decide : UInt32.ofNat 0 = 0)]
        rw [ifTrue' (by decide : ((1 : UInt32) &&& 1) ≠ 0)]
        unfold powFinishProg
        apply wp_decChecked_immediate hFacFits (by simp [Wasm.Locals.get])
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ret_cons]
        exact hQret res hInv0
      · have hWne0 : UInt32.ofNat w ≠ 0 := by
          intro h; apply hw0
          have hN := congrArg UInt32.toNat h
          rw [UInt32.toNat_ofNat_of_lt' hWlt32] at hN; exact hN
        have hbLt32 : b < 32 := by
          by_contra hGe
          have hEq : 32 - b = 0 := by omega
          rw [hEq] at hWlt; omega
        have hbNe32 : UInt32.ofNat b ≠ 32 := by
          intro h
          have hN := congrArg UInt32.toNat h
          rw [UInt32.toNat_ofNat_of_lt' (by omega)] at hN
          change b = 32 at hN; omega
        rw [ifTrue' (by decide : (1 + (0 : UInt32)) = 1), ifFalse' hWne0]
        rw [ifFalse' (by decide : ¬ ((0 : UInt32) &&& 1) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ifFalse' hbNe32, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_and_cons]
        have hAfterOdd : ∀ (Qloop : Wasm.Assertion host) (res' : Nat) (tmp1 : UInt32),
            res' ≤ maxImmediatePayload →
            res' * fac ^ (2 * (w / 2)) = xv ^ yv →
            (fac = 0 ∨ 1 ≤ res') →
            (∀ (r : Nat), r = xv ^ yv → Qloop (.Return store [.i32 (encNat r)])) →
            (∀ (facSq : Nat),
              facSq = fac * fac →
              facSq ≤ maxImmediatePayload →
              res' * facSq ^ (w / 2) = xv ^ yv →
              (facSq = 0 ∨ 1 ≤ res') →
              w / 2 < 2 ^ (32 - (b + 1)) →
              Qloop (.Break 0 store
                (mkLoc (UInt32.ofNat (b + 1)) (UInt32.ofNat (w / 2))
                  (encNat res') (encNat facSq) (encNat facSq)))) →
            Wasm.wp n
              ([.localGet 6, .const 1, .shrU, .localSet 6,
                .localGet 4, .const 1, .add, .localGet 3, .eq,
                .localGet 6, .const 0, .eq, .and,
                .iff 0 0 (powFinishProg core.decOnceIdx) [],
                .localGet 8, .localGet 8, .call core.mulIdx, .localSet 9] ++
                decCheckedProg 8 core.decOnceIdx ++
                [.localGet 9, .localSet 8,
                 .localGet 5, .const 1, .add, .localSet 5, .br 0])
              Qloop
              store (mkLoc (UInt32.ofNat b) (UInt32.ofNat w) (encNat res') (encNat fac) tmp1) env := by
          intro Qloop res' tmp1 hRes'Fits hInv' hPosOrZero' hQret hQbr0
          have hShrW : UInt32.ofNat w >>> ((1 : UInt32) % 32) = UInt32.ofNat (w / 2) := by
            apply UInt32.toNat_inj.mp
            rw [show ((1 : UInt32) % 32) = 1 from rfl, UInt32.toNat_shiftRight,
              UInt32.toNat_ofNat_of_lt' hWlt32, UInt32.toNat_ofNat_of_lt' (by omega)]
            change w >>> (1 % 32) = w / 2
            rw [Nat.shiftRight_eq_div_pow]
          simp only [List.cons_append, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get,
            mkLoc, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
            Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShrW,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
            Wasm.wp_add_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases hw2 : w / 2 = 0
          · have hResEq : res' = xv ^ yv := by simpa [hw2] using hInv'
            rw [hw2, ifTrue' (by decide : UInt32.ofNat 0 = 0),
              ifTrue' (by decide : (1 : UInt32) + 0 = 1),
              ifTrue' (by decide : ((1 : UInt32) &&& 1) ≠ 0)]
            unfold powFinishProg
            apply wp_decChecked_immediate hFacFits (by simp [Wasm.Locals.get])
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
              Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ret_cons]
            exact hQret res' hResEq
          · have hW2ne0 : UInt32.ofNat (w / 2) ≠ 0 := by
              intro h; apply hw2
              have hN := congrArg UInt32.toNat h
              rw [UInt32.toNat_ofNat_of_lt' (by omega)] at hN; exact hN
            rw [ifTrue' (by decide : (1 + (0 : UInt32)) = 1), ifFalse' hW2ne0]
            rw [ifFalse' (by decide : ¬ ((0 : UInt32) &&& 1) ≠ 0)]
            simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
              Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
              Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
              List.getElem?_cons_zero, List.getElem?_cons_succ]
            have hFacSqFits : fac * fac ≤ maxImmediatePayload := by
              rcases hPosOrZero' with rfl | hResPos
              · simp
              · by_cases hFac0 : fac = 0
                · simp [hFac0]
                · have hFacPos : 1 ≤ fac := Nat.pos_of_ne_zero hFac0
                  have hW2Pos : 1 ≤ w / 2 := Nat.pos_of_ne_zero hw2
                  have hSqLePow : fac * fac ≤ (fac * fac) ^ (w / 2) := by
                    calc fac * fac = (fac * fac) ^ 1 := (Nat.pow_one _).symm
                      _ ≤ (fac * fac) ^ (w / 2) :=
                        Nat.pow_le_pow_right (Nat.mul_pos hFacPos hFacPos) hW2Pos
                  have hPowEq : (fac * fac) ^ (w / 2) = fac ^ (2 * (w / 2)) := by
                    rw [← Nat.pow_two, ← Nat.pow_mul]
                  have hLeRes : (fac * fac) ^ (w / 2) ≤ res' * (fac * fac) ^ (w / 2) :=
                    Nat.le_mul_of_pos_left _ hResPos
                  rw [hPowEq] at hSqLePow hLeRes
                  rw [hInv'] at hLeRes
                  exact Nat.le_trans hSqLePow (Nat.le_trans hLeRes hPow)
            apply Wasm.wp_call_tw (terminatesWith_mulFunction_immediate core hFacFits hFacFits hFacSqFits pagesPos)
            rintro store _ ⟨rfl, rfl⟩
            simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
              Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
              List.set_cons_succ, List.set_cons_zero]
            apply wp_decChecked_immediate hFacFits (by simp [Wasm.Locals.get])
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
              Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
              List.getElem?_cons_zero, List.getElem?_cons_succ,
              Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
              Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_br_cons]
            have hBadd : (1 : UInt32) + UInt32.ofNat b = UInt32.ofNat (b + 1) := by
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
                UInt32.toNat_ofNat_of_lt' (by omega)]
              change (1 + b) % UInt32.size = b + 1
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hW2Lt : w / 2 < 2 ^ (32 - (b + 1)) := by
              rw [Nat.div_lt_iff_lt_mul (by decide)]
              have hEq : 2 ^ (32 - (b + 1)) * 2 = 2 ^ (32 - b) := by
                rw [← Nat.pow_succ]; congr 1; omega
              rw [hEq]; exact hWlt
            have hInv2 : res' * (fac * fac) ^ (w / 2) = xv ^ yv := by
              rw [← Nat.pow_two, ← Nat.pow_mul]; exact hInv'
            have hPosOrZero2 : fac * fac = 0 ∨ 1 ≤ res' := by
              rcases hPosOrZero' with rfl | h1
              · exact .inl (by simp)
              · exact .inr h1
            rw [hBadd]
            simpa only [mkLoc] using hQbr0 (fac * fac) rfl hFacSqFits hInv2 hPosOrZero2 hW2Lt
        have hAnd1 : (1 : UInt32) &&& UInt32.ofNat w = UInt32.ofNat (w % 2) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hWlt32,
            UInt32.toNat_ofNat_of_lt' (by omega)]
          change 1 &&& w = w % 2
          rw [Nat.and_comm, Nat.and_one_is_mod]
        apply Wasm.wp_iff_cons rfl
        rw [hAnd1]
        by_cases hOdd : w % 2 = 1
        · rw [hOdd, ifTrue' (by decide : (UInt32.ofNat 1) ≠ 0)]
          rw [List.append_assoc, List.cons_append, List.cons_append, List.cons_append,
            List.cons_append, List.nil_append, Wasm.wp_localGet_cons]
          simp only [Wasm.Locals.get, List.length_cons, List.length_nil, Nat.zero_add,
            Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [Wasm.wp_localGet_cons]
          simp only [Wasm.Locals.get, List.length_cons, List.length_nil, Nat.zero_add,
            Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ]
          have hMulFits : res * fac ≤ maxImmediatePayload := by
            by_cases hFac0 : fac = 0
            · simp [hFac0]
            · have hFacPos : 1 ≤ fac := Nat.pos_of_ne_zero hFac0
              have hWpos : 1 ≤ w := Nat.pos_of_ne_zero hw0
              have hLe : res * fac ≤ res * fac ^ w :=
                Nat.mul_le_mul_left res (by
                  calc fac = fac ^ 1 := (Nat.pow_one _).symm
                    _ ≤ fac ^ w := Nat.pow_le_pow_right hFacPos hWpos)
              rw [hInv] at hLe
              exact Nat.le_trans hLe hPow
          apply Wasm.wp_call_tw (terminatesWith_mulFunction_immediate core hResFits hFacFits hMulFits pagesPos)
          rintro store _ ⟨rfl, rfl⟩
          simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.set_cons_succ, List.set_cons_zero]
          apply wp_decChecked_immediate hResFits (by simp [Wasm.Locals.get])
          rw [Wasm.wp_localGet_cons]
          simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          have hInv' : (res * fac) * fac ^ (2 * (w / 2)) = xv ^ yv := by
            rw [Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one,
              show 2 * (w / 2) + 1 = w by omega]; exact hInv
          have hPosOrZero' : fac = 0 ∨ 1 ≤ res * fac := by
            rcases hPosOrZero with rfl | h1
            · exact .inl rfl
            · by_cases hf0 : fac = 0
              · exact .inl hf0
              · exact .inr (Nat.mul_pos h1 (Nat.pos_of_ne_zero hf0))
          apply hAfterOdd _ (res * fac) (encNat (res * fac)) hMulFits hInv' hPosOrZero'
          · exact hQret
          · intro facSq _ hFacSqFits hInv2 hPosOrZero2 hW2Lt
            simpa only [List.take_zero, List.nil_append] using
              ih (w / 2) (by omega) (b + 1) (res * fac) facSq (encNat facSq)
                (by omega) hW2Lt hMulFits hFacSqFits hInv2 hPosOrZero2
        · have hEven : w % 2 = 0 := by omega
          rw [hEven, ifFalse' (by decide : ¬ (UInt32.ofNat 0) ≠ 0)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          have hInv' : res * fac ^ (2 * (w / 2)) = xv ^ yv := by
            rw [show 2 * (w / 2) = w by omega]; exact hInv
          apply hAfterOdd _ res tmpV hResFits hInv' hPosOrZero
          · exact hQret
          · intro facSq _ hFacSqFits hInv2 hPosOrZero2 hW2Lt
            simpa only [List.take_zero, List.nil_append] using
              ih (w / 2) (by omega) (b + 1) res facSq (encNat facSq)
                (by omega) hW2Lt hResFits hFacSqFits hInv2 hPosOrZero2
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, powProgram, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hx))
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hy))
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_naturalCount core.toCompareCoreInstalled memRel (NatWordRel.ofEnc hy))
  rintro store _ ⟨rfl, rfl⟩
  have hLen1 : (naturalLimbs yv).length = 1 := by rw [immediate_nat_limbs yv hy]; rfl
  rw [hLen1, show UInt32.ofNat 1 = 1 from rfl]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_incOnce_immediate core (encNat_odd hx))
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_sub_cons]
  rw [show (1 : UInt32) + 1 = 2 from rfl, show (1 : UInt32) - 1 = 0 from rfl]
  have hHigh0 := terminatesWith_naturalLimb_immediate (env := env) (store := store) (tail := [])
    core.toCompareCoreInstalled hy (part := .high) (idx := 0) rfl
  rw [← encNat_eq_encodeImmediate hy] at hHigh0
  apply Wasm.wp_call_tw hHigh0
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  simp only [↓reduceIte]
  rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_sub_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  rw [show (2 : UInt32) - 1 = 1 from rfl]
  apply wp_loop_round_unfold rfl (powPartProg_unfold core.naturalLowIdx core.naturalHighIdx core.mulIdx core.decOnceIdx)
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse' (by decide : (0 : UInt32) ≠ 1), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse' (by decide : ¬ (1 &&& (0 : UInt32)) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_shrU_cons]
  have hShr0 : (0 : UInt32) >>> ((1 : UInt32) % 32) = 0 := rfl
  rw [hShr0]
  have hLow0 := terminatesWith_naturalLimb_immediate (env := env) (store := store) (tail := [])
    core.toCompareCoreInstalled hy (part := .low) (idx := 0) rfl
  rw [← encNat_eq_encodeImmediate hy] at hLow0
  apply Wasm.wp_call_tw hLow0
  rintro store _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, Wasm.wp_nil, List.take_zero, List.drop_zero,
    List.nil_append]
  rw [show (3 : UInt32) = encNat 1 from rfl]
  apply hBitLoop _ _ yv 0 1 xv 0 (by decide) (by omega) (by omega) hx (by simp) (.inr (by decide))
  exact hRetPost

/-- Unified execution theorem covering ALL FOUR `Nat.{mul,div,mod,pow}` resident
helpers on immediate operands with immediate results (`op.specFn xv yv ≤ maxImmediatePayload`):
exact mathematical result, zero heap allocation, store completely unchanged. -/
theorem natMulDiv_runs_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) (op : NatMulDivOp)
    {s : MemoryState} {store : Wasm.Store host} {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hx : xv ≤ maxImmediatePayload) (hy : yv ≤ maxImmediatePayload)
    (hRes : op.specFn xv yv ≤ maxImmediatePayload) (pagesPos : 0 < store.mem.pages) :
    TerminatesWith env n (core.opIdx op) store
      (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (op.specFn xv yv)) :: tail) := by
  cases op with
  | mul => exact terminatesWith_mulFunction_immediate core hx hy hRes pagesPos
  | div => exact terminatesWith_divFunction_immediate core memRel hx hy pagesPos
  | mod => exact terminatesWith_modFunction_immediate core hx hy pagesPos
  | pow => exact terminatesWith_powFunction_immediate core memRel hx hy hRes pagesPos

end ExecutionDivPow

/-! ## 4. `HostedStoreRel` / `Pinned` `externalStep` refinement bridge -/

section HostedBridge

open FirTalos.Binary.HelperStays (Same)
open private applyStep applySteps from Fir.Wasm.Emit.ResidentLinker

open FirTalos.Linking.NatDecision (Pinned scalarTargetOracle CanonicalBigNums
  CanonicalNatOperand pinned_hostedStoreRel_silent_event pages_pos_of_frontier)

private theorem scalarTable_natMulDiv_some {op : NatMulDivOp} {cs : List Content} {c : Content}
    (hTab : scalarTable op.declName cs = some c) :
    ∃ cL cR x y, cs = [cL, cR] ∧
      Leaf.read (α := Nat) cL = some x ∧ Leaf.read (α := Nat) cR = some y ∧
      c = Leaf.give (op.specFn x y) := by
  have hLT : leafTable op.declName = natTable op.declName := by cases op <;> rfl
  simp only [scalarTable, hLT, Option.bind_eq_bind] at hTab
  cases op <;>
    (simp only [NatMulDivOp.declName, natTable, fn2, fn2?, Option.bind_some] at hTab
     rcases cs with _ | ⟨cL, _ | ⟨cR, _ | _⟩⟩ <;> try cases hTab
     cases hL : Leaf.read (α := Nat) cL with
     | none => simp [hL] at hTab
     | some x =>
       cases hR : Leaf.read (α := Nat) cR with
       | none => simp [hL, hR] at hTab
       | some y =>
         simp only [hL, hR, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTab
         exact ⟨cL, cR, x, y, rfl, hL, hR, hTab.symm⟩)

private theorem contentsAt_two_eq {s : MemoryState} {ps : Array Spec.Param}
    {a0 a1 : ConcreteValue} {c0 c1 : Content}
    (h : contentsAt s ps #[a0, a1] = some [c0, c1]) :
    ∃ p0 p1, decode s (paramType p0) a0 = some c0 ∧ decode s (paramType p1) a1 = some c1 := by
  unfold contentsAt at h
  rcases hPs : ps.toList with _ | ⟨p0, _ | ⟨p1, _⟩⟩
  · simp [hPs] at h
  · simp [hPs] at h
    cases hd0 : decode s (paramType p0) a0 <;> simp [hd0] at h
  · simp only [hPs, List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, Pure.pure] at h
    cases hd0 : decode s (paramType p0) a0 with
    | none => simp [hd0] at h
    | some x0 =>
      rw [hd0] at h
      cases hd1 : decode s (paramType p1) a1 with
      | none => simp [hd1] at h
      | some x1 =>
        simp only [hd1, Option.some.injEq, List.cons.injEq] at h
        exact ⟨p0, p1, by rw [hd0, h.1], by rw [hd1, h.2.1]⟩

private theorem decodePhysicalLanes_two_i32 {k0 k1 : AbiKind}
    {args : List Value} {lanes : List LaneValue}
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hOk : decodePhysicalLanes 0 [k0, k1] args = .ok lanes) :
    ∃ lw rw : UInt32, args = [.i32 lw, .i32 rw] ∧
      lanes = [.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] := by
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · simp [decodePhysicalLanes] at hOk
  · simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hOk
    cases h0 : decodePhysicalLane k0 v0 with
    | error e => cases e <;> simp [h0] at hOk
    | ok l0 => simp [h0] at hOk
  · cases v0 <;> cases v1 <;>
      simp [decodePhysicalLanes, decodePhysicalLane, hK0, hK1,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    exact ⟨_, _, rfl, hOk.symm⟩
  · simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hOk
    cases h0 : decodePhysicalLane k0 v0 with
    | error e => cases e <;> simp [h0] at hOk
    | ok l0 =>
      rw [h0] at hOk
      cases h1 : decodePhysicalLane k1 v1 with
      | error e => cases e <;> simp [h1] at hOk
      | ok l1 => simp [h1] at hOk

private theorem decodeWord_tagged_eq {s : MemoryState} {w : Word32} {n : Nat}
    {hBnd : n ≤ WordSize.bits32.maxTaggedPayload}
    (hDec : decodeWord s w = some (.tagged n hBnd)) :
    UInt32.ofNat w.value = UInt32.ofNat (Word32.encodeImmediate n hBnd).value := by
  unfold decodeWord at hDec
  cases hC : w.classify with
  | immediate =>
    rw [hC] at hDec
    unfold Word32.decodeImmediate? at hDec
    rw [hC] at hDec
    simp only [↓reduceIte, Option.bind_some] at hDec
    by_cases hIn : w.value / 2 ≤ WordSize.bits32.maxTaggedPayload
    · rw [dite_eq_left hIn] at hDec
      have hN : w.value / 2 = n := Content.tagged.inj (Option.some.inj hDec)
      have hOdd : w.value % 2 = 1 := by
        unfold Word32.classify at hC
        by_contra hNot
        have hEven : w.value % 2 = 0 := by omega
        simp only [hEven] at hC
        by_cases hZ : w.value = 0 <;> by_cases hA : w.value % target.heapAlignment = 0 <;>
          simp [hZ, hA] at hC
      have hEq : w.value = n * 2 + 1 := by omega
      change UInt32.ofNat w.value = UInt32.ofNat (n * 2 + 1)
      rw [← hEq]
    · rw [dite_eq_right hIn] at hDec; cases hDec
  | heap => rw [hC] at hDec; cases hR : readObject s w <;> simp [hR] at hDec
  | sentinel => rw [hC] at hDec; cases hDec
  | invalid => rw [hC] at hDec; cases hDec

private theorem decode_natWordRel {start : Nat} {s t : MemoryState} {ty : ImpureType}
    {w : Word32} {c : Content} {x : Nat}
    (mir : Mirrors start s t) (hCanon : CanonicalNatOperand start s w)
    (hDec : decode s ty (.word32 w) = some c)
    (hRead : Leaf.read (α := Nat) c = some x) :
    NatWordRel t (UInt32.ofNat w.value) x := by
  have hWord : decodeWord s w = some c := by
    cases ty with
    | scalar sc => cases sc <;> simp [decode] at hDec <;> subst c <;> simp [Leaf.read] at hRead
    | _ => simpa [decode] using hDec
  cases c with
  | tagged n hBnd =>
    simp only [Leaf.read, Option.some.injEq] at hRead; subst x
    rw [decodeWord_tagged_eq hWord]
    exact .immediate n hBnd
  | leaf o =>
    cases o with
    | natural m =>
      simp only [Leaf.read, Option.some.injEq] at hRead; subst x
      unfold decodeWord at hWord
      cases hC : w.classify with
      | heap =>
        rw [hC] at hWord
        cases hObj : readObject s w with
        | none => simp [hObj] at hWord
        | some obj =>
          simp only [hObj, Option.map_some, Option.some.injEq, Content.leaf.injEq] at hWord
          subst obj
          unfold readObject at hObj
          cases hHdr : s.readLiveHeader w with
          | error => simp [hHdr] at hObj
          | ok hdr =>
            rw [hHdr] at hObj
            dsimp only at hObj
            cases hK : hdr.kind with
            | natural =>
              rw [hK] at hObj
              cases hRN : readNatural s w with
              | error => simp [hRN, Except.toOption] at hObj
              | ok val =>
                simp only [hRN, Except.toOption, Option.map_some, Option.some.injEq,
                  Spec.HeapObject.natural.injEq] at hObj
                rw [hObj] at hRN
                obtain ⟨hdr', hAdm, hOwn⟩ := hCanon m hRN
                exact .heap w m hdr' (FirTalos.Linking.NatDecision.NaturalValidatorAdmission.of_mirrors mir hAdm hOwn)
            | _ =>
              rw [hK] at hObj
              simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hObj
      | immediate =>
        rw [hC] at hWord
        cases hI : w.decodeImmediate? with
        | none => simp [hI] at hWord
        | some n => simp only [hI, Option.bind_some] at hWord; split at hWord <;> cases hWord
      | sentinel => rw [hC] at hWord; cases hWord
      | invalid => rw [hC] at hWord; cases hWord
    | _ => simp [Leaf.read] at hRead
  | _ => simp [Leaf.read] at hRead

private theorem leafHost_obs_none {mod : Spec.Module} {table : Name → List Content → Option Content}
    {opName : Name} {args : Array ConcreteValue} {s : MemoryState} {w : Nat}
    {val : ConcreteValue} {s' : MemoryState} {w' : Nat} {obs : Option Observed}
    (h : leafHost mod table opName args s w = .ok val s' w' obs) : obs = none := by
  unfold leafHost at h
  cases hFind : mod.program.findDecl? opName with
  | none => rw [hFind] at h; cases h
  | some d =>
    rw [hFind] at h; dsimp only at h
    split at h
    · cases hCs : contentsAt s d.params args with
      | none => rw [hCs] at h; cases h
      | some cs =>
        rw [hCs] at h; simp only [Option.bind_some] at h
        cases hTab : table opName cs with
        | none => rw [hTab] at h; cases h
        | some c =>
          rw [hTab] at h; dsimp only at h
          split at h
          · rcases c with _ | x | ⟨n, p⟩ | o
            · simp [answer] at h; exact h.2.2.2.symm
            · simp [answer] at h; exact h.2.2.2.symm
            · simp [answer] at h; exact h.2.2.2.symm
            · simp only [answer] at h
              split at h
              · cases h
              · cases hA : allocateLeaf s o with
                | ok p => rw [hA] at h; simp at h; exact h.2.2.2.symm
                | error e => rw [hA] at h; cases h
          · cases h
    · cases h

private theorem natWordRel_of_odd {t : MemoryState} {w : UInt32} {x : Nat}
    (hRel : NatWordRel t w x) (hOdd : (w &&& 1) = 1) :
    x ≤ maxImmediatePayload ∧ w = encNat x := by
  cases hRel with
  | immediate n hBnd =>
    exact ⟨hBnd, (encNat_eq_encodeImmediate hBnd).symm⟩
  | heap addr n hdr adm =>
    exfalso
    have hHeap : addr.classify = .heap := by
      have hR := adm.headerRead
      by_contra hNe
      unfold MemoryState.readLiveHeader at hR
      simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hR
    have hEven : addr.value % 2 = 0 := by
      unfold Word32.classify at hHeap
      by_cases hZ : addr.value = 0
      · omega
      · by_cases hM : addr.value % 2 = 1
        · simp [hZ, hM] at hHeap
        · omega
    have h0 : (UInt32.ofNat addr.value &&& 1).toNat = 0 := by
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' addr.isLt]
      change addr.value &&& 1 = 0
      rw [Nat.and_one_is_mod]; exact hEven
    have h1 := congrArg UInt32.toNat hOdd
    rw [h0] at h1
    exact absurd h1 (by decide)

private theorem hostedStoreRel_pages_pos {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b) :
    0 < b.mem.pages := by
  obtain ⟨tMem, hMemRel, hMir⟩ := rel.store.memory
  have hBase : 0 < heapBase := by decide
  have hCur : 0 < a.host.runtime.heap.heapCursor := lt_of_lt_of_le (lt_of_lt_of_le hBase rel.startBase) rel.startLe
  have hSize : a.host.runtime.heap.heapCursor ≤ a.host.runtime.heap.memory.size := rel.frontier.cursorInBounds
  have hLe1 : a.host.runtime.heap.memory.size ≤ tMem.memory.size := hMir.size
  have hEq2 : tMem.memory.size = b.mem.pages * wasmPageBytes := hMemRel.size_eq
  have hPage : wasmPageBytes = 65536 := rfl
  rw [hPage] at hEq2
  omega

/-- Exact return characterization of `externalStep` for any `Nat.{mul,div,mod,pow}`
external under `Pinned (hostedServices.externals (scalarTargetOracle mod))` whenever
the mathematical result fits in `maxImmediatePayload`: returns
`[.i32 (encNat (op.specFn x y))]`, leaves heap/world/globals unchanged, appends
one silent (`observe = none`) event, and witnesses `NatWordRel` in the mirrored
linked memory `t`. -/
theorem externalStep_pinned_natMulDiv_smallResult
    {mod : Spec.Module} {start : Nat} {t : MemoryState}
    {extOp : ExternalOperation} {resultKind k0 k1 : AbiKind} {op : NatMulDivOp}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : extOp.name = op.declName)
    (hNotPanic : extOp.isPanicCore = false)
    (hPriv : (mod.metaOf extOp.name).publicIO = false)
    (hParams : extOp.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep extOp resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      NatWordRel t lw x ∧ NatWordRel t rw y ∧
      hostedServices.observe (scalarTargetOracle mod) e = none ∧
      (op.specFn x y ≤ maxImmediatePayload →
        out = [.i32 (encNat (op.specFn x y))] ∧
        a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e }) := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hDec] at hRet
    dsimp only at hRet
    rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest extOp resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with hReqDef
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable extOp.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest, ConcreteValue.ofLaneValue]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    cases hLH : leafHost mod scalarTable extOp.name
        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
        a.host.runtime.heap a.host.runtime.world with
    | refuse _ => rw [hLH] at hRet; simp [trap] at hRet
    | panic _ => rw [hLH] at hRet; simp [trap] at hRet
    | exhausted _ => rw [hLH] at hRet; simp [trap] at hRet
    | ok retVal retHeap retWorld retObs =>
      have hObsNone : retObs = none := leafHost_obs_none hLH
      have hLH' := hLH
      unfold leafHost at hLH'
      cases hFind : mod.program.findDecl? extOp.name with
      | none => rw [hFind] at hLH'; cases hLH'
      | some d =>
        rw [hFind] at hLH'; dsimp only at hLH'
        cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
            ((mod.metaOf extOp.name).resultMode == .owned)) with
        | false => rw [hLent] at hLH'; simp at hLH'
        | true =>
          rw [hLent] at hLH'; simp only [↓reduceIte] at hLH'
          cases hCs : contentsAt a.host.runtime.heap d.params
              #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
          | none => rw [hCs] at hLH'; simp at hLH'
          | some cs =>
            rw [hCs] at hLH'; simp only [Option.bind_some] at hLH'
            cases hTab : scalarTable extOp.name cs with
            | none => rw [hTab] at hLH'; cases hLH'
            | some c =>
              rw [hTab] at hLH'; dsimp only at hLH'
              cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
              | false => rw [hAnsOk] at hLH'; simp at hLH'
              | true =>
                rw [hAnsOk] at hLH'; simp only [↓reduceIte] at hLH'
                rw [hName] at hTab
                obtain ⟨cL, cR, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_natMulDiv_some hTab
                obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
                have hLW : NatWordRel t lw x := by
                  have h := decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 lw)) hDecL hRL
                  simpa [Word32.ofUInt32] using h
                have hRW : NatWordRel t rw y := by
                  have h := decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 rw)) hDecR hRR
                  simpa [Word32.ofUInt32] using h
                rw [hLH] at hRet
                simp only [] at hRet
                cases hTy : (retVal.toLaneValue.valueType == resultKind.valueType) with
                | false => rw [hTy] at hRet; simp [trap] at hRet
                | true =>
                  rw [hTy] at hRet
                  simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
                  obtain ⟨rfl, rfl⟩ := hRet
                  refine ⟨lw, rw, x, y,
                    req.event a.host.runtime.heap a.host.runtime.world retVal.toLaneValue retWorld,
                    rfl, hLW, hRW, ?_, ?_⟩
                  · simp only [hostedServices, ConcreteExternalRequest.event, req,
                      concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                      scalarTargetOracle, withPublicHost, hPriv]
                    have hArgsEq : Array.map ConcreteValue.ofLaneValue
                        #[LaneValue.word32 (Word32.ofUInt32 lw), LaneValue.word32 (Word32.ofUInt32 rw)] =
                        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] := by
                      simp [ConcreteValue.ofLaneValue]
                    rw [hArgsEq, hLH, hObsNone]
                  · intro hFits
                    have hFits' : op.specFn x y ≤ WordSize.bits32.maxTaggedPayload := hFits
                    have hGive : Leaf.give (op.specFn x y) = Content.tagged (op.specFn x y) hFits' := by
                      simp only [Leaf.give, dite_eq_left hFits']
                    rw [hGive] at hLH'
                    simp only [answer, TargetReply.ok.injEq] at hLH'
                    obtain ⟨rfl, rfl, rfl, _⟩ := hLH'
                    constructor
                    · simp only [ConcreteValue.toLaneValue, physicalOfLane, List.cons.injEq,
                        and_true, Value.i32.injEq]
                      exact (encNat_eq_encodeImmediate hFits).symm
                    · simp [ConcreteRuntimeState.applyExternalResponse]

/-- End-to-end `HostedStoreRel` refinement for ALL FOUR `Nat.{mul,div,mod,pow}`
resident helpers (`core.opIdx op`) on every immediate-operand, immediate-result
call under `Pinned (hostedServices.externals (scalarTargetOracle mod))`:
executes the closed binary helper to the exact `externalStep` return value while
preserving `Pinned ... HostedStoreRel` (including `ReportImage`) and
`CanonicalBigNums` with zero heap allocation. -/
theorem hosted_natMulDiv_immediate_refines
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {extOp : ExternalOperation} {resultKind k0 k1 : AbiKind} {op : NatMulDivOp}
    {a a' : Store Host} {b : Store Unit} {lw rw : UInt32} {out tail : List Value}
    (core : NatMulDivCoreInstalled sm n)
    (hRel : Pinned (hostedServices.externals (scalarTargetOracle mod))
      (HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : extOp.name = op.declName)
    (hNotPanic : extOp.isPanicCore = false)
    (hPriv : (mod.metaOf extOp.name).publicIO = false)
    (hParams : extOp.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hOddL : (lw &&& 1) = 1) (hOddR : (rw &&& 1) = 1)
    (hResBound : op.specFn (lw.toNat / 2) (rw.toNat / 2) ≤ maxImmediatePayload)
    (hRet : externalStep extOp resultKind a [.i32 lw, .i32 rw] = .Return out a') :
    TerminatesWith {} n (core.opIdx op) b (.i32 rw :: .i32 lw :: tail)
      (fun b' vs =>
        vs = out ++ tail ∧
        Pinned (hostedServices.externals (scalarTargetOracle mod))
          (HostedStoreRel n T start g world0 dispatch descriptors
            (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a' b' ∧
        CanonicalBigNums start a'.host.runtime.heap) := by
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.1.store.memory
  obtain ⟨lw', rw', x, y, e, hArgsEq, hLW, hRW, hSilent, hSmall⟩ :=
    externalStep_pinned_natMulDiv_smallResult hRel.2 hMir hCanon hName hNotPanic hPriv
      hParams hK0 hK1 hRet
  simp only [List.cons.injEq, Value.i32.injEq, and_true] at hArgsEq
  obtain ⟨rfl, rfl⟩ := hArgsEq
  obtain ⟨hx, rfl⟩ := natWordRel_of_odd hLW hOddL
  obtain ⟨hy, rfl⟩ := natWordRel_of_odd hRW hOddR
  have hDivX : (encNat x).toNat / 2 = x := by
    have hMax := maxImm_eq; have h32 := u32_size_eq
    unfold encNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hDivY : (encNat y).toNat / 2 = y := by
    have hMax := maxImm_eq; have h32 := u32_size_eq
    unfold encNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  rw [hDivX, hDivY] at hResBound
  obtain ⟨rfl, rfl⟩ := hSmall hResBound
  have hPages : 0 < b.mem.pages := hostedStoreRel_pages_pos hRel.1
  have hRun := natMulDiv_runs_immediate (env := {}) core op hMemRel hx hy hResBound hPages (tail := tail)
  obtain ⟨N, hN⟩ := hRun
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEval, hSt, rfl⟩ := hN fuel hle
  rw [hSt] at hEval
  refine ⟨_, b, hEval, rfl, pinned_hostedStoreRel_silent_event hRel hSilent, hCanon⟩

/-- End-to-end `HostedStoreRel` refinement for `Nat.div x 0 = 0` on **arbitrary
canonical heap `BigNat` OR immediate** dividends `x`! -/
theorem hosted_natDiv_zeroDivisor_refines
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {extOp : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {a a' : Store Host} {b : Store Unit} {lw : UInt32} {out tail : List Value}
    (core : NatMulDivCoreInstalled sm n)
    (hRel : Pinned (hostedServices.externals (scalarTargetOracle mod))
      (HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : extOp.name = NatMulDivOp.div.declName)
    (hNotPanic : extOp.isPanicCore = false)
    (hPriv : (mod.metaOf extOp.name).publicIO = false)
    (hParams : extOp.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep extOp resultKind a [.i32 lw, .i32 1] = .Return out a') :
    TerminatesWith {} n core.divIdx b (.i32 1 :: .i32 lw :: tail)
      (fun b' vs =>
        vs = out ++ tail ∧
        Pinned (hostedServices.externals (scalarTargetOracle mod))
          (HostedStoreRel n T start g world0 dispatch descriptors
            (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a' b' ∧
        CanonicalBigNums start a'.host.runtime.heap) := by
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.1.store.memory
  obtain ⟨lw', rw', x, y, e, hArgsEq, hLW, hRW, hSilent, hSmall⟩ :=
    externalStep_pinned_natMulDiv_smallResult (op := .div) hRel.2 hMir hCanon hName hNotPanic hPriv
      hParams hK0 hK1 hRet
  simp only [List.cons.injEq, Value.i32.injEq, and_true] at hArgsEq
  obtain ⟨rfl, rfl⟩ := hArgsEq
  obtain ⟨hy, hEncY⟩ := natWordRel_of_odd hRW (by decide)
  have hy0 : y = 0 := (encNat_eq_one_iff hy).mp hEncY.symm
  subst hy0
  have hRes0 : NatMulDivOp.div.specFn x 0 = 0 := Nat.div_zero x
  obtain ⟨rfl, rfl⟩ := hSmall (by rw [hRes0]; exact Nat.zero_le _)
  rw [hRes0, encNat_zero]
  have hRun := terminatesWith_divFunction_zeroDivisor (env := {}) core hMemRel hLW (tail := tail)
  obtain ⟨N, hN⟩ := hRun
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEval, hSt, rfl⟩ := hN fuel hle
  rw [hSt] at hEval
  refine ⟨_, b, hEval, rfl, pinned_hostedStoreRel_silent_event hRel hSilent, hCanon⟩

/-- End-to-end shipping summary: once `.natArithmeticAvailable` installs any
`op : NatMulDivOp` helper (and every helper in `natMulDivHelpers`), all later
linker steps and dead-code pruning preserve every reachable helper with identical
signature and body. -/
theorem natMulDiv_installed_and_pruned
    {m mid after pruned : Fir.Wasm.Module} {op : NatMulDivOp}
    {laterSteps : List ResidentLinker.Step} {exports : Array Name}
    {h : Fir.Wasm.Function}
    (hInst : applyStep false .natArithmeticAvailable m = .ok mid)
    (hImp : m.imports.any (·.declaration? == some op.declName) = true)
    (hAfter : applySteps false laterSteps mid = .ok after)
    (hPrune : ResidentDeadCode.pruneToExports after exports false = .ok pruned)
    (hReach : h ∈ pruned.functions) (hName : h.name = op.helperFn.name) :
    op.helperFn ∈ mid.functions ∧
    (∃ g ∈ after.functions, Same op.helperFn g) ∧
    (∃ k ∈ pruned.functions, Same op.helperFn k) := by
  have hMid : op.helperFn ∈ mid.functions :=
    (natArithmeticAvailable_installs_op op hImp hInst).1
  have hMem : op.helperFn ∈ natMulDivHelpers := by
    cases op <;> simp [NatMulDivOp.helperFn, natMulDivHelpers]
  obtain ⟨g, hG, hSameG⟩ := steps_keeps_natMulDivHelper hMem hMid (Same.refl _) hAfter
  obtain ⟨k, hK, hSameK⟩ := prune_keeps_natMulDivHelper hMem hG hSameG hReach hName hPrune
  exact ⟨hMid, ⟨g, hG, hSameG⟩, ⟨k, hK, hSameK⟩⟩

end HostedBridge

/-! ## 5. Mechanized counterexamples for wide-operand scratch allocation & aliasing

See `bugs/FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.md`.
All four wide/generic resident helpers (`mulGenericFunction`, `divGenericFunction`,
`modGenericFunction`, `powFunction`) allocate transient heap `Natural` buffers
exceeding `Contract.objectBytes` + `Contract.reservedBytes` (and `leafHost`),
and `returnOtherIfOne` / `checkedModFallback` retain-and-alias borrowed heap
inputs instead of allocating fresh copies. -/

section Counterexamples

private theorem cellBytes_natural_oneLimb {n : Nat} (hPos : 0 < n) (hLt : n < UInt64.size) :
    cellBytes (.natural n) = 40 := by
  have hLen : (naturalLimbs n).length = 1 :=
    naturalLimbs_length_eq_of_pow_bounds (value := n) (width := 1) (by decide)
      (by simpa using (show 1 ≤ n by omega)) (by simpa using hLt)
  simp [cellBytes, payloadBytes, hLen, headerBytes, align8]

/-- `Nat.mul (2^32) 2 = 2^33`: `objectBytes (.natural (2^33)) = 52` and
`cellBytes (.natural (2^33)) = 40`, whereas `mulGenericFunction` allocates a
2-limb scratch buffer `raw` (`48` bytes) AND a 1-limb output via `makeNatural`
(`40` bytes) *before* releasing `raw` (`88` bytes total > `52`).
At `heapCursor = wordModulus - 53`, `leafHost` (`40 ≤ 53`) and `SmallRun` /
`binaryHeadroom` (`52 ≤ 53`) succeed while `mulGenericFunction` OOM-traps (`88 > 53`). -/
theorem natMul_generic_scratch_exceeds_objectBytes :
    let res := Nat.mul (2 ^ 32) 2
    let rawScratch := headerBytes + naturalLimbBytes * 2
    let outAlloc := headerBytes + naturalLimbBytes * 1
    let cursor := wordModulus - 53
    objectBytes (.natural res) = 52 ∧
    cellBytes (.natural res) = 40 ∧
    reservedBytes ``Nat.mul #[.natural (2 ^ 32), .tagged 2] = 0 ∧
    rawScratch + outAlloc = 88 ∧
    objectBytes (.natural res) < rawScratch + outAlloc ∧
    cursor + cellBytes (.natural res) ≤ wordModulus ∧
    cursor + objectBytes (.natural res) ≤ wordModulus ∧
    wordModulus < cursor + (rawScratch + outAlloc) := by
  have hCell : cellBytes (.natural (Nat.mul (2 ^ 32) 2)) = 40 :=
    cellBytes_natural_oneLimb (by decide) (by decide)
  dsimp only
  rw [hCell]
  decide

/-- General scaling of `mulGenericFunction` scratch overhead: multiplying any
`k`-limb natural (`k ≥ 1`) by `2` when the top 64-bit limb does not carry
charges `objectBytes ≤ 40 + 8*k` (exact cell `32 + 8*k`), while
`mulGenericFunction` allocates `raw` (`k + 1` limbs = `40 + 8*k`) and then
`out` (`k` limbs = `32 + 8*k`) before releasing `raw` — total `72 + 16*k` bytes. -/
theorem natMul_klimb_by_two_scratch_growth (k : Nat) (hk : 1 ≤ k) :
    let rawScratch := headerBytes + naturalLimbBytes * (k + 1)
    let outAlloc := headerBytes + naturalLimbBytes * k
    let objBudget := headerBytes + (64 * (k - 1) + 1) / 8 + 16
    rawScratch + outAlloc = 72 + 16 * k ∧
    objBudget = 40 + 8 * k ∧
    objBudget < rawScratch + outAlloc := by
  simp only [headerBytes, naturalLimbBytes]
  omega

/-- `Nat.div (2^31) (2^31) = 1` (immediate result!): source heap growth is `0`,
`reservedBytes = 0`, and `leafHost` allocates `0` bytes; `divGenericFunction`
allocates a `40`-byte heap `Natural` for intermediate `remainder = 2^31` before
subtracting `2^31`. At `cursor = wordModulus - 17`, `leafHost` and `binaryHeadroom`
succeed while `divGenericFunction` OOM-traps (`40 > 17`). -/
theorem natDiv_generic_scratch_exceeds_zero :
    let res := Nat.div (2 ^ 31) (2 ^ 31)
    let intermediateAlloc := headerBytes + naturalLimbBytes * 1
    let cursor := wordModulus - 17
    res = 1 ∧
    res ≤ WordSize.bits32.maxTaggedPayload ∧
    reservedBytes ``Nat.div #[.natural (2 ^ 31), .natural (2 ^ 31)] = 0 ∧
    intermediateAlloc = 40 ∧
    cursor ≤ wordModulus ∧
    wordModulus < cursor + intermediateAlloc := by
  decide

/-- `Nat.mod (2^32) (2^31 + 1) = 2^31 - 1` (immediate result!): source heap growth
is `0`, `reservedBytes = 0`, and `leafHost` allocates `0` bytes; `modGenericFunction`
allocates `40`-byte intermediate heap `Natural`s (`remainder = 2^31, 2^32`) before
subtracting `2^31 + 1`. At `cursor = wordModulus - 17`, `leafHost` and `binaryHeadroom`
succeed while `modGenericFunction` OOM-traps (`40 > 17`). -/
theorem natMod_generic_scratch_exceeds_zero :
    let res := Nat.mod (2 ^ 32) (2 ^ 31 + 1)
    let intermediateAlloc := headerBytes + naturalLimbBytes * 1
    let cursor := wordModulus - 17
    res = 2 ^ 31 - 1 ∧
    res ≤ WordSize.bits32.maxTaggedPayload ∧
    reservedBytes ``Nat.mod #[.natural (2 ^ 32), .natural (2 ^ 31 + 1)] = 0 ∧
    intermediateAlloc = 40 ∧
    cursor ≤ wordModulus ∧
    wordModulus < cursor + intermediateAlloc := by
  decide

/-- `Nat.pow 2 33 = 2^33`: `objectBytes = 52`, `cellBytes = 40`, `reservedBytes = 0`,
whereas `powFunction` squares `factor` to `2^32` (`40` bytes) and then multiplies
`2 * 2^32` via `mulGenericFunction` (`48 + 40 = 88` bytes) before releasing `factor`
— peak cursor advance `128` bytes (`> 52`). At `cursor = wordModulus - 53`,
`leafHost` and `binaryHeadroom` succeed while `powFunction` OOM-traps (`128 > 53`). -/
theorem natPow_scratch_exceeds_objectBytes :
    let res := Nat.pow 2 33
    let factorSquare := headerBytes + naturalLimbBytes * 1
    let mulRaw := headerBytes + naturalLimbBytes * 2
    let mulOut := headerBytes + naturalLimbBytes * 1
    let peakAlloc := factorSquare + mulRaw + mulOut
    let cursor := wordModulus - 53
    objectBytes (.natural res) = 52 ∧
    cellBytes (.natural res) = 40 ∧
    reservedBytes ``Nat.pow #[.tagged 2, .tagged 33] = 0 ∧
    peakAlloc = 128 ∧
    objectBytes (.natural res) < peakAlloc ∧
    cursor + cellBytes (.natural res) ≤ wordModulus ∧
    cursor + objectBytes (.natural res) ≤ wordModulus ∧
    wordModulus < cursor + peakAlloc := by
  have hCell : cellBytes (.natural (Nat.pow 2 33)) = 40 :=
    cellBytes_natural_oneLimb (by decide) (by decide)
  dsimp only
  rw [hCell]
  decide

/-- Borrowed-input aliasing mismatch against `leafHost` / `StoreView`:
`1 * 2^32`, `2^31 % 0`, and `(2^32) ^ 1` all exceed `maxTaggedPayload` so
`leafHost` (`allocateNatural`) advances `heapCursor` by `40` bytes with unchanged
input refcount, whereas `returnOtherIfOne` (`mulGenericFunction` / `powFunction`)
and `checkedModFallback` (`modFunction`) advance `heapCursor` by `0` bytes and
increment the borrowed input's refcount in-place. -/
theorem natMul_unit_and_natMod_zero_aliasing :
    let n1 := Nat.mul 1 (2 ^ 32)
    let n2 := Nat.mod (2 ^ 31) 0
    let n3 := Nat.pow (2 ^ 32) 1
    ¬ n1 ≤ WordSize.bits32.maxTaggedPayload ∧
    ¬ n2 ≤ WordSize.bits32.maxTaggedPayload ∧
    ¬ n3 ≤ WordSize.bits32.maxTaggedPayload ∧
    cellBytes (.natural n1) = 40 ∧
    cellBytes (.natural n2) = 40 ∧
    cellBytes (.natural n3) = 40 ∧
    (0 : Nat) ≠ 40 := by
  have h1 : cellBytes (.natural (Nat.mul 1 (2 ^ 32))) = 40 :=
    cellBytes_natural_oneLimb (by decide) (by decide)
  have h2 : cellBytes (.natural (Nat.mod (2 ^ 31) 0)) = 40 :=
    cellBytes_natural_oneLimb (by decide) (by decide)
  have h3 : cellBytes (.natural (Nat.pow (2 ^ 32) 1)) = 40 :=
    cellBytes_natural_oneLimb (by decide) (by decide)
  dsimp only
  rw [h1, h2, h3]
  decide

end Counterexamples

end FirTalos.Linking.NatMulDiv
