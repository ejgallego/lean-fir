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
import FirTalos.Binary.LinkerFixedWidthNat
import FirTalos.Binary.LinkerLiteral
import FirTalos.Binary.LinkerNatDecision
import FirTalos.Binary.MarkerLoop
import FirTalos.ConcreteResidentBigNumeric
import FirTalos.ConcreteResidentBigNumericAllocator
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

set_option maxRecDepth 8192 in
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
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.allocateName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.allocateName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalCountName,
       ResidentNumeric.makeNaturalName,
       ResidentBigNumeric.allocateName,
       ResidentBigNumeric.allocateName].reverse := rfl
  have hDivG : collectCallsAcc [] ResidentNatArithmetic.divGenericFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.compareName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.allocateName,
       ResidentBigNumeric.allocateName,
       ResidentNumeric.makeNaturalName,
       ResidentNumeric.makeNaturalName,
       ResidentBigNumeric.allocateName,
       ResidentBigNumeric.allocateName,
       ResidentRelease.decrementOnceName,
       ResidentNumeric.makeNaturalName].reverse := rfl
  have hModG : collectCallsAcc [] ResidentNatArithmetic.modGenericFunction.body =
      [ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.validateNaturalName,
       ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.allocateName,
       ResidentBigNumeric.compareName,
       ResidentBigNumeric.allocateName,
       ResidentBigNumeric.naturalCountName,
       ResidentNumeric.makeNaturalName,
       ResidentNumeric.makeNaturalName,
       ResidentBigNumeric.allocateName,
       ResidentRelease.decrementOnceName,
       ResidentRelease.decrementOnceName,
       ResidentNumeric.makeNaturalName,
       ResidentBigNumeric.allocateName,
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
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hModG, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hMul, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hDiv, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl | rfl <;> simp)
  · intro n hn; rw [hMod, List.mem_reverse] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    exact helper_callee_isHelper n (by rcases hn with rfl | rfl <;> simp)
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
  computePartCount compareValues releaseLocal incrementLocal
  returnImmediate makeNaturalResult
  genericDivBody divSingleLimbBody divMultiLimbBody divReturnFreshLeft divReturnU64
  divLoadLimb64 divLoadDigit32 divAsObject divLocal
  powFinish replaceWithProduct powBitBody powPartBody
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private a b na nb na32 nb32 count capacity nOut32 out i iEnd j k x y
  topA topB a0 a1 b0 b1 p00 p01 p10 p11 mid lo64 hi64 s1 s2 accLo accHi prod newLo topNonzero
  copyLoopA doneCopyA copyLoopB doneCopyB colLoop doneCol innerLoop doneInner
  dryColLoop doneDryCol dryInnerLoop doneDryInner
  set32 advance address asObject allocate loadLimb64 digit copyOtherIfOne mul128Top
  oneByOnePath combaPass determineExactCount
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
      List.replicate 14 (.i32 0) ++ List.replicate 19 (.i64 0) ++ [.i32 0] := by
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
  indexLocal partCountLocal partIndexLocal bitIndexLocal limbIndexLocal wordLocal
  remainderLocal quotientLocal temporaryLocal comparisonLocal resultLocal factorLocal
  divB64Local divRem64Local divCur64Local divTmp64Local divAux64Local
  divQCountLocal divQ64Local divOutLocal
  powPartLoop powBitLoop
  validateInputs naturalCount naturalPart computePartCount compareValues
  releaseLocal incrementLocal returnImmediate
  callGenericDiv rightIsCanonicalZero genericDivBody divSingleLimbBody divMultiLimbBody
  divReturnFreshLeft divReturnU64 divLoadLimb64 divLoadDigit32 divAsObject divLocal
  divAllocNatural divLimbAddr
  powFinish replaceWithProduct powBitBody powPartBody
  from Fir.Wasm.Emit.ResidentNatArithmetic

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

private theorem instructions_ifElse_cons_ok {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {a b rest : List Fir.Wasm.Instruction} {out : Wasm.Program}
    (ok : FirTalos.instructions sm f labels (.ifElse a b :: rest) = .ok out) :
    ∃ pa pb prest,
      FirTalos.instructions sm f (none :: labels) a = .ok pa ∧
      FirTalos.instructions sm f (none :: labels) b = .ok pb ∧
      FirTalos.instructions sm f labels rest = .ok prest ∧
      out = .iff 0 0 pa pb :: prest := by
  simp only [FirTalos.instructions, FirTalos.instruction] at ok
  obtain ⟨p1, h1, r⟩ := bind_ok_except ok
  obtain ⟨pa, hA, r1⟩ := bind_ok_except h1
  obtain ⟨pb, hB, r2⟩ := bind_ok_except r1
  simp only [pure, Except.pure, Except.ok.injEq] at r2
  subst p1
  obtain ⟨prest, hR, hEq⟩ := bind_ok_except r
  simp only [pure, Except.pure, Except.ok.injEq] at hEq
  exact ⟨pa, pb, prest, hA, hB, hR, hEq.symm⟩

private theorem instructions_ifElse_append_ok {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {a b rest : List Fir.Wasm.Instruction} {out : Wasm.Program}
    (ok : FirTalos.instructions sm f labels ([.ifElse a b] ++ rest) = .ok out) :
    ∃ pa pb prest,
      FirTalos.instructions sm f (none :: labels) a = .ok pa ∧
      FirTalos.instructions sm f (none :: labels) b = .ok pb ∧
      FirTalos.instructions sm f labels rest = .ok prest ∧
      out = .iff 0 0 pa pb :: prest :=
  instructions_ifElse_cons_ok (by simpa only [List.singleton_append] using ok)

private theorem u32_wrap_extend (x : UInt32) :
    UInt32.ofNat ((UInt64.ofNat x.toNat).toNat % 2 ^ 32) = x := by
  apply UInt32.toNat_inj.mp
  have hLt : x.toNat < 2 ^ 32 := x.toNat_lt
  rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]

/-- Complete non-allocating refinement of the in-place `divGenericFunction`
(`fir_nat_div_generic`) on ALL two-immediate pairs `x, y ≤ maxImmediatePayload`
with `y > 0`: covers `x < y` (`0`), `x = y` (`1`), `y = 1` (`x`), and `x > y > 1`
(2-iteration `s32Loop` + `makeNatural`) with zero heap allocation! -/
theorem terminatesWith_divGeneric_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatMulDivCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hx : xv ≤ maxImmediatePayload) (hy : yv ≤ maxImmediatePayload)
    (hyPos : 0 < yv) :
    TerminatesWith env n core.divGenericIdx store
      (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
      (fun final values => final = store ∧ values = .i32 (encNat (xv / yv)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.divGenericAdapted
  let f := ResidentNatArithmetic.divGenericFunction
  have h0  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftParam = some 0 := by decide
  have h1  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightParam = some 1 := by decide
  have h2  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftCountLocal = some 2 := by decide
  have h3  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightCountLocal = some 3 := by decide
  have h4  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) indexLocal = some 4 := by decide
  have h5  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) comparisonLocal = some 5 := by decide
  have h6  : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) partIndexLocal = some 6 := by decide
  have h11 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) wordLocal = some 11 := by decide
  have h16 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) divB64Local = some 16 := by decide
  have h17 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) divRem64Local = some 17 := by decide
  have h18 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) divCur64Local = some 18 := by decide
  have h19 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) divTmp64Local = some 19 := by decide
  have h22 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) divQCountLocal = some 22 := by decide
  have h23 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) divQ64Local = some 23 := by decide
  have hAdaptBody : ∃ b, FirTalos.instructions sm f [] f.body = .ok b := by
    have had := core.divGenericAdapted
    unfold FirTalos.function at had
    obtain ⟨b, hB, _⟩ := bind_ok_except had
    exact ⟨b, hB⟩
  obtain ⟨bodyProg, hBodyOk⟩ := hAdaptBody
  have hBodyShape : f.body =
      (validateInputs ++ naturalCount leftParam leftCountLocal ++
        compareValues leftParam rightParam comparisonLocal ++ [
        .localGet comparisonLocal, .i32Const .uint32 1, .i32Eq,
        .ifElse (returnImmediate 1) [],
        .localGet comparisonLocal, .i32Eqz,
        .ifElse (returnImmediate 3) []] ++
        naturalCount rightParam rightCountLocal ++ [
        .localGet rightCountLocal, .i32Const .uint32 1, .i32Eq]) ++
      [.ifElse (divSingleLimbBody true) (divMultiLimbBody true), .unreachable] := by
    simp [f, ResidentNatArithmetic.divGenericFunction, genericDivBody, List.append_assoc]
  rw [hBodyShape] at hBodyOk
  obtain ⟨pPrefix, pIfMain, hPreOk, hIfMainOk, hBodyEq⟩ := instructions_append_ok hBodyOk
  obtain ⟨pSingle, pMulti, pUnreach, hSingleOk, _, _, hIfMainEq⟩ :=
    instructions_ifElse_cons_ok hIfMainOk
  have hSingleShape : divSingleLimbBody true =
      [.localGet rightParam, .i32Const .tobject 3, .i32Eq] ++
      [.ifElse (divReturnFreshLeft "copyOne") []] ++
      [.i32Const .uint32 0, .localSet indexLocal] ++
      divLoadLimb64 rightParam indexLocal divB64Local ++
      [.localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
      divLoadLimb64 leftParam indexLocal divRem64Local ++
      [.localGet divRem64Local, .localGet divB64Local, .i64LtU,
       .ifElse
         [.localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet divQCountLocal]
         [.localGet leftCountLocal, .localSet divQCountLocal],
       .localGet divQCountLocal, .i32Const .uint32 1, .i32GtU] ++
      [.ifElse (divAllocNatural divQCountLocal quotientLocal) []] ++
      [.i64Const .uint64 0, .localSet divQ64Local,
       .i64Const .uint64 0, .localSet divRem64Local,
       .localGet divB64Local, .i64Const .uint64 32, .i64ShrU, .i64Eqz] ++
      [.ifElse
        ([.localGet leftCountLocal, .i32Const .uint32 1, .i32Shl, .localSet partIndexLocal,
          .block (divLocal "s32Done") [
            .loop (divLocal "s32Loop") ([
              .localGet partIndexLocal, .i32Eqz,
              .ifElse [.br (divLocal "s32Done")] [],
              .localGet partIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet partIndexLocal] ++
              divLoadDigit32 leftParam partIndexLocal wordLocal ++ [
              .localGet divRem64Local, .i64Const .uint64 32, .i64Shl,
              .localGet wordLocal, .i64ExtendI32U .uint64, .i64Or, .localSet divCur64Local,
              .localGet divCur64Local, .localGet divB64Local, .i64RemU, .localSet divRem64Local,
              .localGet partIndexLocal,
              .localGet divQCountLocal, .i32Const .uint32 1, .i32Shl, .i32LtU,
              .ifElse [
                .localGet divCur64Local, .localGet divB64Local, .i64DivU,
                .localSet divTmp64Local,
                .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
                .ifElse [
                  .localGet partIndexLocal, .i32Eqz,
                  .ifElse
                    [.localGet divQ64Local, .localGet divTmp64Local, .i64Or, .localSet divQ64Local]
                    [.localGet divQ64Local,
                      .localGet divTmp64Local, .i64Const .uint64 32, .i64Shl,
                      .i64Or, .localSet divQ64Local]]
                  (divLimbAddr quotientLocal partIndexLocal 2 ++ [
                    .localGet divTmp64Local, .i32WrapI64 .uint32, .i32Store .uint32 0])] [],
              .br (divLocal "s32Loop")])],
          .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
          .ifElse (divReturnU64 divQ64Local)
            ([.localGet quotientLocal] ++ divAsObject ++ [.ret])])
        ([.localGet leftCountLocal, .localSet limbIndexLocal,
          .block (divLocal "s64Done") [
            .loop (divLocal "s64Loop") ([
              .localGet limbIndexLocal, .i32Eqz,
              .ifElse [.br (divLocal "s64Done")] [],
              .localGet limbIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet limbIndexLocal] ++
              divLoadLimb64 leftParam limbIndexLocal divCur64Local ++ [
              .i64Const .uint64 0, .localSet divAux64Local,
              .i32Const .uint32 64, .localSet bitIndexLocal,
              .block (divLocal "s64BitDone") [
                .loop (divLocal "s64BitLoop") [
                  .localGet bitIndexLocal, .i32Eqz,
                  .ifElse [.br (divLocal "s64BitDone")] [],
                  .localGet bitIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet bitIndexLocal,
                  .localGet divRem64Local, .i64Const .uint64 63, .i64ShrU, .localSet divTmp64Local,
                  .localGet divRem64Local, .i64Const .uint64 1, .i64Shl,
                  .localGet divCur64Local, .localGet bitIndexLocal, .i64ExtendI32U .uint64,
                  .i64ShrU, .i64Const .uint64 1, .i64And,
                  .i64Or, .localSet divRem64Local,
                  .localGet divTmp64Local, .i64Const .uint64 0, .i64Ne,
                  .localGet divRem64Local, .localGet divB64Local, .i64GeU, .i32Or,
                  .ifElse [
                    .localGet divRem64Local, .localGet divB64Local, .i64Sub,
                    .localSet divRem64Local,
                    .localGet divAux64Local,
                    .i64Const .uint64 1, .localGet bitIndexLocal, .i64ExtendI32U .uint64,
                    .i64Shl, .i64Or, .localSet divAux64Local] [],
                  .br (divLocal "s64BitLoop")]],
              .localGet limbIndexLocal, .localGet divQCountLocal, .i32LtU,
              .ifElse [
                .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
                .ifElse [.localGet divAux64Local, .localSet divQ64Local]
                  (divLimbAddr quotientLocal limbIndexLocal 3 ++ [
                    .localGet divAux64Local, .i64Store .uint64 0])] [],
              .br (divLocal "s64Loop")])],
          .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
          .ifElse (divReturnU64 divQ64Local)
            ([.localGet quotientLocal] ++ divAsObject ++ [.ret])])] := by
    simp [divSingleLimbBody, List.append_assoc]
  rw [hSingleShape] at hSingleOk
  simp only [List.append_assoc] at hSingleOk
  obtain ⟨pS1, pS1r, hS1, hS1r, rfl⟩ := instructions_append_ok hSingleOk
  obtain ⟨pCopyOne, pCopyOneElse, pS2r, hCopyOne, hCopyOneElse, hS2r, rfl⟩ := instructions_ifElse_append_ok hS1r
  have hCopyOneElseEq : pCopyOneElse = [] := by
    simpa [FirTalos.instructions, pure, Except.pure] using hCopyOneElse.symm
  have hCopyOneShape : divReturnFreshLeft "copyOne" =
      [.localGet leftParam, .i32Const .uint32 1, .i32And] ++
      [.ifElse [.localGet leftParam, .ret]
        (divAllocNatural leftCountLocal divOutLocal ++ [
          .i32Const .uint32 0, .localSet indexLocal,
          .block (divLocal ("copyOne" ++ "Done")) [
            .loop (divLocal ("copyOne" ++ "Loop")) ([
              .localGet indexLocal, .localGet leftCountLocal, .i32Eq,
              .ifElse [.br (divLocal ("copyOne" ++ "Done"))] []] ++
              divLimbAddr divOutLocal indexLocal 3 ++
              divLimbAddr leftParam indexLocal 3 ++ [
              .i64Load .uint64 0, .i64Store .uint64 0,
              .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
              .br (divLocal ("copyOne" ++ "Loop"))])],
          .localGet divOutLocal] ++ divAsObject ++ [.ret])] := by
    simp [divReturnFreshLeft, List.append_assoc]
  rw [hCopyOneShape] at hCopyOne
  obtain ⟨pCO1, pCOif, hCO1, hCOif, rfl⟩ := instructions_append_ok hCopyOne
  obtain ⟨pCOthen, pCOelse, hCOthen, _, rfl⟩ := instructions_ifElse_singleton_ok hCOif
  obtain ⟨pIdx0, pS3r, hIdx0, hS3r, rfl⟩ := instructions_append_ok hS2r
  have hLoadRShape : divLoadLimb64 rightParam indexLocal divB64Local =
      [.localGet rightParam, .i32Const .uint32 1, .i32And] ++
      [.ifElse
        [.localGet rightParam, .i32Const .uint32 1, .i32ShrU,
          .i64ExtendI32U .uint64, .localSet divB64Local]
        (divLimbAddr rightParam indexLocal 3 ++
          [.i64Load .uint64 0, .localSet divB64Local])] := by
    simp [divLoadLimb64]
  rw [hLoadRShape, List.append_assoc] at hS3r
  obtain ⟨pLR1, pS4r, hLR1, hS4r, rfl⟩ := instructions_append_ok hS3r
  obtain ⟨pLRthen, pLRelse, pS5r, hLRthen, _, hS5r, rfl⟩ := instructions_ifElse_append_ok hS4r
  obtain ⟨pIdxL, pS6r, hIdxL, hS6r, rfl⟩ := instructions_append_ok hS5r
  have hLoadLShape : divLoadLimb64 leftParam indexLocal divRem64Local =
      [.localGet leftParam, .i32Const .uint32 1, .i32And] ++
      [.ifElse
        [.localGet leftParam, .i32Const .uint32 1, .i32ShrU,
          .i64ExtendI32U .uint64, .localSet divRem64Local]
        (divLimbAddr leftParam indexLocal 3 ++
          [.i64Load .uint64 0, .localSet divRem64Local])] := by
    simp [divLoadLimb64]
  rw [hLoadLShape, List.append_assoc] at hS6r
  obtain ⟨pLL1, pS7r, hLL1, hS7r, rfl⟩ := instructions_append_ok hS6r
  obtain ⟨pLLthen, pLLelse, pS8r, hLLthen, _, hS8r, rfl⟩ := instructions_ifElse_append_ok hS7r
  obtain ⟨pQSet, pS9r, hQSet, hS9r, rfl⟩ := instructions_append_ok hS8r
  obtain ⟨pAllocQ, pAllocQElse, pS10r, _, hAllocQElse, hS10r, rfl⟩ := instructions_ifElse_append_ok hS9r
  obtain ⟨pZeroRQ, pS11r, hZeroRQ, hS11r, rfl⟩ := instructions_append_ok hS10r
  obtain ⟨pS32, pS64, hS32Ok, _, rfl⟩ := instructions_ifElse_singleton_ok hS11r
  have hPreEq : pPrefix =
      [.localGet 0, .call core.validateNaturalIdx,
       .localGet 1, .call core.validateNaturalIdx,
       .localGet 0, .call core.naturalCountIdx, .localSet 2,
       .localGet 0, .const 0, .localGet 1, .const 0, .call core.compareIdx, .localSet 5,
       .localGet 5, .const 1, .eq, .iff 0 0 [.const 1, .ret] [],
       .localGet 5, .eqz, .iff 0 0 [.const 3, .ret] [],
       .localGet 1, .call core.naturalCountIdx, .localSet 3,
       .localGet 3, .const 1, .eq] := by
    have hEval : FirTalos.instructions sm f []
        (validateInputs ++ naturalCount leftParam leftCountLocal ++
          compareValues leftParam rightParam comparisonLocal ++ [
          .localGet comparisonLocal, .i32Const .uint32 1, .i32Eq,
          .ifElse (returnImmediate 1) [],
          .localGet comparisonLocal, .i32Eqz,
          .ifElse (returnImmediate 3) []] ++
          naturalCount rightParam rightCountLocal ++ [
          .localGet rightCountLocal, .i32Const .uint32 1, .i32Eq]) =
        .ok [.localGet 0, .call core.validateNaturalIdx,
             .localGet 1, .call core.validateNaturalIdx,
             .localGet 0, .call core.naturalCountIdx, .localSet 2,
             .localGet 0, .const 0, .localGet 1, .const 0, .call core.compareIdx, .localSet 5,
             .localGet 5, .const 1, .eq, .iff 0 0 [.const 1, .ret] [],
             .localGet 5, .eqz, .iff 0 0 [.const 3, .ret] [],
             .localGet 1, .call core.naturalCountIdx, .localSet 3,
             .localGet 3, .const 1, .eq] := by
      simp [validateInputs, naturalCount, compareValues, returnImmediate,
        FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h5,
        core.validateNaturalAt, core.naturalCountAt, core.compareAt,
        Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hPreOk.symm.trans hEval)
  have hS1Eq : pS1 = [.localGet 1, .const 3, .eq] := by
    have hE : FirTalos.instructions sm f [none] [.localGet rightParam, .i32Const .tobject 3, .i32Eq] =
        .ok [.localGet 1, .const 3, .eq] := by
      simp [FirTalos.instructions, FirTalos.instruction, h1, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hS1.symm.trans hE)
  have hCO1Eq : pCO1 = [.localGet 0, .const 1, .and] := by
    have hE : FirTalos.instructions sm f [none, none] [.localGet leftParam, .i32Const .uint32 1, .i32And] =
        .ok [.localGet 0, .const 1, .and] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hCO1.symm.trans hE)
  have hCOthenEq : pCOthen = [.localGet 0, .ret] := by
    have hE : FirTalos.instructions sm f [none, none, none] [.localGet leftParam, .ret] =
        .ok [.localGet 0, .ret] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hCOthen.symm.trans hE)
  have hIdx0Eq : pIdx0 = [.const 0, .localSet 4] := by
    have hE : FirTalos.instructions sm f [none] [.i32Const .uint32 0, .localSet indexLocal] =
        .ok [.const 0, .localSet 4] := by
      simp [FirTalos.instructions, FirTalos.instruction, h4, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hIdx0.symm.trans hE)
  have hLR1Eq : pLR1 = [.localGet 1, .const 1, .and] := by
    have hE : FirTalos.instructions sm f [none] [.localGet rightParam, .i32Const .uint32 1, .i32And] =
        .ok [.localGet 1, .const 1, .and] := by
      simp [FirTalos.instructions, FirTalos.instruction, h1, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hLR1.symm.trans hE)
  have hLRthenEq : pLRthen = [.localGet 1, .const 1, .shrU, .extendUI32, .localSet 16] := by
    have hE : FirTalos.instructions sm f [none, none]
        [.localGet rightParam, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64, .localSet divB64Local] =
        .ok [.localGet 1, .const 1, .shrU, .extendUI32, .localSet 16] := by
      simp [FirTalos.instructions, FirTalos.instruction, h1, h16, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hLRthen.symm.trans hE)
  have hIdxLEq : pIdxL = [.localGet 2, .const 1, .sub, .localSet 4] := by
    have hE : FirTalos.instructions sm f [none]
        [.localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] =
        .ok [.localGet 2, .const 1, .sub, .localSet 4] := by
      simp [FirTalos.instructions, FirTalos.instruction, h2, h4, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hIdxL.symm.trans hE)
  have hLL1Eq : pLL1 = [.localGet 0, .const 1, .and] := by
    have hE : FirTalos.instructions sm f [none] [.localGet leftParam, .i32Const .uint32 1, .i32And] =
        .ok [.localGet 0, .const 1, .and] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hLL1.symm.trans hE)
  have hLLthenEq : pLLthen = [.localGet 0, .const 1, .shrU, .extendUI32, .localSet 17] := by
    have hE : FirTalos.instructions sm f [none, none]
        [.localGet leftParam, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64, .localSet divRem64Local] =
        .ok [.localGet 0, .const 1, .shrU, .extendUI32, .localSet 17] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, h17, Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hLLthen.symm.trans hE)
  have hQSetEq : pQSet =
      [.localGet 17, .localGet 16, .ltUI64,
       .iff 0 0 [.localGet 2, .const 1, .sub, .localSet 22] [.localGet 2, .localSet 22],
       .localGet 22, .const 1, .gtU] := by
    have hE : FirTalos.instructions sm f [none]
        [.localGet divRem64Local, .localGet divB64Local, .i64LtU,
         .ifElse
           [.localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet divQCountLocal]
           [.localGet leftCountLocal, .localSet divQCountLocal],
         .localGet divQCountLocal, .i32Const .uint32 1, .i32GtU] =
        .ok [.localGet 17, .localGet 16, .ltUI64,
             .iff 0 0 [.localGet 2, .const 1, .sub, .localSet 22] [.localGet 2, .localSet 22],
             .localGet 22, .const 1, .gtU] := by
      simp [FirTalos.instructions, FirTalos.instruction, h2, h16, h17, h22,
        Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hQSet.symm.trans hE)
  have hAllocQElseEq : pAllocQElse = [] := by
    simp [FirTalos.instructions, pure, Except.pure] at hAllocQElse; exact hAllocQElse
  have hZeroRQEq : pZeroRQ =
      [.constI64 0, .localSet 23, .constI64 0, .localSet 17,
       .localGet 16, .constI64 32, .shrUI64, .eqzI64] := by
    have hE : FirTalos.instructions sm f [none]
        [.i64Const .uint64 0, .localSet divQ64Local,
         .i64Const .uint64 0, .localSet divRem64Local,
         .localGet divB64Local, .i64Const .uint64 32, .i64ShrU, .i64Eqz] =
        .ok [.constI64 0, .localSet 23, .constI64 0, .localSet 17,
             .localGet 16, .constI64 32, .shrUI64, .eqzI64] := by
      simp [FirTalos.instructions, FirTalos.instruction, h16, h17, h23,
        Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (hZeroRQ.symm.trans hE)
  have hS32Unpack : ∃ pDigElse pQHeap pRetHeap,
      pS32 =
        [.localGet 2, .const 1, .shl, .localSet 6,
         .block 0 0 [
           .loop 0 0 [
             .localGet 6, .eqz, .iff 0 0 [.br 2] [],
             .localGet 6, .const 1, .sub, .localSet 6,
             .localGet 0, .const 1, .and,
             .iff 0 0
               [.localGet 6, .eqz, .iff 0 0 [.localGet 0, .const 1, .shrU, .localSet 11] [.const 0, .localSet 11]]
               pDigElse,
             .localGet 17, .constI64 32, .shlI64,
             .localGet 11, .extendUI32, .orI64, .localSet 18,
             .localGet 18, .localGet 16, .remUI64, .localSet 17,
             .localGet 6, .localGet 22, .const 1, .shl, .ltU,
             .iff 0 0 [
               .localGet 18, .localGet 16, .divUI64, .localSet 19,
               .localGet 22, .const 1, .eq,
               .iff 0 0 [
                 .localGet 6, .eqz,
                 .iff 0 0
                   [.localGet 23, .localGet 19, .orI64, .localSet 23]
                   [.localGet 23, .localGet 19, .constI64 32, .shlI64, .orI64, .localSet 23]]
                 pQHeap] [],
             .br 0]],
         .localGet 22, .const 1, .eq,
         .iff 0 0
           [.localGet 23, .wrapI64,
            .localGet 23, .constI64 32, .shrUI64, .wrapI64,
            .call core.makeNaturalIdx, .extendUI32, .wrapI64, .ret]
           pRetHeap] := by
    have hL2 : FirTalos.findLabel?
        [none, some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
        (divLocal "s32Done") = some 2 := by decide
    have hL0 : FirTalos.findLabel?
        [some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
        (divLocal "s32Loop") = some 0 := by decide
    change FirTalos.instructions sm f [none, none]
        ([.localGet leftCountLocal, .i32Const .uint32 1, .i32Shl, .localSet partIndexLocal] ++
         ([.block (divLocal "s32Done") [
             .loop (divLocal "s32Loop") ([
               .localGet partIndexLocal, .i32Eqz,
               .ifElse [.br (divLocal "s32Done")] [],
               .localGet partIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet partIndexLocal] ++
               divLoadDigit32 leftParam partIndexLocal wordLocal ++ [
               .localGet divRem64Local, .i64Const .uint64 32, .i64Shl,
               .localGet wordLocal, .i64ExtendI32U .uint64, .i64Or, .localSet divCur64Local,
               .localGet divCur64Local, .localGet divB64Local, .i64RemU, .localSet divRem64Local,
               .localGet partIndexLocal,
               .localGet divQCountLocal, .i32Const .uint32 1, .i32Shl, .i32LtU,
               .ifElse [
                 .localGet divCur64Local, .localGet divB64Local, .i64DivU,
                 .localSet divTmp64Local,
                 .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
                 .ifElse [
                   .localGet partIndexLocal, .i32Eqz,
                   .ifElse
                     [.localGet divQ64Local, .localGet divTmp64Local, .i64Or, .localSet divQ64Local]
                     [.localGet divQ64Local,
                       .localGet divTmp64Local, .i64Const .uint64 32, .i64Shl,
                       .i64Or, .localSet divQ64Local]]
                   (divLimbAddr quotientLocal partIndexLocal 2 ++ [
                     .localGet divTmp64Local, .i32WrapI64 .uint32, .i32Store .uint32 0])] [],
               .br (divLocal "s32Loop")])]] ++
          [.localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
           .ifElse (divReturnU64 divQ64Local)
             ([.localGet quotientLocal] ++ divAsObject ++ [.ret])])) = .ok pS32 at hS32Ok
    obtain ⟨pInitPi, pRest1, hInitPi, hRest1, rfl⟩ := instructions_append_ok hS32Ok
    obtain ⟨pBlk, pAfterBlk, hBlk, hAfterBlk, rfl⟩ := instructions_append_ok hRest1
    have hInitPiEq : pInitPi = [.localGet 2, .const 1, .shl, .localSet 6] := by
      have hE : FirTalos.instructions sm f [none, none]
          [.localGet leftCountLocal, .i32Const .uint32 1, .i32Shl, .localSet partIndexLocal] =
          .ok [.localGet 2, .const 1, .shl, .localSet 6] := by
        simp [FirTalos.instructions, FirTalos.instruction, h2, h6, Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hInitPi.symm.trans hE)
    -- Extract `pAfterBlk`:
    have hAfterSplit :
        ([.localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
          .ifElse (divReturnU64 divQ64Local)
            ([.localGet quotientLocal] ++ divAsObject ++ [.ret])] : List Fir.Wasm.Instruction) =
        [.localGet divQCountLocal, .i32Const .uint32 1, .i32Eq] ++
        [.ifElse (divReturnU64 divQ64Local) ([.localGet quotientLocal] ++ divAsObject ++ [.ret])] := rfl
    rw [hAfterSplit] at hAfterBlk
    obtain ⟨pQEq1, pIfRet, hQEq1, hIfRet, rfl⟩ := instructions_append_ok hAfterBlk
    obtain ⟨pRetImm, pRetHeap, hRetImm, _, rfl⟩ := instructions_ifElse_singleton_ok hIfRet
    have hQEq1Eq : pQEq1 = [.localGet 22, .const 1, .eq] := by
      have hE : FirTalos.instructions sm f [none, none]
          [.localGet divQCountLocal, .i32Const .uint32 1, .i32Eq] = .ok [.localGet 22, .const 1, .eq] := by
        simp [FirTalos.instructions, FirTalos.instruction, h22, Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hQEq1.symm.trans hE)
    have hRetImmEq : pRetImm =
        [.localGet 23, .wrapI64, .localGet 23, .constI64 32, .shrUI64, .wrapI64,
         .call core.makeNaturalIdx, .extendUI32, .wrapI64, .ret] := by
      have hE : FirTalos.instructions sm f [none, none, none] (divReturnU64 divQ64Local) =
          .ok [.localGet 23, .wrapI64, .localGet 23, .constI64 32, .shrUI64, .wrapI64,
               .call core.makeNaturalIdx, .extendUI32, .wrapI64, .ret] := by
        simp [divReturnU64, divAsObject, FirTalos.instructions, FirTalos.instruction, h23,
          core.makeNaturalAt, Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hRetImm.symm.trans hE)
    -- Extract `pBlk` = `[.block 0 0 [.loop 0 0 pLoopBody]]`:
    simp only [FirTalos.instructions, FirTalos.instruction] at hBlk
    obtain ⟨pB1, hB1, hBrest⟩ := bind_ok_except hBlk
    obtain ⟨pBlkIn, hBlkIn, hB1Eq⟩ := bind_ok_except hB1
    simp only [pure, Except.pure, Except.ok.injEq] at hB1Eq hBrest
    subst pB1
    obtain ⟨pBNil, hBNil, hBlkEq⟩ := bind_ok_except hBrest
    simp only [Except.ok.injEq] at hBNil hBlkEq
    subst pBNil
    obtain ⟨pL1, hL1, hLrest⟩ := bind_ok_except hBlkIn
    obtain ⟨pLoopBody, hLoopBody, hL1Eq⟩ := bind_ok_except hL1
    simp only [pure, Except.pure, Except.ok.injEq] at hL1Eq hLrest
    subst pL1
    obtain ⟨pLNil, hLNil, hLoopEq⟩ := bind_ok_except hLrest
    simp only [Except.ok.injEq] at hLNil hLoopEq
    subst pLNil
    -- Split `hLoopBody` into 4 small pieces:
    rw [List.append_assoc] at hLoopBody
    obtain ⟨pLp1, pLpRest1, hLp1, hLpRest1, rfl⟩ := instructions_append_ok hLoopBody
    obtain ⟨pLpDig, pLpRest2, hLpDig, hLpRest2, rfl⟩ := instructions_append_ok hLpRest1
    have hLp1Eq : pLp1 =
        [.localGet 6, .eqz, .iff 0 0 [.br 2] [], .localGet 6, .const 1, .sub, .localSet 6] := by
      have hE : FirTalos.instructions sm f [some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
          [.localGet partIndexLocal, .i32Eqz, .ifElse [.br (divLocal "s32Done")] [],
           .localGet partIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet partIndexLocal] =
          .ok [.localGet 6, .eqz, .iff 0 0 [.br 2] [], .localGet 6, .const 1, .sub, .localSet 6] := by
        simp [FirTalos.instructions, FirTalos.instruction, h6, hL2, Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hLp1.symm.trans hE)
    -- `divLoadDigit32`:
    have hDigShape : divLoadDigit32 leftParam partIndexLocal wordLocal =
        [.localGet leftParam, .i32Const .uint32 1, .i32And] ++
        [.ifElse
          [.localGet partIndexLocal, .i32Eqz,
           .ifElse [.localGet leftParam, .i32Const .uint32 1, .i32ShrU, .localSet wordLocal]
             [.i32Const .uint32 0, .localSet wordLocal]]
          (divLimbAddr leftParam partIndexLocal 2 ++ [.i32Load .uint32 0, .localSet wordLocal])] := by
      simp [divLoadDigit32]
    rw [hDigShape] at hLpDig
    obtain ⟨pD1, pDif, hD1, hDif, rfl⟩ := instructions_append_ok hLpDig
    obtain ⟨pDthen, pDigElse, hDthen, _, rfl⟩ := instructions_ifElse_singleton_ok hDif
    have hD1Eq : pD1 = [.localGet 0, .const 1, .and] := by
      have hE : FirTalos.instructions sm f [some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
          [.localGet leftParam, .i32Const .uint32 1, .i32And] = .ok [.localGet 0, .const 1, .and] := by
        simp [FirTalos.instructions, FirTalos.instruction, h0, Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hD1.symm.trans hE)
    have hDthenEq : pDthen =
        [.localGet 6, .eqz, .iff 0 0 [.localGet 0, .const 1, .shrU, .localSet 11] [.const 0, .localSet 11]] := by
      have hE : FirTalos.instructions sm f [none, some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
          [.localGet partIndexLocal, .i32Eqz,
           .ifElse [.localGet leftParam, .i32Const .uint32 1, .i32ShrU, .localSet wordLocal]
             [.i32Const .uint32 0, .localSet wordLocal]] =
          .ok [.localGet 6, .eqz, .iff 0 0 [.localGet 0, .const 1, .shrU, .localSet 11] [.const 0, .localSet 11]] := by
        simp [FirTalos.instructions, FirTalos.instruction, h0, h6, h11, Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hDthen.symm.trans hE)
    -- `pLpRest2` = cur/rem + ifElse(q update) + br 0:
    have hR2Shape :
        ([.localGet divRem64Local, .i64Const .uint64 32, .i64Shl,
          .localGet wordLocal, .i64ExtendI32U .uint64, .i64Or, .localSet divCur64Local,
          .localGet divCur64Local, .localGet divB64Local, .i64RemU, .localSet divRem64Local,
          .localGet partIndexLocal,
          .localGet divQCountLocal, .i32Const .uint32 1, .i32Shl, .i32LtU,
          .ifElse [
            .localGet divCur64Local, .localGet divB64Local, .i64DivU,
            .localSet divTmp64Local,
            .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
            .ifElse [
              .localGet partIndexLocal, .i32Eqz,
              .ifElse
                [.localGet divQ64Local, .localGet divTmp64Local, .i64Or, .localSet divQ64Local]
                [.localGet divQ64Local,
                  .localGet divTmp64Local, .i64Const .uint64 32, .i64Shl,
                  .i64Or, .localSet divQ64Local]]
              (divLimbAddr quotientLocal partIndexLocal 2 ++ [
                .localGet divTmp64Local, .i32WrapI64 .uint32, .i32Store .uint32 0])] [],
          .br (divLocal "s32Loop")] : List Fir.Wasm.Instruction) =
        [.localGet divRem64Local, .i64Const .uint64 32, .i64Shl,
         .localGet wordLocal, .i64ExtendI32U .uint64, .i64Or, .localSet divCur64Local,
         .localGet divCur64Local, .localGet divB64Local, .i64RemU, .localSet divRem64Local,
         .localGet partIndexLocal,
         .localGet divQCountLocal, .i32Const .uint32 1, .i32Shl, .i32LtU] ++
        ([.ifElse
            ([.localGet divCur64Local, .localGet divB64Local, .i64DivU,
              .localSet divTmp64Local,
              .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq] ++
             [.ifElse [
                .localGet partIndexLocal, .i32Eqz,
                .ifElse
                  [.localGet divQ64Local, .localGet divTmp64Local, .i64Or, .localSet divQ64Local]
                  [.localGet divQ64Local,
                    .localGet divTmp64Local, .i64Const .uint64 32, .i64Shl,
                    .i64Or, .localSet divQ64Local]]
                (divLimbAddr quotientLocal partIndexLocal 2 ++ [
                  .localGet divTmp64Local, .i32WrapI64 .uint32, .i32Store .uint32 0])]) []] ++
         [.br (divLocal "s32Loop")]) := rfl
    rw [hR2Shape] at hLpRest2
    obtain ⟨pCurRem, pQIfBr, hCurRem, hQIfBr, rfl⟩ := instructions_append_ok hLpRest2
    obtain ⟨pQOuter, pQOuterElse, pBr0, hQOuter, hQOuterElse, hBr0, rfl⟩ :=
      instructions_ifElse_append_ok hQIfBr
    obtain ⟨pQDiv, pQInnerIf, hQDiv, hQInnerIf, rfl⟩ := instructions_append_ok hQOuter
    obtain ⟨pQImm, pQHeap, hQImm, _, rfl⟩ := instructions_ifElse_singleton_ok hQInnerIf
    have hCurRemEq : pCurRem =
        [.localGet 17, .constI64 32, .shlI64, .localGet 11, .extendUI32, .orI64, .localSet 18,
         .localGet 18, .localGet 16, .remUI64, .localSet 17,
         .localGet 6, .localGet 22, .const 1, .shl, .ltU] := by
      have hE : FirTalos.instructions sm f [some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
          [.localGet divRem64Local, .i64Const .uint64 32, .i64Shl,
           .localGet wordLocal, .i64ExtendI32U .uint64, .i64Or, .localSet divCur64Local,
           .localGet divCur64Local, .localGet divB64Local, .i64RemU, .localSet divRem64Local,
           .localGet partIndexLocal,
           .localGet divQCountLocal, .i32Const .uint32 1, .i32Shl, .i32LtU] =
          .ok [.localGet 17, .constI64 32, .shlI64, .localGet 11, .extendUI32, .orI64, .localSet 18,
               .localGet 18, .localGet 16, .remUI64, .localSet 17,
               .localGet 6, .localGet 22, .const 1, .shl, .ltU] := by
        simp [FirTalos.instructions, FirTalos.instruction, h6, h11, h16, h17, h18, h22,
          Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hCurRem.symm.trans hE)
    have hQDivEq : pQDiv =
        [.localGet 18, .localGet 16, .divUI64, .localSet 19, .localGet 22, .const 1, .eq] := by
      have hE : FirTalos.instructions sm f [none, some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
          [.localGet divCur64Local, .localGet divB64Local, .i64DivU,
           .localSet divTmp64Local, .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq] =
          .ok [.localGet 18, .localGet 16, .divUI64, .localSet 19, .localGet 22, .const 1, .eq] := by
        simp [FirTalos.instructions, FirTalos.instruction, h16, h18, h19, h22,
          Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hQDiv.symm.trans hE)
    have hQImmEq : pQImm =
        [.localGet 6, .eqz,
         .iff 0 0
           [.localGet 23, .localGet 19, .orI64, .localSet 23]
           [.localGet 23, .localGet 19, .constI64 32, .shlI64, .orI64, .localSet 23]] := by
      have hE : FirTalos.instructions sm f [none, none, some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
          [.localGet partIndexLocal, .i32Eqz,
           .ifElse
             [.localGet divQ64Local, .localGet divTmp64Local, .i64Or, .localSet divQ64Local]
             [.localGet divQ64Local,
               .localGet divTmp64Local, .i64Const .uint64 32, .i64Shl,
               .i64Or, .localSet divQ64Local]] =
          .ok [.localGet 6, .eqz,
               .iff 0 0
                 [.localGet 23, .localGet 19, .orI64, .localSet 23]
                 [.localGet 23, .localGet 19, .constI64 32, .shlI64, .orI64, .localSet 23]] := by
        simp [FirTalos.instructions, FirTalos.instruction, h6, h19, h23,
          Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hQImm.symm.trans hE)
    have hQOuterElseEq : pQOuterElse = [] := by
      simp [FirTalos.instructions, pure, Except.pure] at hQOuterElse; exact hQOuterElse
    have hBr0Eq : pBr0 = [.br 0] := by
      have hE : FirTalos.instructions sm f [some (divLocal "s32Loop"), some (divLocal "s32Done"), none, none]
          [.br (divLocal "s32Loop")] = .ok [.br 0] := by
        simp [FirTalos.instructions, FirTalos.instruction, hL0, Bind.bind, Except.bind, pure, Except.pure]
      exact Except.ok.inj (hBr0.symm.trans hE)
    refine ⟨pDigElse, pQHeap, pRetHeap, ?_⟩
    rw [← hBlkEq, ← hLoopEq, hInitPiEq, hQEq1Eq, hRetImmEq, hLp1Eq, hD1Eq, hDthenEq,
      hCurRemEq, hQDivEq, hQImmEq, hQOuterElseEq, hBr0Eq]
    rfl
  obtain ⟨pDigElse, pQHeap, pRetHeap, hS32Eq⟩ := hS32Unpack
  have hBodyFinal : core.divGenericFn.body =
      bodyProg ++ FirTalos.functionTerminal sm f := by
    have had := core.divGenericAdapted
    unfold FirTalos.function at had
    rw [hBodyShape, hBodyOk] at had
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at had
    rw [← had]
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at core.divGenericNotImport core.divGenericInstalled
  rw [hBodyFinal, hBodyEq, hPreEq, hIfMainEq]
  have hP : core.divGenericFn.params.length = 2 := by rw [paramsEq]; rfl
  have hR : core.divGenericFn.results.length = 1 := by rw [resultsEq]; rfl
  have hL : core.divGenericFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
       .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
       .i32 0, .i32 0, .i64 0] := by
    rw [localsEq]; rfl
  have hRetPost : ∀ v : Nat, v = xv / yv →
      FirTalos.Correctness.FunctionBodyPost core.divGenericFn
        (.i32 (encNat yv) :: .i32 (encNat xv) :: tail)
        (fun final values => final = store ∧ values = .i32 (encNat (xv / yv)) :: tail)
        (.Return store [.i32 (encNat v)]) := by
    rintro v rfl
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hx))
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural_immediate core.toNatDecisionCoreInstalled (encNat_odd hy))
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (terminatesWith_naturalCount core.toCompareCoreInstalled memRel (NatWordRel.ofEnc hx))
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  have hCntX : (naturalLimbs xv).length = 1 := by rw [immediate_nat_limbs xv hx]; rfl
  rw [hCntX]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, List.length_cons, List.length_nil,
    show 0 < 2 by decide, show 1 < 2 by decide, show ¬ (2 < 2) by decide,
    show 2 < 2 + 22 by decide, show 2 - 2 = 0 by decide, ↓reduceIte,
    List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hCmpRun := terminatesWith_compare (env := env) (tail := []) core.toCompareCoreInstalled memRel
    (MagWordRel.ofNat (NatWordRel.ofEnc hx)) (MagWordRel.ofNat (NatWordRel.ofEnc hy))
  apply Wasm.wp_call_tw (by simpa [List.append_nil] using hCmpRun)
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (5 < 2) by decide, show 5 < 2 + 22 by decide, show 5 - 2 = 3 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  by_cases hLt : xv < yv
  · have hCmp1 : cmpCode xv yv = 1 := by simp [cmpCode, hLt, Nat.ne_of_lt hLt]
    rw [hCmp1]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
    exact hRetPost 0 (Nat.div_eq_of_lt hLt).symm
  · by_cases hEq : xv = yv
    · subst hEq
      have hCmp0 : cmpCode xv xv = 0 := by simp [cmpCode]
      rw [hCmp0]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : (0 : UInt32) ≠ 1), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0),
        Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (5 < 2) by decide, show 5 < 2 + 22 by decide, show 5 - 2 = 3 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eqz_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
      exact hRetPost 1 (Nat.div_self hyPos).symm
    · have hGt : yv < xv := by omega
      have hCmp2 : cmpCode xv yv = 2 := by simp [cmpCode, hLt, hEq]
      rw [hCmp2]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : (2 : UInt32) ≠ 1), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0),
        Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (5 < 2) by decide, show 5 < 2 + 22 by decide, show 5 - 2 = 3 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eqz_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : (2 : UInt32) ≠ 0), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0),
        Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_call_tw (terminatesWith_naturalCount core.toCompareCoreInstalled memRel (NatWordRel.ofEnc hy))
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      have hCntY : (naturalLimbs yv).length = 1 := by rw [immediate_nat_limbs yv hy]; rfl
      rw [hCntY]
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (3 < 2) by decide, show 3 < 2 + 22 by decide, show 3 - 2 = 1 by decide, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      have h1Eq1 : UInt32.ofNat 1 = (1 : UInt32) := rfl
      rw [ifTrue' h1Eq1, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      rw [hS1Eq, hCO1Eq, hCOthenEq, hIdx0Eq, hLR1Eq, hLRthenEq, hIdxLEq, hLL1Eq, hLLthenEq,
        hQSetEq, hAllocQElseEq, hZeroRQEq, hS32Eq]
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      by_cases hy1 : yv = 1
      · subst hy1
        apply Wasm.wp_iff_cons rfl
        have hEnc1 : encNat 1 = (3 : UInt32) := rfl
        rw [ifTrue' hEnc1, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte,
          List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, encNat_odd hx]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_ret_cons]
        exact hRetPost xv (Nat.div_one xv).symm
      · have hNe3 : encNat yv ≠ 3 := by
          intro h
          have hMax := maxImm_eq; have h32 := u32_size_eq
          have hN := congrArg UInt32.toNat h
          rw [encNat_toNat hy] at hN
          have : (3 : UInt32).toNat = 3 := rfl
          omega
        apply Wasm.wp_iff_cons rfl
        rw [hCopyOneElseEq, ifFalse' hNe3, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_and_cons, List.length_cons, List.length_nil,
          show 1 < 2 by decide, show ¬ (4 < 2) by decide, show 4 < 2 + 22 by decide, show 4 - 2 = 2 by decide,
          ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
          List.getElem?_cons_zero, List.getElem?_cons_succ, encNat_odd hy]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        have hMax := maxImm_eq; have h32 := u32_size_eq; have h64 := u64_size_eq
        have hShrY : encNat yv >>> ((1 : UInt32) % 32) = UInt32.ofNat yv := encNat_shr1_mod32 hy
        have hShrX : encNat xv >>> ((1 : UInt32) % 32) = UInt32.ofNat xv := encNat_shr1_mod32 hx
        have hExtY : UInt64.ofNat (UInt32.ofNat yv).toNat = UInt64.ofNat yv := by
          rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        have hExtX : UInt64.ofNat (UInt32.ofNat xv).toNat = UInt64.ofNat xv := by
          rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
          hShrY, Wasm.wp_extendUI32_cons, hExtY, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil, show 1 < 2 by decide, show ¬ (16 < 2) by decide,
          show 16 < 2 + 22 by decide, show 16 - 2 = 14 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_and_cons, List.length_cons, List.length_nil,
          show 0 < 2 by decide, show ¬ (2 < 2) by decide, show 2 < 2 + 22 by decide, show 2 - 2 = 0 by decide,
          show ¬ (4 < 2) by decide, show 4 < 2 + 22 by decide, show 4 - 2 = 2 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          encNat_odd hx]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        have hNotLt64 : ¬ (UInt64.ofNat xv < UInt64.ofNat yv) := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by omega),
            UInt64.toNat_ofNat_of_lt' (by omega)]; omega
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
          hShrX, Wasm.wp_extendUI32_cons, hExtX, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil, show 0 < 2 by decide, show ¬ (17 < 2) by decide,
          show 17 < 2 + 22 by decide, show 17 - 2 = 15 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltUI64_cons,
          List.length_cons, List.length_nil, show ¬ (16 < 2) by decide, show 16 < 2 + 22 by decide,
          show 16 - 2 = 14 by decide, show ¬ (17 < 2) by decide, show 17 < 2 + 22 by decide,
          show 17 - 2 = 15 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
          ifFalse' hNotLt64]
        apply Wasm.wp_iff_cons rfl
        rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil, show ¬ (2 < 2) by decide, show 2 < 2 + 22 by decide,
          show 2 - 2 = 0 by decide, show ¬ (22 < 2) by decide, show 22 < 2 + 22 by decide,
          show 22 - 2 = 20 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.set_cons_zero, List.set_cons_succ, Wasm.wp_nil, List.take_zero, List.drop_zero,
          List.nil_append, Wasm.wp_const_cons, Wasm.wp_gtU_cons]
        apply Wasm.wp_iff_cons rfl
        have h1NotGt1 : ¬ (UInt32.ofNat 1 > (1 : UInt32)) := by decide
        rw [ifFalse' h1NotGt1, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        have hMax := maxImm_eq
        have h64 : UInt64.size = 2 ^ 64 := rfl
        have hYShr32 : UInt64.ofNat yv >>> ((32 : UInt64) % 64) = 0 := by
          apply UInt64.toNat_inj.mp
          rw [show ((32 : UInt64) % 64) = 32 from rfl, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' (by omega)]
          change yv >>> (32 % 64) = 0
          rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (by omega)
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_constI64_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_shrUI64_cons, hYShr32, Wasm.wp_eqzI64_cons,
          List.length_cons, List.length_nil, show ¬ (16 < 2) by decide, show 16 < 2 + 22 by decide,
          show 16 - 2 = 14 by decide, show ¬ (17 < 2) by decide, show 17 < 2 + 22 by decide,
          show 17 - 2 = 15 by decide, show ¬ (23 < 2) by decide, show 23 < 2 + 22 by decide,
          show 23 - 2 = 21 by decide, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_shl_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          show ¬ (2 < 2) by decide, show 2 < 2 + 22 by decide, show 2 - 2 = 0 by decide,
          show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
        have hYNe0 : UInt64.ofNat yv ≠ 0 := by
          intro h; have hN := congrArg UInt64.toNat h
          rw [UInt64.toNat_ofNat_of_lt' (by omega)] at hN; change yv = 0 at hN; omega
        have hRem0 : (0 : UInt64) % UInt64.ofNat yv = 0 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by omega)]; simp
        have hDiv0 : (0 : UInt64) / UInt64.ofNat yv = 0 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' (by omega)]; simp
        have hRemXY : UInt64.ofNat xv % UInt64.ofNat yv = UInt64.ofNat (xv % yv) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by omega),
            UInt64.toNat_ofNat_of_lt' (by omega),
            UInt64.toNat_ofNat_of_lt' (by have := Nat.mod_le xv yv; omega)]
        have hDivXY : UInt64.ofNat xv / UInt64.ofNat yv = UInt64.ofNat (xv / yv) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' (by omega),
            UInt64.toNat_ofNat_of_lt' (by omega),
            UInt64.toNat_ofNat_of_lt' (by have := Nat.div_le_self xv yv; omega)]
        apply Wasm.wp_block_cons
        let mkS32Loc (pi : UInt32) (w : UInt32) (rem cur tmp q : UInt64) : Wasm.Locals :=
          { params := [.i32 (encNat xv), .i32 (encNat yv)]
            locals := [.i32 1, .i32 1, .i32 0, .i32 2, .i32 pi, .i32 0, .i32 0, .i32 0, .i32 0,
              .i32 w, .i32 0, .i32 0, .i32 0, .i32 0, .i64 (UInt64.ofNat yv), .i64 rem, .i64 cur,
              .i64 tmp, .i64 0, .i32 0, .i32 1, .i64 q]
            values := [] }
        let Inv : Wasm.AssertionF host := fun st loc =>
          st = store ∧
          (loc = mkS32Loc 2 0 0 0 0 0 ∨
           loc = mkS32Loc 1 0 0 0 0 0 ∨
           loc = mkS32Loc 0 (UInt32.ofNat xv) (UInt64.ofNat (xv % yv)) (UInt64.ofNat xv)
             (UInt64.ofNat (xv / yv)) (UInt64.ofNat (xv / yv)))
        let μ : Wasm.Store host → Wasm.Locals → Nat := fun _ loc =>
          match loc.get 6 with | some (.i32 pi) => pi.toNat | _ => 0
        have hInitEq :
            ({ params := [.i32 (encNat xv), .i32 (encNat yv)]
               locals := [.i32 (UInt32.ofNat 1), .i32 (UInt32.ofNat 1), .i32 (UInt32.ofNat 1 - 1), .i32 2,
                 .i32 (UInt32.ofNat 1 <<< ((1 : UInt32) % 32)), .i32 0, .i32 0, .i32 0, .i32 0,
                 .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 (UInt64.ofNat yv), .i64 0,
                 .i64 0, .i64 0, .i64 0, .i32 0, .i32 (UInt32.ofNat 1), .i64 0]
               values := [] } : Wasm.Locals) = mkS32Loc 2 0 0 0 0 0 := rfl
        rw [hInitEq]
        refine Wasm.wp_loop_cons Inv μ ⟨rfl, .inl rfl⟩ ?_
        rintro st loc ⟨rfl, hLocCase⟩
        rcases hLocCase with rfl | rfl | rfl
        · simp only [mkS32Loc, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eqz_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ifFalse' (by decide : (2 : UInt32) ≠ 0), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_and_cons, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ, encNat_odd hx]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eqz_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ifFalse' (by decide : ¬ (if (2 : UInt32) - 1 = 0 then (1 : UInt32) else 0) ≠ 0)]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
            List.length_cons, List.length_nil, show ¬ (11 < 2) by decide, show 11 < 2 + 22 by decide,
            show 11 - 2 = 9 by decide, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
            Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
            Wasm.wp_extendUI32_cons, Wasm.wp_orI64_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
            Wasm.wp_remUI64_cons, hYNe0, hRem0, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_ltU_cons,
            show ((0 : UInt64) <<< (32 % 64)) = 0 from rfl,
            show ((0 : UInt64) ||| UInt64.ofNat (UInt32.toNat 0)) = 0 from rfl,
            List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide,
            show ¬ (11 < 2) by decide, show 11 < 2 + 22 by decide, show 11 - 2 = 9 by decide,
            show ¬ (16 < 2) by decide, show 16 < 2 + 22 by decide, show 16 - 2 = 14 by decide,
            show ¬ (17 < 2) by decide, show 17 < 2 + 22 by decide, show 17 - 2 = 15 by decide,
            show ¬ (18 < 2) by decide, show 18 < 2 + 22 by decide, show 18 - 2 = 16 by decide,
            show ¬ (22 < 2) by decide, show 22 < 2 + 22 by decide, show 22 - 2 = 20 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (if (2 : UInt32) - (1 : UInt32) < (1 : UInt32) <<< ((1 : UInt32) % 32) then (1 : UInt32) else 0) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_divUI64_cons, hYNe0, hDiv0,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons, Wasm.wp_eq_cons,
            List.length_cons, List.length_nil,
            show ¬ (16 < 2) by decide, show 16 < 2 + 22 by decide, show 16 - 2 = 14 by decide,
            show ¬ (18 < 2) by decide, show 18 < 2 + 22 by decide, show 18 - 2 = 16 by decide,
            show ¬ (19 < 2) by decide, show 19 < 2 + 22 by decide, show 19 - 2 = 17 by decide,
            show ¬ (22 < 2) by decide, show 22 < 2 + 22 by decide, show 22 - 2 = 20 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eqz_cons,
            List.length_cons, List.length_nil, show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide,
            show 6 - 2 = 4 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ifFalse' (by decide : ¬ (if (2 : UInt32) - 1 = 0 then (1 : UInt32) else 0) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
            Wasm.wp_orI64_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
            show ((0 : UInt64) ||| (0 : UInt64) <<< (32 % 64)) = 0 from rfl,
            show ((2 : UInt32) - 1) = 1 from rfl,
            List.length_cons, List.length_nil,
            show ¬ (19 < 2) by decide, show 19 < 2 + 22 by decide, show 19 - 2 = 17 by decide,
            show ¬ (23 < 2) by decide, show 23 < 2 + 22 by decide, show 23 - 2 = 21 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ, Wasm.wp_nil, List.take_zero, List.drop_zero,
            List.nil_append, Wasm.wp_br_cons]
          exact ⟨⟨rfl, .inr (.inl rfl)⟩, by
            dsimp only [μ, mkS32Loc]
            simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
              show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide,
              ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
            decide⟩
        · simp only [mkS32Loc, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eqz_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ifFalse' (by decide : (1 : UInt32) ≠ 0), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_and_cons, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ, encNat_odd hx]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eqz_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (if (1 : UInt32) - 1 = 0 then (1 : UInt32) else 0) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
            hShrX, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show ¬ (11 < 2) by decide, show 11 < 2 + 22 by decide,
            show 11 - 2 = 9 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ, Wasm.wp_nil, List.take_zero, List.drop_zero,
            List.nil_append]
          have hZeroOr : (0 : UInt64) ||| UInt64.ofNat xv = UInt64.ofNat xv := by
            apply UInt64.toNat_inj.mp; simp
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
            Wasm.wp_extendUI32_cons, hExtX, Wasm.wp_orI64_cons,
            show ((0 : UInt64) <<< (32 % 64)) = 0 from rfl, hZeroOr,
            Wasm.wp_localSet_cons, Wasm.Locals.set?,
            Wasm.wp_remUI64_cons, hYNe0, hRemXY, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_ltU_cons,
            List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide,
            show ¬ (11 < 2) by decide, show 11 < 2 + 22 by decide, show 11 - 2 = 9 by decide,
            show ¬ (16 < 2) by decide, show 16 < 2 + 22 by decide, show 16 - 2 = 14 by decide,
            show ¬ (17 < 2) by decide, show 17 < 2 + 22 by decide, show 17 - 2 = 15 by decide,
            show ¬ (18 < 2) by decide, show 18 < 2 + 22 by decide, show 18 - 2 = 16 by decide,
            show ¬ (22 < 2) by decide, show 22 < 2 + 22 by decide, show 22 - 2 = 20 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (if (1 : UInt32) - (1 : UInt32) < (1 : UInt32) <<< ((1 : UInt32) % 32) then (1 : UInt32) else 0) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_divUI64_cons, hYNe0, hDivXY,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons, Wasm.wp_eq_cons,
            List.length_cons, List.length_nil,
            show ¬ (16 < 2) by decide, show 16 < 2 + 22 by decide, show 16 - 2 = 14 by decide,
            show ¬ (18 < 2) by decide, show 18 < 2 + 22 by decide, show 18 - 2 = 16 by decide,
            show ¬ (19 < 2) by decide, show 19 < 2 + 22 by decide, show 19 - 2 = 17 by decide,
            show ¬ (22 < 2) by decide, show 22 < 2 + 22 by decide, show 22 - 2 = 20 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eqz_cons,
            List.length_cons, List.length_nil, show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide,
            show 6 - 2 = 4 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (if (1 : UInt32) - 1 = 0 then (1 : UInt32) else 0) ≠ 0)]
          have hZeroOrQ : (0 : UInt64) ||| UInt64.ofNat (xv / yv) = UInt64.ofNat (xv / yv) := by
            apply UInt64.toNat_inj.mp; simp
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_orI64_cons, hZeroOrQ,
            show ((1 : UInt32) - 1) = 0 from rfl,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
            show ¬ (19 < 2) by decide, show 19 < 2 + 22 by decide, show 19 - 2 = 17 by decide,
            show ¬ (23 < 2) by decide, show 23 < 2 + 22 by decide, show 23 - 2 = 21 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ, Wasm.wp_nil, List.take_zero, List.drop_zero,
            List.nil_append, Wasm.wp_br_cons]
          exact ⟨⟨rfl, .inr (.inr rfl)⟩, by
            dsimp only [μ, mkS32Loc]
            simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
              show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide,
              ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
            decide⟩
        · simp only [mkS32Loc, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 22 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eqz_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (1 : UInt32) ≠ 0), Wasm.wp_br_cons]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons,
            List.length_cons, List.length_nil, show ¬ (22 < 2) by decide, show 22 < 2 + 22 by decide,
            show 22 - 2 = 20 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          have hQLe : xv / yv ≤ maxImmediatePayload := Nat.le_trans (Nat.div_le_self xv yv) hx
          have h32 := u32_size_eq
          have hQWrap : UInt32.ofNat ((UInt64.ofNat (xv / yv)).toNat % 2 ^ 32) = UInt32.ofNat (xv / yv) := by
            apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega),
              UInt32.toNat_ofNat_of_lt' (by omega)]
          have hQHi : UInt32.ofNat ((UInt64.ofNat (xv / yv) >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32) = 0 := by
            have h0 : UInt64.ofNat (xv / yv) >>> ((32 : UInt64) % 64) = 0 := by
              apply UInt64.toNat_inj.mp
              rw [show ((32 : UInt64) % 64) = 32 from rfl, UInt64.toNat_shiftRight,
                UInt64.toNat_ofNat_of_lt' (by omega)]
              change (xv / yv) >>> (32 % 64) = 0
              rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow]
              exact Nat.div_eq_of_lt (by omega)
            rw [h0]; rfl
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_wrapI64_cons, hQWrap,
            Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hQHi, List.length_cons, List.length_nil,
            show ¬ (23 < 2) by decide, show 23 < 2 + 22 by decide, show 23 - 2 = 21 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          have hMkRun := ResidentNat.terminatesWith_makeNaturalImmediate_of_adapted
            (env := env) (store := st) (payload := xv / yv) (tail := [])
            core.makeNaturalAdapted hQLe
            core.makeNaturalNotImport core.makeNaturalInstalled
          apply Wasm.wp_call_tw (by simpa [List.append_nil] using hMkRun)
          rintro _ _ ⟨rfl, rfl⟩
          rw [← encNat_eq_encodeImmediate hQLe]
          simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend, Wasm.wp_ret_cons]
          exact hRetPost (xv / yv) rfl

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
    apply Wasm.wp_call_tw (terminatesWith_divGeneric_immediate core memRel hx hy hyPos)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
      Wasm.Function.numParams, hP, hR, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, and_self]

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

/-! ## 5. Mechanized counterexamples for remaining multi-limb `div`/`mod` and `pow` scratch

See `bugs/FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.md`.
With exact-size Comba `Nat.mul` and in-place `div`/`mod` (commit `3aa3b6e0e`),
`Nat.mul` allocates exact `cellBytes` with zero scratch and zero aliasing, and
single-limb `Nat.div`/`Nat.mod` run with zero remainder-buffer scratch.
Multi-limb `Nat.div`/`Nat.mod` (`nb ≥ 2`) still allocate one `nb`-limb
temporary remainder buffer (`32 + 8 * nb` bytes), and `Nat.pow` still holds
transient `factor` and `result` temporaries simultaneously. -/

section Counterexamples

private theorem cellBytes_natural_oneLimb {n : Nat} (hPos : 0 < n) (hLt : n < UInt64.size) :
    cellBytes (.natural n) = 40 := by
  have hLen : (naturalLimbs n).length = 1 :=
    naturalLimbs_length_eq_of_pow_bounds (value := n) (width := 1) (by decide)
      (by simpa using (show 1 ≤ n by omega)) (by simpa using hLt)
  simp [cellBytes, payloadBytes, hLen, headerBytes, align8]

/-- Multi-limb `Nat.div (2^65) (2^64 + 1) = 1` (`nb = 2`, immediate result!):
source heap growth is `0`, `reservedBytes = 0`, and `leafHost` allocates `0`
bytes; `divMultiLimbBody` allocates a 2-limb (`48`-byte) temporary remainder
buffer `rawLocal` before dividing in place. At `cursor = wordModulus - 17`,
`leafHost` and `binaryHeadroom` succeed while `divMultiLimbBody` OOM-traps (`48 > 17`). -/
theorem natDiv_multiLimb_remBuf_exceeds_zero :
    let res := Nat.div (2 ^ 65) (2 ^ 64 + 1)
    let remBufAlloc := headerBytes + naturalLimbBytes * 2
    let cursor := wordModulus - 17
    res = 1 ∧
    res ≤ WordSize.bits32.maxTaggedPayload ∧
    reservedBytes ``Nat.div #[.natural (2 ^ 65), .natural (2 ^ 64 + 1)] = 0 ∧
    remBufAlloc = 48 ∧
    cursor ≤ wordModulus ∧
    wordModulus < cursor + remBufAlloc := by
  decide

/-- Multi-limb `Nat.mod (2^64 + 2) (2^64 + 1) = 1` (`nb = 2`, immediate result!):
source heap growth is `0`, `reservedBytes = 0`, and `leafHost` allocates `0`
bytes; `divMultiLimbBody` allocates a 2-limb (`48`-byte) temporary remainder
buffer `rawLocal` before trimming and releasing it. At `cursor = wordModulus - 17`,
`leafHost` and `binaryHeadroom` succeed while `divMultiLimbBody` OOM-traps (`48 > 17`). -/
theorem natMod_multiLimb_remBuf_exceeds_zero :
    let res := Nat.mod (2 ^ 64 + 2) (2 ^ 64 + 1)
    let remBufAlloc := headerBytes + naturalLimbBytes * 2
    let cursor := wordModulus - 17
    res = 1 ∧
    res ≤ WordSize.bits32.maxTaggedPayload ∧
    reservedBytes ``Nat.mod #[.natural (2 ^ 64 + 2), .natural (2 ^ 64 + 1)] = 0 ∧
    remBufAlloc = 48 ∧
    cursor ≤ wordModulus ∧
    wordModulus < cursor + remBufAlloc := by
  decide

/-- `Nat.pow 2 33 = 2^33`: `objectBytes = 52`, `cellBytes = 40`, `reservedBytes = 0`.
Even with exact-size `Nat.mul`, `powFunction` squares `factor` to `2^32` (`40` bytes)
and then multiplies `2 * 2^32` (`40` bytes) before releasing `factor` — peak cursor
advance `80` bytes (`> 52`). At `cursor = wordModulus - 53`, `leafHost` and
`binaryHeadroom` succeed while `powFunction` OOM-traps (`80 > 53`). -/
theorem natPow_scratch_exceeds_objectBytes :
    let res := Nat.pow 2 33
    let factorSquare := headerBytes + naturalLimbBytes * 1
    let mulOut := headerBytes + naturalLimbBytes * 1
    let peakAlloc := factorSquare + mulOut
    let cursor := wordModulus - 53
    objectBytes (.natural res) = 52 ∧
    cellBytes (.natural res) = 40 ∧
    reservedBytes ``Nat.pow #[.tagged 2, .tagged 33] = 0 ∧
    peakAlloc = 80 ∧
    objectBytes (.natural res) < peakAlloc ∧
    cursor + cellBytes (.natural res) ≤ wordModulus ∧
    cursor + objectBytes (.natural res) ≤ wordModulus ∧
    wordModulus < cursor + peakAlloc := by
  have hCell : cellBytes (.natural (Nat.pow 2 33)) = 40 :=
    cellBytes_natural_oneLimb (by decide) (by decide)
  dsimp only
  rw [hCell]
  decide

end Counterexamples

/-! ## 6. Full Arbitrary-Precision `Nat.mul` Refinement (`JointTable`-ready)

Proves exact-result-size arbitrary-precision Wasm refinement for
`ResidentNatMultiplication.function` (`mulGenericFunction`),
`ResidentNatArithmetic.mulFunction`, and `mulCallSiteRewrite` over
`StoreView start g` and `HostedStoreRel` (reuse + bump + OOM), matching
`leafHost` (`allocateIn (allocateNatural · (x * y))`) with zero temporary
scratch, zero operand aliasing, and `reservedBytes ``Nat.mul _ = 0`. -/

section ArbitraryPrecisionMul

open private a b na nb na32 nb32 count capacity nOut32 out i iEnd j k x y
  topA topB a0 a1 b0 b1 p00 p01 p10 p11 mid lo64 hi64 s1 s2 accLo accHi prod newLo topNonzero
  copyLoopA doneCopyA copyLoopB doneCopyB colLoop doneCol innerLoop doneInner
  dryColLoop doneDryCol dryInnerLoop doneDryInner
  set32 advance address asObject allocate loadLimb64 digit copyOtherIfOne mul128Top
  oneByOnePath combaPass determineExactCount
  from Fir.Wasm.Emit.ResidentNatMultiplication

open FirTalos.Resident.Reuse (FreeLists entryAt linkAt slot pagesFor bumped takeExact_split)
open FirTalos.Binary.BinaryModel (reportDescriptor observer)
open private applyStep applySteps from Fir.Wasm.Emit.ResidentLinker
open FirTalos.Linking (StoreView Own Mirrors ZeroTail
  allocBlock_storeView_reuse allocBlock_storeView_bump allocBlock_storeView_oom
  wp_call_trap writeHeader32 writeLimbsWasm writeNaturalBytes
  bigNatural_objectWriteSpec storeView_alloc_reuse storeView_alloc_bump
  bumped_globals_frame HostedStoreRel LowCongr reportImage_lowCongr
  hostedStoreRel_allocating_observer)
open FirTalos.Linking.NatDecision (NatDecisionCoreInstalled immediate_nat_limbs
  terminatesWith_validateNatural terminatesWith_naturalCount terminatesWith_naturalLimb
  Pinned scalarTargetOracle CanonicalBigNums pinned_hostedStoreRel_silent_event)
open FirTalos.MarkerLoop (wp_loop_round)
open FirTalos.Linking.FixedWidthNat (limbPairValue oneLimbNatural_objectWriteSpec
  terminatesWith_allocateOneLimb_of_alloc allocateOneLimb_oom
  makeNatural_immediate makeNatural_large_of_oneLimb makeNatural_large_oom
  makeNatural_storeView_reuse makeNatural_storeView_bump)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Concrete.ResidentBigNumericAllocator (allocateObjectProgram
  allocateObjectTargetFunction adaptedAllocateObjectFunction_eq)

open private leftParam rightParam leftCountLocal rightCountLocal wordLocal
  leftLowLocal leftHighLocal rightLowLocal lowLocal highLocal carryLocal
  rawLocal raw64Local savedScratchLocal objectResultLocal mulSmallLoop
  validateInputs naturalCount retypeRawResult makeNaturalResult
  smallMulBody immediateMulBody checkedMulBody callGenericMul
  from Fir.Wasm.Emit.ResidentNatArithmetic

/-! ### 6a. Pure base-`2^32` / base-`2^64` Comba & 128-bit arithmetic -/

/-- `k`-th base-`2^32` digit of a natural number `n`. -/
def natDigit32 (n k : Nat) : Nat := (n / 2 ^ (32 * k)) % 2 ^ 32

/-- `l`-th base-`2^64` limb of a natural number `n`. -/
def natLimb64 (n l : Nat) : Nat := (n / 2 ^ (64 * l)) % 2 ^ 64

theorem natDigit32_lt (n k : Nat) : natDigit32 n k < 2 ^ 32 :=
  Nat.mod_lt _ (by decide)

theorem natLimb64_lt (n l : Nat) : natLimb64 n l < 2 ^ 64 :=
  Nat.mod_lt _ (by decide)

theorem natLimb64_eq_digits (n l : Nat) :
    natLimb64 n l = natDigit32 n (2 * l) + 2 ^ 32 * natDigit32 n (2 * l + 1) := by
  unfold natLimb64 natDigit32
  have h1 : 32 * (2 * l) = 64 * l := by omega
  have h2 : 32 * (2 * l + 1) = 64 * l + 32 := by omega
  have hPow : 2 ^ (64 * l + 32) = 2 ^ (64 * l) * 2 ^ 32 := Nat.pow_add 2 (64 * l) 32
  have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h1, h2, hPow, ← Nat.div_div_eq_div_mul]
  set q := n / 2 ^ (64 * l)
  have hDivMod := Nat.div_add_mod (q % (2 ^ 32 * 2 ^ 32)) (2 ^ 32)
  have hMod1 : (q % (2 ^ 32 * 2 ^ 32)) % 2 ^ 32 = q % 2 ^ 32 := by
    rw [Nat.mod_mul_right_mod]
  have hDiv1 : (q % (2 ^ 32 * 2 ^ 32)) / 2 ^ 32 = (q / 2 ^ 32) % 2 ^ 32 := by
    rw [Nat.mod_mul_right_div_self]
  rw [h64, ← hMod1, ← hDiv1]
  omega

theorem naturalLimbs_getElem?_eq_natLimb64 (n l : Nat) (hLt : l < (naturalLimbs n).length) :
    (naturalLimbs n)[l]? = some (UInt64.ofNat (natLimb64 n l)) := by
  induction n using naturalLimbs.induct generalizing l with
  | case1 v hSmall =>
    rw [naturalLimbs] at hLt ⊢
    simp only [hSmall, ↓reduceDIte, List.length_singleton] at hLt ⊢
    have hl0 : l = 0 := by omega
    subst hl0
    simp only [List.getElem?_cons_zero, Option.some.injEq, natLimb64, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one]
    have hMod : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by simpa [UInt64.size] using hSmall)
    rw [hMod]
  | case2 v hBig ih =>
    rw [naturalLimbs] at hLt ⊢
    simp only [hBig, ↓reduceDIte, List.length_cons] at hLt ⊢
    cases l with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, natLimb64, Nat.mul_zero,
        Nat.pow_zero, Nat.div_one, UInt64.size]
      rfl
    | succ l' =>
      simp only [List.getElem?_cons_succ]
      rw [ih l' (by omega)]
      congr 2
      unfold natLimb64
      have hPow : 2 ^ (64 * (l' + 1)) = 2 ^ 64 * 2 ^ (64 * l') := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add]
      rw [hPow, ← Nat.div_div_eq_div_mul]
      rfl

theorem nat_lt_pow64_limbs (n : Nat) : n < 2 ^ (64 * (naturalLimbs n).length) := by
  by_cases h0 : n = 0
  · subst h0
    have hPos : 0 < 2 ^ (64 * (naturalLimbs 0).length) := Nat.pow_pos (by decide)
    omega
  · have hB := (naturalLimbs_pow_bounds n (Nat.pos_of_ne_zero h0)).2
    have hU : UInt64.size = 2 ^ 64 := rfl
    rw [hU, ← Nat.pow_mul] at hB
    exact hB

theorem nat_ge_pow64_pred_limbs {n : Nat} (hPos : 0 < n) :
    2 ^ (64 * ((naturalLimbs n).length - 1)) ≤ n := by
  have hB := (naturalLimbs_pow_bounds n hPos).1
  have hU : UInt64.size = 2 ^ 64 := rfl
  rw [hU, ← Nat.pow_mul] at hB
  exact hB

theorem natLimb64_top_pos {n : Nat} (hPos : 0 < n) :
    0 < natLimb64 n ((naturalLimbs n).length - 1) := by
  have hLenPos : 0 < (naturalLimbs n).length := by
    cases hL : naturalLimbs n with
    | nil => exact (naturalLimbs_ne_nil n hL).elim
    | cons _ _ => simp
  have hGe := nat_ge_pow64_pred_limbs hPos
  have hLt := nat_lt_pow64_limbs n
  have hPow : 2 ^ (64 * (naturalLimbs n).length) =
      2 ^ (64 * ((naturalLimbs n).length - 1)) * 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hPow] at hLt
  unfold natLimb64
  have hDivPos : 0 < n / 2 ^ (64 * ((naturalLimbs n).length - 1)) :=
    Nat.div_pos hGe (Nat.pow_pos (by decide))
  have hDivLt : n / 2 ^ (64 * ((naturalLimbs n).length - 1)) < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hDivLt]; exact hDivPos

theorem natLimb64_eq_zero_of_ge {n l : Nat} (hGe : (naturalLimbs n).length ≤ l) :
    natLimb64 n l = 0 := by
  have hLt := nat_lt_pow64_limbs n
  have hPowLe : 2 ^ (64 * (naturalLimbs n).length) ≤ 2 ^ (64 * l) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold natLimb64
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hLt hPowLe), Nat.zero_mod]

/-- Exact 64×64 → 128-bit unsigned product identity for `ResidentNatMultiplication.mul128Top`. -/
theorem mul128Top_arith (topA topB : UInt64) :
    let a0 := topA &&& (0xFFFFFFFF : UInt64)
    let a1 := topA >>> (32 : UInt64)
    let b0 := topB &&& (0xFFFFFFFF : UInt64)
    let b1 := topB >>> (32 : UInt64)
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := (p00 >>> (32 : UInt64)) + (p01 &&& (0xFFFFFFFF : UInt64)) + (p10 &&& (0xFFFFFFFF : UInt64))
    let lo64 := (p00 &&& (0xFFFFFFFF : UInt64)) ||| (mid <<< (32 : UInt64))
    let hi64 := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
    lo64.toNat + 2 ^ 64 * hi64.toNat = topA.toNat * topB.toNat := by
  have hAndMask : ∀ u : UInt64, (u &&& (0xFFFFFFFF : UInt64)).toNat = u.toNat % 2 ^ 32 := by
    intro u
    rw [UInt64.toNat_and]
    change u.toNat &&& (2 ^ 32 - 1) = u.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod u.toNat 32
  have hShr32 : ∀ u : UInt64, (u >>> (32 : UInt64)).toNat = u.toNat / 2 ^ 32 := by
    intro u
    rw [UInt64.toNat_shiftRight]
    change u.toNat >>> (32 % 64) = u.toNat / 2 ^ 32
    simp [Nat.shiftRight_eq_div_pow]
  have hShl32 : ∀ u : UInt64, (u <<< (32 : UInt64)).toNat = (u.toNat % 2 ^ 32) * 2 ^ 32 := by
    intro u
    rw [UInt64.toNat_shiftLeft]
    change (u.toNat <<< (32 % 64)) % 2 ^ 64 = (u.toNat % 2 ^ 32) * 2 ^ 32
    simp only [Nat.reduceMod, Nat.shiftLeft_eq]
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mul_mod_mul_right]
  have hOrSplit : ∀ x y : UInt64, x.toNat < 2 ^ 32 → y.toNat % 2 ^ 32 = 0 →
      (x ||| y).toNat = x.toNat + y.toNat := by
    intro x y hx hy
    rw [UInt64.toNat_or]
    have hEq : y.toNat = (y.toNat / 2 ^ 32) * 2 ^ 32 := by omega
    rw [hEq, Nat.or_comm]
    have hOr := Nat.shiftLeft_add_eq_or_of_lt (a := y.toNat / 2 ^ 32) hx
    rw [Nat.shiftLeft_eq] at hOr
    omega
  set A0 := topA.toNat % 2 ^ 32
  set A1 := topA.toNat / 2 ^ 32
  set B0 := topB.toNat % 2 ^ 32
  set B1 := topB.toNat / 2 ^ 32
  have hA0Lt : A0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hB0Lt : B0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hA1Lt : A1 < 2 ^ 32 := by
    have := topA.toNat_lt; change topA.toNat < 2 ^ 64 at this
    exact Nat.div_lt_of_lt_mul (by omega)
  have hB1Lt : B1 < 2 ^ 32 := by
    have := topB.toNat_lt; change topB.toNat < 2 ^ 64 at this
    exact Nat.div_lt_of_lt_mul (by omega)
  have hTopA : topA.toNat = A0 + 2 ^ 32 * A1 := by omega
  have hTopB : topB.toNat = B0 + 2 ^ 32 * B1 := by omega
  dsimp only
  set uA0 : UInt64 := topA &&& (0xFFFFFFFF : UInt64)
  set uA1 : UInt64 := topA >>> (32 : UInt64)
  set uB0 : UInt64 := topB &&& (0xFFFFFFFF : UInt64)
  set uB1 : UInt64 := topB >>> (32 : UInt64)
  have ha0 : uA0.toNat = A0 := hAndMask topA
  have ha1 : uA1.toNat = A1 := hShr32 topA
  have hb0 : uB0.toNat = B0 := hAndMask topB
  have hb1 : uB1.toNat = B1 := hShr32 topB
  have hProdLt : ∀ u v : Nat, u < 2 ^ 32 → v < 2 ^ 32 → u * v < 2 ^ 64 := by
    intro u v hu hv
    have : u * v ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  set uP00 : UInt64 := uA0 * uB0
  set uP01 : UInt64 := uA0 * uB1
  set uP10 : UInt64 := uA1 * uB0
  set uP11 : UInt64 := uA1 * uB1
  have hp00 : uP00.toNat = A0 * B0 := by
    rw [UInt64.toNat_mul, ha0, hb0, Nat.mod_eq_of_lt (hProdLt A0 B0 hA0Lt hB0Lt)]
  have hp01 : uP01.toNat = A0 * B1 := by
    rw [UInt64.toNat_mul, ha0, hb1, Nat.mod_eq_of_lt (hProdLt A0 B1 hA0Lt hB1Lt)]
  have hp10 : uP10.toNat = A1 * B0 := by
    rw [UInt64.toNat_mul, ha1, hb0, Nat.mod_eq_of_lt (hProdLt A1 B0 hA1Lt hB0Lt)]
  have hp11 : uP11.toNat = A1 * B1 := by
    rw [UInt64.toNat_mul, ha1, hb1, Nat.mod_eq_of_lt (hProdLt A1 B1 hA1Lt hB1Lt)]
  have hp00Hi : A0 * B0 / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by have := hProdLt A0 B0 hA0Lt hB0Lt; omega)
  have hp01Hi : A0 * B1 / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by have := hProdLt A0 B1 hA0Lt hB1Lt; omega)
  have hp10Hi : A1 * B0 / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by have := hProdLt A1 B0 hA1Lt hB0Lt; omega)
  set P00 := A0 * B0
  set P01 := A0 * B1
  set P10 := A1 * B0
  set P11 := A1 * B1
  set uMid : UInt64 := (uP00 >>> (32 : UInt64)) + (uP01 &&& (0xFFFFFFFF : UInt64)) + (uP10 &&& (0xFFFFFFFF : UInt64))
  have hMid : uMid.toNat = P00 / 2 ^ 32 + P01 % 2 ^ 32 + P10 % 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, hShr32, hAndMask, hAndMask, hp00, hp01, hp10]
    have h1 : P00 / 2 ^ 32 + P01 % 2 ^ 32 < 2 ^ 64 := by
      have := Nat.mod_lt P01 (by decide : 0 < 2 ^ 32); omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : P00 / 2 ^ 32 + P01 % 2 ^ 32 + P10 % 2 ^ 32 < 2 ^ 64 := by
      have := Nat.mod_lt P01 (by decide : 0 < 2 ^ 32)
      have := Nat.mod_lt P10 (by decide : 0 < 2 ^ 32); omega
    exact Nat.mod_eq_of_lt h2
  set M := P00 / 2 ^ 32 + P01 % 2 ^ 32 + P10 % 2 ^ 32
  have hMLt : M < 3 * 2 ^ 32 := by
    have := Nat.mod_lt P01 (by decide : 0 < 2 ^ 32)
    have := Nat.mod_lt P10 (by decide : 0 < 2 ^ 32); omega
  have hMHi : M / 2 ^ 32 < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hLo : ((uP00 &&& (0xFFFFFFFF : UInt64)) ||| (uMid <<< (32 : UInt64))).toNat =
      P00 % 2 ^ 32 + (M % 2 ^ 32) * 2 ^ 32 := by
    rw [hOrSplit]
    · rw [hAndMask, hp00, hShl32, hMid]
    · rw [hAndMask, hp00]; exact Nat.mod_lt _ (by decide)
    · rw [hShl32]; exact Nat.mul_mod_left ..
  have hExpand : (A0 + 2 ^ 32 * A1) * (B0 + 2 ^ 32 * B1) =
      P00 + 2 ^ 32 * P01 + 2 ^ 32 * P10 + 2 ^ 64 * P11 := by
    dsimp only [P00, P01, P10, P11]
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have t1 : A0 * (2 ^ 32 * B1) = 2 ^ 32 * (A0 * B1) := by rw [← Nat.mul_assoc, Nat.mul_comm A0, Nat.mul_assoc]
    have t2 : 2 ^ 32 * A1 * B0 = 2 ^ 32 * (A1 * B0) := by rw [Nat.mul_assoc]
    have t3 : 2 ^ 32 * A1 * (2 ^ 32 * B1) = 2 ^ 32 * 2 ^ 32 * (A1 * B1) := by
      calc 2 ^ 32 * A1 * (2 ^ 32 * B1)
          = 2 ^ 32 * (A1 * (2 ^ 32 * B1)) := Nat.mul_assoc ..
        _ = 2 ^ 32 * (2 ^ 32 * (A1 * B1)) := by rw [← Nat.mul_assoc A1, Nat.mul_comm A1, Nat.mul_assoc]
        _ = 2 ^ 32 * 2 ^ 32 * (A1 * B1) := (Nat.mul_assoc ..).symm
    rw [t1, t2, t3]; omega
  have hDM00 := Nat.div_add_mod P00 (2 ^ 32)
  have hDM01 := Nat.div_add_mod P01 (2 ^ 32)
  have hDM10 := Nat.div_add_mod P10 (2 ^ 32)
  have hDMM := Nat.div_add_mod M (2 ^ 32)
  have hExactNat : P00 % 2 ^ 32 + (M % 2 ^ 32) * 2 ^ 32 +
      2 ^ 64 * (P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 + M / 2 ^ 32) =
      topA.toNat * topB.toNat := by
    rw [hTopA, hTopB, hExpand]; omega
  have hProdMax : topA.toNat * topB.toNat < 2 ^ 64 * 2 ^ 64 := by
    have ha := topA.toNat_lt; have hb := topB.toNat_lt
    change topA.toNat < 2 ^ 64 at ha; change topB.toNat < 2 ^ 64 at hb
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hHiLt : P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 + M / 2 ^ 32 < 2 ^ 64 := by
    have : 2 ^ 64 * (P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 + M / 2 ^ 32) < 2 ^ 64 * 2 ^ 64 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hHi : (uP11 + (uP01 >>> (32 : UInt64)) + (uP10 >>> (32 : UInt64)) + (uMid >>> (32 : UInt64))).toNat =
      P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 + M / 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hp11, hShr32, hShr32, hShr32,
      hp01, hp10, hMid]
    rw [Nat.mod_eq_of_lt (show P11 + P01 / 2 ^ 32 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hHiLt]
  rw [hLo, hHi]
  exact hExactNat

/-- Exact limb-count characterization for arbitrary-precision `Nat.mul`:
for `x, y > 0` with `na = (naturalLimbs x).length`, `nb = (naturalLimbs y).length`,
the output limb count lies in `{na + nb - 1, na + nb}`, and matches all three
branches of `ResidentNatMultiplication.determineExactCount`! -/
theorem mul_limbs_length_cases {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    let na := (naturalLimbs x).length
    let nb := (naturalLimbs y).length
    let topA := natLimb64 x (na - 1)
    let topB := natLimb64 y (nb - 1)
    na + nb - 1 ≤ (naturalLimbs (x * y)).length ∧
    (naturalLimbs (x * y)).length ≤ na + nb ∧
    ((naturalLimbs (x * y)).length = na + nb ↔ 2 ^ (64 * (na + nb - 1)) ≤ x * y) ∧
    ((naturalLimbs (x * y)).length = na + nb ↔ natLimb64 (x * y) (na + nb - 1) ≠ 0) ∧
    (2 ^ 64 ≤ topA * topB → (naturalLimbs (x * y)).length = na + nb) ∧
    (topA * topB + topA + topB < 2 ^ 64 → (naturalLimbs (x * y)).length = na + nb - 1) ∧
    ((natDigit32 (x * y) (2 * (na + nb) - 2) ≠ 0 ∨ natDigit32 (x * y) (2 * (na + nb) - 1) ≠ 0) ↔
      (naturalLimbs (x * y)).length = na + nb) := by
  dsimp only
  set na := (naturalLimbs x).length
  set nb := (naturalLimbs y).length
  set topA := natLimb64 x (na - 1)
  set topB := natLimb64 y (nb - 1)
  have hNaPos : 1 ≤ na := by
    cases h : naturalLimbs x with
    | nil => exact (naturalLimbs_ne_nil x h).elim
    | cons _ _ => simp [na, h]
  have hNbPos : 1 ≤ nb := by
    cases h : naturalLimbs y with
    | nil => exact (naturalLimbs_ne_nil y h).elim
    | cons _ _ => simp [nb, h]
  have hXGe := nat_ge_pow64_pred_limbs hx
  have hYGe := nat_ge_pow64_pred_limbs hy
  have hXLt := nat_lt_pow64_limbs x
  have hYLt := nat_lt_pow64_limbs y
  have hXYPos : 0 < x * y := Nat.mul_pos hx hy
  have hLower : 2 ^ (64 * (na + nb - 2)) ≤ x * y := by
    have hPow : 2 ^ (64 * (na + nb - 2)) = 2 ^ (64 * (na - 1)) * 2 ^ (64 * (nb - 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hPow]; exact Nat.mul_le_mul hXGe hYGe
  have hUpper : x * y < 2 ^ (64 * (na + nb)) := by
    have hPow : 2 ^ (64 * (na + nb)) = 2 ^ (64 * na) * 2 ^ (64 * nb) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hPow]; exact Nat.mul_lt_mul_of_lt_of_lt hXLt hYLt
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hCaseGe : 2 ^ (64 * (na + nb - 1)) ≤ x * y → (naturalLimbs (x * y)).length = na + nb := by
    intro hGe
    refine naturalLimbs_length_eq_of_pow_bounds (value := x * y) (width := na + nb) (by omega) ?_ ?_
    · rw [hU64, ← Nat.pow_mul]; exact hGe
    · rw [hU64, ← Nat.pow_mul]; exact hUpper
  have hCaseLt : x * y < 2 ^ (64 * (na + nb - 1)) → (naturalLimbs (x * y)).length = na + nb - 1 := by
    intro hLt
    refine naturalLimbs_length_eq_of_pow_bounds (value := x * y) (width := na + nb - 1) (by omega) ?_ ?_
    · rw [hU64, ← Nat.pow_mul, show 64 * (na + nb - 1 - 1) = 64 * (na + nb - 2) by omega]; exact hLower
    · rw [hU64, ← Nat.pow_mul]; exact hLt
  have hBounds : na + nb - 1 ≤ (naturalLimbs (x * y)).length ∧ (naturalLimbs (x * y)).length ≤ na + nb := by
    by_cases hC : 2 ^ (64 * (na + nb - 1)) ≤ x * y
    · rw [hCaseGe hC]; omega
    · rw [hCaseLt (Nat.lt_of_not_ge hC)]; omega
  have hIffPow : (naturalLimbs (x * y)).length = na + nb ↔ 2 ^ (64 * (na + nb - 1)) ≤ x * y := by
    constructor
    · intro hEq
      have hGe := nat_ge_pow64_pred_limbs hXYPos
      rwa [hEq] at hGe
    · exact hCaseGe
  have hIffLimb : (naturalLimbs (x * y)).length = na + nb ↔ natLimb64 (x * y) (na + nb - 1) ≠ 0 := by
    constructor
    · intro hEq
      have hPos := natLimb64_top_pos hXYPos
      rw [hEq] at hPos; omega
    · intro hNe
      by_contra hNot
      have hLe : (naturalLimbs (x * y)).length ≤ na + nb - 1 := by omega
      exact hNe (natLimb64_eq_zero_of_ge hLe)
  have hTopAEq : topA = x / 2 ^ (64 * (na - 1)) := by
    have hPow : 2 ^ (64 * na) = 2 ^ (64 * (na - 1)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hDivLt : x / 2 ^ (64 * (na - 1)) < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [← hPow]; exact hXLt)
    exact Nat.mod_eq_of_lt hDivLt
  have hTopBEq : topB = y / 2 ^ (64 * (nb - 1)) := by
    have hPow : 2 ^ (64 * nb) = 2 ^ (64 * (nb - 1)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hDivLt : y / 2 ^ (64 * (nb - 1)) < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [← hPow]; exact hYLt)
    exact Nat.mod_eq_of_lt hDivLt
  have hFastHi : 2 ^ 64 ≤ topA * topB → (naturalLimbs (x * y)).length = na + nb := by
    intro hGe64
    apply hCaseGe
    have hxMul : topA * 2 ^ (64 * (na - 1)) ≤ x := by
      rw [hTopAEq, Nat.mul_comm]; exact Nat.mul_div_le ..
    have hyMul : topB * 2 ^ (64 * (nb - 1)) ≤ y := by
      rw [hTopBEq, Nat.mul_comm]; exact Nat.mul_div_le ..
    have hPow1 : 2 ^ (64 * (na + nb - 1)) = 2 ^ 64 * (2 ^ (64 * (na - 1)) * 2 ^ (64 * (nb - 1))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    calc 2 ^ (64 * (na + nb - 1))
        = 2 ^ 64 * (2 ^ (64 * (na - 1)) * 2 ^ (64 * (nb - 1))) := hPow1
      _ ≤ (topA * topB) * (2 ^ (64 * (na - 1)) * 2 ^ (64 * (nb - 1))) :=
          Nat.mul_le_mul_right _ hGe64
      _ = (topA * 2 ^ (64 * (na - 1))) * (topB * 2 ^ (64 * (nb - 1))) := by
          ac_rfl
      _ ≤ x * y := Nat.mul_le_mul hxMul hyMul
  have hFastLo : topA * topB + topA + topB < 2 ^ 64 → (naturalLimbs (x * y)).length = na + nb - 1 := by
    intro hLt64
    apply hCaseLt
    have hxLt : x < (topA + 1) * 2 ^ (64 * (na - 1)) := by
      rw [hTopAEq, Nat.add_mul, Nat.one_mul]
      have hDM := Nat.div_add_mod x (2 ^ (64 * (na - 1)))
      have hMLt := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := 64 * (na - 1)) (by decide))
      rw [Nat.mul_comm] at hDM; omega
    have hyLt : y < (topB + 1) * 2 ^ (64 * (nb - 1)) := by
      rw [hTopBEq, Nat.add_mul, Nat.one_mul]
      have hDM := Nat.div_add_mod y (2 ^ (64 * (nb - 1)))
      have hMLt := Nat.mod_lt y (Nat.pow_pos (a := 2) (n := 64 * (nb - 1)) (by decide))
      rw [Nat.mul_comm] at hDM; omega
    have hProdLe : (topA + 1) * (topB + 1) ≤ 2 ^ 64 := by
      have : (topA + 1) * (topB + 1) = topA * topB + topA + topB + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    have hPow1 : 2 ^ (64 * (na + nb - 1)) = 2 ^ 64 * (2 ^ (64 * (na - 1)) * 2 ^ (64 * (nb - 1))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    calc x * y
        < ((topA + 1) * 2 ^ (64 * (na - 1))) * ((topB + 1) * 2 ^ (64 * (nb - 1))) :=
          Nat.mul_lt_mul_of_lt_of_lt hxLt hyLt
      _ = ((topA + 1) * (topB + 1)) * (2 ^ (64 * (na - 1)) * 2 ^ (64 * (nb - 1))) := by
          ac_rfl
      _ ≤ 2 ^ 64 * (2 ^ (64 * (na - 1)) * 2 ^ (64 * (nb - 1))) :=
          Nat.mul_le_mul_right _ hProdLe
      _ = 2 ^ (64 * (na + nb - 1)) := hPow1.symm
  have hDigitsIff :
      (natDigit32 (x * y) (2 * (na + nb) - 2) ≠ 0 ∨ natDigit32 (x * y) (2 * (na + nb) - 1) ≠ 0) ↔
      (naturalLimbs (x * y)).length = na + nb := by
    rw [hIffLimb, natLimb64_eq_digits]
    have h1 : 2 * (na + nb - 1) = 2 * (na + nb) - 2 := by omega
    have h2 : 2 * (na + nb) - 2 + 1 = 2 * (na + nb) - 1 := by omega
    rw [h1, h2]
    constructor
    · rintro (h | h) <;> omega
    · intro h; by_contra hBoth; push Not at hBoth; omega
  exact ⟨hBounds.1, hBounds.2, hIffPow, hIffLimb, hFastHi, hFastLo, hDigitsIff⟩

/-- Structurally recursive helper for `sumRange`. -/
def sumRangeGo (lo : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => sumRangeGo lo f d + f (lo + d)

/-- Elementary sum `∑_{i = lo}^{hi - 1} f i` over a natural range `[lo, hi)`. -/
def sumRange (lo hi : Nat) (f : Nat → Nat) : Nat :=
  sumRangeGo lo f (hi - lo)

theorem sumRange_empty {lo hi : Nat} (h : hi ≤ lo) (f : Nat → Nat) :
    sumRange lo hi f = 0 := by
  unfold sumRange; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem sumRange_succ_right {lo hi : Nat} (h : lo ≤ hi) (f : Nat → Nat) :
    sumRange lo (hi + 1) f = sumRange lo hi f + f hi := by
  unfold sumRange
  have h1 : hi + 1 - lo = (hi - lo) + 1 := by omega
  have h2 : lo + (hi - lo) = hi := by omega
  rw [h1, sumRangeGo, h2]

theorem sumRange_congr {lo hi : Nat} {f g : Nat → Nat}
    (h : ∀ i, lo ≤ i → i < hi → f i = g i) :
    sumRange lo hi f = sumRange lo hi g := by
  induction hi with
  | zero => rw [sumRange_empty (Nat.zero_le _), sumRange_empty (Nat.zero_le _)]
  | succ hi ih =>
    by_cases hLe : lo ≤ hi
    · rw [sumRange_succ_right hLe, sumRange_succ_right hLe,
        ih (fun i h1 h2 => h i h1 (by omega)), h hi hLe (by omega)]
    · rw [sumRange_empty (by omega), sumRange_empty (by omega)]

theorem sumRange_add {lo hi : Nat} (f g : Nat → Nat) :
    sumRange lo hi (fun i => f i + g i) = sumRange lo hi f + sumRange lo hi g := by
  induction hi with
  | zero => simp [sumRange_empty]
  | succ hi ih =>
    by_cases hLe : lo ≤ hi
    · rw [sumRange_succ_right hLe, sumRange_succ_right hLe, sumRange_succ_right hLe, ih]; omega
    · simp [sumRange_empty (show hi + 1 ≤ lo by omega)]

theorem sumRange_mul_left (c : Nat) {lo hi : Nat} (f : Nat → Nat) :
    sumRange lo hi (fun i => c * f i) = c * sumRange lo hi f := by
  induction hi with
  | zero => simp [sumRange_empty]
  | succ hi ih =>
    by_cases hLe : lo ≤ hi
    · rw [sumRange_succ_right hLe, sumRange_succ_right hLe, ih, Nat.mul_add]
    · simp [sumRange_empty (show hi + 1 ≤ lo by omega)]

theorem sumRange_mul_right (c : Nat) {lo hi : Nat} (f : Nat → Nat) :
    sumRange lo hi (fun i => f i * c) = sumRange lo hi f * c := by
  induction hi with
  | zero => simp [sumRange_empty]
  | succ hi ih =>
    by_cases hLe : lo ≤ hi
    · rw [sumRange_succ_right hLe, sumRange_succ_right hLe, ih, Nat.add_mul]
    · simp [sumRange_empty (show hi + 1 ≤ lo by omega)]

theorem sumRange_zero_fn (lo hi : Nat) : sumRange lo hi (fun _ => 0) = 0 := by
  induction hi with
  | zero => exact sumRange_empty (Nat.zero_le _) _
  | succ hi ih =>
    by_cases hLe : lo ≤ hi
    · rw [sumRange_succ_right hLe, ih, Nat.add_zero]
    · exact sumRange_empty (by omega) _

theorem sumRange_le_mul {lo hi B : Nat} {f : Nat → Nat}
    (h : ∀ i, lo ≤ i → i < hi → f i ≤ B) :
    sumRange lo hi f ≤ (hi - lo) * B := by
  induction hi with
  | zero => simp [sumRange_empty]
  | succ hi ih =>
    by_cases hLe : lo ≤ hi
    · rw [sumRange_succ_right hLe]
      have h1 := ih (fun i h1 h2 => h i h1 (by omega))
      have h2 := h hi hLe (by omega)
      have h3 : (hi + 1 - lo) * B = (hi - lo) * B + B := by
        rw [show hi + 1 - lo = (hi - lo) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · rw [sumRange_empty (by omega)]; exact Nat.zero_le _

theorem sumRange_split_lo {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (f : Nat → Nat) :
    sumRange lo hi f = sumRange lo mid f + sumRange mid hi f := by
  induction hi with
  | zero =>
    have hm : mid = 0 := by omega
    have hl : lo = 0 := by omega
    subst hm hl; simp [sumRange_empty]
  | succ hi ih =>
    by_cases hEq : mid = hi + 1
    · subst hEq; rw [sumRange_empty (Nat.le_refl _)]; exact (Nat.add_zero _).symm
    · rw [sumRange_succ_right (by omega), sumRange_succ_right (by omega), ih (by omega)]; omega

theorem sumRange_mod_eq {n m : Nat} :
    sumRange 0 m (fun r => natDigit32 n r * 2 ^ (32 * r)) = n % 2 ^ (32 * m) := by
  induction m with
  | zero => simp [sumRange_empty, Nat.mod_one]
  | succ m ih =>
    rw [sumRange_succ_right (Nat.zero_le _), ih]
    unfold natDigit32
    have hPow : 2 ^ (32 * (m + 1)) = 2 ^ (32 * m) * 2 ^ 32 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hPow]
    have hDM := Nat.div_add_mod (n % (2 ^ (32 * m) * 2 ^ 32)) (2 ^ (32 * m))
    have hMod1 : (n % (2 ^ (32 * m) * 2 ^ 32)) % 2 ^ (32 * m) = n % 2 ^ (32 * m) :=
      Nat.mod_mul_right_mod ..
    have hDiv1 : (n % (2 ^ (32 * m) * 2 ^ 32)) / 2 ^ (32 * m) = (n / 2 ^ (32 * m)) % 2 ^ 32 :=
      Nat.mod_mul_right_div_self ..
    rw [hMod1, hDiv1, Nat.mul_comm (2 ^ (32 * m))] at hDM
    omega

theorem sumRange_digits_eq {n m : Nat} (hLt : n < 2 ^ (32 * m)) :
    sumRange 0 m (fun r => natDigit32 n r * 2 ^ (32 * r)) = n := by
  rw [sumRange_mod_eq, Nat.mod_eq_of_lt hLt]

/-- Comba inner-loop start index `iStart = if k < nb32 then 0 else k - nb32 + 1`. -/
def combaIStart (nb32 k : Nat) : Nat := if k < nb32 then 0 else k - nb32 + 1

/-- Comba inner-loop end index `iEnd = min na32 (k + 1)`. -/
def combaIEnd (na32 k : Nat) : Nat := min na32 (k + 1)

/-- Column sum for 32-bit output column `k`. -/
def combaColSum (x y na32 nb32 k : Nat) : Nat :=
  sumRange (combaIStart nb32 k) (combaIEnd na32 k) (fun i => natDigit32 x i * natDigit32 y (k - i))

/-- Carry entering 32-bit output column `k`. -/
def combaCarry (x y na32 nb32 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (combaCarry x y na32 nb32 k + combaColSum x y na32 nb32 k) / 2 ^ 32

/-- Full 32-bit column accumulator after processing column `k`. -/
def combaAcc (x y na32 nb32 k : Nat) : Nat :=
  combaCarry x y na32 nb32 k + combaColSum x y na32 nb32 k

/-- Output 32-bit digit emitted by column `k`. -/
def combaDigit (x y na32 nb32 k : Nat) : Nat :=
  combaAcc x y na32 nb32 k % 2 ^ 32

theorem combaColSum_eq_double_sum (x y na32 nb32 k : Nat) :
    combaColSum x y na32 nb32 k * 2 ^ (32 * k) =
    sumRange 0 na32 (fun i =>
      sumRange 0 nb32 (fun j =>
        if i + j = k then natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)) else 0)) := by
  have hInner : ∀ i,
      sumRange 0 nb32 (fun j =>
        if i + j = k then natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)) else 0) =
      if i ≤ k ∧ k - i < nb32 then natDigit32 x i * natDigit32 y (k - i) * 2 ^ (32 * k) else 0 := by
    intro i
    by_cases hIn : i ≤ k ∧ k - i < nb32
    · rw [ifTrue' hIn]
      set j0 := k - i
      have hj0Lt : j0 < nb32 := hIn.2
      rw [sumRange_split_lo (Nat.zero_le j0) (Nat.le_of_lt hj0Lt),
        sumRange_split_lo (show j0 ≤ j0 + 1 by omega) (show j0 + 1 ≤ nb32 by omega) (hi := nb32)]
      have hLeft : sumRange 0 j0 (fun j =>
          if i + j = k then natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)) else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun j _ hj => ifFalse' (by omega)), sumRange_zero_fn]
      have hRight : sumRange (j0 + 1) nb32 (fun j =>
          if i + j = k then natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)) else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun j hj _ => ifFalse' (by omega)), sumRange_zero_fn]
      have hMid : sumRange j0 (j0 + 1) (fun j =>
          if i + j = k then natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)) else 0) =
          natDigit32 x i * natDigit32 y j0 * 2 ^ (32 * k) := by
        rw [sumRange_succ_right (Nat.le_refl j0), sumRange_empty (Nat.le_refl j0), Nat.zero_add,
          ifTrue' (by omega), show i + j0 = k by omega]
      rw [hLeft, hMid, hRight, Nat.zero_add, Nat.add_zero]
    · rw [ifFalse' hIn]
      rw [sumRange_congr (g := fun _ => 0) (fun j _ hj => ifFalse' (by omega)), sumRange_zero_fn]
  rw [sumRange_congr (fun i _ _ => hInner i)]
  unfold combaColSum
  rw [← sumRange_mul_right]
  set lo := combaIStart nb32 k
  set hi := combaIEnd na32 k
  have hCondIff : ∀ i, i < na32 → ((i ≤ k ∧ k - i < nb32) ↔ (lo ≤ i ∧ i < hi)) := by
    intro i hiLt
    dsimp only [lo, hi, combaIStart, combaIEnd]
    by_cases hk : k < nb32 <;> simp only [hk, ↓reduceIte, Nat.lt_min] <;> omega
  by_cases hEmpty : hi ≤ lo
  · rw [sumRange_empty hEmpty]
    symm
    rw [sumRange_congr (g := fun _ => 0) (fun i _ hiLt =>
      ifFalse' (by intro hC; have := (hCondIff i hiLt).mp hC; omega)), sumRange_zero_fn]
  · have hLoLeHi : lo ≤ hi := by omega
    have hHiLeNa : hi ≤ na32 := Nat.min_le_left ..
    symm
    rw [sumRange_split_lo (Nat.zero_le lo) (Nat.le_trans hLoLeHi hHiLeNa),
      sumRange_split_lo hLoLeHi hHiLeNa]
    have hL : sumRange 0 lo (fun i =>
        if i ≤ k ∧ k - i < nb32 then natDigit32 x i * natDigit32 y (k - i) * 2 ^ (32 * k) else 0) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i _ hILt =>
        ifFalse' (by intro hC; have := (hCondIff i (by omega)).mp hC; omega)), sumRange_zero_fn]
    have hR : sumRange hi na32 (fun i =>
        if i ≤ k ∧ k - i < nb32 then natDigit32 x i * natDigit32 y (k - i) * 2 ^ (32 * k) else 0) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i hIGe hILt =>
        ifFalse' (by intro hC; have := (hCondIff i hILt).mp hC; omega)), sumRange_zero_fn]
    have hM : sumRange lo hi (fun i =>
        if i ≤ k ∧ k - i < nb32 then natDigit32 x i * natDigit32 y (k - i) * 2 ^ (32 * k) else 0) =
        sumRange lo hi (fun i => natDigit32 x i * natDigit32 y (k - i) * 2 ^ (32 * k)) :=
      sumRange_congr fun i h1 h2 => ifTrue' ((hCondIff i (by omega)).mpr ⟨h1, h2⟩)
    rw [hL, hM, hR, Nat.zero_add, Nat.add_zero]

/-- Fundamental Comba polynomial invariant across columns `0 .. k - 1`. -/
theorem comba_partial_sum (x y na32 nb32 k : Nat) :
    sumRange 0 k (fun r => combaDigit x y na32 nb32 r * 2 ^ (32 * r)) +
      combaCarry x y na32 nb32 k * 2 ^ (32 * k) =
    sumRange 0 na32 (fun i =>
      sumRange 0 nb32 (fun j =>
        if i + j < k then natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)) else 0)) := by
  induction k with
  | zero =>
    simp [sumRange_empty, combaCarry, sumRange_zero_fn]
  | succ k ih =>
    rw [sumRange_succ_right (Nat.zero_le _)]
    have hPow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add]
    have hDM := Nat.div_add_mod (combaAcc x y na32 nb32 k) (2 ^ 32)
    have hStep : combaDigit x y na32 nb32 k * 2 ^ (32 * k) +
        combaCarry x y na32 nb32 (k + 1) * 2 ^ (32 * (k + 1)) =
        (combaCarry x y na32 nb32 k + combaColSum x y na32 nb32 k) * 2 ^ (32 * k) := by
      rw [hPow, ← Nat.mul_assoc]
      change combaAcc x y na32 nb32 k % 2 ^ 32 * 2 ^ (32 * k) +
          combaAcc x y na32 nb32 k / 2 ^ 32 * 2 ^ 32 * 2 ^ (32 * k) =
          combaAcc x y na32 nb32 k * 2 ^ (32 * k)
      rw [← Nat.add_mul, Nat.mul_comm (combaAcc x y na32 nb32 k / 2 ^ 32), Nat.add_comm, hDM]
    have hLHS :
        sumRange 0 k (fun r => combaDigit x y na32 nb32 r * 2 ^ (32 * r)) +
          combaDigit x y na32 nb32 k * 2 ^ (32 * k) +
          combaCarry x y na32 nb32 (k + 1) * 2 ^ (32 * (k + 1)) =
        (sumRange 0 k (fun r => combaDigit x y na32 nb32 r * 2 ^ (32 * r)) +
          combaCarry x y na32 nb32 k * 2 ^ (32 * k)) +
          combaColSum x y na32 nb32 k * 2 ^ (32 * k) := by
      have hDist := Nat.add_mul (combaCarry x y na32 nb32 k) (combaColSum x y na32 nb32 k) (2 ^ (32 * k))
      omega
    rw [hLHS, ih, combaColSum_eq_double_sum, ← sumRange_add]
    refine sumRange_congr fun i _ _ => ?_
    rw [← sumRange_add]
    refine sumRange_congr fun j _ _ => ?_
    by_cases hLt : i + j < k
    · have hLt1 : i + j < k + 1 := by omega
      have hNe : i + j ≠ k := by omega
      simp [hLt, hLt1, hNe]
    · by_cases hEq : i + j = k
      · simp [hEq]
      · have hNotLt1 : ¬ i + j < k + 1 := by omega
        simp [hLt, hNotLt1, hEq]

/-- Every 32-bit digit emitted by the Comba column pass equals the exact 32-bit
digit of `x * y`! -/
theorem comba_exact_digits {x y na32 nb32 : Nat}
    (hx : x < 2 ^ (32 * na32)) (hy : y < 2 ^ (32 * nb32)) (k : Nat) :
    combaDigit x y na32 nb32 k = natDigit32 (x * y) k := by
  have hXY : x * y =
      sumRange 0 na32 (fun i =>
        sumRange 0 nb32 (fun j => natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)))) := by
    conv_lhs => rw [← sumRange_digits_eq hx, ← sumRange_digits_eq hy]
    rw [← sumRange_mul_right]
    refine sumRange_congr fun i _ _ => ?_
    rw [← sumRange_mul_left]
    refine sumRange_congr fun j _ _ => ?_
    rw [Nat.mul_add, Nat.pow_add]; ac_rfl
  have hModEq : ∀ m, sumRange 0 m (fun r => combaDigit x y na32 nb32 r * 2 ^ (32 * r)) =
      (x * y) % 2 ^ (32 * m) := by
    intro m
    have hSplit : x * y =
        sumRange 0 na32 (fun i =>
          sumRange 0 nb32 (fun j =>
            if i + j < m then natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)) else 0)) +
        sumRange 0 na32 (fun i =>
          sumRange 0 nb32 (fun j =>
            if i + j < m then 0 else natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)))) := by
      rw [hXY, ← sumRange_add]
      refine sumRange_congr fun i _ _ => ?_
      rw [← sumRange_add]
      refine sumRange_congr fun j _ _ => ?_
      by_cases h : i + j < m <;> simp [h]
    have hDvd : 2 ^ (32 * m) ∣
        sumRange 0 na32 (fun i =>
          sumRange 0 nb32 (fun j =>
            if i + j < m then 0 else natDigit32 x i * natDigit32 y j * 2 ^ (32 * (i + j)))) := by
      have hSumDvd : ∀ {lo hi : Nat} {g : Nat → Nat},
          (∀ idx, lo ≤ idx → idx < hi → 2 ^ (32 * m) ∣ g idx) →
          2 ^ (32 * m) ∣ sumRange lo hi g := by
        intro lo hi g hg
        induction hi with
        | zero => rw [sumRange_empty (Nat.zero_le _)]; exact Nat.dvd_zero _
        | succ hi ih =>
          by_cases hLe : lo ≤ hi
          · rw [sumRange_succ_right hLe]
            exact Nat.dvd_add (ih (fun idx h1 h2 => hg idx h1 (by omega))) (hg hi hLe (by omega))
          · rw [sumRange_empty (by omega)]; exact Nat.dvd_zero _
      refine hSumDvd fun i _ _ => hSumDvd fun j _ _ => ?_
      by_cases h : i + j < m
      · rw [ifTrue' h]; exact Nat.dvd_zero _
      · rw [ifFalse' h]
        have hPow : 2 ^ (32 * m) ∣ 2 ^ (32 * (i + j)) :=
          Nat.pow_dvd_pow 2 (by omega)
        exact Nat.dvd_mul_left_of_dvd hPow _
    obtain ⟨qRest, hRest⟩ := hDvd
    have hSumLt : sumRange 0 m (fun r => combaDigit x y na32 nb32 r * 2 ^ (32 * r)) < 2 ^ (32 * m) := by
      clear hSplit hRest
      induction m with
      | zero => simp [sumRange_empty]
      | succ m ih =>
        rw [sumRange_succ_right (Nat.zero_le _)]
        have hDigLt : combaDigit x y na32 nb32 m < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hPow : 2 ^ (32 * (m + 1)) = 2 ^ 32 * 2 ^ (32 * m) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add]
        have hMulLe : combaDigit x y na32 nb32 m * 2 ^ (32 * m) ≤ (2 ^ 32 - 1) * 2 ^ (32 * m) :=
          Nat.mul_le_mul_right _ (by omega)
        have hSub : (2 ^ 32 - 1) * 2 ^ (32 * m) + 2 ^ (32 * m) = 2 ^ 32 * 2 ^ (32 * m) := by
          calc (2 ^ 32 - 1) * 2 ^ (32 * m) + 2 ^ (32 * m)
              = (2 ^ 32 - 1) * 2 ^ (32 * m) + 1 * 2 ^ (32 * m) := by rw [Nat.one_mul]
            _ = (2 ^ 32 - 1 + 1) * 2 ^ (32 * m) := (Nat.add_mul ..).symm
            _ = 2 ^ 32 * 2 ^ (32 * m) := rfl
        omega
    rw [← comba_partial_sum x y na32 nb32 m, hRest] at hSplit
    have hFull : x * y =
        sumRange 0 m (fun r => combaDigit x y na32 nb32 r * 2 ^ (32 * r)) +
        2 ^ (32 * m) * (combaCarry x y na32 nb32 m + qRest) := by
      rw [Nat.mul_add, Nat.mul_comm (2 ^ (32 * m)) (combaCarry x y na32 nb32 m)]; omega
    rw [hFull, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSumLt]
  have hK := hModEq k
  have hK1 := hModEq (k + 1)
  rw [sumRange_succ_right (Nat.zero_le _), hK] at hK1
  have hPow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
  have hDivMod : ((x * y) % 2 ^ (32 * (k + 1))) / 2 ^ (32 * k) = natDigit32 (x * y) k := by
    rw [hPow, Nat.mod_mul_right_div_self]; rfl
  have hModLt : (x * y) % 2 ^ (32 * k) < 2 ^ (32 * k) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hPosPow : 0 < 2 ^ (32 * k) := Nat.pow_pos (by decide)
  rw [← hDivMod, ← hK1, Nat.add_mul_div_right _ _ hPosPow, Nat.div_eq_of_lt hModLt, Nat.zero_add]

/-- Zero-overflow bound on the Comba `(accLo, accHi)` accumulator:
whenever `min na32 nb32 ≤ M`, the carry entering every column satisfies
`combaCarry < M * 2^32`, and every partial column sum satisfies
`combaCarry + partialSum < M * 2^64`. In particular, for any memory-represented
operand (`M < 2^30`), `accHi < 2^30 < 2^32`, so neither `accHi + 1` nor the
32-bit right shift ever overflows or loses bits! -/
theorem comba_carry_lt {x y na32 nb32 M : Nat} (hM : min na32 nb32 ≤ M) (hMPos : 0 < M) (k : Nat) :
    combaCarry x y na32 nb32 k < M * 2 ^ 32 := by
  have hSpan : ∀ c, combaIEnd na32 c - combaIStart nb32 c ≤ M := by
    intro c
    unfold combaIEnd combaIStart
    by_cases hc : c < nb32 <;> simp only [hc, ↓reduceIte] <;> omega
  induction k with
  | zero => simp [combaCarry]; omega
  | succ k ih =>
    unfold combaCarry
    have hColLe : combaColSum x y na32 nb32 k ≤ M * (2 ^ 32 - 1) ^ 2 := by
      unfold combaColSum
      have hTerm : ∀ i, combaIStart nb32 k ≤ i → i < combaIEnd na32 k →
          natDigit32 x i * natDigit32 y (k - i) ≤ (2 ^ 32 - 1) ^ 2 := by
        intro i _ _
        have h1 := natDigit32_lt x i
        have h2 := natDigit32_lt y (k - i)
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.le_trans (sumRange_le_mul hTerm) (Nat.mul_le_mul_right _ (hSpan k))
    have hSq : (2 ^ 32 - 1) ^ 2 + 2 ^ 32 ≤ 2 ^ 64 := by decide
    have hSumLt : combaCarry x y na32 nb32 k + combaColSum x y na32 nb32 k < M * 2 ^ 64 := by
      have h1 : M * 2 ^ 32 + M * (2 ^ 32 - 1) ^ 2 ≤ M * 2 ^ 64 := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left M (by omega)
      omega
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hMulEq : 2 ^ 32 * (M * 2 ^ 32) = M * 2 ^ 64 := by
      rw [h64]; ac_rfl
    exact Nat.div_lt_of_lt_mul (by rw [hMulEq]; exact hSumLt)

theorem comba_partial_acc_lt {x y na32 nb32 M k t : Nat}
    (hM : min na32 nb32 ≤ M) (hMPos : 0 < M) (ht : t ≤ combaIEnd na32 k) :
    combaCarry x y na32 nb32 k +
      sumRange (combaIStart nb32 k) t (fun i => natDigit32 x i * natDigit32 y (k - i)) < M * 2 ^ 64 := by
  have hCarry := comba_carry_lt (x := x) (y := y) hM hMPos k
  have hSpan : t - combaIStart nb32 k ≤ M := by
    unfold combaIEnd at ht
    unfold combaIStart
    by_cases hc : k < nb32 <;> simp only [hc, ↓reduceIte] <;> omega
  have hSumLe : sumRange (combaIStart nb32 k) t (fun i => natDigit32 x i * natDigit32 y (k - i)) ≤
      M * (2 ^ 32 - 1) ^ 2 := by
    have hTerm : ∀ i, combaIStart nb32 k ≤ i → i < t →
        natDigit32 x i * natDigit32 y (k - i) ≤ (2 ^ 32 - 1) ^ 2 := by
      intro i _ _
      have h1 := natDigit32_lt x i; have h2 := natDigit32_lt y (k - i)
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans (sumRange_le_mul hTerm) (Nat.mul_le_mul_right _ hSpan)
  have hSq : (2 ^ 32 - 1) ^ 2 + 2 ^ 32 ≤ 2 ^ 64 := by decide
  have h1 : M * 2 ^ 32 + M * (2 ^ 32 - 1) ^ 2 ≤ M * 2 ^ 64 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left M (by omega)
  omega

/-- Exact headroom theorem for `Nat.mul`: every heap product (`maxImmediatePayload < x * y`)
allocates `align8 (32 + 8 * limbs.length) = cellBytes (.natural (x * y)) ≤ objectBytes (.natural (x * y))`,
matching `Contract.Frugal` with `reservedBytes ``Nat.mul _ = 0`! -/
theorem natMul_exact_allocBytes (x y : Nat) :
    align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length) =
      cellBytes (.natural (x * y)) ∧
    cellBytes (.natural (x * y)) ≤ objectBytes (.natural (x * y)) ∧
    reservedBytes ``Nat.mul #[.natural x, .natural y] = 0 := by
  have hCell : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length) =
      cellBytes (.natural (x * y)) := by
    simp [cellBytes, payloadBytes]
  refine ⟨hCell, ?_, by simp [reservedBytes, slotBytes]⟩
  exact Fir.Wasm.Concrete.SpecHeap.cellBytes_le (.natural (x * y))

/-! ### 6b. `writeNaturalBytes` equivalence & `NatWordRel` limb/digit reading -/

private theorem u8_ofNat_eq_u64_shr_and (v s : UInt64) :
    ((v >>> s) &&& 0xFF).toUInt8 = UInt8.ofNat ((v.toNat / 2 ^ (s.toNat % 64)) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hShr : v.toNat >>> (s.toNat % 64) = v.toNat / 2 ^ (s.toNat % 64) :=
    Nat.shiftRight_eq_div_pow ..
  have hAnd : (v.toNat / 2 ^ (s.toNat % 64)) &&& (0xFF : UInt64).toNat = (v.toNat / 2 ^ (s.toNat % 64)) % 256 := by
    change (v.toNat / 2 ^ (s.toNat % 64)) &&& (2 ^ 8 - 1) = (v.toNat / 2 ^ (s.toNat % 64)) % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [hShr, hAnd, UInt8.toNat_ofNat']

private theorem u8_ofNat_eq_u32_shr_and (v s : UInt32) :
    ((v >>> s) &&& 0xFF).toUInt8 = UInt8.ofNat ((v.toNat / 2 ^ (s.toNat % 32)) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
  have hShr : v.toNat >>> (s.toNat % 32) = v.toNat / 2 ^ (s.toNat % 32) :=
    Nat.shiftRight_eq_div_pow ..
  have hAnd : (v.toNat / 2 ^ (s.toNat % 32)) &&& (0xFF : UInt32).toNat = (v.toNat / 2 ^ (s.toNat % 32)) % 256 := by
    change (v.toNat / 2 ^ (s.toNat % 32)) &&& (2 ^ 8 - 1) = (v.toNat / 2 ^ (s.toNat % 32)) % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [hShr, hAnd, UInt8.toNat_ofNat']

/-- Writing a 64-bit limb `v` with `Wasm.Mem.write64` is byte-for-byte identical
to writing its low and high 32-bit halves with `Wasm.Mem.write32`! -/
theorem mem_write64_eq_write32_pair (mem : Wasm.Mem) (a : UInt32) (v : UInt64)
    (hFit : a.toNat + 8 ≤ UInt32.size) :
    (mem.write32 a v.toUInt32).write32 (a + 4) (v >>> 32).toUInt32 = mem.write64 a v := by
  have h32 : UInt32.size = 4294967296 := rfl
  have hA4 : (a + 4).toNat = a.toNat + 4 := by
    rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hLo : v.toUInt32.toNat = v.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 v
  have hHi : (v >>> 32).toUInt32.toNat = v.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
    have hShr : v.toNat >>> ((32 : UInt64).toNat % 64) = v.toNat / 2 ^ 32 := by
      change v.toNat >>> 32 = v.toNat / 2 ^ 32; exact Nat.shiftRight_eq_div_pow ..
    rw [hShr]
    have hLt : v.toNat / 2 ^ 32 < 2 ^ 32 := by
      have := v.toNat_lt; change v.toNat < 2 ^ 64 at this
      exact Nat.div_lt_of_lt_mul (by omega)
    exact Nat.mod_eq_of_lt hLt
  cases mem with
  | mk pages bytes =>
    simp only [Wasm.Mem.write64, Wasm.Mem.write32, hA4]
    congr 1
    funext i
    have hByte : ∀ (k : Nat), k < 4 →
        ((v.toNat % 2 ^ 32) / 2 ^ (8 * k)) % 256 = (v.toNat / 2 ^ (8 * k)) % 256 := by
      intro k hk
      have hPow : (2 ^ 32 : Nat) = 2 ^ (8 * k) * 2 ^ (32 - 8 * k) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hDvd : 256 ∣ 2 ^ (32 - 8 * k) := by
        change 2 ^ 8 ∣ 2 ^ (32 - 8 * k); exact Nat.pow_dvd_pow 2 (by omega)
      rw [hPow, Nat.mod_mul_right_div_self]
      obtain ⟨q, hq⟩ := hDvd
      rw [hq, Nat.mod_mul_right_mod]
    have hByteHi : ∀ (k : Nat), k < 4 →
        ((v.toNat / 2 ^ 32) / 2 ^ (8 * k)) % 256 = (v.toNat / 2 ^ (32 + 8 * k)) % 256 := by
      intro k _
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    by_cases h0 : i = a.toNat
    · subst h0
      simp only [show ¬ a.toNat = a.toNat + 4 by omega, show ¬ a.toNat = a.toNat + 4 + 1 by omega,
        show ¬ a.toNat = a.toNat + 4 + 2 by omega, show ¬ a.toNat = a.toNat + 4 + 3 by omega,
        ↓reduceIte]
      have hL := u8_ofNat_eq_u32_shr_and v.toUInt32 0
      have hR := u8_ofNat_eq_u64_shr_and v 0
      simp only [UInt32.shiftRight_zero, UInt64.shiftRight_zero,
        show (0 : UInt32).toNat = 0 from rfl, show (0 : UInt64).toNat = 0 from rfl,
        Nat.zero_mod, Nat.pow_zero, Nat.div_one] at hL hR
      rw [hL, hR, hLo]
      simpa only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] using congrArg UInt8.ofNat (hByte 0 (by decide))
    · by_cases h1 : i = a.toNat + 1
      · subst h1
        simp only [show ¬ a.toNat + 1 = a.toNat + 4 by omega, show ¬ a.toNat + 1 = a.toNat + 4 + 1 by omega,
          show ¬ a.toNat + 1 = a.toNat + 4 + 2 by omega, show ¬ a.toNat + 1 = a.toNat + 4 + 3 by omega,
          show ¬ a.toNat + 1 = a.toNat by omega, ↓reduceIte]
        rw [u8_ofNat_eq_u32_shr_and v.toUInt32 8, u8_ofNat_eq_u64_shr_and v 8, hLo]
        simpa using congrArg UInt8.ofNat (hByte 1 (by decide))
      · by_cases h2 : i = a.toNat + 2
        · subst h2
          simp only [show ¬ a.toNat + 2 = a.toNat + 4 by omega, show ¬ a.toNat + 2 = a.toNat + 4 + 1 by omega,
            show ¬ a.toNat + 2 = a.toNat + 4 + 2 by omega, show ¬ a.toNat + 2 = a.toNat + 4 + 3 by omega,
            show ¬ a.toNat + 2 = a.toNat by omega, show ¬ a.toNat + 2 = a.toNat + 1 by omega, ↓reduceIte]
          rw [u8_ofNat_eq_u32_shr_and v.toUInt32 16, u8_ofNat_eq_u64_shr_and v 16, hLo]
          simpa using congrArg UInt8.ofNat (hByte 2 (by decide))
        · by_cases h3 : i = a.toNat + 3
          · subst h3
            simp only [show ¬ a.toNat + 3 = a.toNat + 4 by omega, show ¬ a.toNat + 3 = a.toNat + 4 + 1 by omega,
              show ¬ a.toNat + 3 = a.toNat + 4 + 2 by omega, show ¬ a.toNat + 3 = a.toNat + 4 + 3 by omega,
              show ¬ a.toNat + 3 = a.toNat by omega, show ¬ a.toNat + 3 = a.toNat + 1 by omega,
              show ¬ a.toNat + 3 = a.toNat + 2 by omega, ↓reduceIte]
            rw [u8_ofNat_eq_u32_shr_and v.toUInt32 24, u8_ofNat_eq_u64_shr_and v 24, hLo]
            simpa using congrArg UInt8.ofNat (hByte 3 (by decide))
          · by_cases h4 : i = a.toNat + 4
            · subst h4
              simp only [show ¬ a.toNat + 4 = a.toNat by omega, show ¬ a.toNat + 4 = a.toNat + 1 by omega,
                show ¬ a.toNat + 4 = a.toNat + 2 by omega, show ¬ a.toNat + 4 = a.toNat + 3 by omega, ↓reduceIte]
              have hL := u8_ofNat_eq_u32_shr_and (v >>> 32).toUInt32 0
              have hR := u8_ofNat_eq_u64_shr_and v 32
              simp only [UInt32.shiftRight_zero, show (0 : UInt32).toNat = 0 from rfl,
                Nat.zero_mod, Nat.pow_zero, Nat.div_one] at hL
              rw [hL, hR, hHi]
              rfl
            · by_cases h5 : i = a.toNat + 5
              · subst h5
                simp only [show a.toNat + 5 = a.toNat + 4 + 1 by omega,
                  show ¬ a.toNat + 5 = a.toNat by omega, show ¬ a.toNat + 5 = a.toNat + 1 by omega,
                  show ¬ a.toNat + 5 = a.toNat + 2 by omega, show ¬ a.toNat + 5 = a.toNat + 3 by omega,
                  show ¬ a.toNat + 5 = a.toNat + 4 by omega, ↓reduceIte]
                rw [u8_ofNat_eq_u32_shr_and (v >>> 32).toUInt32 8, u8_ofNat_eq_u64_shr_and v 40, hHi]
                simpa using congrArg UInt8.ofNat (hByteHi 1 (by decide))
              · by_cases h6 : i = a.toNat + 6
                · subst h6
                  simp only [show ¬ a.toNat + 6 = a.toNat + 4 by omega, show ¬ a.toNat + 6 = a.toNat + 4 + 1 by omega,
                    show a.toNat + 6 = a.toNat + 4 + 2 by omega,
                    show ¬ a.toNat + 6 = a.toNat by omega, show ¬ a.toNat + 6 = a.toNat + 1 by omega,
                    show ¬ a.toNat + 6 = a.toNat + 2 by omega, show ¬ a.toNat + 6 = a.toNat + 3 by omega,
                    show ¬ a.toNat + 6 = a.toNat + 5 by omega, ↓reduceIte]
                  rw [u8_ofNat_eq_u32_shr_and (v >>> 32).toUInt32 16, u8_ofNat_eq_u64_shr_and v 48, hHi]
                  simpa using congrArg UInt8.ofNat (hByteHi 2 (by decide))
                · by_cases h7 : i = a.toNat + 7
                  · subst h7
                    simp only [show ¬ a.toNat + 7 = a.toNat + 4 by omega, show ¬ a.toNat + 7 = a.toNat + 4 + 1 by omega,
                      show ¬ a.toNat + 7 = a.toNat + 4 + 2 by omega, show a.toNat + 7 = a.toNat + 4 + 3 by omega,
                      show ¬ a.toNat + 7 = a.toNat by omega, show ¬ a.toNat + 7 = a.toNat + 1 by omega,
                      show ¬ a.toNat + 7 = a.toNat + 2 by omega, show ¬ a.toNat + 7 = a.toNat + 3 by omega,
                      show ¬ a.toNat + 7 = a.toNat + 5 by omega, ↓reduceIte]
                    rw [u8_ofNat_eq_u32_shr_and (v >>> 32).toUInt32 24, u8_ofNat_eq_u64_shr_and v 56, hHi]
                    simpa using congrArg UInt8.ofNat (hByteHi 3 (by decide))
                  · simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

private theorem write32_overwrite_in (m1 m2 : Wasm.Mem) (a v : UInt32) (x : Nat)
    (hIn : a.toNat ≤ x ∧ x < a.toNat + 4) :
    (m1.write32 a v).bytes x = (m2.write32 a v).bytes x := by
  simp only [Wasm.Mem.write32]
  by_cases h0 : x = a.toNat
  · simp [h0]
  · by_cases h1 : x = a.toNat + 1
    · simp [h1]
    · by_cases h2 : x = a.toNat + 2
      · simp [h2]
      · have h3 : x = a.toNat + 3 := by omega
        simp [h3]

private theorem writeHeader32_overwrite_in (m1 m2 : Wasm.Mem)
    (addr kindCode aux0 aux1 allocBytes : UInt32) (off : Nat)
    (hFit : addr.toNat + headerBytes ≤ UInt32.size) (hOff : off < headerBytes) :
    (writeHeader32 m1 addr kindCode aux0 aux1 allocBytes).bytes (addr.toNat + off) =
    (writeHeader32 m2 addr kindCode aux0 aux1 allocBytes).bytes (addr.toNat + off) := by
  have hB : headerBytes = 32 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hWord : ∀ (k : Nat), k < 8 →
      (addr + UInt32.ofNat (4 * k)).toNat = addr.toNat + 4 * k := by
    intro k hk
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (by rw [hB] at hFit; omega)]
  have hStep : ∀ (n1 n2 : Wasm.Mem) (w : Nat) (v : UInt32),
      w < 8 →
      (off < 4 * w ∨ 4 * w + 4 ≤ off) →
      n1.bytes (addr.toNat + off) = n2.bytes (addr.toNat + off) →
      (n1.write32 (addr + UInt32.ofNat (4 * w)) v).bytes (addr.toNat + off) =
      (n2.write32 (addr + UInt32.ofNat (4 * w)) v).bytes (addr.toNat + off) := by
    intro n1 n2 w v hw hOut hEq
    rw [FirTalos.Linking.mem_write32_byte_outside (by rw [hWord w hw]; omega),
      FirTalos.Linking.mem_write32_byte_outside (by rw [hWord w hw]; omega), hEq]
  unfold writeHeader32
  have hOffs :
      headerKindOffset = 4 * 0 ∧ headerFlagsOffset = 4 * 1 ∧
      headerRefCountOffset = 4 * 2 ∧ headerAllocationBytesOffset = 4 * 3 ∧
      headerAux0Offset = 4 * 4 ∧ headerAux1Offset = 4 * 5 ∧
      headerAux2Offset = 4 * 6 ∧ headerAux3Offset = 4 * 7 := by decide
  rcases hOffs with ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩
  rw [o0, o1, o2, o3, o4, o5, o6, o7]
  by_cases c7 : 28 ≤ off
  · exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 7 (by decide)]; rw [hB] at hOff; omega)
  · apply hStep _ _ 7 _ (by decide) (by omega)
    by_cases c6 : 24 ≤ off
    · exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 6 (by decide)]; omega)
    · apply hStep _ _ 6 _ (by decide) (by omega)
      by_cases c5 : 20 ≤ off
      · exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 5 (by decide)]; omega)
      · apply hStep _ _ 5 _ (by decide) (by omega)
        by_cases c4 : 16 ≤ off
        · exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 4 (by decide)]; omega)
        · apply hStep _ _ 4 _ (by decide) (by omega)
          by_cases c3 : 12 ≤ off
          · exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 3 (by decide)]; omega)
          · apply hStep _ _ 3 _ (by decide) (by omega)
            by_cases c2 : 8 ≤ off
            · exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 2 (by decide)]; omega)
            · apply hStep _ _ 2 _ (by decide) (by omega)
              by_cases c1 : 4 ≤ off
              · exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 1 (by decide)]; omega)
              · apply hStep _ _ 1 _ (by decide) (by omega)
                exact write32_overwrite_in _ _ _ _ _ (by rw [hWord 0 (by decide)]; omega)

/-- Writing the 8-word header followed by `writeLimbsWasm` produces the EXACT
`writeNaturalBytes` memory (because `writeHeader32` + `writeLimbsWasm` overwrite
every single byte in `[addr, addr + 32 + 8 * limbs.length)`!). -/
theorem writeLimbsWasm_after_header_eq_writeNaturalBytes (mem : Wasm.Mem) (addr : UInt32) (value : Nat)
    (hFit : addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ≤ UInt32.size) :
    let limbs := naturalLimbs value
    let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
    writeLimbsWasm (writeHeader32 mem addr ObjectKind.natural.code bigNaturalMarker
      (UInt32.ofNat limbs.length) (UInt32.ofNat allocSize)) addr 0 limbs =
    writeNaturalBytes mem addr value := by
  dsimp only
  set limbs := naturalLimbs value
  set allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAlign : allocSize = 32 + 8 * limbs.length := by simp only [allocSize, align8, hB, hL]; omega
  cases mem with
  | mk pages bytes =>
    have hPages :
        (writeLimbsWasm (writeHeader32 ⟨pages, bytes⟩ addr ObjectKind.natural.code bigNaturalMarker
          (UInt32.ofNat limbs.length) (UInt32.ofNat allocSize)) addr 0 limbs).pages =
        (writeNaturalBytes ⟨pages, bytes⟩ addr value).pages := by
      simp [writeNaturalBytes]
    have hEqMem : ∀ (m1 m2 : Wasm.Mem), m1.pages = m2.pages → (∀ x, m1.bytes x = m2.bytes x) → m1 = m2 := by
      rintro ⟨p1, b1⟩ ⟨p2, b2⟩ rfl hb; congr; funext x; exact hb x
    refine hEqMem _ _ hPages fun x => ?_
    by_cases hIn : addr.toNat ≤ x ∧ x < addr.toNat + allocSize
    · have hOff : x = addr.toNat + (x - addr.toNat) := by omega
      have hOffLt : x - addr.toNat < allocSize := by omega
      rw [hOff]
      unfold writeNaturalBytes; dsimp only
      apply FirTalos.Linking.writeLimbsWasm_rel_eq _ _ addr addr 0 (x - addr.toNat) limbs
        (by rw [hB, hL]; omega) (by rw [hB, hL]; omega)
      intro hOut
      rw [hB, hL] at hOut
      exact writeHeader32_overwrite_in _ _ addr _ _ _ _ (x - addr.toNat)
        (by rw [hB]; omega) (by rw [hB]; omega)
    · have hOut : x < addr.toNat ∨ addr.toNat + allocSize ≤ x := by omega
      rw [FirTalos.Linking.writeNaturalBytes_outside ⟨pages, bytes⟩ hFit hOut]
      rw [FirTalos.Linking.writeLimbsWasm_outside _ (by rw [hB, hL]; omega)
        (by rw [hB, hL]; omega)]
      rw [FirTalos.Linking.writeHeader32_outside _ (by rw [hB]; omega)
        (by rw [hB]; omega)]

/-- Sequential 32-bit digit writes starting at `addr + headerBytes + 4 * k` for
`k = 0 .. n - 1` (the exact memory effect of `combaPass true`). -/
def writeDigits32Wasm (mem : Wasm.Mem) (addr : UInt32) (value : Nat) : Nat → Wasm.Mem
  | 0 => mem
  | k + 1 =>
    (writeDigits32Wasm mem addr value k).write32
      (addr + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (UInt32.ofNat (natDigit32 value k))

theorem writeDigits32Wasm_pages (mem : Wasm.Mem) (addr : UInt32) (value k : Nat) :
    (writeDigits32Wasm mem addr value k).pages = mem.pages := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [writeDigits32Wasm, Wasm.Mem.write32] using ih

theorem writeDigits32Wasm_eq_writeLimbsWasm (mem : Wasm.Mem) (addr : UInt32) (value : Nat)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs value).length ≤ UInt32.size) :
    writeDigits32Wasm mem addr value (2 * (naturalLimbs value).length) =
    writeLimbsWasm mem addr 0 (naturalLimbs value) := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  -- Prove generalized prefix relation: writing `2 * l` digits equals writing `(naturalLimbs value).take l` limbs.
  suffices hGen : ∀ (l : Nat) (hl : l ≤ (naturalLimbs value).length),
      writeDigits32Wasm mem addr value (2 * l) =
      writeLimbsWasm mem addr 0 ((naturalLimbs value).take l) by
    simpa [List.take_length] using hGen (naturalLimbs value).length (Nat.le_refl _)
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    have hGet := naturalLimbs_getElem?_eq_natLimb64 value l (by omega)
    have hTake : (naturalLimbs value).take (l + 1) =
        (naturalLimbs value).take l ++ [UInt64.ofNat (natLimb64 value l)] := by
      rw [List.take_add_one, hGet]; rfl
    have hWriteApp : ∀ (m0 : Wasm.Mem) (s0 : Nat) (xs ys : List UInt64),
        writeLimbsWasm m0 addr s0 (xs ++ ys) =
        writeLimbsWasm (writeLimbsWasm m0 addr s0 xs) addr (s0 + xs.length) ys := by
      intro m0 s0 xs ys
      induction xs generalizing m0 s0 with
      | nil => simp [writeLimbsWasm]
      | cons x xs ihx =>
        simp only [List.cons_append, writeLimbsWasm, List.length_cons]
        rw [ihx, Nat.add_assoc, Nat.add_comm 1 xs.length]
    rw [hTake, hWriteApp, Nat.zero_add, List.length_take_of_le (by omega),
      writeLimbsWasm, writeLimbsWasm, show 2 * (l + 1) = (2 * l + 1) + 1 by omega,
      writeDigits32Wasm, writeDigits32Wasm, ih (by omega)]
    have hAddr0 : addr + UInt32.ofNat headerBytes + UInt32.ofNat (4 * (2 * l)) =
        addr + UInt32.ofNat (headerBytes + naturalLimbBytes * l) := by
      rw [hB, hL] at hFit ⊢
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hAddr1 : addr + UInt32.ofNat headerBytes + UInt32.ofNat (4 * (2 * l + 1)) =
        (addr + UInt32.ofNat (headerBytes + naturalLimbBytes * l)) + 4 := by
      rw [hB, hL] at hFit ⊢
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega),
        show (4 : UInt32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hLoEq : (UInt64.ofNat (natLimb64 value l)).toUInt32 = UInt32.ofNat (natDigit32 value (2 * l)) := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using natLimb64_lt value l),
        natLimb64_eq_digits, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (natDigit32_lt value (2 * l)),
        UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using natDigit32_lt value (2 * l))]
    have hHiEq : (UInt64.ofNat (natLimb64 value l) >>> 32).toUInt32 =
        UInt32.ofNat (natDigit32 value (2 * l + 1)) := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
        UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using natLimb64_lt value l)]
      change (natLimb64 value l >>> (32 % 64)) % 2 ^ 32 = _
      rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow, natLimb64_eq_digits,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
        Nat.div_eq_of_lt (natDigit32_lt value (2 * l)), Nat.zero_add,
        Nat.mod_eq_of_lt (natDigit32_lt value (2 * l + 1)),
        UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using natDigit32_lt value (2 * l + 1))]
    rw [hAddr0, hAddr1, ← hLoEq, ← hHiEq]
    refine mem_write64_eq_write32_pair _ _ _ ?_
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hB, hL] at hFit ⊢; omega),
      Nat.mod_eq_of_lt (by rw [hB, hL] at hFit ⊢; omega)]
    rw [hB, hL] at hFit ⊢; omega

/-- Sequential 64-bit limb writes starting at `addr + headerBytes + 8 * l` for
`l = 0 .. k - 1` (the exact memory effect of `copyOtherIfOne`). -/
def writeLimbs64Prefix (mem : Wasm.Mem) (addr : UInt32) (value : Nat) : Nat → Wasm.Mem
  | 0 => mem
  | k + 1 =>
    (writeLimbs64Prefix mem addr value k).write64
      (addr + UInt32.ofNat headerBytes + UInt32.ofNat (8 * k))
      (UInt64.ofNat (natLimb64 value k))

theorem writeLimbs64Prefix_eq_writeLimbsWasm (mem : Wasm.Mem) (addr : UInt32) (value : Nat)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs value).length ≤ UInt32.size) :
    writeLimbs64Prefix mem addr value (naturalLimbs value).length =
    writeLimbsWasm mem addr 0 (naturalLimbs value) := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  suffices hGen : ∀ (l : Nat) (hl : l ≤ (naturalLimbs value).length),
      writeLimbs64Prefix mem addr value l = writeLimbsWasm mem addr 0 ((naturalLimbs value).take l) by
    simpa [List.take_length] using hGen (naturalLimbs value).length (Nat.le_refl _)
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    have hGet := naturalLimbs_getElem?_eq_natLimb64 value l (by omega)
    have hTake : (naturalLimbs value).take (l + 1) =
        (naturalLimbs value).take l ++ [UInt64.ofNat (natLimb64 value l)] := by
      rw [List.take_add_one, hGet]; rfl
    have hWriteApp : ∀ (m0 : Wasm.Mem) (s0 : Nat) (xs ys : List UInt64),
        writeLimbsWasm m0 addr s0 (xs ++ ys) =
        writeLimbsWasm (writeLimbsWasm m0 addr s0 xs) addr (s0 + xs.length) ys := by
      intro m0 s0 xs ys
      induction xs generalizing m0 s0 with
      | nil => simp [writeLimbsWasm]
      | cons x xs ihx =>
        simp only [List.cons_append, writeLimbsWasm, List.length_cons]
        rw [ihx, Nat.add_assoc, Nat.add_comm 1 xs.length]
    rw [hTake, hWriteApp, Nat.zero_add, List.length_take_of_le (by omega),
      writeLimbsWasm, writeLimbsWasm, writeLimbs64Prefix, ih (by omega)]
    congr 1
    rw [hB, hL] at hFit ⊢
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- Reading any 64-bit limb `l < (naturalLimbs x).length` directly from a heap
`NaturalValidatorAdmission` in `ResidentMemoryRel s mem` yields `UInt64.ofNat (natLimb64 x l)`. -/
theorem naturalAdmission_read64 {s : MemoryState} {mem : Wasm.Mem} {addr : Word32}
    {x : Nat} {hdr : Header} {l : Nat}
    (memRel : ResidentMemoryRel s mem)
    (adm : NaturalValidatorAdmission s addr x hdr)
    (hFit : addr.value + headerBytes + naturalLimbBytes * (naturalLimbs x).length ≤ UInt32.size)
    (hl : l < (naturalLimbs x).length) :
    let base := UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)
    base.toNat = addr.value + headerBytes + 8 * l ∧
    base.toNat + 8 ≤ mem.pages * wasmPageBytes ∧
    mem.read64 base = UInt64.ofNat (natLimb64 x l) := by
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
  have hExt := hFacts.2.2.2.2.2
  rw [adm.allocationBytes] at hExt
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hMemSz : s.memory.size = mem.pages * wasmPageBytes := memRel.size_eq
  have hBound : addr.value + headerBytes + 8 * l + 8 ≤ s.memory.size := by
    rw [hB, hL] at hExt; rw [hB]; omega
  have hAddrLt : addr.value + 32 + 8 * l + 8 ≤ 4294967296 := by
    rw [hB, hL, h32] at hFit; omega
  have hBaseNat : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)).toNat =
      addr.value + headerBytes + 8 * l := by
    rw [hB]
    rw [UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' addr.isLt,
      UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (show addr.value + 32 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show addr.value + 32 + 8 * l < 2 ^ 32 by omega)]
  refine ⟨hBaseNat, by rw [hBaseNat, ← hMemSz]; exact hBound, ?_⟩
  have hRead := adm.limbAt l (UInt64.ofNat (natLimb64 x l)) (naturalLimbs_getElem?_eq_natLimb64 x l hl)
  have hRead' : s.memory.readUInt64 (addr.value + headerBytes + 8 * l) =
      .ok (UInt64.ofNat (natLimb64 x l)) := by
    simpa [naturalLimbBytes] using hRead
  -- Directly unpack `LinearMemory.readUInt64` and `readUInt32` via `memRel.byte_eq`!
  unfold LinearMemory.readUInt64 LinearMemory.readUInt32 at hRead'
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hRead'
  have hByteEq : ∀ j < 8,
      s.memory.readByte (addr.value + headerBytes + 8 * l + j) =
      .ok (mem.bytes (addr.value + headerBytes + 8 * l + j)) := by
    intro j hj
    have hLtS : addr.value + headerBytes + 8 * l + j < s.memory.size := by omega
    simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLtS]
    exact congrArg Except.ok (memRel.byte_eq (addr.value + headerBytes + 8 * l + j) hLtS).symm
  have h0 := hByteEq 0 (by decide); rw [Nat.add_zero] at h0
  have h4 := hByteEq 4 (by decide)
  have h5 : addr.value + headerBytes + 8 * l + 4 + 1 = addr.value + headerBytes + 8 * l + 5 := by omega
  have h6 : addr.value + headerBytes + 8 * l + 4 + 2 = addr.value + headerBytes + 8 * l + 6 := by omega
  have h7 : addr.value + headerBytes + 8 * l + 4 + 3 = addr.value + headerBytes + 8 * l + 7 := by omega
  rw [h0, hByteEq 1 (by decide), hByteEq 2 (by decide), hByteEq 3 (by decide),
      h4, h5, hByteEq 5 (by decide), h6, hByteEq 6 (by decide), h7, hByteEq 7 (by decide)] at hRead'
  simp only [Except.ok.injEq] at hRead'
  rw [← hRead']
  unfold Wasm.Mem.read64
  simp only [hBaseNat]
  -- Both sides assemble the same 8 little-endian bytes into a UInt64.
  have hPack64 : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8),
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56) =
      (b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 + b3.toUInt32 * 16777216).toUInt64 +
      (b4.toUInt32 + b5.toUInt32 * 256 + b6.toUInt32 * 65536 + b7.toUInt32 * 16777216).toUInt64 * 4294967296 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    have hOrDisj : ∀ (x y s : Nat), x < 2 ^ s → (x ||| (y * 2 ^ s)) = x + y * 2 ^ s := by
      intro x y s hx
      rw [Nat.or_comm]
      have := Nat.shiftLeft_add_eq_or_of_lt (a := y) hx
      rw [Nat.shiftLeft_eq] at this; omega
    have hSh64 : ∀ (x : UInt8) (s : UInt64), s.toNat < 57 →
        (x.toUInt64 <<< s).toNat = x.toNat * 2 ^ s.toNat := by
      intro x s hs
      rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
        Nat.mod_eq_of_lt (show s.toNat < 64 by omega), Nat.shiftLeft_eq]
      have hLt : x.toNat < 256 := x.toNat_lt
      have hPow : 2 ^ s.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      have hMul : x.toNat * 2 ^ s.toNat ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) hPow
      exact Nat.mod_eq_of_lt (by omega)
    have hW32 : ∀ (c0 c1 c2 c3 : UInt8),
        (c0.toUInt32 + c1.toUInt32 * 256 + c2.toUInt32 * 65536 + c3.toUInt32 * 16777216).toNat =
        c0.toNat + c1.toNat * 256 + c2.toNat * 65536 + c3.toNat * 16777216 := by
      intro c0 c1 c2 c3
      have h0 := c0.toNat_lt; have h1 := c1.toNat_lt; have h2 := c2.toNat_lt; have h3 := c3.toNat_lt
      repeat rw [UInt32.toNat_add]
      repeat rw [UInt32.toNat_mul]
      repeat rw [UInt8.toNat_toUInt32]
      change (((((c0.toNat + (c1.toNat * 256) % 2 ^ 32) % 2 ^ 32) + (c2.toNat * 65536) % 2 ^ 32) % 2 ^ 32) +
          (c3.toNat * 16777216) % 2 ^ 32) % 2 ^ 32 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply UInt64.toNat_inj.mp
    repeat rw [UInt64.toNat_or]
    rw [UInt8.toNat_toUInt64,
      hSh64 b1 8 (by decide), hSh64 b2 16 (by decide), hSh64 b3 24 (by decide),
      hSh64 b4 32 (by decide), hSh64 b5 40 (by decide), hSh64 b6 48 (by decide),
      hSh64 b7 56 (by decide),
      UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      hW32 b0 b1 b2 b3, hW32 b4 b5 b6 b7]
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
    have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
    change (b0.toNat ||| b1.toNat * 2 ^ 8 ||| b2.toNat * 2 ^ 16 ||| b3.toNat * 2 ^ 24 |||
      b4.toNat * 2 ^ 32 ||| b5.toNat * 2 ^ 40 ||| b6.toNat * 2 ^ 48 ||| b7.toNat * 2 ^ 56) =
      (_ + (_ * 4294967296) % 2 ^ 64) % 2 ^ 64
    rw [hOrDisj b0.toNat b1.toNat 8 (by omega),
      hOrDisj _ b2.toNat 16 (by omega),
      hOrDisj _ b3.toNat 24 (by omega),
      hOrDisj _ b4.toNat 32 (by omega),
      hOrDisj _ b5.toNat 40 (by omega),
      hOrDisj _ b6.toNat 48 (by omega),
      hOrDisj _ b7.toNat 56 (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact hPack64 ..

/-- Reading any 32-bit digit `k < 2 * (naturalLimbs x).length` directly from a
heap `NaturalValidatorAdmission` in `ResidentMemoryRel s mem` yields
`UInt32.ofNat (natDigit32 x k)`. -/
theorem naturalAdmission_read32 {s : MemoryState} {mem : Wasm.Mem} {addr : Word32}
    {x : Nat} {hdr : Header} {k : Nat}
    (memRel : ResidentMemoryRel s mem)
    (adm : NaturalValidatorAdmission s addr x hdr)
    (hFit : addr.value + headerBytes + naturalLimbBytes * (naturalLimbs x).length ≤ UInt32.size)
    (hk : k < 2 * (naturalLimbs x).length) :
    let base := UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
    base.toNat = addr.value + headerBytes + 4 * k ∧
    base.toNat + 4 ≤ mem.pages * wasmPageBytes ∧
    mem.read32 base = UInt32.ofNat (natDigit32 x k) := by
  have hl : k / 2 < (naturalLimbs x).length := by omega
  obtain ⟨hB64, hFit64, hR64⟩ := naturalAdmission_read64 memRel adm hFit hl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hAddrLt : addr.value + 32 + 8 * (k / 2) + 8 ≤ 4294967296 := by
    rw [hB, hL, h32] at hFit; omega
  have hBaseNat : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat =
      addr.value + headerBytes + 4 * k := by
    rw [hB]
    rw [UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' addr.isLt,
      UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (show addr.value + 32 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show addr.value + 32 + 4 * k < 2 ^ 32 by omega)]
  refine ⟨hBaseNat, by omega, ?_⟩
  have hLimbEq := natLimb64_eq_digits x (k / 2)
  have hOrDisj : ∀ (x y s : Nat), x < 2 ^ s → (x ||| (y * 2 ^ s)) = x + y * 2 ^ s := by
    intro x y s hx
    rw [Nat.or_comm]
    have := Nat.shiftLeft_add_eq_or_of_lt (a := y) hx
    rw [Nat.shiftLeft_eq] at this; omega
  have hSh64 : ∀ (x : UInt8) (s : UInt64), s.toNat < 57 →
      (x.toUInt64 <<< s).toNat = x.toNat * 2 ^ s.toNat := by
    intro x s hs
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt (show s.toNat < 64 by omega), Nat.shiftLeft_eq]
    have hLt : x.toNat < 256 := x.toNat_lt
    have hPow : 2 ^ s.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have hMul : x.toNat * 2 ^ s.toNat ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) hPow
    exact Nat.mod_eq_of_lt (by omega)
  have hSh32 : ∀ (x : UInt8) (s : UInt32), s.toNat < 25 →
      (x.toUInt32 <<< s).toNat = x.toNat * 2 ^ s.toNat := by
    intro x s hs
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
      Nat.mod_eq_of_lt (show s.toNat < 32 by omega), Nat.shiftLeft_eq]
    have hLt : x.toNat < 256 := x.toNat_lt
    have hPow : 2 ^ s.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    have hMul : x.toNat * 2 ^ s.toNat ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) hPow
    exact Nat.mod_eq_of_lt (by omega)
  have hRead32Lo : ∀ (p : UInt32), (mem.read64 p).toUInt32 = mem.read32 p := by
    intro p
    have hPack : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8),
        (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
         (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)).toUInt32 =
        b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
      intro b0 b1 b2 b3 b4 b5 b6 b7
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32]
      repeat rw [UInt64.toNat_or]
      repeat rw [UInt32.toNat_or]
      rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt32,
        hSh64 b1 8 (by decide), hSh64 b2 16 (by decide), hSh64 b3 24 (by decide),
        hSh64 b4 32 (by decide), hSh64 b5 40 (by decide), hSh64 b6 48 (by decide), hSh64 b7 56 (by decide),
        hSh32 b1 8 (by decide), hSh32 b2 16 (by decide), hSh32 b3 24 (by decide)]
      have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
      have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
      change (b0.toNat ||| b1.toNat * 2 ^ 8 ||| b2.toNat * 2 ^ 16 ||| b3.toNat * 2 ^ 24 |||
        b4.toNat * 2 ^ 32 ||| b5.toNat * 2 ^ 40 ||| b6.toNat * 2 ^ 48 ||| b7.toNat * 2 ^ 56) % 2 ^ 32 =
        (b0.toNat ||| b1.toNat * 2 ^ 8 ||| b2.toNat * 2 ^ 16 ||| b3.toNat * 2 ^ 24)
      rw [hOrDisj b0.toNat b1.toNat 8 (by omega),
          hOrDisj _ b2.toNat 16 (by omega),
          hOrDisj _ b3.toNat 24 (by omega),
          hOrDisj _ b4.toNat 32 (by omega),
          hOrDisj _ b5.toNat 40 (by omega),
          hOrDisj _ b6.toNat 48 (by omega),
          hOrDisj _ b7.toNat 56 (by omega)]
      have hHighEq :
          b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
          b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 =
          (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24) +
          2 ^ 32 * (b4.toNat + b5.toNat * 2 ^ 8 + b6.toNat * 2 ^ 16 + b7.toNat * 2 ^ 24) := by omega
      rw [hHighEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hPack ..
  have hRead32Hi : ∀ (p : UInt32), p.toNat + 4 < UInt32.size →
      (mem.read64 p >>> 32).toUInt32 = mem.read32 (p + 4) := by
    intro p hp
    have hp4 : (p + 4).toNat = p.toNat + 4 := by
      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl, Nat.mod_eq_of_lt hp]
    have hPack : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8),
        ((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
         (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) >>> 32).toUInt32 =
        b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24) := by
      intro b0 b1 b2 b3 b4 b5 b6 b7
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
      repeat rw [UInt64.toNat_or]
      repeat rw [UInt32.toNat_or]
      rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt32,
        hSh64 b1 8 (by decide), hSh64 b2 16 (by decide), hSh64 b3 24 (by decide),
        hSh64 b4 32 (by decide), hSh64 b5 40 (by decide), hSh64 b6 48 (by decide), hSh64 b7 56 (by decide),
        hSh32 b5 8 (by decide), hSh32 b6 16 (by decide), hSh32 b7 24 (by decide)]
      have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
      have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
      change ((b0.toNat ||| b1.toNat * 2 ^ 8 ||| b2.toNat * 2 ^ 16 ||| b3.toNat * 2 ^ 24 |||
        b4.toNat * 2 ^ 32 ||| b5.toNat * 2 ^ 40 ||| b6.toNat * 2 ^ 48 ||| b7.toNat * 2 ^ 56) >>> (32 % 64)) % 2 ^ 32 =
        (b4.toNat ||| b5.toNat * 2 ^ 8 ||| b6.toNat * 2 ^ 16 ||| b7.toNat * 2 ^ 24)
      rw [hOrDisj b0.toNat b1.toNat 8 (by omega),
          hOrDisj _ b2.toNat 16 (by omega),
          hOrDisj _ b3.toNat 24 (by omega),
          hOrDisj _ b4.toNat 32 (by omega),
          hOrDisj _ b5.toNat 40 (by omega),
          hOrDisj _ b6.toNat 48 (by omega),
          hOrDisj _ b7.toNat 56 (by omega),
          hOrDisj b4.toNat b5.toNat 8 (by omega),
          hOrDisj _ b6.toNat 16 (by omega),
          hOrDisj _ b7.toNat 24 (by omega)]
      have hHighEq :
          b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
          b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 =
          (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24) +
          2 ^ 32 * (b4.toNat + b5.toNat * 2 ^ 8 + b6.toNat * 2 ^ 16 + b7.toNat * 2 ^ 24) := by omega
      rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow, hHighEq,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
        Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    unfold Wasm.Mem.read64 Wasm.Mem.read32
    simp only [hp4, Nat.add_assoc]
    exact hPack ..
  set p64 := UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (8 * (k / 2))
  by_cases hEven : k % 2 = 0
  · have hK : k = 2 * (k / 2) := by omega
    have hPEq : UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k) = p64 := by
      apply UInt32.toNat_inj.mp; rw [hBaseNat, hB64]; omega
    rw [hPEq, ← hRead32Lo, hR64]
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using natLimb64_lt x (k / 2)),
      hLimbEq, ← hK, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (natDigit32_lt x k),
      UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using natDigit32_lt x k)]
  · have hK : k = 2 * (k / 2) + 1 := by omega
    have hPEq : UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k) = p64 + 4 := by
      apply UInt32.toNat_inj.mp
      rw [hBaseNat, UInt32.toNat_add, hB64, show (4 : UInt32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hPEq, ← hRead32Hi p64 (by rw [hB64]; omega), hR64]
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using natLimb64_lt x (k / 2))]
    change (natLimb64 x (k / 2) >>> (32 % 64)) % 2 ^ 32 = _
    rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow, hLimbEq, ← hK,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
      Nat.div_eq_of_lt (natDigit32_lt x (2 * (k / 2))), Nat.zero_add,
      Nat.mod_eq_of_lt (natDigit32_lt x k),
      UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using natDigit32_lt x k)]

/-! ### 6c. `ResidentBigNumeric.allocateFunction` over `StoreView start g` (reuse, bump, OOM) -/

/-- Execute `ResidentBigNumeric.allocateFunction` given ANY `ResidentAllocator.allocateName`
termination returning `addr` in `b1`: writes the exact 8-word `writeHeader32` header
at `addr` and returns `addr`. -/
theorem bigNaturalAllocate_runs_of_alloc
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {allocFnIdx bigAllocIdx : Nat} {gBigAlloc : Wasm.Function}
    {b b1 : Store Unit} {limbCount : Nat} {addr : UInt32} {tail : List Value}
    (allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocFnIdx)
    (bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok gBigAlloc)
    (bigAllocNotImport : n.imports[bigAllocIdx]? = none)
    (bigAllocFound : n.funcs[bigAllocIdx - n.imports.length]? = some gBigAlloc)
    (hCountLt : limbCount < 536870908)
    (hAllocRun : TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * limbCount))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hHdrIn : addr.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes)
    (_hHdrU32 : addr.toNat + headerBytes ≤ UInt32.size) :
    let allocSize := headerBytes + naturalLimbBytes * limbCount
    TerminatesWith {} n bigAllocIdx b
      ([.i32 (UInt32.ofNat limbCount), .i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] ++ tail)
      (fun st' vs =>
        st' = { b1 with mem := (writeHeader32 b1.mem addr ObjectKind.natural.code
                  bigNaturalMarker (UInt32.ofNat limbCount) (UInt32.ofNat allocSize)) } ∧
        vs = .i32 addr :: tail) := by
  dsimp only
  obtain ⟨oomIdx, _, hShape⟩ := adaptedAllocateObjectFunction_eq allocCall bigAllocAdapted
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hSc1 : UInt32.ofNat limbCount + UInt32.ofNat limbCount = UInt32.ofNat (2 * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSc2 : UInt32.ofNat (2 * limbCount) + UInt32.ofNat (2 * limbCount) = UInt32.ofNat (4 * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSc3 : UInt32.ofNat (4 * limbCount) + UInt32.ofNat (4 * limbCount) = UInt32.ofNat (8 * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hAddHdr : UInt32.ofNat headerBytes + UInt32.ofNat (8 * limbCount) =
      UInt32.ofNat (headerBytes + naturalLimbBytes * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hB]; omega),
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by rw [hB, hL]; omega),
      Nat.mod_eq_of_lt (by rw [hB]; omega)]; rw [hB, hL]
  have hNotOvf : UInt32.ofNat limbCount < (536870908 : UInt32) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact hCountLt
  have hBnd : ∀ off : Nat, off + 4 ≤ headerBytes →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := by
    intro off hoff
    have hW : wasmPageBytes = 65536 := rfl
    rw [UInt32.toNat_ofNat_of_lt' (by rw [hB] at hoff; omega)]
    rw [hW] at hHdrIn; omega
  have hP0 := hBnd headerKindOffset (by decide)
  have hP4 := hBnd headerFlagsOffset (by decide)
  have hP8 := hBnd headerRefCountOffset (by decide)
  have hP12 := hBnd headerAllocationBytesOffset (by decide)
  have hP16 := hBnd headerAux0Offset (by decide)
  have hP20 := hBnd headerAux1Offset (by decide)
  have hP24 := hBnd headerAux2Offset (by decide)
  have hP28 := hBnd headerAux3Offset (by decide)
  have hP0' : ¬ (addr.toNat + (0 : UInt32).toNat + 4 > b1.mem.pages * 65536) := hP0
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at bigAllocNotImport bigAllocFound ?_
  rw [hShape]
  have hWP : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [allocateObjectTargetFunction, allocateObjectProgram,
    FirTalos.Concrete.ResidentBigNumericAllocator.scale8Program,
    Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    show 3 < 4 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    ifTrue' hNotOvf]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue' (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil]
  have hAddHdr' : UInt32.ofNat (8 * limbCount) + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + naturalLimbBytes * limbCount) := by
    rw [UInt32.add_comm]; exact hAddHdr
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, hSc1, hSc2, hSc3,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons, hAddHdr',
    List.length_cons, List.length_nil,
    show 3 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero]
  apply Wasm.wp_call_tw hAllocRun
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, hAddHdr', Wasm.wp_store32_cons,
    List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 2 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ,
    hWP, hP0, hP4, hP8, hP12, hP16, hP20, hP24, hP28]
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, List.length_cons, List.length_nil]
  refine ⟨?_, by simp⟩
  congr 1

private theorem run_trap_of_wp_body {n : Wasm.Module} {fnIdx : Nat} {fn : Wasm.Function}
    {st st' : Store Unit} {args : List Value} {msg : String}
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some fn)
    (hBody : Wasm.wp n fn.body (fun c => c = .Trap st' msg) st
      (fn.toLocals (args.take fn.numParams).reverse) {}) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fnIdx st args {} = .Trap st' msg := by
  unfold Wasm.wp at hBody
  obtain ⟨N, hN⟩ := hBody
  refine ⟨N + 1, fun fuel hle => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [Wasm.run, notImport, found]
  rw [hN (f + 1) (by omega)]

/-- OOM arm of `ResidentBigNumeric.allocateFunction` over `StoreView start g`:
when `allocBlock_storeView_oom` traps with `setFrontierStore b g oomFrontierMark`,
the call traps with `setFrontierStore b g oomFrontierMark`! -/
theorem bigNaturalAllocate_runs_oom_alloc
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g allocFnIdx bigAllocIdx : Nat} {gAlloc gBigAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {limbCount : Nat} {tail : List Value}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocFnIdx)
    (bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok gBigAlloc)
    (bigAllocNotImport : n.imports[bigAllocIdx]? = none)
    (bigAllocFound : n.funcs[bigAllocIdx - n.imports.length]? = some gBigAlloc)
    (hCountLt : limbCount < 536870908)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
      (headerBytes + naturalLimbBytes * limbCount) = none)
    (hOom : UInt32.size ≤ a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * limbCount) ∨
      b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * limbCount)) ∧
      b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * limbCount))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n bigAllocIdx b
        ([.i32 (UInt32.ofNat limbCount), .i32 0, .i32 bigNaturalMarker,
          .i32 ObjectKind.natural.code] ++ tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hOomCall := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
    memory32 hTake (by rw [hB, hL]; omega) (by rw [hB, hL]; omega) (by rw [hB, hL]; omega) hOom
  obtain ⟨oomIdx, _, hShape⟩ := adaptedAllocateObjectFunction_eq allocCall bigAllocAdapted
  have hSc1 : UInt32.ofNat limbCount + UInt32.ofNat limbCount = UInt32.ofNat (2 * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSc2 : UInt32.ofNat (2 * limbCount) + UInt32.ofNat (2 * limbCount) = UInt32.ofNat (4 * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSc3 : UInt32.ofNat (4 * limbCount) + UInt32.ofNat (4 * limbCount) = UInt32.ofNat (8 * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hAddHdr : UInt32.ofNat (8 * limbCount) + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + naturalLimbBytes * limbCount) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by rw [hB]; omega),
      UInt32.toNat_ofNat_of_lt' (by rw [hB, hL]; omega),
      Nat.mod_eq_of_lt (by rw [hB]; omega)]; rw [hB, hL]; omega
  have hNotOvf : UInt32.ofNat limbCount < (536870908 : UInt32) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact hCountLt
  refine run_trap_of_wp_body bigAllocNotImport bigAllocFound ?_
  rw [hShape]
  simp only [allocateObjectTargetFunction, allocateObjectProgram,
    FirTalos.Concrete.ResidentBigNumericAllocator.scale8Program,
    Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    show 3 < 4 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    ifTrue' hNotOvf]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue' (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, hSc1, hSc2, hSc3,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons, hAddHdr,
    List.length_cons, List.length_nil,
    show 3 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero]
  exact wp_call_trap hOomCall rfl

/-! ### 6d. Full arbitrary-precision Wasm WP for `ResidentNatMultiplication.function` (`mulGenericFunction`) -/

private theorem u32_ofNat_sub {a b : Nat} (hLe : b ≤ a) (hFit : a < UInt32.size) :
    UInt32.ofNat a - UInt32.ofNat b = UInt32.ofNat (a - b) := by
  have h32 : UInt32.size = 4294967296 := rfl
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' hFit, UInt32.toNat_ofNat_of_lt' (by omega),
    UInt32.toNat_ofNat_of_lt' (by omega)]
  omega

private theorem u32_ofNat_sub_one {a : Nat} (hPos : 0 < a) (hFit : a < UInt32.size) :
    UInt32.ofNat a - (1 : UInt32) = UInt32.ofNat (a - 1) :=
  u32_ofNat_sub hPos hFit

private theorem u32_ofNat_sub_two {a : Nat} (hGe : 2 ≤ a) (hFit : a < UInt32.size) :
    UInt32.ofNat a - (2 : UInt32) = UInt32.ofNat (a - 2) :=
  u32_ofNat_sub hGe hFit

private theorem u32_ofNat_add_one {a : Nat} (hFit : a + 1 < UInt32.size) :
    UInt32.ofNat a + (1 : UInt32) = UInt32.ofNat (a + 1) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 from rfl,
    UInt32.toNat_ofNat_of_lt' hFit, Nat.mod_eq_of_lt hFit]

/-- Abstract local-slot updater for a 2-param, 34-local function (`params.length = 2`,
`locals.length = 34`, empty operand stack) — avoids ever expanding a 34-element list! -/
private def setMulLocal (ls : Wasm.Locals) (idx : Nat) (v : Value) : Wasm.Locals :=
  { ls with locals := ls.locals.set (idx - 2) v }

private theorem locals_get_mk (ls : Wasm.Locals) (vs : List Value) (idx : Nat) :
    ({ ls with values := vs } : Wasm.Locals).get idx = ls.get idx := rfl

private theorem setMulLocal_set?_mk (ls : Wasm.Locals) (vs : List Value) (idx : Nat) (v : Value)
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hLo : 2 ≤ idx) (hHi : idx < 36) :
    ({ ls with values := vs } : Wasm.Locals).set? idx v = some { setMulLocal ls idx v with values := vs } := by
  simp only [Wasm.Locals.set?, hP, hL, show ¬ (idx < 2) by omega,
    show idx < 2 + 34 by omega, ↓reduceIte, setMulLocal]

private theorem setMulLocal_set? {ls : Wasm.Locals} {idx : Nat} {v : Value}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hLo : 2 ≤ idx) (hHi : idx < 36) :
    ls.set? idx v = some (setMulLocal ls idx v) := by
  simp only [Wasm.Locals.set?, hP, hL, show ¬ (idx < 2) by omega,
    show idx < 2 + 34 by omega, ↓reduceIte, setMulLocal]

private theorem setMulLocal_params (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulLocal ls idx v).params = ls.params := rfl

private theorem setMulLocal_params_len (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulLocal ls idx v).params.length = ls.params.length := rfl

private theorem setMulLocal_with_values (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    ({ setMulLocal ls idx v with values := ls.values } : Wasm.Locals) = setMulLocal ls idx v := rfl

private theorem setMulLocal_len (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulLocal ls idx v).locals.length = ls.locals.length := by
  simp [setMulLocal]

private theorem setMulLocal_values (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulLocal ls idx v).values = ls.values := rfl

private theorem instructions_append_exact {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {lbls : FirTalos.LabelContext} {xs ys : List Fir.Wasm.Instruction} {a b : Wasm.Program}
    (hx : FirTalos.instructions sm f lbls xs = .ok a)
    (hy : FirTalos.instructions sm f lbls ys = .ok b) :
    FirTalos.instructions sm f lbls (xs ++ ys) = .ok (a ++ b) := by
  rw [FirTalos.Correctness.instructions_append, hx, hy]; rfl

private theorem u32_one_add_ofNat {a : Nat} (hFit : a + 1 < UInt32.size) :
    (1 : UInt32) + UInt32.ofNat a = UInt32.ofNat (a + 1) := by
  rw [UInt32.add_comm]; exact u32_ofNat_add_one hFit

private theorem u32_addr_comm (p h d : UInt32) : d + (h + p) = p + h + d := by
  rw [UInt32.add_comm, UInt32.add_comm h p]

private theorem setMulLocal_get_eq {ls : Wasm.Locals} {idx : Nat} {v : Value}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hLo : 2 ≤ idx) (hHi : idx < 36) :
    (setMulLocal ls idx v).get idx = some v := by
  simp only [Wasm.Locals.get, setMulLocal, hP, List.length_set, hL, show ¬ (idx < 2) by omega,
    show idx < 2 + 34 by omega, ↓reduceIte,
    List.getElem?_set_self (show idx - 2 < ls.locals.length by omega)]

private theorem setMulLocal_get_ne {ls : Wasm.Locals} {idx j : Nat} {v : Value}
    (hP : ls.params.length = 2) (hLo : 2 ≤ idx) (hNe : j ≠ idx) :
    (setMulLocal ls idx v).get j = ls.get j := by
  simp only [Wasm.Locals.get, setMulLocal, hP, List.length_set]
  by_cases hj : j < 2
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    by_cases hjHi : j < 2 + ls.locals.length
    · simp only [hjHi, ↓reduceIte]
      exact List.getElem?_set_ne (by omega)
    · simp [hjHi]

/-- Memory-level reading contract for a canonical natural operand `(w, x)` in `mem`:
invariant under every write to a disjoint output buffer! -/
def ReadsNatural (mem : Wasm.Mem) (w : UInt32) (x : Nat) : Prop :=
  (x ≤ maxImmediatePayload ∧ w = encNat x) ∨
  (maxImmediatePayload < x ∧ (1 &&& w) = 0 ∧
    w.toNat + headerBytes + naturalLimbBytes * (naturalLimbs x).length ≤ UInt32.size ∧
    (∀ l < (naturalLimbs x).length,
      let p := w + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)
      p.toNat = w.toNat + headerBytes + 8 * l ∧
      p.toNat + 8 ≤ mem.pages * wasmPageBytes ∧
      mem.read64 p = UInt64.ofNat (natLimb64 x l)) ∧
    (∀ d < 2 * (naturalLimbs x).length,
      let p := w + UInt32.ofNat headerBytes + UInt32.ofNat (4 * d)
      p.toNat = w.toNat + headerBytes + 4 * d ∧
      p.toNat + 4 ≤ mem.pages * wasmPageBytes ∧
      mem.read32 p = UInt32.ofNat (natDigit32 x d)))

theorem ReadsNatural.of_natWordRel {s : MemoryState} {mem : Wasm.Mem} {w : UInt32} {x : Nat}
    (memRel : ResidentMemoryRel s mem) (rel : NatWordRel s w x)
    (hMemFit : s.memory.size ≤ UInt32.size) :
    ReadsNatural mem w x := by
  cases rel with
  | immediate v hv => exact Or.inl ⟨hv, (encNat_eq_encodeImmediate hv).symm⟩
  | heap addr v hdr adm =>
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
    have hExt := hFacts.2.2.2.2.2
    rw [adm.allocationBytes] at hExt
    have hFit : addr.value + headerBytes + naturalLimbBytes * (naturalLimbs x).length ≤ UInt32.size := by
      omega
    have hEven : (1 &&& UInt32.ofNat addr.value) = 0 := by
      have hCl := hFacts.1
      have hNotOdd : addr.value % 2 = 0 := by
        unfold Word32.classify at hCl
        split at hCl
        · cases hCl
        · split at hCl
          · cases hCl
          · omega
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' addr.isLt]
      change 1 &&& addr.value = 0
      rw [Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hVal : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
    refine Or.inr ⟨adm.heapBacked, hEven, by rw [hVal]; exact hFit, ?_, ?_⟩
    · intro l hl
      obtain ⟨hB, hIn, hR⟩ := naturalAdmission_read64 memRel adm hFit hl
      exact ⟨by rw [hVal]; exact hB, hIn, hR⟩
    · intro d hd
      obtain ⟨hB, hIn, hR⟩ := naturalAdmission_read32 memRel adm hFit hd
      exact ⟨by rw [hVal]; exact hB, hIn, hR⟩

/-- `ReadsNatural` is preserved whenever `mem'` has at least as many pages and
agrees with `mem` on every payload byte of a heap-backed operand `w`. -/
theorem ReadsNatural.of_mem_agree {mem mem' : Wasm.Mem} {w : UInt32} {x : Nat}
    (hr : ReadsNatural mem w x)
    (hPages : mem.pages ≤ mem'.pages)
    (hAgree : maxImmediatePayload < x →
      ∀ p, w.toNat + headerBytes ≤ p →
        p < w.toNat + headerBytes + naturalLimbBytes * (naturalLimbs x).length →
        mem'.bytes p = mem.bytes p) :
    ReadsNatural mem' w x := by
  rcases hr with hImm | ⟨hBig, hEven, hFit, hR64, hR32⟩
  · exact Or.inl hImm
  · refine Or.inr ⟨hBig, hEven, hFit, ?_, ?_⟩
    · intro l hl
      obtain ⟨hP, hIn, hEq⟩ := hR64 l hl
      have hL : naturalLimbBytes = 8 := rfl
      refine ⟨hP, Nat.le_trans hIn (Nat.mul_le_mul_right _ hPages), ?_⟩
      rw [← hEq]
      unfold Wasm.Mem.read64
      have hAg : ∀ j < 8, mem'.bytes ((w + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)).toNat + j) =
          mem.bytes ((w + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)).toNat + j) := by
        intro j hj; apply hAgree hBig; rw [hP]; omega; rw [hP, hL]; omega
      have h0 := hAg 0 (by decide); rw [Nat.add_zero] at h0
      rw [h0, hAg 1 (by decide), hAg 2 (by decide), hAg 3 (by decide),
          hAg 4 (by decide), hAg 5 (by decide), hAg 6 (by decide), hAg 7 (by decide)]
    · intro d hd
      obtain ⟨hP, hIn, hEq⟩ := hR32 d hd
      have hL : naturalLimbBytes = 8 := rfl
      refine ⟨hP, Nat.le_trans hIn (Nat.mul_le_mul_right _ hPages), ?_⟩
      rw [← hEq]
      unfold Wasm.Mem.read32
      have hAg : ∀ j < 4, mem'.bytes ((w + UInt32.ofNat headerBytes + UInt32.ofNat (4 * d)).toNat + j) =
          mem.bytes ((w + UInt32.ofNat headerBytes + UInt32.ofNat (4 * d)).toNat + j) := by
        intro j hj; apply hAgree hBig; rw [hP]; omega; rw [hP, hL]; omega
      have h0 := hAg 0 (by decide); rw [Nat.add_zero] at h0
      rw [h0, hAg 1 (by decide), hAg 2 (by decide), hAg 3 (by decide)]

/-- Disjointness of a natural operand `(w, x)` from a target byte range `[out, out + len)`. -/
def OperandDisjoint (w : UInt32) (x out len : Nat) : Prop :=
  maxImmediatePayload < x →
    w.toNat + headerBytes + naturalLimbBytes * (naturalLimbs x).length ≤ out ∨
    out + len ≤ w.toNat + headerBytes

/-- Exact Wasm target subprograms for `ResidentNatMultiplication.function` (indices `0..35`). -/
private def mulAddrProg (ptr idx : Nat) (shift : UInt32) : Wasm.Program :=
  [.localGet ptr, .const (UInt32.ofNat headerBytes), .add,
   .localGet idx, .const shift, .shl, .add]

private def mulAsObjectProg : Wasm.Program := [.extendUI32, .wrapI64]

private def mulAllocProg (nIdx destIdx bigAllocIdx : Nat) : Wasm.Program :=
  [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
   .localGet nIdx, .call bigAllocIdx, .localSet destIdx]

private def mulLoadLimb64Prog (ptr idx dest : Nat) : Wasm.Program :=
  [.localGet ptr, .const 1, .and,
   .iff 0 0
     [.localGet ptr, .const 1, .shrU, .extendUI32, .localSet dest]
     (mulAddrProg ptr idx 3 ++ [.load64 0, .localSet dest])]

private def mulDigitProg (ptr idx dest : Nat) : Wasm.Program :=
  [.localGet ptr, .const 1, .and,
   .iff 0 0
     [.localGet idx, .eqz,
      .iff 0 0 [.localGet ptr, .const 1, .shrU, .localSet dest] [.const 0, .localSet dest]]
     (mulAddrProg ptr idx 2 ++ [.load32 0, .localSet dest])]

private def mul128TopProg : Wasm.Program :=
  [.localGet 16, .constI64 0xFFFFFFFF, .andI64, .localSet 18,
   .localGet 16, .constI64 32, .shrUI64, .localSet 19,
   .localGet 17, .constI64 0xFFFFFFFF, .andI64, .localSet 20,
   .localGet 17, .constI64 32, .shrUI64, .localSet 21,
   .localGet 18, .localGet 20, .mulI64, .localSet 22,
   .localGet 18, .localGet 21, .mulI64, .localSet 23,
   .localGet 19, .localGet 20, .mulI64, .localSet 24,
   .localGet 19, .localGet 21, .mulI64, .localSet 25,
   .localGet 22, .constI64 32, .shrUI64,
   .localGet 23, .constI64 0xFFFFFFFF, .andI64, .addI64,
   .localGet 24, .constI64 0xFFFFFFFF, .andI64, .addI64, .localSet 26,
   .localGet 22, .constI64 0xFFFFFFFF, .andI64,
   .localGet 26, .constI64 32, .shlI64, .orI64, .localSet 27,
   .localGet 25,
   .localGet 23, .constI64 32, .shrUI64, .addI64,
   .localGet 24, .constI64 32, .shrUI64, .addI64,
   .localGet 26, .constI64 32, .shrUI64, .addI64, .localSet 28]

private def mulCopyOtherIfOneProg (unit other naturalCountIdx bigAllocIdx : Nat) : Wasm.Program :=
  [.localGet unit, .const 3, .eq,
   .iff 0 0 [
     .localGet other, .const 1, .and,
     .iff 0 0 [.localGet other, .ret] (
       [.localGet other, .call naturalCountIdx, .localSet 6] ++
       mulAllocProg 6 9 bigAllocIdx ++
       [.const 0, .localSet 10,
        .block 0 0 [
          .loop 0 0 (
            [.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
            mulAddrProg 9 10 3 ++ mulAddrProg other 10 3 ++
            [.load64 0, .store64 0,
             .localGet 10, .const 1, .add, .localSet 10, .br 0])],
        .localGet 9] ++ mulAsObjectProg ++ [.ret])] []]

private def mulOneByOneProg (makeNaturalIdx bigAllocIdx : Nat) : Wasm.Program :=
  [.localGet 2, .const 1, .eq, .localGet 3, .const 1, .eq, .and,
   .iff 0 0 (
     [.const 0, .localSet 13] ++
     mulLoadLimb64Prog 0 13 16 ++ mulLoadLimb64Prog 1 13 17 ++ mul128TopProg ++ [
     .localGet 28, .eqzI64,
     .iff 0 0
       ([.localGet 27, .wrapI64, .localGet 27, .constI64 32, .shrUI64, .wrapI64,
         .call makeNaturalIdx] ++ mulAsObjectProg ++ [.ret])
       ([.const 2, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
        [.localGet 9, .localGet 27, .store64 (UInt32.ofNat headerBytes),
         .localGet 9, .localGet 28, .store64 (UInt32.ofNat (headerBytes + 8)),
         .localGet 9] ++ mulAsObjectProg ++ [.ret])]) []]

private def mulCombaInnerBodyProg : Wasm.Program :=
  [.localGet 10, .localGet 11, .geU, .iff 0 0 [.br 2] [],
   .localGet 13, .localGet 10, .sub, .localSet 12] ++
  mulDigitProg 0 10 14 ++ mulDigitProg 1 12 15 ++ [
   .localGet 14, .extendUI32, .localGet 15, .extendUI32, .mulI64, .localSet 33,
   .localGet 31, .localGet 33, .addI64, .localSet 34,
   .localGet 34, .localGet 31, .ltUI64,
   .iff 0 0 [.localGet 32, .constI64 1, .addI64, .localSet 32] [],
   .localGet 34, .localSet 31,
   .localGet 10, .const 1, .add, .localSet 10, .br 0]

private def mulCombaOuterBodyProg (writeOut : Bool) : Wasm.Program :=
  [.localGet 13, .localGet 8, .eq, .iff 0 0 [.br 2] [],
   .localGet 13, .localGet 5, .ltU,
   .iff 0 0 [.const 0, .localSet 10]
     [.localGet 13, .localGet 5, .sub, .const 1, .add, .localSet 10],
   .localGet 13, .const 1, .add, .localSet 11,
   .localGet 4, .localGet 11, .ltU,
   .iff 0 0 [.localGet 4, .localSet 11] [],
   .block 0 0 [.loop 0 0 mulCombaInnerBodyProg]] ++
  (if writeOut then
    mulAddrProg 9 13 2 ++ [.localGet 31, .wrapI64, .store32 0]
  else [
    .localGet 13, .localGet 8, .const 2, .sub, .geU,
    .iff 0 0 [.localGet 31, .wrapI64, .iff 0 0 [.const 1, .localSet 35] []] []]) ++ [
   .localGet 31, .constI64 32, .shrUI64,
   .localGet 32, .constI64 32, .shlI64, .orI64, .localSet 31,
   .localGet 32, .constI64 32, .shrUI64, .localSet 32,
   .localGet 13, .const 1, .add, .localSet 13, .br 0]

private def mulCombaPassProg (writeOut : Bool) : Wasm.Program :=
  [.constI64 0, .localSet 31, .constI64 0, .localSet 32] ++
  (if writeOut then [] else [.const 0, .localSet 35]) ++
  [.const 0, .localSet 13,
   .block 0 0 [.loop 0 0 (mulCombaOuterBodyProg writeOut)]]

private def mulDetermineExactCountProg : Wasm.Program :=
  [.localGet 2, .const 1, .sub, .localSet 13] ++
  mulLoadLimb64Prog 0 13 16 ++
  [.localGet 3, .const 1, .sub, .localSet 13] ++
  mulLoadLimb64Prog 1 13 17 ++ mul128TopProg ++ [
   .localGet 28, .eqzI64,
   .iff 0 0 [
     .localGet 27, .localGet 16, .addI64, .localSet 29,
     .localGet 29, .localGet 17, .addI64, .localSet 30,
     .localGet 29, .localGet 27, .ltUI64,
     .localGet 30, .localGet 29, .ltUI64, .or,
     .iff 0 0
       ([.localGet 7, .const 1, .shl, .localSet 8] ++
        mulCombaPassProg false ++ [
        .localGet 35,
        .iff 0 0 [.localGet 7, .localSet 6] [.localGet 7, .const 1, .sub, .localSet 6]])
       [.localGet 7, .const 1, .sub, .localSet 6]]
     [.localGet 7, .localSet 6]]

private def mulGenericBodyProg (validateIdx countIdx makeNatIdx bigAllocIdx : Nat) : Wasm.Program :=
  [.localGet 0, .call validateIdx,
   .localGet 1, .call validateIdx,
   .localGet 0, .const 1, .eq, .localGet 1, .const 1, .eq, .or,
   .iff 0 0 [.const 1, .ret] []] ++
  mulCopyOtherIfOneProg 0 1 countIdx bigAllocIdx ++
  mulCopyOtherIfOneProg 1 0 countIdx bigAllocIdx ++
  [.localGet 0, .call countIdx, .localSet 2,
   .localGet 1, .call countIdx, .localSet 3] ++
  mulOneByOneProg makeNatIdx bigAllocIdx ++
  [.localGet 2, .localGet 3, .add, .localSet 7,
   .localGet 2, .const 1, .shl, .localSet 4,
   .localGet 3, .const 1, .shl, .localSet 5] ++
  mulDetermineExactCountProg ++
  mulAllocProg 6 9 bigAllocIdx ++
  [.localGet 6, .const 1, .shl, .localSet 8] ++
  mulCombaPassProg true ++
  [.localGet 9] ++ mulAsObjectProg ++ [.ret]

/-- Exact adapted-body theorem for `ResidentNatArithmetic.mulGenericFunction`. -/
theorem mulGeneric_adapted_body {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    {validateIdx countIdx makeNatIdx bigAllocIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some validateIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some countIdx)
    (hMake : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNatIdx)
    (hAlloc : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx)
    (hAdapted : FirTalos.function sm ResidentNatArithmetic.mulGenericFunction = .ok fn) :
    fn.body = mulGenericBodyProg validateIdx countIdx makeNatIdx bigAllocIdx ++
      FirTalos.functionTerminal sm ResidentNatArithmetic.mulGenericFunction ∧
    fn.params.length = 2 ∧ fn.locals.length = 34 ∧ fn.results.length = 1 := by
  set f := ResidentNatArithmetic.mulGenericFunction
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapted
  have hFVars :
      let fv := f.params.toList ++ f.locals.toList
      FirTalos.findFVar? fv a = some 0 ∧ FirTalos.findFVar? fv b = some 1 ∧
      FirTalos.findFVar? fv na = some 2 ∧ FirTalos.findFVar? fv nb = some 3 ∧
      FirTalos.findFVar? fv na32 = some 4 ∧ FirTalos.findFVar? fv nb32 = some 5 ∧
      FirTalos.findFVar? fv count = some 6 ∧ FirTalos.findFVar? fv capacity = some 7 ∧
      FirTalos.findFVar? fv nOut32 = some 8 ∧ FirTalos.findFVar? fv out = some 9 ∧
      FirTalos.findFVar? fv i = some 10 ∧ FirTalos.findFVar? fv iEnd = some 11 ∧
      FirTalos.findFVar? fv j = some 12 ∧ FirTalos.findFVar? fv k = some 13 ∧
      FirTalos.findFVar? fv x = some 14 ∧ FirTalos.findFVar? fv y = some 15 ∧
      FirTalos.findFVar? fv topA = some 16 ∧ FirTalos.findFVar? fv topB = some 17 ∧
      FirTalos.findFVar? fv a0 = some 18 ∧ FirTalos.findFVar? fv a1 = some 19 ∧
      FirTalos.findFVar? fv b0 = some 20 ∧ FirTalos.findFVar? fv b1 = some 21 ∧
      FirTalos.findFVar? fv p00 = some 22 ∧ FirTalos.findFVar? fv p01 = some 23 ∧
      FirTalos.findFVar? fv p10 = some 24 ∧ FirTalos.findFVar? fv p11 = some 25 ∧
      FirTalos.findFVar? fv mid = some 26 ∧ FirTalos.findFVar? fv lo64 = some 27 ∧
      FirTalos.findFVar? fv hi64 = some 28 ∧ FirTalos.findFVar? fv s1 = some 29 ∧
      FirTalos.findFVar? fv s2 = some 30 ∧ FirTalos.findFVar? fv accLo = some 31 ∧
      FirTalos.findFVar? fv accHi = some 32 ∧ FirTalos.findFVar? fv prod = some 33 ∧
      FirTalos.findFVar? fv newLo = some 34 ∧ FirTalos.findFVar? fv topNonzero = some 35 := by
    decide
  rcases hFVars with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩
  have hAddr : ∀ {lbls ptr idx pIdx iIdx shift},
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ptr = some pIdx →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) idx = some iIdx →
      FirTalos.instructions sm f lbls (address ptr idx shift) = .ok (mulAddrProg pIdx iIdx shift) := by
    intro lbls ptr idx pIdx iIdx shift hp hi
    simp [address, mulAddrProg, FirTalos.instructions, FirTalos.instruction, hp, hi,
      Bind.bind, Except.bind, pure, Except.pure]
  have hLoad : ∀ {lbls ptr idx dest pIdx iIdx dIdx},
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ptr = some pIdx →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) idx = some iIdx →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) dest = some dIdx →
      FirTalos.instructions sm f lbls (loadLimb64 ptr idx dest) = .ok (mulLoadLimb64Prog pIdx iIdx dIdx) := by
    intro lbls ptr idx dest pIdx iIdx dIdx hp hi hd
    have hE := instructions_append_exact (hAddr (lbls := none :: lbls) (shift := 3) hp hi)
      (by simp [FirTalos.instructions, FirTalos.instruction, hd, Bind.bind, Except.bind, pure, Except.pure] :
        FirTalos.instructions sm f (none :: lbls) [.i64Load .uint64 0, .localSet dest] =
          .ok [.load64 0, .localSet dIdx])
    simp [loadLimb64, mulLoadLimb64Prog, FirTalos.instructions, FirTalos.instruction, hp, hd, hE,
      Bind.bind, Except.bind, pure, Except.pure]
  have hDig : ∀ {lbls ptr idx dest pIdx iIdx dIdx},
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ptr = some pIdx →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) idx = some iIdx →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) dest = some dIdx →
      FirTalos.instructions sm f lbls (digit ptr idx dest) = .ok (mulDigitProg pIdx iIdx dIdx) := by
    intro lbls ptr idx dest pIdx iIdx dIdx hp hi hd
    have hE := instructions_append_exact (hAddr (lbls := none :: lbls) (shift := 2) hp hi)
      (by simp [FirTalos.instructions, FirTalos.instruction, hd, Bind.bind, Except.bind, pure, Except.pure] :
        FirTalos.instructions sm f (none :: lbls) [.i32Load .uint32 0, .localSet dest] =
          .ok [.load32 0, .localSet dIdx])
    simp [digit, set32, mulDigitProg, FirTalos.instructions, FirTalos.instruction, hp, hi, hd, hE,
      Bind.bind, Except.bind, pure, Except.pure]
  have h128 : ∀ {lbls}, FirTalos.instructions sm f lbls mul128Top = .ok mul128TopProg := by
    intro lbls
    have hA1 : FirTalos.instructions sm f lbls [
        .localGet topA, .i64Const .uint64 0xFFFFFFFF, .i64And, .localSet a0,
        .localGet topA, .i64Const .uint64 32, .i64ShrU, .localSet a1,
        .localGet topB, .i64Const .uint64 0xFFFFFFFF, .i64And, .localSet b0,
        .localGet topB, .i64Const .uint64 32, .i64ShrU, .localSet b1,
        .localGet a0, .localGet b0, .i64Mul, .localSet p00,
        .localGet a0, .localGet b1, .i64Mul, .localSet p01] =
        .ok [.localGet 16, .constI64 0xFFFFFFFF, .andI64, .localSet 18,
             .localGet 16, .constI64 32, .shrUI64, .localSet 19,
             .localGet 17, .constI64 0xFFFFFFFF, .andI64, .localSet 20,
             .localGet 17, .constI64 32, .shrUI64, .localSet 21,
             .localGet 18, .localGet 20, .mulI64, .localSet 22,
             .localGet 18, .localGet 21, .mulI64, .localSet 23] := by
      simp [FirTalos.instructions, FirTalos.instruction, h16, h17, h18, h19, h20, h21, h22, h23,
        Bind.bind, Except.bind, pure, Except.pure]
    have hA2 : FirTalos.instructions sm f lbls [
        .localGet a1, .localGet b0, .i64Mul, .localSet p10,
        .localGet a1, .localGet b1, .i64Mul, .localSet p11,
        .localGet p00, .i64Const .uint64 32, .i64ShrU,
        .localGet p01, .i64Const .uint64 0xFFFFFFFF, .i64And, .i64Add,
        .localGet p10, .i64Const .uint64 0xFFFFFFFF, .i64And, .i64Add, .localSet mid] =
        .ok [.localGet 19, .localGet 20, .mulI64, .localSet 24,
             .localGet 19, .localGet 21, .mulI64, .localSet 25,
             .localGet 22, .constI64 32, .shrUI64,
             .localGet 23, .constI64 0xFFFFFFFF, .andI64, .addI64,
             .localGet 24, .constI64 0xFFFFFFFF, .andI64, .addI64, .localSet 26] := by
      simp [FirTalos.instructions, FirTalos.instruction, h19, h20, h21, h22, h23, h24, h25, h26,
        Bind.bind, Except.bind, pure, Except.pure]
    have hA3 : FirTalos.instructions sm f lbls [
        .localGet p00, .i64Const .uint64 0xFFFFFFFF, .i64And,
        .localGet mid, .i64Const .uint64 32, .i64Shl, .i64Or, .localSet lo64,
        .localGet p11,
        .localGet p01, .i64Const .uint64 32, .i64ShrU, .i64Add,
        .localGet p10, .i64Const .uint64 32, .i64ShrU, .i64Add,
        .localGet mid, .i64Const .uint64 32, .i64ShrU, .i64Add, .localSet hi64] =
        .ok [.localGet 22, .constI64 0xFFFFFFFF, .andI64,
             .localGet 26, .constI64 32, .shlI64, .orI64, .localSet 27,
             .localGet 25,
             .localGet 23, .constI64 32, .shrUI64, .addI64,
             .localGet 24, .constI64 32, .shrUI64, .addI64,
             .localGet 26, .constI64 32, .shrUI64, .addI64, .localSet 28] := by
      simp [FirTalos.instructions, FirTalos.instruction, h22, h23, h24, h25, h26, h27, h28,
        Bind.bind, Except.bind, pure, Except.pure]
    exact instructions_append_exact (instructions_append_exact hA1 hA2) hA3
  have hAllocI : ∀ {lbls}, FirTalos.instructions sm f lbls (allocate count out) =
      .ok (mulAllocProg 6 9 bigAllocIdx) := by
    intro lbls
    simp [allocate, mulAllocProg, FirTalos.instructions, FirTalos.instruction, h6, h9, hAlloc,
      Bind.bind, Except.bind, pure, Except.pure]
  have hCopy : ∀ {lbls unit other uIdx oIdx} (loopLbl doneLbl : Lean.FVarId),
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) unit = some uIdx →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) other = some oIdx →
      loopLbl.name ≠ doneLbl.name →
      FirTalos.instructions sm f lbls (copyOtherIfOne unit other loopLbl doneLbl) =
        .ok (mulCopyOtherIfOneProg uIdx oIdx countIdx bigAllocIdx) := by
    intro lbls unit other uIdx oIdx loopLbl doneLbl hu ho hNe
    have hLoopBody : FirTalos.instructions sm f (some loopLbl :: some doneLbl :: none :: none :: lbls)
        ([.localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] ++
          address out i 3 ++ address other i 3 ++ [.i64Load .uint64 0, .i64Store .uint64 0] ++
          advance i ++ [.br loopLbl]) =
        .ok ([.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
          mulAddrProg 9 10 3 ++ mulAddrProg oIdx 10 3 ++
          [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0]) := by
      have hBrDone : FirTalos.findLabel? (none :: some loopLbl :: some doneLbl :: none :: none :: lbls) doneLbl = some 2 := by
        simp [FirTalos.findLabel?, hNe]
      have hBrLoop : FirTalos.findLabel? (some loopLbl :: some doneLbl :: none :: none :: lbls) loopLbl = some 0 := by
        simp [FirTalos.findLabel?]
      have h1' : FirTalos.instructions sm f (some loopLbl :: some doneLbl :: none :: none :: lbls)
          [.localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] =
          .ok [.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] := by
        simp [FirTalos.instructions, FirTalos.instruction, h10, h6, hBrDone,
          Bind.bind, Except.bind, pure, Except.pure]
      have h2' : FirTalos.instructions sm f (some loopLbl :: some doneLbl :: none :: none :: lbls)
          ([.i64Load .uint64 0, .i64Store .uint64 0] ++ advance i ++ [.br loopLbl]) =
          .ok [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0] := by
        simp [advance, FirTalos.instructions, FirTalos.instruction, h10, hBrLoop,
          Bind.bind, Except.bind, pure, Except.pure]
      have hAll := instructions_append_exact
        (instructions_append_exact (instructions_append_exact h1' (hAddr (shift := 3) h9 h10))
          (hAddr (shift := 3) ho h10)) h2'
      simpa [List.append_assoc] using hAll
    have hBlk : FirTalos.instructions sm f (none :: none :: lbls)
        [.block doneLbl [.loop loopLbl ([.localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] ++
          address out i 3 ++ address other i 3 ++ [.i64Load .uint64 0, .i64Store .uint64 0] ++
          advance i ++ [.br loopLbl])]] =
        .ok [.block 0 0 [.loop 0 0 ([.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
          mulAddrProg 9 10 3 ++ mulAddrProg oIdx 10 3 ++
          [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0])]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hLoopBody, Bind.bind, Except.bind, pure, Except.pure]
    have hElseBody : FirTalos.instructions sm f (none :: none :: lbls)
        ([.localGet other, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet count] ++
          allocate count out ++ set32 i 0 ++ [
          .block doneLbl [.loop loopLbl ([.localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] ++
            address out i 3 ++ address other i 3 ++ [.i64Load .uint64 0, .i64Store .uint64 0] ++
            advance i ++ [.br loopLbl])],
          .localGet out] ++ asObject ++ [.ret]) =
        .ok ([.localGet oIdx, .call countIdx, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
          [.const 0, .localSet 10,
           .block 0 0 [.loop 0 0 ([.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
             mulAddrProg 9 10 3 ++ mulAddrProg oIdx 10 3 ++
             [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0])],
           .localGet 9] ++ mulAsObjectProg ++ [.ret]) := by
      have hp1 : FirTalos.instructions sm f (none :: none :: lbls)
          [.localGet other, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet count] =
          .ok [.localGet oIdx, .call countIdx, .localSet 6] := by
        simp [FirTalos.instructions, FirTalos.instruction, ho, hCnt, h6, Bind.bind, Except.bind, pure, Except.pure]
      have hp2 : FirTalos.instructions sm f (none :: none :: lbls) (set32 i 0) =
          .ok [.const 0, .localSet 10] := by
        simp [set32, FirTalos.instructions, FirTalos.instruction, h10, Bind.bind, Except.bind, pure, Except.pure]
      have hp4 : FirTalos.instructions sm f (none :: none :: lbls) ([.localGet out] ++ asObject ++ [.ret]) =
          .ok ([.localGet 9] ++ mulAsObjectProg ++ [.ret]) := by
        simp [asObject, mulAsObjectProg, FirTalos.instructions, FirTalos.instruction, h9,
          Bind.bind, Except.bind, pure, Except.pure]
      have hAll := instructions_append_exact (instructions_append_exact
        (instructions_append_exact (instructions_append_exact hp1 hAllocI) hp2) hBlk) hp4
      simpa [List.append_assoc] using hAll
    have hInnerIf : FirTalos.instructions sm f (none :: lbls)
        [.localGet other, .i32Const .uint32 1, .i32And,
         .ifElse [.localGet other, .ret]
           ([.localGet other, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet count] ++
            allocate count out ++ set32 i 0 ++ [
            .block doneLbl [.loop loopLbl ([.localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] ++
              address out i 3 ++ address other i 3 ++ [.i64Load .uint64 0, .i64Store .uint64 0] ++
              advance i ++ [.br loopLbl])],
            .localGet out] ++ asObject ++ [.ret])] =
        .ok [.localGet oIdx, .const 1, .and,
             .iff 0 0 [.localGet oIdx, .ret]
               ([.localGet oIdx, .call countIdx, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
                [.const 0, .localSet 10,
                 .block 0 0 [.loop 0 0 ([.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
                   mulAddrProg 9 10 3 ++ mulAddrProg oIdx 10 3 ++
                   [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0])],
                 .localGet 9] ++ mulAsObjectProg ++ [.ret])] := by
      have hPre1 : FirTalos.instructions sm f (none :: lbls) [.localGet other, .i32Const .uint32 1, .i32And] =
          .ok [.localGet oIdx, .const 1, .and] := by
        simp [FirTalos.instructions, FirTalos.instruction, ho, Bind.bind, Except.bind, pure, Except.pure]
      have hRetO : FirTalos.instructions sm f (none :: none :: lbls) [.localGet other, .ret] =
          .ok [.localGet oIdx, .ret] := by
        simp [FirTalos.instructions, FirTalos.instruction, ho, Bind.bind, Except.bind, pure, Except.pure]
      have hIf1 : FirTalos.instructions sm f (none :: lbls)
          [.ifElse [.localGet other, .ret]
            ([.localGet other, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet count] ++
             allocate count out ++ set32 i 0 ++ [
             .block doneLbl [.loop loopLbl ([.localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] ++
               address out i 3 ++ address other i 3 ++ [.i64Load .uint64 0, .i64Store .uint64 0] ++
               advance i ++ [.br loopLbl])],
             .localGet out] ++ asObject ++ [.ret])] =
          .ok [.iff 0 0 [.localGet oIdx, .ret]
                ([.localGet oIdx, .call countIdx, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
                 [.const 0, .localSet 10,
                  .block 0 0 [.loop 0 0 ([.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
                    mulAddrProg 9 10 3 ++ mulAddrProg oIdx 10 3 ++
                    [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0])],
                  .localGet 9] ++ mulAsObjectProg ++ [.ret])] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hRetO, hElseBody,
          Bind.bind, Except.bind, pure, Except.pure]
      exact instructions_append_exact hPre1 hIf1
    unfold copyOtherIfOne mulCopyOtherIfOneProg
    have hPre0 : FirTalos.instructions sm f lbls [.localGet unit, .i32Const .tobject 3, .i32Eq] =
        .ok [.localGet uIdx, .const 3, .eq] := by
      simp [FirTalos.instructions, FirTalos.instruction, hu, Bind.bind, Except.bind, pure, Except.pure]
    have hNil0 : FirTalos.instructions sm f (none :: lbls) [] = .ok [] := by
      simp [FirTalos.instructions, pure, Except.pure]
    have hIf0 : FirTalos.instructions sm f lbls
        [.ifElse [.localGet other, .i32Const .uint32 1, .i32And,
          .ifElse [.localGet other, .ret]
            ([.localGet other, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet count] ++
             allocate count out ++ set32 i 0 ++ [
             .block doneLbl [.loop loopLbl ([.localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] ++
               address out i 3 ++ address other i 3 ++ [.i64Load .uint64 0, .i64Store .uint64 0] ++
               advance i ++ [.br loopLbl])],
             .localGet out] ++ asObject ++ [.ret])] []] =
        .ok [.iff 0 0 [.localGet oIdx, .const 1, .and,
          .iff 0 0 [.localGet oIdx, .ret]
            ([.localGet oIdx, .call countIdx, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
             [.const 0, .localSet 10,
              .block 0 0 [.loop 0 0 ([.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
                mulAddrProg 9 10 3 ++ mulAddrProg oIdx 10 3 ++
                [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0])],
              .localGet 9] ++ mulAsObjectProg ++ [.ret])] []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hInnerIf, hNil0,
        Bind.bind, Except.bind, pure, Except.pure]
    exact instructions_append_exact hPre0 hIf0
  have hOneByOne : FirTalos.instructions sm f [] oneByOnePath = .ok (mulOneByOneProg makeNatIdx bigAllocIdx) := by
    have hThen : FirTalos.instructions sm f [none]
        (set32 k 0 ++ loadLimb64 a k topA ++ loadLimb64 b k topB ++ mul128Top ++ [
          .localGet hi64, .i64Eqz,
          .ifElse ([.localGet lo64, .i32WrapI64 .uint32,
            .localGet lo64, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
            .call (.declaration ResidentNumeric.makeNaturalName)] ++ asObject ++ [.ret])
            (set32 count 2 ++ allocate count out ++ [
              .localGet out, .localGet lo64, .i64Store .uint64 (UInt32.ofNat headerBytes),
              .localGet out, .localGet hi64, .i64Store .uint64 (UInt32.ofNat (headerBytes + 8)),
              .localGet out] ++ asObject ++ [.ret])]) =
        .ok ([.const 0, .localSet 13] ++ mulLoadLimb64Prog 0 13 16 ++ mulLoadLimb64Prog 1 13 17 ++ mul128TopProg ++ [
          .localGet 28, .eqzI64,
          .iff 0 0
            ([.localGet 27, .wrapI64, .localGet 27, .constI64 32, .shrUI64, .wrapI64,
              .call makeNatIdx] ++ mulAsObjectProg ++ [.ret])
            ([.const 2, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
             [.localGet 9, .localGet 27, .store64 (UInt32.ofNat headerBytes),
              .localGet 9, .localGet 28, .store64 (UInt32.ofNat (headerBytes + 8)),
              .localGet 9] ++ mulAsObjectProg ++ [.ret])]) := by
      have hp1 : FirTalos.instructions sm f [none] (set32 k 0) = .ok [.const 0, .localSet 13] := by
        simp [set32, FirTalos.instructions, FirTalos.instruction, h13, Bind.bind, Except.bind, pure, Except.pure]
      have hpThenIn : FirTalos.instructions sm f [none, none]
          ([.localGet lo64, .i32WrapI64 .uint32,
            .localGet lo64, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
            .call (.declaration ResidentNumeric.makeNaturalName)] ++ asObject ++ [.ret]) =
          .ok ([.localGet 27, .wrapI64, .localGet 27, .constI64 32, .shrUI64, .wrapI64,
            .call makeNatIdx] ++ mulAsObjectProg ++ [.ret]) := by
        simp [asObject, mulAsObjectProg, FirTalos.instructions, FirTalos.instruction,
          h27, hMake, Bind.bind, Except.bind, pure, Except.pure]
      have hpElse : FirTalos.instructions sm f [none, none]
          (set32 count 2 ++ allocate count out ++ [
            .localGet out, .localGet lo64, .i64Store .uint64 (UInt32.ofNat headerBytes),
            .localGet out, .localGet hi64, .i64Store .uint64 (UInt32.ofNat (headerBytes + 8)),
            .localGet out] ++ asObject ++ [.ret]) =
          .ok ([.const 2, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
            [.localGet 9, .localGet 27, .store64 (UInt32.ofNat headerBytes),
             .localGet 9, .localGet 28, .store64 (UInt32.ofNat (headerBytes + 8)),
             .localGet 9] ++ mulAsObjectProg ++ [.ret]) := by
        have ha : FirTalos.instructions sm f [none, none] (set32 count 2) = .ok [.const 2, .localSet 6] := by
          simp [set32, FirTalos.instructions, FirTalos.instruction, h6, Bind.bind, Except.bind, pure, Except.pure]
        have hc : FirTalos.instructions sm f [none, none]
            ([.localGet out, .localGet lo64, .i64Store .uint64 (UInt32.ofNat headerBytes),
              .localGet out, .localGet hi64, .i64Store .uint64 (UInt32.ofNat (headerBytes + 8)),
              .localGet out] ++ asObject ++ [.ret]) =
            .ok ([.localGet 9, .localGet 27, .store64 (UInt32.ofNat headerBytes),
              .localGet 9, .localGet 28, .store64 (UInt32.ofNat (headerBytes + 8)),
              .localGet 9] ++ mulAsObjectProg ++ [.ret]) := by
          simp [asObject, mulAsObjectProg, FirTalos.instructions, FirTalos.instruction,
            h9, h27, h28, Bind.bind, Except.bind, pure, Except.pure]
        have hAll := instructions_append_exact (instructions_append_exact ha hAllocI) hc
        simpa [List.append_assoc] using hAll
      have hpTailPre : FirTalos.instructions sm f [none] [.localGet hi64, .i64Eqz] =
          .ok [.localGet 28, .eqzI64] := by
        simp [FirTalos.instructions, FirTalos.instruction, h28, Bind.bind, Except.bind, pure, Except.pure]
      have hpTailIf : FirTalos.instructions sm f [none] [
          .ifElse ([.localGet lo64, .i32WrapI64 .uint32,
            .localGet lo64, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
            .call (.declaration ResidentNumeric.makeNaturalName)] ++ asObject ++ [.ret])
            (set32 count 2 ++ allocate count out ++ [
              .localGet out, .localGet lo64, .i64Store .uint64 (UInt32.ofNat headerBytes),
              .localGet out, .localGet hi64, .i64Store .uint64 (UInt32.ofNat (headerBytes + 8)),
              .localGet out] ++ asObject ++ [.ret])] =
          .ok [.iff 0 0
              ([.localGet 27, .wrapI64, .localGet 27, .constI64 32, .shrUI64, .wrapI64,
                .call makeNatIdx] ++ mulAsObjectProg ++ [.ret])
              ([.const 2, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
               [.localGet 9, .localGet 27, .store64 (UInt32.ofNat headerBytes),
                .localGet 9, .localGet 28, .store64 (UInt32.ofNat (headerBytes + 8)),
                .localGet 9] ++ mulAsObjectProg ++ [.ret])] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hpThenIn, hpElse,
          Bind.bind, Except.bind, pure, Except.pure]
      exact instructions_append_exact (instructions_append_exact (instructions_append_exact
        (instructions_append_exact hp1 (hLoad h0 h13 h16)) (hLoad h1 h13 h17)) h128)
        (instructions_append_exact hpTailPre hpTailIf)
    unfold oneByOnePath mulOneByOneProg
    have hCond : FirTalos.instructions sm f []
        [.localGet na, .i32Const .uint32 1, .i32Eq,
         .localGet nb, .i32Const .uint32 1, .i32Eq, .i32And] =
        .ok [.localGet 2, .const 1, .eq, .localGet 3, .const 1, .eq, .and] := by
      simp [FirTalos.instructions, FirTalos.instruction, h2, h3, Bind.bind, Except.bind, pure, Except.pure]
    have hNil : FirTalos.instructions sm f [none] [] = .ok [] := by
      simp [FirTalos.instructions, pure, Except.pure]
    have hIf : FirTalos.instructions sm f [] [
        .ifElse (set32 k 0 ++ loadLimb64 a k topA ++ loadLimb64 b k topB ++ mul128Top ++ [
          .localGet hi64, .i64Eqz,
          .ifElse ([.localGet lo64, .i32WrapI64 .uint32,
            .localGet lo64, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
            .call (.declaration ResidentNumeric.makeNaturalName)] ++ asObject ++ [.ret])
            (set32 count 2 ++ allocate count out ++ [
              .localGet out, .localGet lo64, .i64Store .uint64 (UInt32.ofNat headerBytes),
              .localGet out, .localGet hi64, .i64Store .uint64 (UInt32.ofNat (headerBytes + 8)),
              .localGet out] ++ asObject ++ [.ret])]) []] =
        .ok [.iff 0 0 ([.const 0, .localSet 13] ++ mulLoadLimb64Prog 0 13 16 ++ mulLoadLimb64Prog 1 13 17 ++ mul128TopProg ++ [
          .localGet 28, .eqzI64,
          .iff 0 0
            ([.localGet 27, .wrapI64, .localGet 27, .constI64 32, .shrUI64, .wrapI64,
              .call makeNatIdx] ++ mulAsObjectProg ++ [.ret])
            ([.const 2, .localSet 6] ++ mulAllocProg 6 9 bigAllocIdx ++
             [.localGet 9, .localGet 27, .store64 (UInt32.ofNat headerBytes),
              .localGet 9, .localGet 28, .store64 (UInt32.ofNat (headerBytes + 8)),
              .localGet 9] ++ mulAsObjectProg ++ [.ret])]) []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hThen, hNil,
        Bind.bind, Except.bind, pure, Except.pure]
    exact instructions_append_exact hCond hIf
  have hComba : ∀ {lbls writeOut} (outerLbl doneOuter innerLbl doneInner : Lean.FVarId),
      outerLbl.name ≠ doneOuter.name → innerLbl.name ≠ doneInner.name →
      FirTalos.instructions sm f lbls (combaPass writeOut outerLbl doneOuter innerLbl doneInner) =
        .ok (mulCombaPassProg writeOut) := by
    intro lbls writeOut outerLbl doneOuter innerLbl doneInner hNeO hNeI
    have hInnerBody : FirTalos.instructions sm f
        (some innerLbl :: some doneInner :: some outerLbl :: some doneOuter :: lbls)
        ([.localGet i, .localGet iEnd, .i32GeU, .ifElse [.br doneInner] [],
          .localGet k, .localGet i, .i32Sub, .localSet j] ++
          digit a i x ++ digit b j y ++ [
          .localGet x, .i64ExtendI32U .uint64, .localGet y, .i64ExtendI32U .uint64, .i64Mul, .localSet prod,
          .localGet accLo, .localGet prod, .i64Add, .localSet newLo,
          .localGet newLo, .localGet accLo, .i64LtU,
          .ifElse [.localGet accHi, .i64Const .uint64 1, .i64Add, .localSet accHi] [],
          .localGet newLo, .localSet accLo] ++ advance i ++ [.br innerLbl]) =
        .ok mulCombaInnerBodyProg := by
      have hBrDI : FirTalos.findLabel?
          (none :: some innerLbl :: some doneInner :: some outerLbl :: some doneOuter :: lbls)
          doneInner = some 2 := by simp [FirTalos.findLabel?, hNeI]
      have hBrIL : FirTalos.findLabel?
          (some innerLbl :: some doneInner :: some outerLbl :: some doneOuter :: lbls)
          innerLbl = some 0 := by simp [FirTalos.findLabel?]
      have hp1 : FirTalos.instructions sm f
          (some innerLbl :: some doneInner :: some outerLbl :: some doneOuter :: lbls)
          [.localGet i, .localGet iEnd, .i32GeU, .ifElse [.br doneInner] [],
           .localGet k, .localGet i, .i32Sub, .localSet j] =
          .ok [.localGet 10, .localGet 11, .geU, .iff 0 0 [.br 2] [],
               .localGet 13, .localGet 10, .sub, .localSet 12] := by
        simp [FirTalos.instructions, FirTalos.instruction, h10, h11, h12, h13, hBrDI,
          Bind.bind, Except.bind, pure, Except.pure]
      have hp4 : FirTalos.instructions sm f
          (some innerLbl :: some doneInner :: some outerLbl :: some doneOuter :: lbls)
          ([.localGet x, .i64ExtendI32U .uint64, .localGet y, .i64ExtendI32U .uint64, .i64Mul, .localSet prod,
            .localGet accLo, .localGet prod, .i64Add, .localSet newLo,
            .localGet newLo, .localGet accLo, .i64LtU,
            .ifElse [.localGet accHi, .i64Const .uint64 1, .i64Add, .localSet accHi] [],
            .localGet newLo, .localSet accLo] ++ advance i ++ [.br innerLbl]) =
          .ok [.localGet 14, .extendUI32, .localGet 15, .extendUI32, .mulI64, .localSet 33,
               .localGet 31, .localGet 33, .addI64, .localSet 34,
               .localGet 34, .localGet 31, .ltUI64,
               .iff 0 0 [.localGet 32, .constI64 1, .addI64, .localSet 32] [],
               .localGet 34, .localSet 31,
               .localGet 10, .const 1, .add, .localSet 10, .br 0] := by
        simp [advance, FirTalos.instructions, FirTalos.instruction, h10, h14, h15, h31, h32, h33, h34, hBrIL,
          Bind.bind, Except.bind, pure, Except.pure]
      have hAll := instructions_append_exact (instructions_append_exact (instructions_append_exact hp1
        (hDig h0 h10 h14)) (hDig h1 h12 h15)) hp4
      simpa [mulCombaInnerBodyProg, List.append_assoc] using hAll
    have hInnerBlk : FirTalos.instructions sm f (some outerLbl :: some doneOuter :: lbls)
        [.block doneInner [.loop innerLbl ([.localGet i, .localGet iEnd, .i32GeU, .ifElse [.br doneInner] [],
          .localGet k, .localGet i, .i32Sub, .localSet j] ++ digit a i x ++ digit b j y ++ [
          .localGet x, .i64ExtendI32U .uint64, .localGet y, .i64ExtendI32U .uint64, .i64Mul, .localSet prod,
          .localGet accLo, .localGet prod, .i64Add, .localSet newLo,
          .localGet newLo, .localGet accLo, .i64LtU,
          .ifElse [.localGet accHi, .i64Const .uint64 1, .i64Add, .localSet accHi] [],
          .localGet newLo, .localSet accLo] ++ advance i ++ [.br innerLbl])]] =
        .ok [.block 0 0 [.loop 0 0 mulCombaInnerBodyProg]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hInnerBody,
        Bind.bind, Except.bind, pure, Except.pure]
    have hOuterBody : FirTalos.instructions sm f (some outerLbl :: some doneOuter :: lbls)
        (([.localGet k, .localGet nOut32, .i32Eq, .ifElse [.br doneOuter] [],
           .localGet k, .localGet nb32, .i32LtU,
           .ifElse (set32 i 0) [.localGet k, .localGet nb32, .i32Sub, .i32Const .uint32 1, .i32Add, .localSet i],
           .localGet k, .i32Const .uint32 1, .i32Add, .localSet iEnd,
           .localGet na32, .localGet iEnd, .i32LtU, .ifElse [.localGet na32, .localSet iEnd] [],
           .block doneInner [.loop innerLbl ([.localGet i, .localGet iEnd, .i32GeU, .ifElse [.br doneInner] [],
             .localGet k, .localGet i, .i32Sub, .localSet j] ++ digit a i x ++ digit b j y ++ [
             .localGet x, .i64ExtendI32U .uint64, .localGet y, .i64ExtendI32U .uint64, .i64Mul, .localSet prod,
             .localGet accLo, .localGet prod, .i64Add, .localSet newLo,
             .localGet newLo, .localGet accLo, .i64LtU,
             .ifElse [.localGet accHi, .i64Const .uint64 1, .i64Add, .localSet accHi] [],
             .localGet newLo, .localSet accLo] ++ advance i ++ [.br innerLbl])]] ++
          (if writeOut then address out k 2 ++ [.localGet accLo, .i32WrapI64 .uint32, .i32Store .uint32 0]
           else [.localGet k, .localGet nOut32, .i32Const .uint32 2, .i32Sub, .i32GeU,
                 .ifElse [.localGet accLo, .i32WrapI64 .uint32, .ifElse (set32 topNonzero 1) []] []])) ++
          ([.localGet accLo, .i64Const .uint64 32, .i64ShrU,
            .localGet accHi, .i64Const .uint64 32, .i64Shl, .i64Or, .localSet accLo,
            .localGet accHi, .i64Const .uint64 32, .i64ShrU, .localSet accHi] ++ advance k ++ [.br outerLbl])) =
        .ok (mulCombaOuterBodyProg writeOut) := by
      have hBrDO : FirTalos.findLabel? (none :: some outerLbl :: some doneOuter :: lbls) doneOuter = some 2 := by
        simp [FirTalos.findLabel?, hNeO]
      have hBrOL : FirTalos.findLabel? (some outerLbl :: some doneOuter :: lbls) outerLbl = some 0 := by
        simp [FirTalos.findLabel?]
      have hp1a : FirTalos.instructions sm f (some outerLbl :: some doneOuter :: lbls)
          [.localGet k, .localGet nOut32, .i32Eq, .ifElse [.br doneOuter] [],
           .localGet k, .localGet nb32, .i32LtU,
           .ifElse (set32 i 0) [.localGet k, .localGet nb32, .i32Sub, .i32Const .uint32 1, .i32Add, .localSet i],
           .localGet k, .i32Const .uint32 1, .i32Add, .localSet iEnd,
           .localGet na32, .localGet iEnd, .i32LtU, .ifElse [.localGet na32, .localSet iEnd] []] =
          .ok [.localGet 13, .localGet 8, .eq, .iff 0 0 [.br 2] [],
               .localGet 13, .localGet 5, .ltU,
               .iff 0 0 [.const 0, .localSet 10]
                 [.localGet 13, .localGet 5, .sub, .const 1, .add, .localSet 10],
               .localGet 13, .const 1, .add, .localSet 11,
               .localGet 4, .localGet 11, .ltU, .iff 0 0 [.localGet 4, .localSet 11] []] := by
        simp [set32, FirTalos.instructions, FirTalos.instruction,
          h4, h5, h8, h10, h11, h13, hBrDO, Bind.bind, Except.bind, pure, Except.pure]
      have hp1 := instructions_append_exact hp1a hInnerBlk
      have hp2 : FirTalos.instructions sm f (some outerLbl :: some doneOuter :: lbls)
          (if writeOut then address out k 2 ++ [.localGet accLo, .i32WrapI64 .uint32, .i32Store .uint32 0]
           else [.localGet k, .localGet nOut32, .i32Const .uint32 2, .i32Sub, .i32GeU,
                 .ifElse [.localGet accLo, .i32WrapI64 .uint32, .ifElse (set32 topNonzero 1) []] []]) =
          .ok (if writeOut then mulAddrProg 9 13 2 ++ [.localGet 31, .wrapI64, .store32 0]
               else [.localGet 13, .localGet 8, .const 2, .sub, .geU,
                     .iff 0 0 [.localGet 31, .wrapI64, .iff 0 0 [.const 1, .localSet 35] []] []]) := by
        cases writeOut
        · simp [set32, FirTalos.instructions, FirTalos.instruction, h8, h13, h31, h35,
            Bind.bind, Except.bind, pure, Except.pure]
        · exact instructions_append_exact (hAddr h9 h13)
            (by simp [FirTalos.instructions, FirTalos.instruction, h31, Bind.bind, Except.bind, pure, Except.pure])
      have hp3 : FirTalos.instructions sm f (some outerLbl :: some doneOuter :: lbls)
          ([.localGet accLo, .i64Const .uint64 32, .i64ShrU,
            .localGet accHi, .i64Const .uint64 32, .i64Shl, .i64Or, .localSet accLo,
            .localGet accHi, .i64Const .uint64 32, .i64ShrU, .localSet accHi] ++ advance k ++ [.br outerLbl]) =
          .ok [.localGet 31, .constI64 32, .shrUI64,
               .localGet 32, .constI64 32, .shlI64, .orI64, .localSet 31,
               .localGet 32, .constI64 32, .shrUI64, .localSet 32,
               .localGet 13, .const 1, .add, .localSet 13, .br 0] := by
        simp [advance, FirTalos.instructions, FirTalos.instruction, h13, h31, h32, hBrOL,
          Bind.bind, Except.bind, pure, Except.pure]
      have hAll := instructions_append_exact (instructions_append_exact hp1 hp2) hp3
      simpa [mulCombaOuterBodyProg, List.append_assoc] using hAll
    have hOuterBlk : FirTalos.instructions sm f lbls
        [.block doneOuter [.loop outerLbl
          (([.localGet k, .localGet nOut32, .i32Eq, .ifElse [.br doneOuter] [],
             .localGet k, .localGet nb32, .i32LtU,
             .ifElse (set32 i 0) [.localGet k, .localGet nb32, .i32Sub, .i32Const .uint32 1, .i32Add, .localSet i],
             .localGet k, .i32Const .uint32 1, .i32Add, .localSet iEnd,
             .localGet na32, .localGet iEnd, .i32LtU, .ifElse [.localGet na32, .localSet iEnd] [],
             .block doneInner [.loop innerLbl ([.localGet i, .localGet iEnd, .i32GeU, .ifElse [.br doneInner] [],
               .localGet k, .localGet i, .i32Sub, .localSet j] ++ digit a i x ++ digit b j y ++ [
               .localGet x, .i64ExtendI32U .uint64, .localGet y, .i64ExtendI32U .uint64, .i64Mul, .localSet prod,
               .localGet accLo, .localGet prod, .i64Add, .localSet newLo,
               .localGet newLo, .localGet accLo, .i64LtU,
               .ifElse [.localGet accHi, .i64Const .uint64 1, .i64Add, .localSet accHi] [],
               .localGet newLo, .localSet accLo] ++ advance i ++ [.br innerLbl])]] ++
            (if writeOut then address out k 2 ++ [.localGet accLo, .i32WrapI64 .uint32, .i32Store .uint32 0]
             else [.localGet k, .localGet nOut32, .i32Const .uint32 2, .i32Sub, .i32GeU,
                   .ifElse [.localGet accLo, .i32WrapI64 .uint32, .ifElse (set32 topNonzero 1) []] []])) ++
            ([.localGet accLo, .i64Const .uint64 32, .i64ShrU,
              .localGet accHi, .i64Const .uint64 32, .i64Shl, .i64Or, .localSet accLo,
              .localGet accHi, .i64Const .uint64 32, .i64ShrU, .localSet accHi] ++ advance k ++ [.br outerLbl]))]] =
        .ok [.block 0 0 [.loop 0 0 (mulCombaOuterBodyProg writeOut)]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hOuterBody,
        Bind.bind, Except.bind, pure, Except.pure]
    have hInit : FirTalos.instructions sm f lbls
        ([.i64Const .uint64 0, .localSet accLo, .i64Const .uint64 0, .localSet accHi] ++
          (if writeOut then [] else set32 topNonzero 0) ++ set32 k 0) =
        .ok ([.constI64 0, .localSet 31, .constI64 0, .localSet 32] ++
          (if writeOut then [] else [.const 0, .localSet 35]) ++ [.const 0, .localSet 13]) := by
      cases writeOut <;>
        simp [set32, FirTalos.instructions, FirTalos.instruction, h13, h31, h32, h35,
          Bind.bind, Except.bind, pure, Except.pure]
    unfold combaPass mulCombaPassProg
    have hAll := instructions_append_exact hInit hOuterBlk
    simpa [List.append_assoc] using hAll
  have hDet : FirTalos.instructions sm f [] determineExactCount = .ok mulDetermineExactCountProg := by
    have hDry := hComba (lbls := [none, none]) (writeOut := false)
      dryColLoop doneDryCol dryInnerLoop doneDryInner (by decide) (by decide)
    have hp1 : FirTalos.instructions sm f [] [.localGet na, .i32Const .uint32 1, .i32Sub, .localSet k] =
        .ok [.localGet 2, .const 1, .sub, .localSet 13] := by
      simp [FirTalos.instructions, FirTalos.instruction, h2, h13, Bind.bind, Except.bind, pure, Except.pure]
    have hp3 : FirTalos.instructions sm f [] [.localGet nb, .i32Const .uint32 1, .i32Sub, .localSet k] =
        .ok [.localGet 3, .const 1, .sub, .localSet 13] := by
      simp [FirTalos.instructions, FirTalos.instruction, h3, h13, Bind.bind, Except.bind, pure, Except.pure]
    have hDryBranch : FirTalos.instructions sm f [none, none]
        ([.localGet capacity, .i32Const .uint32 1, .i32Shl, .localSet nOut32] ++
          combaPass false dryColLoop doneDryCol dryInnerLoop doneDryInner ++ [
          .localGet topNonzero,
          .ifElse [.localGet capacity, .localSet count]
            [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]]) =
        .ok ([.localGet 7, .const 1, .shl, .localSet 8] ++ mulCombaPassProg false ++ [
          .localGet 35,
          .iff 0 0 [.localGet 7, .localSet 6] [.localGet 7, .const 1, .sub, .localSet 6]]) := by
      have ha : FirTalos.instructions sm f [none, none]
          [.localGet capacity, .i32Const .uint32 1, .i32Shl, .localSet nOut32] =
          .ok [.localGet 7, .const 1, .shl, .localSet 8] := by
        simp [FirTalos.instructions, FirTalos.instruction, h7, h8, Bind.bind, Except.bind, pure, Except.pure]
      have hc : FirTalos.instructions sm f [none, none]
          [.localGet topNonzero,
           .ifElse [.localGet capacity, .localSet count]
             [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]] =
          .ok [.localGet 35,
               .iff 0 0 [.localGet 7, .localSet 6] [.localGet 7, .const 1, .sub, .localSet 6]] := by
        simp [FirTalos.instructions, FirTalos.instruction, h6, h7, h35, Bind.bind, Except.bind, pure, Except.pure]
      exact instructions_append_exact (instructions_append_exact ha hDry) hc
    have hOvfPre : FirTalos.instructions sm f [none] [
        .localGet lo64, .localGet topA, .i64Add, .localSet s1,
        .localGet s1, .localGet topB, .i64Add, .localSet s2,
        .localGet s1, .localGet lo64, .i64LtU,
        .localGet s2, .localGet s1, .i64LtU, .i32Or] =
        .ok [.localGet 27, .localGet 16, .addI64, .localSet 29,
             .localGet 29, .localGet 17, .addI64, .localSet 30,
             .localGet 29, .localGet 27, .ltUI64,
             .localGet 30, .localGet 29, .ltUI64, .or] := by
      simp [FirTalos.instructions, FirTalos.instruction, h16, h17, h27, h29, h30,
        Bind.bind, Except.bind, pure, Except.pure]
    have hCapSub : FirTalos.instructions sm f [none, none]
        [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count] =
        .ok [.localGet 7, .const 1, .sub, .localSet 6] := by
      simp [FirTalos.instructions, FirTalos.instruction, h6, h7, Bind.bind, Except.bind, pure, Except.pure]
    have hOvfIf : FirTalos.instructions sm f [none] [
        .ifElse
          ([.localGet capacity, .i32Const .uint32 1, .i32Shl, .localSet nOut32] ++
            combaPass false dryColLoop doneDryCol dryInnerLoop doneDryInner ++ [
            .localGet topNonzero,
            .ifElse [.localGet capacity, .localSet count]
              [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]])
          [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]] =
        .ok [.iff 0 0
          ([.localGet 7, .const 1, .shl, .localSet 8] ++ mulCombaPassProg false ++ [
            .localGet 35,
            .iff 0 0 [.localGet 7, .localSet 6] [.localGet 7, .const 1, .sub, .localSet 6]])
          [.localGet 7, .const 1, .sub, .localSet 6]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hDryBranch, hCapSub,
        Bind.bind, Except.bind, pure, Except.pure]
    have hDetThen : FirTalos.instructions sm f [none] [
          .localGet lo64, .localGet topA, .i64Add, .localSet s1,
          .localGet s1, .localGet topB, .i64Add, .localSet s2,
          .localGet s1, .localGet lo64, .i64LtU,
          .localGet s2, .localGet s1, .i64LtU, .i32Or,
          .ifElse
            ([.localGet capacity, .i32Const .uint32 1, .i32Shl, .localSet nOut32] ++
              combaPass false dryColLoop doneDryCol dryInnerLoop doneDryInner ++ [
              .localGet topNonzero,
              .ifElse [.localGet capacity, .localSet count]
                [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]])
            [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]] =
        .ok [
          .localGet 27, .localGet 16, .addI64, .localSet 29,
          .localGet 29, .localGet 17, .addI64, .localSet 30,
          .localGet 29, .localGet 27, .ltUI64,
          .localGet 30, .localGet 29, .ltUI64, .or,
          .iff 0 0
            ([.localGet 7, .const 1, .shl, .localSet 8] ++ mulCombaPassProg false ++ [
              .localGet 35,
              .iff 0 0 [.localGet 7, .localSet 6] [.localGet 7, .const 1, .sub, .localSet 6]])
            [.localGet 7, .const 1, .sub, .localSet 6]] := by
      simpa only [List.cons_append, List.nil_append] using instructions_append_exact hOvfPre hOvfIf
    have hDetElse : FirTalos.instructions sm f [none] [.localGet capacity, .localSet count] =
        .ok [.localGet 7, .localSet 6] := by
      simp [FirTalos.instructions, FirTalos.instruction, h6, h7, Bind.bind, Except.bind, pure, Except.pure]
    have hDetPre : FirTalos.instructions sm f [] [.localGet hi64, .i64Eqz] =
        .ok [.localGet 28, .eqzI64] := by
      simp [FirTalos.instructions, FirTalos.instruction, h28, Bind.bind, Except.bind, pure, Except.pure]
    have hDetIf : FirTalos.instructions sm f [] [
        .ifElse [
          .localGet lo64, .localGet topA, .i64Add, .localSet s1,
          .localGet s1, .localGet topB, .i64Add, .localSet s2,
          .localGet s1, .localGet lo64, .i64LtU,
          .localGet s2, .localGet s1, .i64LtU, .i32Or,
          .ifElse
            ([.localGet capacity, .i32Const .uint32 1, .i32Shl, .localSet nOut32] ++
              combaPass false dryColLoop doneDryCol dryInnerLoop doneDryInner ++ [
              .localGet topNonzero,
              .ifElse [.localGet capacity, .localSet count]
                [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]])
            [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]]
          [.localGet capacity, .localSet count]] =
        .ok [.iff 0 0 [
          .localGet 27, .localGet 16, .addI64, .localSet 29,
          .localGet 29, .localGet 17, .addI64, .localSet 30,
          .localGet 29, .localGet 27, .ltUI64,
          .localGet 30, .localGet 29, .ltUI64, .or,
          .iff 0 0
            ([.localGet 7, .const 1, .shl, .localSet 8] ++ mulCombaPassProg false ++ [
              .localGet 35,
              .iff 0 0 [.localGet 7, .localSet 6] [.localGet 7, .const 1, .sub, .localSet 6]])
            [.localGet 7, .const 1, .sub, .localSet 6]]
          [.localGet 7, .localSet 6]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hDetThen, hDetElse,
        Bind.bind, Except.bind, pure, Except.pure]
    exact instructions_append_exact (instructions_append_exact (instructions_append_exact
      (instructions_append_exact (instructions_append_exact hp1 (hLoad h0 h13 h16)) hp3)
      (hLoad h1 h13 h17)) h128) (instructions_append_exact hDetPre hDetIf)
  have hBodyInstrs : FirTalos.instructions sm f [] f.body =
      .ok (mulGenericBodyProg validateIdx countIdx makeNatIdx bigAllocIdx) := by
    have hPre : FirTalos.instructions sm f [] [
        .localGet a, .call (.declaration ResidentBigNumeric.validateNaturalName),
        .localGet b, .call (.declaration ResidentBigNumeric.validateNaturalName),
        .localGet a, .i32Const .tobject 1, .i32Eq,
        .localGet b, .i32Const .tobject 1, .i32Eq, .i32Or,
        .ifElse [.i32Const .tobject 1, .ret] []] =
        .ok [.localGet 0, .call validateIdx,
             .localGet 1, .call validateIdx,
             .localGet 0, .const 1, .eq, .localGet 1, .const 1, .eq, .or,
             .iff 0 0 [.const 1, .ret] []] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, h1, hVal,
        Bind.bind, Except.bind, pure, Except.pure]
    have hCnts : FirTalos.instructions sm f [] [
        .localGet a, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet na,
        .localGet b, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet nb] =
        .ok [.localGet 0, .call countIdx, .localSet 2, .localGet 1, .call countIdx, .localSet 3] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, hCnt,
        Bind.bind, Except.bind, pure, Except.pure]
    have hCap : FirTalos.instructions sm f [] [
        .localGet na, .localGet nb, .i32Add, .localSet capacity,
        .localGet na, .i32Const .uint32 1, .i32Shl, .localSet na32,
        .localGet nb, .i32Const .uint32 1, .i32Shl, .localSet nb32] =
        .ok [.localGet 2, .localGet 3, .add, .localSet 7,
             .localGet 2, .const 1, .shl, .localSet 4,
             .localGet 3, .const 1, .shl, .localSet 5] := by
      simp [FirTalos.instructions, FirTalos.instruction, h2, h3, h4, h5, h7,
        Bind.bind, Except.bind, pure, Except.pure]
    have hSetNOut : FirTalos.instructions sm f []
        [.localGet count, .i32Const .uint32 1, .i32Shl, .localSet nOut32] =
        .ok [.localGet 6, .const 1, .shl, .localSet 8] := by
      simp [FirTalos.instructions, FirTalos.instruction, h6, h8, Bind.bind, Except.bind, pure, Except.pure]
    have hRetOut : FirTalos.instructions sm f [] ([.localGet out] ++ asObject ++ [.ret]) =
        .ok ([.localGet 9] ++ mulAsObjectProg ++ [.ret]) := by
      simp [asObject, mulAsObjectProg, FirTalos.instructions, FirTalos.instruction, h9,
        Bind.bind, Except.bind, pure, Except.pure]
    have hWrite := hComba (lbls := []) (writeOut := true)
      colLoop doneCol innerLoop doneInner (by decide) (by decide)
    have hAll :=
      instructions_append_exact (instructions_append_exact (instructions_append_exact
      (instructions_append_exact (instructions_append_exact (instructions_append_exact
      (instructions_append_exact (instructions_append_exact (instructions_append_exact
      (instructions_append_exact hPre (hCopy copyLoopA doneCopyA h0 h1 (by decide)))
      (hCopy copyLoopB doneCopyB h1 h0 (by decide))) hCnts) hOneByOne) hCap) hDet) hAllocI) hSetNOut) hWrite) hRetOut
    simpa [f, ResidentNatArithmetic.mulGenericFunction, ResidentNatMultiplication.function,
      mulGenericBodyProg, List.append_assoc] using hAll
  refine ⟨ResidentPrimitives.adaptedFunction_body_of_exact hAdapted hBodyInstrs, ?_, ?_, ?_⟩
  · simpa [f, ResidentNatArithmetic.mulGenericFunction, ResidentNatMultiplication.function] using
      congrArg List.length hSig.1
  · simpa [f, ResidentNatArithmetic.mulGenericFunction, ResidentNatMultiplication.function] using
      congrArg List.length hSig.2.1
  · simpa [f, ResidentNatArithmetic.mulGenericFunction, ResidentNatMultiplication.function] using
      congrArg List.length hSig.2.2

/-- WP for `mulLoadLimb64Prog`: loads 64-bit limb `l < (naturalLimbs xv).length`
from `ptr` into `dest`, preserving all other locals and memory. -/
private theorem wp_mulLoadLimb64 {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {ptr idx dest l xv : Nat} {pw : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34)
    (hDestLo : 2 ≤ dest) (hDestHi : dest < 36)
    (hPtr : ls.get ptr = some (.i32 pw))
    (hIdx : ls.get idx = some (.i32 (UInt32.ofNat l)))
    (hRead : ReadsNatural st.mem pw xv)
    (hl : l < (naturalLimbs xv).length)
    (hK : Wasm.wp n rest Q st (setMulLocal ls dest (.i64 (UInt64.ofNat (natLimb64 xv l)))) env) :
    Wasm.wp n (mulLoadLimb64Prog ptr idx dest ++ rest) Q st ls env := by
  simp only [mulLoadLimb64Prog, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, hPtr, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rcases hRead with ⟨hImm, rfl⟩ | ⟨_, hEven, hFit, hR64, _⟩
  · have hOdd : (1 &&& encNat xv) = 1 := encNat_odd hImm
    have hl0 : l = 0 := by
      have hLen : (naturalLimbs xv).length = 1 := by rw [immediate_nat_limbs xv hImm]; rfl
      omega
    subst hl0
    rw [hOdd, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    have hShr : encNat xv >>> (1 : UInt32) = UInt32.ofNat xv := by
      have hMax := maxImm_eq; have h32 := u32_size_eq
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftRight, encNat_toNat hImm, UInt32.toNat_ofNat_of_lt' (by omega)]
      change (2 * xv + 1) >>> (1 % 32) = xv
      rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftRight_eq_div_pow]; omega
    have hLimb0 : UInt64.ofNat (UInt32.ofNat xv).toNat = UInt64.ofNat (natLimb64 xv 0) := by
      have hMax := maxImm_eq; have h32 := u32_size_eq
      rw [UInt32.toNat_ofNat_of_lt' (by omega)]
      congr 1; unfold natLimb64
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
    simp only [Wasm.wp_localGet_cons, hPtr, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
      show ((1 : UInt32) % 32) = 1 from rfl, hShr,
      Wasm.wp_extendUI32_cons, hLimb0, Wasm.wp_localSet_cons,
      setMulLocal_set?_mk, hP, hL, hDestLo, hDestHi, Wasm.wp_nil,
      List.take_zero, List.drop_zero, List.nil_append, setMulLocal_with_values]
    exact hK
  · rw [hEven, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    obtain ⟨hAddr, hIn, hVal⟩ := hR64 l hl
    have h32 : UInt32.size = 4294967296 := rfl
    have hB : headerBytes = 32 := rfl
    have hLb : naturalLimbBytes = 8 := rfl
    have hShl : UInt32.ofNat l <<< (3 : UInt32) = UInt32.ofNat (8 * l) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by rw [hB, hLb, h32] at hFit; omega),
        UInt32.toNat_ofNat_of_lt' (by rw [hB, hLb, h32] at hFit; omega)]
      change (l <<< (3 % 32)) % 2 ^ 32 = 8 * l
      rw [show (3 % 32 : Nat) = 3 from rfl, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by rw [hB, hLb, h32] at hFit; omega)]
      omega
    have hNotOob : ¬ ((pw + UInt32.ofNat headerBytes + UInt32.ofNat (8 * l)).toNat + (0 : UInt32).toNat + 8 >
        st.mem.pages * 65536) := by
      have hW : wasmPageBytes = 65536 := rfl
      rw [hW] at hIn; change ¬ (_ + 0 + 8 > _); omega
    simp only [mulAddrProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hPtr, hIdx, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons,
      show ((3 : UInt32) % 32) = 3 from rfl, hShl, u32_addr_comm,
      Wasm.wp_load64_cons, hNotOob, ↓reduceIte, UInt32.add_zero, hVal,
      Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP, hL, hDestLo, hDestHi, Wasm.wp_nil,
      List.take_zero, List.drop_zero, List.nil_append, setMulLocal_with_values]
    exact hK

/-- WP for `mulDigitProg`: loads 32-bit digit `d < 2 * (naturalLimbs xv).length`
from `ptr` into `dest`, preserving all other locals and memory. -/
private theorem wp_mulDigit {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {ptr idx dest d xv : Nat} {pw : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34)
    (hDestLo : 2 ≤ dest) (hDestHi : dest < 36)
    (hPtr : ls.get ptr = some (.i32 pw))
    (hIdx : ls.get idx = some (.i32 (UInt32.ofNat d)))
    (hRead : ReadsNatural st.mem pw xv)
    (hd : d < 2 * (naturalLimbs xv).length)
    (hK : Wasm.wp n rest Q st (setMulLocal ls dest (.i32 (UInt32.ofNat (natDigit32 xv d)))) env) :
    Wasm.wp n (mulDigitProg ptr idx dest ++ rest) Q st ls env := by
  simp only [mulDigitProg, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, hPtr, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rcases hRead with ⟨hImm, rfl⟩ | ⟨_, hEven, hFit, _, hR32⟩
  · have hOdd : (1 &&& encNat xv) = 1 := encNat_odd hImm
    have hLen : (naturalLimbs xv).length = 1 := by rw [immediate_nat_limbs xv hImm]; rfl
    rw [hLen] at hd
    rw [hOdd, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hIdx, Wasm.wp_eqz_cons]
    apply Wasm.wp_iff_cons rfl
    have hMax := maxImm_eq; have h32 := u32_size_eq
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : UInt32.ofNat 0 = (0 : UInt32) := rfl
      rw [ifTrue' h0, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      have hShr : encNat xv >>> (1 : UInt32) = UInt32.ofNat (natDigit32 xv 0) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_shiftRight, encNat_toNat hImm]
        unfold natDigit32
        have hXvLt : xv < 2 ^ 32 := by omega
        rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXvLt,
          UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat % 32 = 1 from rfl,
          Nat.shiftRight_eq_div_pow]; omega
      simp only [Wasm.wp_localGet_cons, hPtr, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
        show ((1 : UInt32) % 32) = 1 from rfl, hShr,
        Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP, hL, hDestLo, hDestHi, Wasm.wp_nil,
        List.take_zero, List.drop_zero, List.nil_append, setMulLocal_with_values]
      exact hK
    · have hd1 : d = 1 := by omega
      subst hd1
      rw [ifFalse' (by decide : UInt32.ofNat 1 ≠ 0), ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hDig1 : natDigit32 xv 1 = 0 := by
        unfold natDigit32; rw [Nat.mul_one, Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      rw [hDig1] at hK
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons,
        setMulLocal_set?_mk, hP, hL, hDestLo, hDestHi, Wasm.wp_nil,
        List.take_zero, List.drop_zero, List.nil_append, setMulLocal_with_values]
      exact hK
  · rw [hEven, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    obtain ⟨hAddr, hIn, hVal⟩ := hR32 d hd
    have h32 : UInt32.size = 4294967296 := rfl
    have hB : headerBytes = 32 := rfl
    have hLb : naturalLimbBytes = 8 := rfl
    have hShl : UInt32.ofNat d <<< (2 : UInt32) = UInt32.ofNat (4 * d) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by rw [hB, hLb, h32] at hFit; omega),
        UInt32.toNat_ofNat_of_lt' (by rw [hB, hLb, h32] at hFit; omega)]
      change (d <<< (2 % 32)) % 2 ^ 32 = 4 * d
      rw [show (2 % 32 : Nat) = 2 from rfl, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by rw [hB, hLb, h32] at hFit; omega)]
      omega
    have hNotOob : ¬ ((pw + UInt32.ofNat headerBytes + UInt32.ofNat (4 * d)).toNat + (0 : UInt32).toNat + 4 >
        st.mem.pages * 65536) := by
      have hW : wasmPageBytes = 65536 := rfl
      rw [hW] at hIn; change ¬ (_ + 0 + 4 > _); omega
    simp only [mulAddrProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hPtr, hIdx, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons,
      show ((2 : UInt32) % 32) = 2 from rfl, hShl, u32_addr_comm,
      Wasm.wp_load32_cons, hNotOob, ↓reduceIte, UInt32.add_zero, hVal,
      Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP, hL, hDestLo, hDestHi, Wasm.wp_nil,
      List.take_zero, List.drop_zero, List.nil_append, setMulLocal_with_values]
    exact hK

/-- WP for `mul128TopProg`: computes exact 128-bit unsigned product `(lo64, hi64)`
in locals `27` and `28`, preserving memory and every local outside `18..28`. -/
private theorem wp_mul128Top {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {tA tB : UInt64}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34)
    (hA : ls.get 16 = some (.i64 tA)) (hB : ls.get 17 = some (.i64 tB))
    (hK : ∀ ls' lo64 hi64,
      ls'.params = ls.params → ls'.locals.length = 34 → ls'.values = ls.values →
      (∀ idx, idx < 18 ∨ 28 < idx → ls'.get idx = ls.get idx) →
      ls'.get 27 = some (.i64 lo64) → ls'.get 28 = some (.i64 hi64) →
      lo64.toNat + 2 ^ 64 * hi64.toNat = tA.toNat * tB.toNat →
      Wasm.wp n rest Q st ls' env) :
    Wasm.wp n (mul128TopProg ++ rest) Q st ls env := by
  simp only [mul128TopProg, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_mk, Wasm.wp_constI64_cons, Wasm.wp_andI64_cons,
    Wasm.wp_shrUI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_mulI64_cons, Wasm.wp_addI64_cons,
    Wasm.wp_orI64_cons, Wasm.wp_localSet_cons,
    show ((32 : UInt64) % 64) = 32 from rfl,
    hA, hB, ne_eq, not_false_eq_true,
    setMulLocal_set?_mk, setMulLocal_get_eq, setMulLocal_get_ne,
    setMulLocal_params_len, setMulLocal_len, setMulLocal_values,
    hP, hL,
    show (2 : Nat) ≤ 18 by decide, show (18 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 19 by decide, show (19 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 20 by decide, show (20 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 21 by decide, show (21 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 22 by decide, show (22 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 23 by decide, show (23 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 24 by decide, show (24 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 25 by decide, show (25 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 26 by decide, show (26 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 27 by decide, show (27 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 28 by decide, show (28 : Nat) < 36 by decide,
    show (16 : Nat) ≠ 18 by decide, show (17 : Nat) ≠ 18 by decide, show (17 : Nat) ≠ 19 by decide,
    show (17 : Nat) ≠ 20 by decide, show (18 : Nat) ≠ 19 by decide, show (18 : Nat) ≠ 20 by decide,
    show (18 : Nat) ≠ 21 by decide, show (18 : Nat) ≠ 22 by decide, show (19 : Nat) ≠ 20 by decide,
    show (19 : Nat) ≠ 21 by decide, show (19 : Nat) ≠ 22 by decide, show (19 : Nat) ≠ 23 by decide,
    show (19 : Nat) ≠ 24 by decide, show (20 : Nat) ≠ 21 by decide, show (20 : Nat) ≠ 22 by decide,
    show (20 : Nat) ≠ 23 by decide, show (21 : Nat) ≠ 22 by decide, show (21 : Nat) ≠ 23 by decide,
    show (21 : Nat) ≠ 24 by decide, show (22 : Nat) ≠ 23 by decide, show (22 : Nat) ≠ 24 by decide,
    show (22 : Nat) ≠ 25 by decide, show (22 : Nat) ≠ 26 by decide, show (23 : Nat) ≠ 24 by decide,
    show (23 : Nat) ≠ 25 by decide, show (23 : Nat) ≠ 26 by decide, show (23 : Nat) ≠ 27 by decide,
    show (24 : Nat) ≠ 25 by decide, show (24 : Nat) ≠ 26 by decide, show (24 : Nat) ≠ 27 by decide,
    show (25 : Nat) ≠ 26 by decide, show (25 : Nat) ≠ 27 by decide, show (26 : Nat) ≠ 27 by decide]
  apply hK
  · rfl
  · simp [setMulLocal_len, hL]
  · rfl
  · intro idx hOut
    rw [locals_get_mk]
    repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by omega)]
  · rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide)]
    exact setMulLocal_get_eq (by simp [setMulLocal_params, hP]) (by simp [setMulLocal_len, hL]) (by decide) (by decide)
  · rw [locals_get_mk]
    exact setMulLocal_get_eq (by simp [setMulLocal_params, hP]) (by simp [setMulLocal_len, hL]) (by decide) (by decide)
  · exact mul128Top_arith tA tB

/-- Inner loop WP for `mulCombaInnerBodyProg` (shared between dry-run and write passes!):
accumulates `∑_{i = i0}^{iEnd - 1} natDigit32 xv i * natDigit32 yv (k - i)` into `(accLo, accHi)`
with zero memory modification and zero overflow (for `min na32 nb32 ≤ 2^30`). -/
private theorem wp_mulCombaInner {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {xv yv k i0 : Nat} {aw bw : UInt32} {accLo0 accHi0 : UInt64}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hVals : ls.values = [])
    (hA : ls.get 0 = some (.i32 aw)) (hB : ls.get 1 = some (.i32 bw))
    (hRA : ReadsNatural st.mem aw xv) (hRB : ReadsNatural st.mem bw yv)
    (hNaFit : 2 * (naturalLimbs xv).length < UInt32.size)
    (_hNbFit : 2 * (naturalLimbs yv).length < UInt32.size)
    (hKFit : k + 1 < UInt32.size)
    (hMinBnd : min (2 * (naturalLimbs xv).length) (2 * (naturalLimbs yv).length) ≤ 2 ^ 30)
    (hK : ls.get 13 = some (.i32 (UInt32.ofNat k)))
    (hI : ls.get 10 = some (.i32 (UInt32.ofNat i0)))
    (hIEnd : ls.get 11 = some (.i32 (UInt32.ofNat (combaIEnd (2 * (naturalLimbs xv).length) k))))
    (hAccLo : ls.get 31 = some (.i64 accLo0))
    (hAccHi : ls.get 32 = some (.i64 accHi0))
    (hI0Lo : combaIStart (2 * (naturalLimbs yv).length) k ≤ i0)
    (hI0Hi : i0 ≤ combaIEnd (2 * (naturalLimbs xv).length) k)
    (hAccEq : accLo0.toNat + 2 ^ 64 * accHi0.toNat =
      combaCarry xv yv (2 * (naturalLimbs xv).length) (2 * (naturalLimbs yv).length) k +
        sumRange (combaIStart (2 * (naturalLimbs yv).length) k) i0
          (fun r => natDigit32 xv r * natDigit32 yv (k - r)))
    (hPost : ∀ ls' accLoF accHiF,
      ls'.params = ls.params → ls'.locals.length = 34 → ls'.values = [] →
      (∀ idx, idx < 10 ∨ idx = 11 ∨ idx = 13 ∨ idx = 35 → ls'.get idx = ls.get idx) →
      ls'.get 31 = some (.i64 accLoF) → ls'.get 32 = some (.i64 accHiF) →
      accLoF.toNat + 2 ^ 64 * accHiF.toNat =
        combaAcc xv yv (2 * (naturalLimbs xv).length) (2 * (naturalLimbs yv).length) k →
      accHiF.toNat < 2 ^ 30 →
      Wasm.wp n rest Q st ls' env) :
    Wasm.wp n (.block 0 0 [.loop 0 0 mulCombaInnerBodyProg] :: rest) Q st ls env := by
  set na32 := 2 * (naturalLimbs xv).length
  set nb32 := 2 * (naturalLimbs yv).length
  set iEndV := combaIEnd na32 k
  have hIEndLt : iEndV < UInt32.size := by
    unfold iEndV combaIEnd; omega
  have hGo : ∀ (rem : Nat) (iCur : Nat) (lsC : Wasm.Locals) (loC hiC : UInt64),
      iEndV - iCur = rem →
      combaIStart nb32 k ≤ iCur → iCur ≤ iEndV →
      lsC.params = ls.params → lsC.locals.length = 34 → lsC.values = [] →
      (∀ idx, idx < 10 ∨ idx = 11 ∨ idx = 13 ∨ idx = 35 → lsC.get idx = ls.get idx) →
      lsC.get 10 = some (.i32 (UInt32.ofNat iCur)) →
      lsC.get 31 = some (.i64 loC) → lsC.get 32 = some (.i64 hiC) →
      loC.toNat + 2 ^ 64 * hiC.toNat =
        combaCarry xv yv na32 nb32 k +
          sumRange (combaIStart nb32 k) iCur (fun r => natDigit32 xv r * natDigit32 yv (k - r)) →
      Wasm.wp n [.loop 0 0 mulCombaInnerBodyProg]
        (fun c => match c with
          | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break (m + 1) st' s' => Q (.Break m st' s')
          | other => Q other) st lsC env := by
    intro rem
    induction rem with
    | zero =>
      intro iCur lsC loC hiC hRem hLo hHi hPC hLC hVC hPres hIC hLoC hHiC hAccC
      have hEq : iCur = iEndV := by omega
      subst iCur
      have h11C : lsC.get 11 = some (.i32 (UInt32.ofNat iEndV)) := by rw [hPres 11 (by omega), hIEnd]
      apply wp_loop_round
      simp only [mulCombaInnerBodyProg, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, hIC, h11C, Wasm.wp_geU_cons,
        ifTrue' (UInt32.le_refl (UInt32.ofNat iEndV))]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_br_cons, List.take_zero, List.drop_zero, hVals, List.nil_append]
      have hHiBnd : hiC.toNat < 2 ^ 30 := by
        have hBnd := comba_partial_acc_lt (x := xv) (y := yv) hMinBnd (by decide) (Nat.le_refl iEndV)
        have : 2 ^ 64 * hiC.toNat < 2 ^ 64 * 2 ^ 30 := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hAccFinal : loC.toNat + 2 ^ 64 * hiC.toNat = combaAcc xv yv na32 nb32 k := by
        simpa [combaAcc, combaColSum] using hAccC
      have hLsEq : ({ lsC with values := [] } : Wasm.Locals) = lsC := by
        cases lsC; simp at hVC; subst hVC; rfl
      rw [hLsEq]
      exact hPost lsC loC hiC hPC hLC hVC hPres hLoC hHiC hAccFinal hHiBnd
    | succ rem ih =>
      intro iCur lsC loC hiC hRem hLo hHi hPC hLC hVC hPres hIC hLoC hHiC hAccC
      have hILt : iCur < iEndV := by omega
      have hILtNa : iCur < na32 := by
        have : iEndV ≤ na32 := Nat.min_le_left ..; omega
      have hILeK : iCur ≤ k := by
        have : iEndV ≤ k + 1 := Nat.min_le_right ..; omega
      have hJLtNb : k - iCur < nb32 := by
        unfold combaIStart at hLo
        by_cases hk : k < nb32 <;> simp only [hk, ↓reduceIte] at hLo <;> omega
      have h11C : lsC.get 11 = some (.i32 (UInt32.ofNat iEndV)) := by rw [hPres 11 (by omega), hIEnd]
      have h13C : lsC.get 13 = some (.i32 (UInt32.ofNat k)) := by rw [hPres 13 (by omega), hK]
      have h0C : lsC.get 0 = some (.i32 aw) := by rw [hPres 0 (by omega), hA]
      have h1C : lsC.get 1 = some (.i32 bw) := by rw [hPres 1 (by omega), hB]
      have hP2 : lsC.params.length = 2 := by rw [hPC, hP]
      have hNotGe : ¬ (UInt32.ofNat iEndV ≤ UInt32.ofNat iCur) := by
        rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hIEndLt,
          UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hSubJ : UInt32.ofNat k - UInt32.ofNat iCur = UInt32.ofNat (k - iCur) :=
        u32_ofNat_sub hILeK (by omega)
      apply wp_loop_round
      simp only [mulCombaInnerBodyProg, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, hIC, h11C, Wasm.wp_geU_cons, ifFalse' hNotGe]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hVC]
      have hLsCId : ({ lsC with values := [] } : Wasm.Locals) = lsC := by
        cases lsC; simp at hVC; subst hVC; rfl
      rw [hLsCId]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h13C, hIC, Wasm.wp_sub_cons, hSubJ,
        Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP2, hLC,
        show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 36 by decide]
      have hLs1Eq : ({ setMulLocal lsC 12 (.i32 (UInt32.ofNat (k - iCur))) with values := lsC.values } : Wasm.Locals) =
          setMulLocal lsC 12 (.i32 (UInt32.ofNat (k - iCur))) := rfl
      rw [hLs1Eq]
      set ls1 := setMulLocal lsC 12 (.i32 (UInt32.ofNat (k - iCur)))
      have hLs1P : ls1.params.length = 2 := hP2
      have hLs1L : ls1.locals.length = 34 := by rw [setMulLocal_len, hLC]
      apply wp_mulDigit hLs1P hLs1L (by decide) (by decide)
        (by rw [setMulLocal_get_ne hP2 (by decide) (by decide), h0C])
        (by rw [setMulLocal_get_ne hP2 (by decide) (by decide), hIC]) hRA hILtNa
      set ls2 := setMulLocal ls1 14 (.i32 (UInt32.ofNat (natDigit32 xv iCur)))
      have hLs2P : ls2.params.length = 2 := hLs1P
      have hLs2L : ls2.locals.length = 34 := by rw [setMulLocal_len, hLs1L]
      apply wp_mulDigit hLs2P hLs2L (by decide) (by decide)
        (by rw [setMulLocal_get_ne hLs1P (by decide) (by decide),
          setMulLocal_get_ne hP2 (by decide) (by decide), h1C])
        (by rw [setMulLocal_get_ne hLs1P (by decide) (by decide),
          setMulLocal_get_eq hP2 hLC (by decide) (by decide)]) hRB hJLtNb
      set ls3 := setMulLocal ls2 15 (.i32 (UInt32.ofNat (natDigit32 yv (k - iCur))))
      have hLs3P : ls3.params.length = 2 := hLs2P
      have hLs3L : ls3.locals.length = 34 := by rw [setMulLocal_len, hLs2L]
      have h14_3 : ls3.get 14 = some (.i32 (UInt32.ofNat (natDigit32 xv iCur))) := by
        rw [setMulLocal_get_ne hLs2P (by decide) (by decide)]
        exact setMulLocal_get_eq hLs1P hLs1L (by decide) (by decide)
      have h15_3 : ls3.get 15 = some (.i32 (UInt32.ofNat (natDigit32 yv (k - iCur)))) :=
        setMulLocal_get_eq hLs2P hLs2L (by decide) (by decide)
      have h31_3 : ls3.get 31 = some (.i64 loC) := by
        rw [setMulLocal_get_ne hLs2P (by decide) (by decide),
          setMulLocal_get_ne hLs1P (by decide) (by decide),
          setMulLocal_get_ne hP2 (by decide) (by decide), hLoC]
      have h32_3 : ls3.get 32 = some (.i64 hiC) := by
        rw [setMulLocal_get_ne hLs2P (by decide) (by decide),
          setMulLocal_get_ne hLs1P (by decide) (by decide),
          setMulLocal_get_ne hP2 (by decide) (by decide), hHiC]
      have h10_3 : ls3.get 10 = some (.i32 (UInt32.ofNat iCur)) := by
        rw [setMulLocal_get_ne hLs2P (by decide) (by decide),
          setMulLocal_get_ne hLs1P (by decide) (by decide),
          setMulLocal_get_ne hP2 (by decide) (by decide), hIC]
      set prodV : UInt64 := UInt64.ofNat (UInt32.ofNat (natDigit32 xv iCur)).toNat *
          UInt64.ofNat (UInt32.ofNat (natDigit32 yv (k - iCur))).toNat
      have hProdNat : prodV.toNat = natDigit32 xv iCur * natDigit32 yv (k - iCur) := by
        have hxD := natDigit32_lt xv iCur
        have hyD := natDigit32_lt yv (k - iCur)
        have h32 : UInt32.size = 2 ^ 32 := rfl
        have h64 : UInt64.size = 2 ^ 64 := rfl
        have hMulLt : natDigit32 xv iCur * natDigit32 yv (k - iCur) < 2 ^ 64 := by
          have : natDigit32 xv iCur * natDigit32 yv (k - iCur) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        dsimp only [prodV]
        rw [UInt64.toNat_mul,
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
          UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt hMulLt]
      set newLoV : UInt64 := loC + prodV
      have hHiLt30 : hiC.toNat < 2 ^ 30 := by
        have hBnd := comba_partial_acc_lt (x := xv) (y := yv) hMinBnd (by decide) (Nat.le_of_lt hILt)
        have : 2 ^ 64 * hiC.toNat < 2 ^ 64 * 2 ^ 30 := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hAdd1I : (1 : UInt32) + UInt32.ofNat iCur = UInt32.ofNat (iCur + 1) := u32_one_add_ofNat (by omega)
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h14_3, h15_3, Wasm.wp_extendUI32_cons, Wasm.wp_mulI64_cons,
        Wasm.wp_localSet_cons, setMulLocal_set?_mk, ne_eq, not_false_eq_true,
        setMulLocal_get_eq, setMulLocal_get_ne, setMulLocal_params_len, setMulLocal_len,
        hLs3P, hLs3L, h31_3, Wasm.wp_addI64_cons, Wasm.wp_ltUI64_cons,
        show (2 : Nat) ≤ 33 by decide, show (33 : Nat) < 36 by decide,
        show (2 : Nat) ≤ 34 by decide, show (34 : Nat) < 36 by decide,
        show (31 : Nat) ≠ 33 by decide, show (31 : Nat) ≠ 34 by decide]
      apply Wasm.wp_iff_cons rfl
      have hCarryCheck :
          let hiN := if newLoV < loC then hiC + 1 else hiC
          newLoV.toNat + 2 ^ 64 * hiN.toNat = loC.toNat + prodV.toNat + 2 ^ 64 * hiC.toNat := by
        dsimp only
        have hLoLt := loC.toNat_lt; have hPrLt := prodV.toNat_lt
        change loC.toNat < 2 ^ 64 at hLoLt; change prodV.toNat < 2 ^ 64 at hPrLt
        have hNewDef : newLoV.toNat = (loC.toNat + prodV.toNat) % 2 ^ 64 := UInt64.toNat_add ..
        by_cases hOvf : 2 ^ 64 ≤ loC.toNat + prodV.toNat
        · have hNewEq : newLoV.toNat = loC.toNat + prodV.toNat - 2 ^ 64 := by
            rw [hNewDef]; omega
          have hLt : newLoV < loC := by rw [UInt64.lt_iff_toNat_lt]; omega
          rw [ifTrue' hLt, hNewEq, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · have hNewEq : newLoV.toNat = loC.toNat + prodV.toNat := by
            rw [hNewDef]; exact Nat.mod_eq_of_lt (by omega)
          have hNotLt : ¬ (newLoV < loC) := by rw [UInt64.lt_iff_toNat_lt]; omega
          rw [ifFalse' hNotLt]; omega
      have hNextAcc :
          let hiN := if newLoV < loC then hiC + 1 else hiC
          newLoV.toNat + 2 ^ 64 * hiN.toNat =
            combaCarry xv yv na32 nb32 k +
              sumRange (combaIStart nb32 k) (iCur + 1) (fun r => natDigit32 xv r * natDigit32 yv (k - r)) := by
        dsimp only
        rw [hCarryCheck, sumRange_succ_right hLo, hProdNat]
        omega
      by_cases hLtC : newLoV < loC
      · rw [ifTrue' hLtC, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, locals_get_mk, Wasm.wp_constI64_cons, Wasm.wp_addI64_cons,
          Wasm.wp_localSet_cons, Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          setMulLocal_set?_mk, setMulLocal_get_eq, setMulLocal_get_ne, ne_eq, not_false_eq_true,
          setMulLocal_params_len, setMulLocal_len, setMulLocal_values,
          hLs3P, hLs3L, h32_3, h10_3, hVC,
          show (2 : Nat) ≤ 34 by decide, show (34 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 33 by decide, show (33 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 32 by decide, show (32 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 31 by decide, show (31 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 36 by decide,
          show (32 : Nat) ≠ 34 by decide, show (32 : Nat) ≠ 33 by decide,
          show (34 : Nat) ≠ 32 by decide, show (10 : Nat) ≠ 31 by decide,
          show (10 : Nat) ≠ 32 by decide, show (10 : Nat) ≠ 34 by decide, show (10 : Nat) ≠ 33 by decide,
          Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd1I, Wasm.wp_br_cons]
        apply ih (iCur + 1) _ newLoV (hiC + 1) (by omega) (by omega) (by omega)
        · simpa [ls3, ls2, ls1, setMulLocal_params] using hPC
        · simp [ls3, ls2, ls1, setMulLocal_len, hLC]
        · rfl
        · intro idx hIdx
          rw [locals_get_mk]
          repeat rw [setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by omega)]
          exact hPres idx hIdx
        · rw [locals_get_mk]
          exact setMulLocal_get_eq (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by simp [ls3, ls2, ls1, setMulLocal_len, hLC]) (by decide) (by decide)
        · rw [locals_get_mk, setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide)]
          exact setMulLocal_get_eq (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by simp [ls3, ls2, ls1, setMulLocal_len, hLC]) (by decide) (by decide)
        · rw [locals_get_mk, setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide),
            setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide)]
          exact setMulLocal_get_eq (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by simp [ls3, ls2, ls1, setMulLocal_len, hLC]) (by decide) (by decide)
        · simpa [hLtC] using hNextAcc
      · rw [ifFalse' hLtC, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, locals_get_mk, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
          setMulLocal_set?_mk, setMulLocal_get_eq, setMulLocal_get_ne, ne_eq, not_false_eq_true,
          setMulLocal_params_len, setMulLocal_len, setMulLocal_values,
          hLs3P, hLs3L, h10_3, hVC,
          show (2 : Nat) ≤ 34 by decide, show (34 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 33 by decide, show (33 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 31 by decide, show (31 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 36 by decide,
          show (10 : Nat) ≠ 31 by decide, show (10 : Nat) ≠ 34 by decide, show (10 : Nat) ≠ 33 by decide,
          hAdd1I, Wasm.wp_br_cons]
        apply ih (iCur + 1) _ newLoV hiC (by omega) (by omega) (by omega)
        · simpa [ls3, ls2, ls1, setMulLocal_params] using hPC
        · simp [ls3, ls2, ls1, setMulLocal_len, hLC]
        · rfl
        · intro idx hIdx
          rw [locals_get_mk]
          repeat rw [setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by omega)]
          exact hPres idx hIdx
        · rw [locals_get_mk]
          exact setMulLocal_get_eq (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by simp [ls3, ls2, ls1, setMulLocal_len, hLC]) (by decide) (by decide)
        · rw [locals_get_mk, setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide)]
          exact setMulLocal_get_eq (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by simp [ls3, ls2, ls1, setMulLocal_len, hLC]) (by decide) (by decide)
        · rw [locals_get_mk, setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide),
            setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide),
            setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide),
            setMulLocal_get_ne (by simp [ls3, ls2, ls1, setMulLocal_params, hP2]) (by decide) (by decide), h32_3]
        · simpa [hLtC] using hNextAcc
  apply Wasm.wp_block_cons
  exact hGo (iEndV - i0) i0 ls accLo0 accHi0 rfl hI0Lo hI0Hi rfl hL hVals (fun _ _ => rfl) hI hAccLo hAccHi hAccEq

/-- Helper arithmetic for shifting `(accLo, accHi)` right by 32 bits in `combaPass`:
when `accHi < 2^30`, `(accLo >>> 32 ||| accHi <<< 32, accHi >>> 32)` represents
`(accLo + 2^64 * accHi) / 2^32` exactly! -/
private theorem comba_shift32_arith (accLo accHi : UInt64) (hHi : accHi.toNat < 2 ^ 30) :
    let nextLo := (accLo >>> 32) ||| (accHi <<< 32)
    let nextHi := accHi >>> 32
    nextLo.toNat + 2 ^ 64 * nextHi.toNat = (accLo.toNat + 2 ^ 64 * accHi.toNat) / 2 ^ 32 ∧
    nextHi = 0 := by
  dsimp only
  have hShrHi : accHi >>> 32 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight]
    change accHi.toNat >>> (32 % 64) = 0
    rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
  have hShrLo : (accLo >>> 32).toNat = accLo.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]
    change accLo.toNat >>> (32 % 64) = _
    rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hShlHi : (accHi <<< 32).toNat = accHi.toNat * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft]
    change (accHi.toNat <<< (32 % 64)) % 2 ^ 64 = _
    rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hLoLt : accLo.toNat / 2 ^ 32 < 2 ^ 32 := by
    have := accLo.toNat_lt; change accLo.toNat < 2 ^ 64 at this
    exact Nat.div_lt_of_lt_mul (by omega)
  have hOr : ((accLo >>> 32) ||| (accHi <<< 32)).toNat = accLo.toNat / 2 ^ 32 + accHi.toNat * 2 ^ 32 := by
    rw [UInt64.toNat_or, hShrLo, hShlHi, Nat.or_comm]
    have := Nat.shiftLeft_add_eq_or_of_lt (a := accHi.toNat) hLoLt
    rw [Nat.shiftLeft_eq] at this; omega
  refine ⟨?_, hShrHi⟩
  rw [hOr, hShrHi]
  have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, h64,
    Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32), Nat.mul_comm (2 ^ 32)]

/-- Helper: `wp` for the Comba loop setup (`i := iStart`, `iEnd := min na32 (k + 1)`). -/
private theorem wp_mulCombaColSetup {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {na32 nb32 k : Nat}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hVals : ls.values = [])
    (hNaFit : na32 < UInt32.size) (hNbFit : nb32 < UInt32.size) (hKFit : k + 1 < UInt32.size)
    (h4 : ls.get 4 = some (.i32 (UInt32.ofNat na32)))
    (h5 : ls.get 5 = some (.i32 (UInt32.ofNat nb32)))
    (h13 : ls.get 13 = some (.i32 (UInt32.ofNat k)))
    (hPost : ∀ ls',
      ls'.params = ls.params → ls'.locals.length = 34 → ls'.values = [] →
      (∀ idx, idx ≠ 10 → idx ≠ 11 → ls'.get idx = ls.get idx) →
      ls'.get 10 = some (.i32 (UInt32.ofNat (combaIStart nb32 k))) →
      ls'.get 11 = some (.i32 (UInt32.ofNat (combaIEnd na32 k))) →
      Wasm.wp n rest Q st ls' env) :
    Wasm.wp n ([.localGet 13, .localGet 5, .ltU,
      .iff 0 0 [.const 0, .localSet 10]
        [.localGet 13, .localGet 5, .sub, .const 1, .add, .localSet 10],
      .localGet 13, .const 1, .add, .localSet 11,
      .localGet 4, .localGet 11, .ltU,
      .iff 0 0 [.localGet 4, .localSet 11] []] ++ rest) Q st ls env := by
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  have hK1 : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := u32_one_add_ofNat hKFit
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_mk, h13, h5, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  have hAfterI : ∀ (ls1 : Wasm.Locals),
      ls1.params = ls.params → ls1.locals.length = 34 → ls1.values = [] →
      (∀ idx, idx ≠ 10 → ls1.get idx = ls.get idx) →
      ls1.get 10 = some (.i32 (UInt32.ofNat (combaIStart nb32 k))) →
      Wasm.wp n (.localGet 13 :: .const 1 :: .add :: .localSet 11 ::
        .localGet 4 :: .localGet 11 :: .ltU ::
        .iff 0 0 [.localGet 4, .localSet 11] [] :: rest) Q st ls1 env := by
    intro ls1 hP1 hL1 hV1 hPres1 h10_1
    have hP1' : ls1.params.length = 2 := by rw [hP1, hP]
    have h13_1 : ls1.get 13 = some (.i32 (UInt32.ofNat k)) := by rw [hPres1 13 (by decide), h13]
    have h4_1 : ls1.get 4 = some (.i32 (UInt32.ofNat na32)) := by rw [hPres1 4 (by decide), h4]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h13_1, Wasm.wp_const_cons, Wasm.wp_add_cons, hK1,
      Wasm.wp_localSet_cons, setMulLocal_set?_mk, setMulLocal_get_eq, setMulLocal_get_ne, ne_eq, not_false_eq_true,
      setMulLocal_params_len, setMulLocal_len, hP1', hL1, h4_1,
      show (2 : Nat) ≤ 11 by decide, show (11 : Nat) < 36 by decide, show (4 : Nat) ≠ 11 by decide,
      Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    set ls2 := setMulLocal ls1 11 (.i32 (UInt32.ofNat (k + 1)))
    have hP2' : ls2.params.length = 2 := hP1'
    have hL2' : ls2.locals.length = 34 := by rw [setMulLocal_len, hL1]
    have hV2' : ls2.values = [] := hV1
    have h4_2 : ls2.get 4 = some (.i32 (UInt32.ofNat na32)) := by
      rw [setMulLocal_get_ne hP1' (by decide) (by decide), h4_1]
    by_cases hMin : na32 < k + 1
    · have hLtU : UInt32.ofNat na32 < UInt32.ofNat (k + 1) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hNaFit,
          UInt32.toNat_ofNat_of_lt' hKFit]; exact hMin
      rw [ifTrue' hLtU, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h4_2, Wasm.wp_localSet_cons,
        setMulLocal_set?_mk, hP2', hL2', show (2 : Nat) ≤ 11 by decide, show (11 : Nat) < 36 by decide,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, setMulLocal_values, hV2', hV1]
      rw [hLsId _ (by simp [setMulLocal_values, hV2'])]
      exact hPost _ (by simpa [ls2, setMulLocal_params] using hP1) (by simp [ls2, setMulLocal_len, hL1]) hV1
        (fun idx h10 h11 => by
          rw [setMulLocal_get_ne hP2' (by decide) h11, setMulLocal_get_ne hP1' (by decide) h11,
            hPres1 idx h10])
        (by rw [setMulLocal_get_ne hP2' (by decide) (by decide),
          setMulLocal_get_ne hP1' (by decide) (by decide), h10_1])
        (by
          rw [show combaIEnd na32 k = na32 by unfold combaIEnd; omega]
          exact setMulLocal_get_eq hP2' hL2' (by decide) (by decide))
    · have hNotLt : ¬ (UInt32.ofNat na32 < UInt32.ofNat (k + 1)) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hNaFit,
          UInt32.toNat_ofNat_of_lt' hKFit]; omega
      rw [ifFalse' hNotLt, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hV2', hV1]
      rw [hLsId _ hV2']
      exact hPost _ (by simpa [ls2, setMulLocal_params] using hP1) hL2' hV1
        (fun idx h10 h11 => by rw [setMulLocal_get_ne hP1' (by decide) h11, hPres1 idx h10])
        (by rw [setMulLocal_get_ne hP1' (by decide) (by decide), h10_1])
        (by
          rw [show combaIEnd na32 k = k + 1 by unfold combaIEnd; omega]
          exact setMulLocal_get_eq hP1' hL1 (by decide) (by decide))
  by_cases hk : k < nb32
  · have hLtU : UInt32.ofNat k < UInt32.ofNat nb32 := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' hNbFit]; exact hk
    rw [ifTrue' hLtU, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons,
      setMulLocal_set?_mk, hP, hL, show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 36 by decide,
      Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, setMulLocal_values, hVals]
    rw [hLsId _ (by simp [setMulLocal_values, hVals])]
    exact hAfterI _ rfl (by rw [setMulLocal_len, hL]) hVals
      (fun idx hne => setMulLocal_get_ne hP (by decide) hne)
      (by
        rw [show combaIStart nb32 k = 0 by unfold combaIStart; simp [hk]]
        exact setMulLocal_get_eq hP hL (by decide) (by decide))
  · have hNotLt : ¬ (UInt32.ofNat k < UInt32.ofNat nb32) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' hNbFit]; omega
    have hSubAdd : (1 : UInt32) + (UInt32.ofNat k - UInt32.ofNat nb32) = UInt32.ofNat (k - nb32 + 1) := by
      rw [u32_ofNat_sub (by omega) (by omega), u32_one_add_ofNat (by omega)]
    rw [ifFalse' hNotLt, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    rw [Wasm.wp_localGet_cons]; simp only [locals_get_mk, h13]
    rw [Wasm.wp_localGet_cons]; simp only [locals_get_mk, h5]
    simp only [Wasm.wp_sub_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, hSubAdd, Wasm.wp_localSet_cons,
      setMulLocal_set?_mk, hP, hL, show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 36 by decide]
    rw [Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, setMulLocal_values, hVals]
    rw [hLsId _ (by simp [setMulLocal_values, hVals])]
    exact hAfterI _ rfl (by rw [setMulLocal_len, hL]) hVals
      (fun idx hne => setMulLocal_get_ne hP (by decide) hne)
      (by
        rw [show combaIStart nb32 k = k - nb32 + 1 by unfold combaIStart; simp [hk]]
        exact setMulLocal_get_eq hP hL (by decide) (by decide))

/-- WP for `mulCombaPassProg false` (zero-allocation dry run):
never modifies memory, preserves all locals `< 10`, and sets local `35` (`topNonzero`)
to `1` iff `natDigit32 (xv * yv) (nOut32 - 2) ≠ 0 ∨ natDigit32 (xv * yv) (nOut32 - 1) ≠ 0`! -/
private theorem wp_mulCombaPass_dry {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {xv yv nOut : Nat} {aw bw : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hVals : ls.values = [])
    (hA : ls.get 0 = some (.i32 aw)) (hB : ls.get 1 = some (.i32 bw))
    (hRA : ReadsNatural st.mem aw xv) (hRB : ReadsNatural st.mem bw yv)
    (h4 : ls.get 4 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs xv).length))))
    (h5 : ls.get 5 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs yv).length))))
    (h8 : ls.get 8 = some (.i32 (UInt32.ofNat nOut)))
    (hNOutGe : 2 ≤ nOut) (hNOutLe : nOut ≤ 2 * (naturalLimbs xv).length + 2 * (naturalLimbs yv).length)
    (hNOutFit : nOut < UInt32.size)
    (hNaFit : 2 * (naturalLimbs xv).length < UInt32.size)
    (hNbFit : 2 * (naturalLimbs yv).length < UInt32.size)
    (hMinBnd : min (2 * (naturalLimbs xv).length) (2 * (naturalLimbs yv).length) ≤ 2 ^ 30)
    (hPost : ∀ ls' (tnz : UInt32),
      ls'.params = ls.params → ls'.locals.length = 34 → ls'.values = [] →
      (∀ idx, idx < 10 → ls'.get idx = ls.get idx) →
      ls'.get 35 = some (.i32 tnz) →
      (tnz ≠ 0 ↔ natDigit32 (xv * yv) (nOut - 2) ≠ 0 ∨ natDigit32 (xv * yv) (nOut - 1) ≠ 0) →
      Wasm.wp n rest Q st ls' env) :
    Wasm.wp n (mulCombaPassProg false ++ rest) Q st ls env := by
  set na32 := 2 * (naturalLimbs xv).length
  set nb32 := 2 * (naturalLimbs yv).length
  have hxLt : xv < 2 ^ (32 * na32) := by
    have := nat_lt_pow64_limbs xv; rwa [show 32 * na32 = 64 * (naturalLimbs xv).length by omega]
  have hyLt : yv < 2 ^ (32 * nb32) := by
    have := nat_lt_pow64_limbs yv; rwa [show 32 * nb32 = 64 * (naturalLimbs yv).length by omega]
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  simp only [mulCombaPassProg, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
    Wasm.wp_constI64_cons, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    setMulLocal_set?_mk, setMulLocal_params_len, setMulLocal_len, hP, hL,
    show (2 : Nat) ≤ 31 by decide, show (31 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 32 by decide, show (32 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 35 by decide, show (35 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide]
  apply Wasm.wp_block_cons
  have hGo : ∀ (rem kCur : Nat) (lsC : Wasm.Locals) (loC hiC : UInt64) (tnzC : UInt32),
      nOut - kCur = rem → kCur ≤ nOut →
      lsC.params = ls.params → lsC.locals.length = 34 → lsC.values = [] →
      (∀ idx, idx < 10 → lsC.get idx = ls.get idx) →
      lsC.get 13 = some (.i32 (UInt32.ofNat kCur)) →
      lsC.get 31 = some (.i64 loC) → lsC.get 32 = some (.i64 hiC) →
      lsC.get 35 = some (.i32 tnzC) →
      loC.toNat + 2 ^ 64 * hiC.toNat = combaCarry xv yv na32 nb32 kCur →
      (tnzC ≠ 0 ↔ ∃ r, nOut - 2 ≤ r ∧ r < kCur ∧ natDigit32 (xv * yv) r ≠ 0) →
      Wasm.wp n [.loop 0 0 (mulCombaOuterBodyProg false)]
        (fun c => match c with
          | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break (m + 1) st' s' => Q (.Break m st' s')
          | other => Q other) st lsC env := by
    intro rem
    induction rem with
    | zero =>
      intro kCur lsC loC hiC tnzC hRem hkLe hPC hLC hVC hPres hKC hLoC hHiC hTnzC _ hTnzIff
      have hEq : kCur = nOut := by omega
      subst kCur
      have h8C : lsC.get 8 = some (.i32 (UInt32.ofNat nOut)) := by rw [hPres 8 (by decide), h8]
      apply wp_loop_round
      simp only [mulCombaOuterBodyProg, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, hKC, h8C, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_br_cons, List.take_zero, List.drop_zero, hVals, List.nil_append]
      rw [hLsId _ hVC]
      refine hPost lsC tnzC hPC hLC hVC hPres hTnzC ?_
      rw [hTnzIff]
      constructor
      · rintro ⟨r, hr1, hr2, hrNe⟩
        by_cases hrEq : r = nOut - 2
        · exact Or.inl (hrEq ▸ hrNe)
        · exact Or.inr (show r = nOut - 1 by omega ▸ hrNe)
      · rintro (h | h)
        · exact ⟨nOut - 2, Nat.le_refl _, by omega, h⟩
        · exact ⟨nOut - 1, by omega, by omega, h⟩
    | succ rem ih =>
      intro kCur lsC loC hiC tnzC hRem hkLe hPC hLC hVC hPres hKC hLoC hHiC hTnzC hCarryC hTnzIff
      have hKLt : kCur < nOut := by omega
      have hP2 : lsC.params.length = 2 := by rw [hPC, hP]
      have h8C : lsC.get 8 = some (.i32 (UInt32.ofNat nOut)) := by rw [hPres 8 (by decide), h8]
      have h4C : lsC.get 4 = some (.i32 (UInt32.ofNat na32)) := by rw [hPres 4 (by decide), h4]
      have h5C : lsC.get 5 = some (.i32 (UInt32.ofNat nb32)) := by rw [hPres 5 (by decide), h5]
      have h0C : lsC.get 0 = some (.i32 aw) := by rw [hPres 0 (by decide), hA]
      have h1C : lsC.get 1 = some (.i32 bw) := by rw [hPres 1 (by decide), hB]
      have hNeEnd : UInt32.ofNat kCur ≠ UInt32.ofNat nOut := by
        intro h; have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hNOutFit] at this; omega
      apply wp_loop_round
      simp only [mulCombaOuterBodyProg, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, hKC, h8C, Wasm.wp_eq_cons, ifFalse' hNeEnd]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hVC]
      rw [hLsId _ hVC]
      apply wp_mulCombaColSetup hP2 hLC hVC hNaFit hNbFit (by omega) h4C h5C hKC
      intro ls1 hP1 hL1 hV1 hPres1 h10_1 h11_1
      have hP1' : ls1.params.length = 2 := by rw [hP1, hP2]
      have h0_1 : ls1.get 0 = some (.i32 aw) := by rw [hPres1 0 (by decide) (by decide), h0C]
      have h1_1 : ls1.get 1 = some (.i32 bw) := by rw [hPres1 1 (by decide) (by decide), h1C]
      have h13_1 : ls1.get 13 = some (.i32 (UInt32.ofNat kCur)) := by rw [hPres1 13 (by decide) (by decide), hKC]
      have h31_1 : ls1.get 31 = some (.i64 loC) := by rw [hPres1 31 (by decide) (by decide), hLoC]
      have h32_1 : ls1.get 32 = some (.i64 hiC) := by rw [hPres1 32 (by decide) (by decide), hHiC]
      apply wp_mulCombaInner hP1' hL1 hV1 h0_1 h1_1 hRA hRB hNaFit hNbFit (by omega) hMinBnd
        h13_1 h10_1 h11_1 h31_1 h32_1 (Nat.le_refl _) (by
          unfold combaIStart combaIEnd
          by_cases hk : kCur < nb32 <;> simp only [hk, ↓reduceIte] <;> omega)
        (by rw [sumRange_empty (Nat.le_refl _), Nat.add_zero]; exact hCarryC)
      intro ls2 loF hiF hP2' hL2' hV2' hPres2 hLoF hHiF hAccF hHiBnd
      have hP2'' : ls2.params.length = 2 := by rw [hP2', hP1']
      have h13_2 : ls2.get 13 = some (.i32 (UInt32.ofNat kCur)) := by rw [hPres2 13 (by omega), h13_1]
      have h8_2 : ls2.get 8 = some (.i32 (UInt32.ofNat nOut)) := by
        rw [hPres2 8 (by omega), hPres1 8 (by decide) (by decide), h8C]
      have h35_2 : ls2.get 35 = some (.i32 tnzC) := by
        rw [hPres2 35 (by omega), hPres1 35 (by decide) (by decide), hTnzC]
      have hDigEq : UInt32.ofNat (loF.toNat % 2 ^ 32) = UInt32.ofNat (natDigit32 (xv * yv) kCur) := by
        have hMod : loF.toNat % 2 ^ 32 = combaDigit xv yv na32 nb32 kCur := by
          unfold combaDigit
          rw [← hAccF, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_assoc,
            Nat.add_mul_mod_self_left]
        rw [hMod, comba_exact_digits hxLt hyLt kCur]
      have hSub2 : UInt32.ofNat nOut - 2 = UInt32.ofNat (nOut - 2) := u32_ofNat_sub_two hNOutGe hNOutFit
      have hAfterTnz : ∀ (ls3 : Wasm.Locals) (tnzN : UInt32),
          ls3.params = ls.params → ls3.locals.length = 34 → ls3.values = [] →
          (∀ idx, idx < 10 → ls3.get idx = ls.get idx) →
          ls3.get 13 = some (.i32 (UInt32.ofNat kCur)) →
          ls3.get 31 = some (.i64 loF) → ls3.get 32 = some (.i64 hiF) →
          ls3.get 35 = some (.i32 tnzN) →
          (tnzN ≠ 0 ↔ ∃ r, nOut - 2 ≤ r ∧ r < kCur + 1 ∧ natDigit32 (xv * yv) r ≠ 0) →
          Wasm.wp n [.localGet 31, .constI64 32, .shrUI64,
            .localGet 32, .constI64 32, .shlI64, .orI64, .localSet 31,
            .localGet 32, .constI64 32, .shrUI64, .localSet 32,
            .localGet 13, .const 1, .add, .localSet 13, .br 0]
            (fun c => match c with
              | .Fallthrough st' s' => Wasm.wp n []
                  (fun c => match c with
                    | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                    | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                    | .Break (m + 1) st' s' => Q (.Break m st' s')
                    | other => Q other) st' { s' with values := [] } env
              | .Break 0 st' s' => Wasm.wp n [.loop 0 0 (mulCombaOuterBodyProg false)]
                  (fun c => match c with
                    | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                    | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                    | .Break (m + 1) st' s' => Q (.Break m st' s')
                    | other => Q other) st' { s' with values := [] } env
              | .Break (m + 1) st' s' => match (Continuation.Break m st' s') with
                  | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                  | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                  | .Break (m + 1) st' s' => Q (.Break m st' s')
                  | other => Q other
              | other => match other with
                  | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                  | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := ls.values } env
                  | .Break (m + 1) st' s' => Q (.Break m st' s')
                  | other => Q other) st ls3 env := by
        intro ls3 tnzN hP3 hL3 hV3 hPres3 h13_3 h31_3 h32_3 h35_3 hTnzN
        have hP3' : ls3.params.length = 2 := by rw [hP3, hP]
        have hK1 : (1 : UInt32) + UInt32.ofNat kCur = UInt32.ofNat (kCur + 1) := u32_one_add_ofNat (by omega)
        obtain ⟨hShiftEq, _⟩ := comba_shift32_arith loF hiF hHiBnd
        simp only [Wasm.wp_localGet_cons, locals_get_mk, h31_3, h32_3, h13_3, Wasm.wp_constI64_cons,
          Wasm.wp_shrUI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_orI64_cons, Wasm.wp_const_cons,
          show ((32 : UInt64) % 64) = 32 from rfl,
          Wasm.wp_add_cons, hK1, Wasm.wp_localSet_cons,
          setMulLocal_set?_mk, setMulLocal_get_ne, ne_eq, not_false_eq_true, setMulLocal_params_len, setMulLocal_len, setMulLocal_values,
          hP3', hL3, hV3, hVC,
          show (2 : Nat) ≤ 31 by decide, show (31 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 32 by decide, show (32 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide,
          show (32 : Nat) ≠ 31 by decide, show (13 : Nat) ≠ 32 by decide, show (13 : Nat) ≠ 31 by decide,
          Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
        apply ih (kCur + 1) _ ((loF >>> 32) ||| (hiF <<< 32)) (hiF >>> 32) tnzN
          (by clear * - hRem hKLt; omega) (by clear * - hKLt; omega)
        · simpa [setMulLocal_params] using hP3
        · simp [setMulLocal_len, hL3]
        · rfl
        · intro idx hIdx
          rw [locals_get_mk]
          repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP3']) (by decide) (by omega)]
          exact hPres3 idx hIdx
        · rw [locals_get_mk]
          exact setMulLocal_get_eq (by simp [setMulLocal_params, hP3']) (by simp [setMulLocal_len, hL3]) (by decide) (by decide)
        · rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP3']) (by decide) (by decide),
            setMulLocal_get_ne (by simp [setMulLocal_params, hP3']) (by decide) (by decide)]
          exact setMulLocal_get_eq hP3' hL3 (by decide) (by decide)
        · rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP3']) (by decide) (by decide)]
          exact setMulLocal_get_eq (by simp [setMulLocal_params, hP3']) (by simp [setMulLocal_len, hL3]) (by decide) (by decide)
        · rw [locals_get_mk]
          repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP3']) (by decide) (by decide)]
          exact h35_3
        · rw [hShiftEq, hAccF]; rfl
        · exact hTnzN
      rw [Wasm.wp_localGet_cons, locals_get_mk, h13_2]; dsimp only
      rw [Wasm.wp_localGet_cons, locals_get_mk, h8_2]; dsimp only
      simp only [Wasm.wp_const_cons, Wasm.wp_sub_cons, hSub2, Wasm.wp_geU_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hTop : nOut - 2 ≤ kCur
      · have hGeU : UInt32.ofNat (nOut - 2) ≤ UInt32.ofNat kCur := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]; exact hTop
        rw [ifTrue' hGeU, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        rw [Wasm.wp_localGet_cons]; simp only [locals_get_mk, hLoF]
        simp only [Wasm.wp_wrapI64_cons, hDigEq]
        apply Wasm.wp_iff_cons rfl
        by_cases hDigNe : natDigit32 (xv * yv) kCur ≠ 0
        · have hU32Ne : UInt32.ofNat (natDigit32 (xv * yv) kCur) ≠ 0 := by
            intro h; have := congrArg UInt32.toNat h
            rw [UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using natDigit32_lt (xv * yv) kCur)] at this
            exact hDigNe this
          rw [ifTrue' hU32Ne]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, setMulLocal_set?_mk,
            hP2'', hL2', show (2 : Nat) ≤ 35 by decide, show (35 : Nat) < 36 by decide]
          rw [Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, setMulLocal_values, hV2']
          rw [Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, setMulLocal_values, hV2']
          rw [hLsId _ (by simp [setMulLocal_values, hV2'])]
          exact hAfterTnz _ 1 (by rw [setMulLocal_params, hP2', hP1, hPC])
            (by rw [setMulLocal_len, hL2']) (by simp [setMulLocal_values, hV2'])
            (fun idx hIdx => by
              rw [setMulLocal_get_ne hP2'' (by decide) (by omega), hPres2 idx (by omega),
                hPres1 idx (by omega) (by omega), hPres idx hIdx])
            (by rw [setMulLocal_get_ne hP2'' (by decide) (by decide), h13_2])
            (by rw [setMulLocal_get_ne hP2'' (by decide) (by decide), hLoF])
            (by rw [setMulLocal_get_ne hP2'' (by decide) (by decide), hHiF])
            (setMulLocal_get_eq hP2'' hL2' (by decide) (by decide))
            ⟨fun _ => ⟨kCur, hTop, by omega, hDigNe⟩, fun _ => by decide⟩
        · push Not at hDigNe
          rw [hDigNe, ifFalse' (by decide : ¬ (UInt32.ofNat 0 ≠ 0)), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, hV2']
          rw [Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, hV2']
          rw [hLsId _ hV2']
          refine hAfterTnz ls2 tnzC (by rw [hP2', hP1, hPC]) hL2' hV2'
            (fun idx hIdx => by
              rw [hPres2 idx (by omega), hPres1 idx (by omega) (by omega), hPres idx hIdx])
            h13_2 hLoF hHiF h35_2 ?_
          rw [hTnzIff]
          constructor
          · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, h1, by omega, h3⟩
          · rintro ⟨r, h1, h2, h3⟩
            by_cases hr : r = kCur
            · subst hr; exact (h3 hDigNe).elim
            · exact ⟨r, h1, by omega, h3⟩
      · have hNotGe : ¬ (UInt32.ofNat (nOut - 2) ≤ UInt32.ofNat kCur) := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]; omega
        rw [ifFalse' hNotGe, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, hV2']
        rw [hLsId _ hV2']
        refine hAfterTnz ls2 tnzC (by rw [hP2', hP1, hPC]) hL2' hV2'
          (fun idx hIdx => by
            rw [hPres2 idx (by omega), hPres1 idx (by omega) (by omega), hPres idx hIdx])
          h13_2 hLoF hHiF h35_2 ?_
        rw [hTnzIff]
        constructor
        · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, h1, by omega, h3⟩
        · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, h1, by omega, h3⟩
  exact hGo nOut 0 _ 0 0 0 (Nat.sub_zero _) (Nat.zero_le _)
    (by simp [setMulLocal_params]) (by simp [setMulLocal_len, hL]) hVals
    (fun idx hIdx => by
      rw [locals_get_mk]
      repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by omega)])
    (by
      rw [locals_get_mk]
      exact setMulLocal_get_eq (by simp [setMulLocal_params, hP]) (by simp [setMulLocal_len, hL]) (by decide) (by decide))
    (by
      rw [locals_get_mk]
      repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide)]
      exact setMulLocal_get_eq hP hL (by decide) (by decide))
    (by
      rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide),
        setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide)]
      exact setMulLocal_get_eq (by simp [setMulLocal_params, hP]) (by simp [setMulLocal_len, hL]) (by decide) (by decide))
    (by
      rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide)]
      exact setMulLocal_get_eq (by simp [setMulLocal_params, hP]) (by simp [setMulLocal_len, hL]) (by decide) (by decide))
    (by simp [combaCarry])
    ⟨fun h => (h rfl).elim, fun ⟨r, h1, h2, _⟩ => by omega⟩

/-- WP for `mulDetermineExactCountProg`: sets local `6` (`count`) to the EXACT
output limb count `(naturalLimbs (xv * yv)).length` with ZERO memory modification! -/
private theorem wp_mulDetermineExactCount {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {xv yv : Nat} {aw bw : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hVals : ls.values = [])
    (hxPos : 0 < xv) (hyPos : 0 < yv)
    (hA : ls.get 0 = some (.i32 aw)) (hB : ls.get 1 = some (.i32 bw))
    (hRA : ReadsNatural st.mem aw xv) (hRB : ReadsNatural st.mem bw yv)
    (h2 : ls.get 2 = some (.i32 (UInt32.ofNat (naturalLimbs xv).length)))
    (h3 : ls.get 3 = some (.i32 (UInt32.ofNat (naturalLimbs yv).length)))
    (h4 : ls.get 4 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs xv).length))))
    (h5 : ls.get 5 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs yv).length))))
    (h7 : ls.get 7 = some (.i32 (UInt32.ofNat ((naturalLimbs xv).length + (naturalLimbs yv).length))))
    (hCapFit : 2 * ((naturalLimbs xv).length + (naturalLimbs yv).length) < UInt32.size)
    (hMinBnd : min (2 * (naturalLimbs xv).length) (2 * (naturalLimbs yv).length) ≤ 2 ^ 30)
    (hPost : ∀ ls',
      ls'.params = ls.params → ls'.locals.length = 34 → ls'.values = [] →
      (∀ idx, idx < 6 → ls'.get idx = ls.get idx) →
      ls'.get 6 = some (.i32 (UInt32.ofNat (naturalLimbs (xv * yv)).length)) →
      Wasm.wp n rest Q st ls' env) :
    Wasm.wp n (mulDetermineExactCountProg ++ rest) Q st ls env := by
  set na := (naturalLimbs xv).length
  set nb := (naturalLimbs yv).length
  have hNaPos : 0 < na := by
    cases h : naturalLimbs xv with
    | nil => exact (naturalLimbs_ne_nil xv h).elim
    | cons _ _ => simp [na, h]
  have hNbPos : 0 < nb := by
    cases h : naturalLimbs yv with
    | nil => exact (naturalLimbs_ne_nil yv h).elim
    | cons _ _ => simp [nb, h]
  have hCases := mul_limbs_length_cases hxPos hyPos
  rcases hCases with ⟨hLenLo, hLenHi, _, _, hFastHi, hFastLo, hDigitsIff⟩
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  have hSubNa : UInt32.ofNat na - 1 = UInt32.ofNat (na - 1) := u32_ofNat_sub_one hNaPos (by omega)
  have hSubNb : UInt32.ofNat nb - 1 = UInt32.ofNat (nb - 1) := u32_ofNat_sub_one hNbPos (by omega)
  have hSubCap : UInt32.ofNat (na + nb) - 1 = UInt32.ofNat (na + nb - 1) := u32_ofNat_sub_one (by omega) (by omega)
  simp only [mulDetermineExactCountProg, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, locals_get_mk, h2, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubNa,
    Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP, hL,
    show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide]
  have hLs1Eq : ({ setMulLocal ls 13 (.i32 (UInt32.ofNat (na - 1))) with values := ls.values } : Wasm.Locals) =
      setMulLocal ls 13 (.i32 (UInt32.ofNat (na - 1))) := rfl
  rw [hLs1Eq]
  set ls1 := setMulLocal ls 13 (.i32 (UInt32.ofNat (na - 1)))
  have hP1 : ls1.params.length = 2 := hP
  have hL1 : ls1.locals.length = 34 := by rw [setMulLocal_len, hL]
  apply wp_mulLoadLimb64 hP1 hL1 (by decide) (by decide)
    (by rw [setMulLocal_get_ne hP (by decide) (by decide), hA])
    (setMulLocal_get_eq hP hL (by decide) (by decide)) hRA (by omega)
  set ls2 := setMulLocal ls1 16 (.i64 (UInt64.ofNat (natLimb64 xv (na - 1))))
  have hP2 : ls2.params.length = 2 := hP1
  have hL2 : ls2.locals.length = 34 := by rw [setMulLocal_len, hL1]
  have h3_2 : ls2.get 3 = some (.i32 (UInt32.ofNat nb)) := by
    rw [setMulLocal_get_ne hP1 (by decide) (by decide), setMulLocal_get_ne hP (by decide) (by decide), h3]
  simp only [Wasm.wp_localGet_cons, locals_get_mk, h3_2, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubNb,
    Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP2, hL2,
    show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide]
  have hLs3Eq : ({ setMulLocal ls2 13 (.i32 (UInt32.ofNat (nb - 1))) with values := ls2.values } : Wasm.Locals) =
      setMulLocal ls2 13 (.i32 (UInt32.ofNat (nb - 1))) := rfl
  rw [hLs3Eq]
  set ls3 := setMulLocal ls2 13 (.i32 (UInt32.ofNat (nb - 1)))
  have hP3 : ls3.params.length = 2 := hP2
  have hL3 : ls3.locals.length = 34 := by rw [setMulLocal_len, hL2]
  apply wp_mulLoadLimb64 hP3 hL3 (by decide) (by decide)
    (by rw [setMulLocal_get_ne hP2 (by decide) (by decide), setMulLocal_get_ne hP1 (by decide) (by decide),
      setMulLocal_get_ne hP (by decide) (by decide), hB])
    (setMulLocal_get_eq hP2 hL2 (by decide) (by decide)) hRB (by omega)
  set ls4 := setMulLocal ls3 17 (.i64 (UInt64.ofNat (natLimb64 yv (nb - 1))))
  have hP4 : ls4.params.length = 2 := hP3
  have hL4 : ls4.locals.length = 34 := by rw [setMulLocal_len, hL3]
  have h16_4 : ls4.get 16 = some (.i64 (UInt64.ofNat (natLimb64 xv (na - 1)))) := by
    rw [setMulLocal_get_ne hP3 (by decide) (by decide), setMulLocal_get_ne hP2 (by decide) (by decide)]
    exact setMulLocal_get_eq hP1 hL1 (by decide) (by decide)
  have h17_4 : ls4.get 17 = some (.i64 (UInt64.ofNat (natLimb64 yv (nb - 1)))) :=
    setMulLocal_get_eq hP3 hL3 (by decide) (by decide)
  have hPres4 : ∀ idx, idx < 10 → ls4.get idx = ls.get idx := by
    intro idx hIdx
    rw [setMulLocal_get_ne hP3 (by decide) (by omega), setMulLocal_get_ne hP2 (by decide) (by omega),
      setMulLocal_get_ne hP1 (by decide) (by omega), setMulLocal_get_ne hP (by decide) (by omega)]
  apply wp_mul128Top hP4 hL4 h16_4 h17_4
  intro ls5 lo64 hi64 hP5 hL5 hV5 hPres5 hLo5 hHi5 hMul128
  have hP5' : ls5.params.length = 2 := by rw [hP5, hP4]
  have hTopAEq : (UInt64.ofNat (natLimb64 xv (na - 1))).toNat = natLimb64 xv (na - 1) :=
    UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using natLimb64_lt xv (na - 1))
  have hTopBEq : (UInt64.ofNat (natLimb64 yv (nb - 1))).toNat = natLimb64 yv (nb - 1) :=
    UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using natLimb64_lt yv (nb - 1))
  rw [hTopAEq, hTopBEq] at hMul128
  have h7_5 : ls5.get 7 = some (.i32 (UInt32.ofNat (na + nb))) := by
    rw [hPres5 7 (by omega), hPres4 7 (by decide), h7]
  have h16_5 : ls5.get 16 = some (.i64 (UInt64.ofNat (natLimb64 xv (na - 1)))) := by
    rw [hPres5 16 (by omega), h16_4]
  have h17_5 : ls5.get 17 = some (.i64 (UInt64.ofNat (natLimb64 yv (nb - 1)))) := by
    rw [hPres5 17 (by omega), h17_4]
  simp only [Wasm.wp_localGet_cons, locals_get_mk, hHi5, Wasm.wp_eqzI64_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hHi0 : hi64 = 0
  · subst hHi0
    rw [ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    have hLoProd : lo64.toNat = natLimb64 xv (na - 1) * natLimb64 yv (nb - 1) := by
      have : (0 : UInt64).toNat = 0 := rfl; omega
    set tA := UInt64.ofNat (natLimb64 xv (na - 1))
    set tB := UInt64.ofNat (natLimb64 yv (nb - 1))
    set s1V := lo64 + tA
    set s2V := s1V + tB
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLo5, h16_5, h17_5, Wasm.wp_addI64_cons,
      Wasm.wp_localSet_cons, setMulLocal_set?_mk, setMulLocal_get_eq, setMulLocal_get_ne, ne_eq, not_false_eq_true,
      setMulLocal_params_len, setMulLocal_len, setMulLocal_values, hP5', hL5, hV5, hVals,
      show (2 : Nat) ≤ 29 by decide, show (29 : Nat) < 36 by decide,
      show (2 : Nat) ≤ 30 by decide, show (30 : Nat) < 36 by decide,
      show (17 : Nat) ≠ 29 by decide, show (27 : Nat) ≠ 29 by decide,
      show (27 : Nat) ≠ 30 by decide, show (29 : Nat) ≠ 30 by decide,
      Wasm.wp_ltUI64_cons, Wasm.wp_or_cons]
    apply Wasm.wp_iff_cons rfl
    set ls6 := setMulLocal (setMulLocal ls5 29 (.i64 s1V)) 30 (.i64 s2V)
    have hP6 : ls6.params.length = 2 := hP5'
    have hL6 : ls6.locals.length = 34 := by simp [ls6, setMulLocal_len, hL5]
    have hV6 : ls6.values = [] := by simp [ls6, ls4, ls3, ls2, ls1, setMulLocal_values, hV5, hVals]
    have hPres6 : ∀ idx, idx < 10 → ls6.get idx = ls.get idx := by
      intro idx hIdx
      simp only [ls6]
      rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP5']) (by decide) (by omega),
        setMulLocal_get_ne hP5' (by decide) (by omega),
        hPres5 idx (by omega), hPres4 idx hIdx]
    have h7_6 : ls6.get 7 = some (.i32 (UInt32.ofNat (na + nb))) := by rw [hPres6 7 (by decide), h7]
    by_cases hOvf : s1V < lo64 ∨ s2V < s1V
    · have hCond1 : ((if s1V < lo64 then (1 : UInt32) else 0) ||| (if s2V < s1V then 1 else 0)) ≠ 0 := by
        rcases hOvf with h | h
        · rw [ifTrue' h]; by_cases h2 : s2V < s1V <;> simp [h2]
        · rw [ifTrue' h]; by_cases h1 : s1V < lo64 <;> simp [h1]
      rw [ifTrue' hCond1]
      have hShlCap : UInt32.ofNat (na + nb) <<< (1 : UInt32) = UInt32.ofNat (2 * (na + nb)) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' hCapFit]
        change ((na + nb) <<< (1 % 32)) % 2 ^ 32 = 2 * (na + nb)
        rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by have := hCapFit; rw [UInt32.size] at this; omega)]; omega
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_mk, h7_6,
        Wasm.wp_const_cons, Wasm.wp_shl_cons, show ((1 : UInt32) % 32) = 1 from rfl, hShlCap,
        Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP6, hL6,
        show (2 : Nat) ≤ 8 by decide, show (8 : Nat) < 36 by decide, setMulLocal_with_values]
      set ls7 := setMulLocal ls6 8 (.i32 (UInt32.ofNat (2 * (na + nb))))
      have hP7 : ls7.params.length = 2 := hP6
      have hL7 : ls7.locals.length = 34 := by rw [setMulLocal_len, hL6]
      have hV7 : ls7.values = [] := hV6
      have hLs7Mk : ({ ls7 with values := ls4.values } : Wasm.Locals) = ls7 := by
        have : ls4.values = [] := by simp [ls4, ls3, ls2, ls1, setMulLocal_values, hVals]
        rw [this]; exact hLsId _ hV7
      rw [hLs7Mk]
      apply wp_mulCombaPass_dry hP7 hL7 hV7
        (by rw [setMulLocal_get_ne hP6 (by decide) (by decide), hPres6 0 (by decide), hA])
        (by rw [setMulLocal_get_ne hP6 (by decide) (by decide), hPres6 1 (by decide), hB])
        hRA hRB
        (by rw [setMulLocal_get_ne hP6 (by decide) (by decide), hPres6 4 (by decide), h4])
        (by rw [setMulLocal_get_ne hP6 (by decide) (by decide), hPres6 5 (by decide), h5])
        (setMulLocal_get_eq hP6 hL6 (by decide) (by decide))
        (by omega) (by omega) hCapFit (by omega) (by omega) hMinBnd
      intro ls8 tnz hP8 hL8 hV8 hPres8 h35_8 hTnzIff
      have hP8' : ls8.params.length = 2 := by rw [hP8, hP7]
      have h7_8 : ls8.get 7 = some (.i32 (UInt32.ofNat (na + nb))) := by
        rw [hPres8 7 (by decide), setMulLocal_get_ne hP6 (by decide) (by decide), h7_6]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h35_8]
      apply Wasm.wp_iff_cons rfl
      by_cases hTnz : tnz ≠ 0
      · have hLenEq : (naturalLimbs (xv * yv)).length = na + nb := hDigitsIff.mp (hTnzIff.mp hTnz)
        rw [ifTrue' hTnz]
        simp only [Wasm.wp_localGet_cons, locals_get_mk, h7_8, Wasm.wp_localSet_cons,
          setMulLocal_set?_mk, hP8', hL8, show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          ls4, ls3, ls2, ls1, setMulLocal_values, hV8, hV6, hVals]
        rw [hLsId _ (by simp [setMulLocal_values, hV8])]
        exact hPost _ (by rw [setMulLocal_params, hP8, setMulLocal_params]; simpa [ls6, ls4, ls3, ls2, ls1, setMulLocal_params] using hP5)
          (by rw [setMulLocal_len, hL8]) hV8
          (fun idx hIdx => by
            rw [setMulLocal_get_ne hP8' (by decide) (by omega), hPres8 idx (by omega),
              setMulLocal_get_ne hP6 (by decide) (by omega), hPres6 idx (by omega)])
          (by rw [hLenEq]; exact setMulLocal_get_eq hP8' hL8 (by decide) (by decide))
      · push Not at hTnz
        have hNotMax : (naturalLimbs (xv * yv)).length ≠ na + nb := by
          intro hEq; exact (hTnzIff.mpr (hDigitsIff.mpr hEq)) hTnz
        have hLenEq : (naturalLimbs (xv * yv)).length = na + nb - 1 := by omega
        rw [ifFalse' (by simp [hTnz])]
        simp only [Wasm.wp_localGet_cons, locals_get_mk, h7_8, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubCap,
          Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP8', hL8,
          show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          ls4, ls3, ls2, ls1, setMulLocal_values, hV8, hV6, hVals]
        rw [hLsId _ (by simp [setMulLocal_values, hV8])]
        exact hPost _ (by rw [setMulLocal_params, hP8, setMulLocal_params]; simpa [ls6, ls4, ls3, ls2, ls1, setMulLocal_params] using hP5)
          (by rw [setMulLocal_len, hL8]) hV8
          (fun idx hIdx => by
            rw [setMulLocal_get_ne hP8' (by decide) (by omega), hPres8 idx (by omega),
              setMulLocal_get_ne hP6 (by decide) (by omega), hPres6 idx (by omega)])
          (by rw [hLenEq]; exact setMulLocal_get_eq hP8' hL8 (by decide) (by decide))
    · push Not at hOvf
      rcases hOvf with ⟨hNo1, hNo2⟩
      have hNo1N : lo64.toNat + tA.toNat < 2 ^ 64 := by
        by_contra hGe; push Not at hGe
        have hS1Def : s1V.toNat = (lo64.toNat + tA.toNat) % 2 ^ 64 := UInt64.toNat_add ..
        have hLtA := tA.toNat_lt; change tA.toNat < 2 ^ 64 at hLtA
        have hLtLo := lo64.toNat_lt; change lo64.toNat < 2 ^ 64 at hLtLo
        have : s1V.toNat = lo64.toNat + tA.toNat - 2 ^ 64 := by rw [hS1Def]; omega
        have : s1V < lo64 := by rw [UInt64.lt_iff_toNat_lt]; omega
        exact absurd this hNo1
      have hS1Nat : s1V.toNat = lo64.toNat + tA.toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hNo1N
      have hNo2N : s1V.toNat + tB.toNat < 2 ^ 64 := by
        by_contra hGe; push Not at hGe
        have hS2Def : s2V.toNat = (s1V.toNat + tB.toNat) % 2 ^ 64 := UInt64.toNat_add ..
        have hLtB := tB.toNat_lt; change tB.toNat < 2 ^ 64 at hLtB
        have hLt1 := s1V.toNat_lt; change s1V.toNat < 2 ^ 64 at hLt1
        have : s2V.toNat = s1V.toNat + tB.toNat - 2 ^ 64 := by rw [hS2Def]; omega
        have : s2V < s1V := by rw [UInt64.lt_iff_toNat_lt]; omega
        exact absurd this hNo2
      have hProdLt : natLimb64 xv (na - 1) * natLimb64 yv (nb - 1) + natLimb64 xv (na - 1) +
          natLimb64 yv (nb - 1) < 2 ^ 64 := by
        have hSumLt : lo64.toNat + tA.toNat + tB.toNat < 2 ^ 64 := by omega
        change tA.toNat = _ at hTopAEq; change tB.toNat = _ at hTopBEq
        rwa [hLoProd, hTopAEq, hTopBEq] at hSumLt
      have hLenEq : (naturalLimbs (xv * yv)).length = na + nb - 1 := hFastLo hProdLt
      have hCond0 : ((if s1V < lo64 then (1 : UInt32) else 0) ||| (if s2V < s1V then 1 else 0)) = 0 := by
        rw [ifFalse' hNo1, ifFalse' hNo2]; rfl
      rw [hCond0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h7_6, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubCap,
        Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP6, hL6,
        show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        ls4, ls3, ls2, ls1, setMulLocal_values, hV6, hVals]
      rw [hLsId _ (by simp [setMulLocal_values, hV6])]
      exact hPost _ (by rw [setMulLocal_params]; simpa [ls6, ls4, ls3, ls2, ls1, setMulLocal_params] using hP5)
        (by rw [setMulLocal_len, hL6]) hV6
        (fun idx hIdx => by rw [setMulLocal_get_ne hP6 (by decide) (by omega), hPres6 idx (by omega)])
        (by rw [hLenEq]; exact setMulLocal_get_eq hP6 hL6 (by decide) (by decide))
  · have hHiPos : 0 < hi64.toNat := by
      by_contra h; push Not at h
      exact hHi0 (UInt64.toNat_inj.mp (by change hi64.toNat = 0; omega))
    have hGe64 : 2 ^ 64 ≤ natLimb64 xv (na - 1) * natLimb64 yv (nb - 1) := by
      have : 2 ^ 64 ≤ 2 ^ 64 * hi64.toNat := Nat.le_mul_of_pos_right _ hHiPos
      omega
    have hLenEq : (naturalLimbs (xv * yv)).length = na + nb := hFastHi hGe64
    rw [ifFalse' hHi0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h7_5, Wasm.wp_localSet_cons,
      setMulLocal_set?_mk, hP5', hL5, show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide,
      Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      ls4, ls3, ls2, ls1, setMulLocal_values, hV5, hVals]
    rw [hLsId _ (by simp [ls4, ls3, ls2, ls1, setMulLocal_values, hV5, hVals])]
    exact hPost _ (by rw [setMulLocal_params, hP5]; rfl) (by rw [setMulLocal_len, hL5])
      (by simp [ls4, ls3, ls2, ls1, setMulLocal_values, hV5, hVals])
      (fun idx hIdx => by rw [setMulLocal_get_ne hP5' (by decide) (by omega), hPres5 idx (by omega), hPres4 idx (by omega)])
      (by rw [hLenEq]; exact setMulLocal_get_eq hP5' hL5 (by decide) (by decide))

/-- WP for `mulCombaPassProg true` (direct-write pass into pre-allocated `out`):
writes all `2 * count` 32-bit digits of `xv * yv` directly into `[out + 32, out + 32 + 8 * count)`,
producing `writeDigits32Wasm st.mem out (xv * yv) (2 * count)`! -/
private theorem wp_mulCombaPass_write {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {xv yv : Nat} {aw bw out : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hVals : ls.values = [])
    (hxPos : 0 < xv) (hyPos : 0 < yv)
    (hA : ls.get 0 = some (.i32 aw)) (hB : ls.get 1 = some (.i32 bw))
    (hRA : ReadsNatural st.mem aw xv) (hRB : ReadsNatural st.mem bw yv)
    (hDisjA : OperandDisjoint aw xv out.toNat (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hDisjB : OperandDisjoint bw yv out.toNat (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (h4 : ls.get 4 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs xv).length))))
    (h5 : ls.get 5 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs yv).length))))
    (h8 : ls.get 8 = some (.i32 (UInt32.ofNat (2 * (naturalLimbs (xv * yv)).length))))
    (h9 : ls.get 9 = some (.i32 out))
    (hOutFit : out.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length ≤ UInt32.size)
    (hOutIn : out.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length ≤ st.mem.pages * wasmPageBytes)
    (hNaFit : 2 * (naturalLimbs xv).length < UInt32.size)
    (hNbFit : 2 * (naturalLimbs yv).length < UInt32.size)
    (hMinBnd : min (2 * (naturalLimbs xv).length) (2 * (naturalLimbs yv).length) ≤ 2 ^ 30)
    (hPost : ∀ ls',
      ls'.params = ls.params → ls'.locals.length = 34 → ls'.values = [] →
      (∀ idx, idx < 10 → ls'.get idx = ls.get idx) →
      Wasm.wp n rest Q
        { st with mem := writeDigits32Wasm st.mem out (xv * yv) (2 * (naturalLimbs (xv * yv)).length) }
        ls' env) :
    Wasm.wp n (mulCombaPassProg true ++ rest) Q st ls env := by
  set na32 := 2 * (naturalLimbs xv).length
  set nb32 := 2 * (naturalLimbs yv).length
  set nOut := 2 * (naturalLimbs (xv * yv)).length
  have hB32 : headerBytes = 32 := rfl
  have hL8 : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hNOutFit : nOut < UInt32.size := by rw [hB32, hL8, h32] at hOutFit; omega
  have hxLt : xv < 2 ^ (32 * na32) := by
    have := nat_lt_pow64_limbs xv; rwa [show 32 * na32 = 64 * (naturalLimbs xv).length by omega]
  have hyLt : yv < 2 ^ (32 * nb32) := by
    have := nat_lt_pow64_limbs yv; rwa [show 32 * nb32 = 64 * (naturalLimbs yv).length by omega]
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  have hWriteDisj : ∀ k (hk : k ≤ nOut) p,
      (p < out.toNat + headerBytes ∨ out.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length ≤ p) →
      (writeDigits32Wasm st.mem out (xv * yv) k).bytes p = st.mem.bytes p := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk p hp
      have hBaseNat : (out + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat =
          out.toNat + headerBytes + 4 * k := by
        rw [hB32, hL8, h32] at hOutFit; rw [hB32]
        rw [UInt32.toNat_add, UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 + 4 * k < 2 ^ 32 by omega)]
      rw [writeDigits32Wasm, FirTalos.Linking.mem_write32_byte_outside (by
          rw [hBaseNat, hB32]; rw [hB32, hL8] at hp; omega)]
      exact ih (by omega) p hp
  have hRA_at : ∀ k (hk : k ≤ nOut), ReadsNatural (writeDigits32Wasm st.mem out (xv * yv) k) aw xv := by
    intro k hk
    refine ReadsNatural.of_mem_agree hRA (by rw [writeDigits32Wasm_pages]) fun hBig p h1 h2 => ?_
    have hD := hDisjA hBig
    rw [hB32] at h1; rw [hB32, hL8] at hD h2
    exact hWriteDisj k hk p (by rw [hB32, hL8]; omega)
  have hRB_at : ∀ k (hk : k ≤ nOut), ReadsNatural (writeDigits32Wasm st.mem out (xv * yv) k) bw yv := by
    intro k hk
    refine ReadsNatural.of_mem_agree hRB (by rw [writeDigits32Wasm_pages]) fun hBig p h1 h2 => ?_
    have hD := hDisjB hBig
    rw [hB32] at h1; rw [hB32, hL8] at hD h2
    exact hWriteDisj k hk p (by rw [hB32, hL8]; omega)
  simp only [mulCombaPassProg, ↓reduceIte, List.cons_append, List.nil_append,
    Wasm.wp_constI64_cons, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    setMulLocal_set?_mk, setMulLocal_params_len, setMulLocal_len, hP, hL,
    show (2 : Nat) ≤ 31 by decide, show (31 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 32 by decide, show (32 : Nat) < 36 by decide,
    show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide]
  apply Wasm.wp_block_cons
  have hGo : ∀ (rem kCur : Nat) (lsC : Wasm.Locals) (loC hiC : UInt64),
      nOut - kCur = rem → kCur ≤ nOut →
      lsC.params = ls.params → lsC.locals.length = 34 → lsC.values = [] →
      (∀ idx, idx < 10 → lsC.get idx = ls.get idx) →
      lsC.get 13 = some (.i32 (UInt32.ofNat kCur)) →
      lsC.get 31 = some (.i64 loC) → lsC.get 32 = some (.i64 hiC) →
      loC.toNat + 2 ^ 64 * hiC.toNat = combaCarry xv yv na32 nb32 kCur →
      Wasm.wp n [.loop 0 0 (mulCombaOuterBodyProg true)]
        (fun c => match c with
          | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break (m + 1) st' s' => Q (.Break m st' s')
          | other => Q other)
        { st with mem := writeDigits32Wasm st.mem out (xv * yv) kCur } lsC env := by
    intro rem
    induction rem with
    | zero =>
      intro kCur lsC loC hiC hRem hkLe hPC hLC hVC hPres hKC _ _ _
      have hEq : kCur = nOut := by omega
      subst kCur
      have h8C : lsC.get 8 = some (.i32 (UInt32.ofNat nOut)) := by rw [hPres 8 (by decide), h8]
      apply wp_loop_round
      simp only [mulCombaOuterBodyProg, ↓reduceIte, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, hKC, h8C, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_br_cons, List.take_zero, List.drop_zero, hVals, List.nil_append]
      rw [hLsId _ hVC]
      exact hPost lsC hPC hLC hVC hPres
    | succ rem ih =>
      intro kCur lsC loC hiC hRem hkLe hPC hLC hVC hPres hKC hLoC hHiC hCarryC
      have hKLt : kCur < nOut := by omega
      have hP2 : lsC.params.length = 2 := by rw [hPC, hP]
      have h8C : lsC.get 8 = some (.i32 (UInt32.ofNat nOut)) := by rw [hPres 8 (by decide), h8]
      have h4C : lsC.get 4 = some (.i32 (UInt32.ofNat na32)) := by rw [hPres 4 (by decide), h4]
      have h5C : lsC.get 5 = some (.i32 (UInt32.ofNat nb32)) := by rw [hPres 5 (by decide), h5]
      have h0C : lsC.get 0 = some (.i32 aw) := by rw [hPres 0 (by decide), hA]
      have h1C : lsC.get 1 = some (.i32 bw) := by rw [hPres 1 (by decide), hB]
      have hNeEnd : UInt32.ofNat kCur ≠ UInt32.ofNat nOut := by
        intro h; have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hNOutFit] at this; omega
      apply wp_loop_round
      simp only [mulCombaOuterBodyProg, ↓reduceIte, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, hKC, h8C, Wasm.wp_eq_cons, ifFalse' hNeEnd]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hVC]
      rw [hLsId _ hVC]
      apply wp_mulCombaColSetup hP2 hLC hVC hNaFit hNbFit (by omega) h4C h5C hKC
      intro ls1 hP1 hL1 hV1 hPres1 h10_1 h11_1
      have hP1' : ls1.params.length = 2 := by rw [hP1, hP2]
      have h0_1 : ls1.get 0 = some (.i32 aw) := by rw [hPres1 0 (by decide) (by decide), h0C]
      have h1_1 : ls1.get 1 = some (.i32 bw) := by rw [hPres1 1 (by decide) (by decide), h1C]
      have h13_1 : ls1.get 13 = some (.i32 (UInt32.ofNat kCur)) := by rw [hPres1 13 (by decide) (by decide), hKC]
      have h31_1 : ls1.get 31 = some (.i64 loC) := by rw [hPres1 31 (by decide) (by decide), hLoC]
      have h32_1 : ls1.get 32 = some (.i64 hiC) := by rw [hPres1 32 (by decide) (by decide), hHiC]
      have hNOutLe : nOut ≤ na32 + nb32 := by
        have := (mul_limbs_length_cases hxPos hyPos).2.1
        show 2 * (naturalLimbs (xv * yv)).length ≤ 2 * (naturalLimbs xv).length + 2 * (naturalLimbs yv).length
        omega
      apply wp_mulCombaInner (st := { st with mem := writeDigits32Wasm st.mem out (xv * yv) kCur })
        hP1' hL1 hV1 h0_1 h1_1 (hRA_at kCur hkLe) (hRB_at kCur hkLe)
        hNaFit hNbFit (by omega) hMinBnd h13_1 h10_1 h11_1 h31_1 h32_1 (Nat.le_refl _)
        (by unfold combaIStart combaIEnd; by_cases hk : kCur < nb32 <;> simp only [hk, ↓reduceIte] <;> omega)
        (by rw [sumRange_empty (Nat.le_refl _), Nat.add_zero]; exact hCarryC)
      intro ls2 loF hiF hP2' hL2' hV2' hPres2 hLoF hHiF hAccF hHiBnd
      have hP2'' : ls2.params.length = 2 := by rw [hP2', hP1']
      have h9_2 : ls2.get 9 = some (.i32 out) := by
        rw [hPres2 9 (by omega), hPres1 9 (by decide) (by decide), hPres 9 (by decide), h9]
      have h13_2 : ls2.get 13 = some (.i32 (UInt32.ofNat kCur)) := by rw [hPres2 13 (by omega), h13_1]
      have hDigEq : UInt32.ofNat (loF.toNat % 2 ^ 32) = UInt32.ofNat (natDigit32 (xv * yv) kCur) := by
        have hMod : loF.toNat % 2 ^ 32 = combaDigit xv yv na32 nb32 kCur := by
          unfold combaDigit
          rw [← hAccF, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_assoc,
            Nat.add_mul_mod_self_left]
        rw [hMod, comba_exact_digits hxLt hyLt kCur]
      have hShl2 : UInt32.ofNat kCur <<< (2 : UInt32) = UInt32.ofNat (4 * kCur) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by rw [hB32, hL8, h32] at hOutFit; omega)]
        change (kCur <<< (2 % 32)) % 2 ^ 32 = 4 * kCur
        rw [show (2 % 32 : Nat) = 2 from rfl, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by rw [hB32, hL8, h32] at hOutFit; omega)]; omega
      have hAddrNat : (out + UInt32.ofNat headerBytes + UInt32.ofNat (4 * kCur)).toNat =
          out.toNat + headerBytes + 4 * kCur := by
        rw [hB32, hL8, h32] at hOutFit; rw [hB32]
        rw [UInt32.toNat_add, UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 + 4 * kCur < 2 ^ 32 by omega)]
      have hNotOob : ¬ ((out + UInt32.ofNat headerBytes + UInt32.ofNat (4 * kCur)).toNat +
          (0 : UInt32).toNat + 4 > (writeDigits32Wasm st.mem out (xv * yv) kCur).pages * 65536) := by
        have hW : wasmPageBytes = 65536 := rfl
        rw [hAddrNat, writeDigits32Wasm_pages]
        rw [hW, hB32, hL8] at hOutIn; rw [hB32]
        change ¬ (_ + 0 + 4 > _); omega
      have hK1 : (1 : UInt32) + UInt32.ofNat kCur = UInt32.ofNat (kCur + 1) := u32_one_add_ofNat (by omega)
      obtain ⟨hShiftEq, _⟩ := comba_shift32_arith loF hiF hHiBnd
      simp only [mulAddrProg, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, h9_2, h13_2, hLoF, hHiF, Wasm.wp_const_cons, Wasm.wp_add_cons,
        Wasm.wp_shl_cons, show ((2 : UInt32) % 32) = 2 from rfl, hShl2, u32_addr_comm,
        Wasm.wp_wrapI64_cons, hDigEq, Wasm.wp_store32_cons,
        hNotOob, ↓reduceIte, UInt32.add_zero,
        Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_orI64_cons,
        show ((32 : UInt64) % 64) = 32 from rfl,
        hK1, Wasm.wp_localSet_cons, setMulLocal_set?_mk, setMulLocal_get_ne, ne_eq, not_false_eq_true,
        setMulLocal_params_len, setMulLocal_len, setMulLocal_values, hP2'', hL2', hV2', hVC,
        show (2 : Nat) ≤ 31 by decide, show (31 : Nat) < 36 by decide,
        show (2 : Nat) ≤ 32 by decide, show (32 : Nat) < 36 by decide,
        show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide,
        show (32 : Nat) ≠ 31 by decide, show (13 : Nat) ≠ 32 by decide, show (13 : Nat) ≠ 31 by decide,
        Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
      exact ih (kCur + 1) _ ((loF >>> 32) ||| (hiF <<< 32)) (hiF >>> 32)
        (by omega) (by omega)
        (by rw [setMulLocal_params, setMulLocal_params, setMulLocal_params, hP2', hP1, hPC])
        (by simp [setMulLocal_len, hL2']) rfl
        (fun idx hIdx => by
          rw [locals_get_mk]
          repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP2'']) (by decide) (by omega)]
          rw [hPres2 idx (by omega), hPres1 idx (by omega) (by omega), hPres idx hIdx])
        (by
          rw [locals_get_mk]
          exact setMulLocal_get_eq (by simp [setMulLocal_params, hP2'']) (by simp [setMulLocal_len, hL2']) (by decide) (by decide))
        (by
          rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP2'']) (by decide) (by decide),
            setMulLocal_get_ne (by simp [setMulLocal_params, hP2'']) (by decide) (by decide)]
          exact setMulLocal_get_eq hP2'' hL2' (by decide) (by decide))
        (by
          rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP2'']) (by decide) (by decide)]
          exact setMulLocal_get_eq (by simp [setMulLocal_params, hP2'']) (by simp [setMulLocal_len, hL2']) (by decide) (by decide))
        (by rw [hShiftEq, hAccF]; rfl)
  exact hGo nOut 0 _ 0 0 (Nat.sub_zero _) (Nat.zero_le _)
    (by simp [setMulLocal_params]) (by simp [setMulLocal_len, hL]) hVals
    (fun idx hIdx => by
      rw [locals_get_mk]
      repeat rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by omega)])
    (by
      rw [locals_get_mk]
      exact setMulLocal_get_eq (by simp [setMulLocal_params, hP]) (by simp [setMulLocal_len, hL]) (by decide) (by decide))
    (by
      rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide),
        setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide)]
      exact setMulLocal_get_eq hP hL (by decide) (by decide))
    (by
      rw [locals_get_mk, setMulLocal_get_ne (by simp [setMulLocal_params, hP]) (by decide) (by decide)]
      exact setMulLocal_get_eq (by simp [setMulLocal_params, hP]) (by simp [setMulLocal_len, hL]) (by decide) (by decide))
    (by simp [combaCarry])

/-- WP for the 64-bit limb copy loop in `mulCopyOtherIfOneProg`: copies all
`(naturalLimbs ov).length` limbs from `other` into `out`, producing
`writeLimbs64Prefix st.mem out ov (naturalLimbs ov).length`! -/
private theorem wp_mulCopyLoop {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {other ov : Nat} {ow out : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 34) (hVals : ls.values = [])
    (hOtherIdx : other < 2)
    (hO : ls.get other = some (.i32 ow))
    (hRO : ReadsNatural st.mem ow ov)
    (hBig : maxImmediatePayload < ov)
    (hDisj : OperandDisjoint ow ov out.toNat (headerBytes + naturalLimbBytes * (naturalLimbs ov).length))
    (h6 : ls.get 6 = some (.i32 (UInt32.ofNat (naturalLimbs ov).length)))
    (h9 : ls.get 9 = some (.i32 out))
    (h10 : ls.get 10 = some (.i32 0))
    (hOutFit : out.toNat + headerBytes + naturalLimbBytes * (naturalLimbs ov).length ≤ UInt32.size)
    (hOutIn : out.toNat + headerBytes + naturalLimbBytes * (naturalLimbs ov).length ≤ st.mem.pages * wasmPageBytes)
    (hPost : ∀ ls',
      ls'.params = ls.params → ls'.locals.length = 34 → ls'.values = [] →
      ls'.get 9 = some (.i32 out) →
      Wasm.wp n rest Q
        { st with mem := writeLimbs64Prefix st.mem out ov (naturalLimbs ov).length }
        ls' env) :
    Wasm.wp n (.block 0 0 [.loop 0 0 (
      [.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
      mulAddrProg 9 10 3 ++ mulAddrProg other 10 3 ++
      [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0])] :: rest)
      Q st ls env := by
  set cnt := (naturalLimbs ov).length
  have hB32 : headerBytes = 32 := rfl
  have hL8 : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hCntFit : cnt < UInt32.size := by rw [hB32, hL8, h32] at hOutFit; omega
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  have hPages : ∀ k, (writeLimbs64Prefix st.mem out ov k).pages = st.mem.pages := by
    intro k; induction k with | zero => rfl | succ k ih => simpa [writeLimbs64Prefix, Wasm.Mem.write64] using ih
  have hWriteDisj : ∀ k (hk : k ≤ cnt) p,
      (p < out.toNat + headerBytes ∨ out.toNat + headerBytes + naturalLimbBytes * cnt ≤ p) →
      (writeLimbs64Prefix st.mem out ov k).bytes p = st.mem.bytes p := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk p hp
      have hBaseNat : (out + UInt32.ofNat headerBytes + UInt32.ofNat (8 * k)).toNat =
          out.toNat + headerBytes + 8 * k := by
        rw [hB32, hL8, h32] at hOutFit; rw [hB32]
        rw [UInt32.toNat_add, UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 + 8 * k < 2 ^ 32 by omega)]
      rw [writeLimbs64Prefix]
      have hOut8 : p < (out + UInt32.ofNat headerBytes + UInt32.ofNat (8 * k)).toNat ∨
          (out + UInt32.ofNat headerBytes + UInt32.ofNat (8 * k)).toNat + 8 ≤ p := by
        rw [hBaseNat, hB32]; rw [hB32, hL8] at hp; omega
      have hWrite64Out : ∀ (m : Wasm.Mem) (a : UInt32) (v : UInt64),
          (p < a.toNat ∨ a.toNat + 8 ≤ p) → (m.write64 a v).bytes p = m.bytes p := by
        intro m a v ho
        simp only [Wasm.Mem.write64]
        have h0 : p ≠ a.toNat := by omega
        have h1 : p ≠ a.toNat + 1 := by omega
        have h2 : p ≠ a.toNat + 2 := by omega
        have h3 : p ≠ a.toNat + 3 := by omega
        have h4 : p ≠ a.toNat + 4 := by omega
        have h5 : p ≠ a.toNat + 5 := by omega
        have h6' : p ≠ a.toNat + 6 := by omega
        have h7 : p ≠ a.toNat + 7 := by omega
        simp [h0, h1, h2, h3, h4, h5, h6', h7]
      rw [hWrite64Out _ _ _ hOut8]
      exact ih (by omega) p hp
  have hRO_at : ∀ k (hk : k ≤ cnt), ReadsNatural (writeLimbs64Prefix st.mem out ov k) ow ov := by
    intro k hk
    refine ReadsNatural.of_mem_agree hRO (by rw [hPages]) fun hB' p h1 h2 => ?_
    have hD := hDisj hB'
    rw [hB32] at h1; rw [hB32, hL8] at hD h2
    exact hWriteDisj k hk p (by rw [hB32, hL8]; omega)
  apply Wasm.wp_block_cons
  have hGo : ∀ (rem iCur : Nat) (lsC : Wasm.Locals),
      cnt - iCur = rem → iCur ≤ cnt →
      lsC.params = ls.params → lsC.locals.length = 34 → lsC.values = [] →
      lsC.get other = some (.i32 ow) →
      lsC.get 6 = some (.i32 (UInt32.ofNat cnt)) →
      lsC.get 9 = some (.i32 out) →
      lsC.get 10 = some (.i32 (UInt32.ofNat iCur)) →
      Wasm.wp n [.loop 0 0 (
        [.localGet 10, .localGet 6, .eq, .iff 0 0 [.br 2] []] ++
        mulAddrProg 9 10 3 ++ mulAddrProg other 10 3 ++
        [.load64 0, .store64 0, .localGet 10, .const 1, .add, .localSet 10, .br 0])]
        (fun c => match c with
          | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break 0 st' s' => Wasm.wp n rest Q st' { s' with values := s'.values.take 0 ++ ls.values.drop 0 } env
          | .Break (m + 1) st' s' => Q (.Break m st' s')
          | other => Q other)
        { st with mem := writeLimbs64Prefix st.mem out ov iCur } lsC env := by
    intro rem
    induction rem with
    | zero =>
      intro iCur lsC hRem _ hPC hLC hVC _ h6C h9C h10C
      have hEq : iCur = cnt := by omega
      subst iCur
      apply wp_loop_round
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_mk, h10C, h6C, Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_br_cons, List.take_zero, List.drop_zero, hVals, List.nil_append]
      rw [hLsId _ hVC]
      exact hPost lsC hPC hLC hVC h9C
    | succ rem ih =>
      intro iCur lsC hRem hiLe hPC hLC hVC hOC h6C h9C h10C
      have hiLt : iCur < cnt := by omega
      have hP2 : lsC.params.length = 2 := by rw [hPC, hP]
      have hNe : UInt32.ofNat iCur ≠ UInt32.ofNat cnt := by
        intro h; have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCntFit] at this; omega
      have hROCur := hRO_at iCur hiLe
      rcases hROCur with ⟨hImm, _⟩ | ⟨_, _, _, hR64, _⟩
      · omega
      obtain ⟨hSrcAddr, hSrcIn, hSrcVal⟩ := hR64 iCur hiLt
      have hShl3 : UInt32.ofNat iCur <<< (3 : UInt32) = UInt32.ofNat (8 * iCur) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by rw [hB32, hL8, h32] at hOutFit; omega)]
        change (iCur <<< (3 % 32)) % 2 ^ 32 = 8 * iCur
        rw [show (3 % 32 : Nat) = 3 from rfl, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by rw [hB32, hL8, h32] at hOutFit; omega)]; omega
      have hDstAddr : (out + UInt32.ofNat headerBytes + UInt32.ofNat (8 * iCur)).toNat =
          out.toNat + headerBytes + 8 * iCur := by
        rw [hB32, hL8, h32] at hOutFit; rw [hB32]
        rw [UInt32.toNat_add, UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show out.toNat + 32 + 8 * iCur < 2 ^ 32 by omega)]
      have hSrcNotOob : ¬ ((ow + UInt32.ofNat headerBytes + UInt32.ofNat (8 * iCur)).toNat +
          (0 : UInt32).toNat + 8 > (writeLimbs64Prefix st.mem out ov iCur).pages * 65536) := by
        have hW : wasmPageBytes = 65536 := rfl
        rw [hW] at hSrcIn; change ¬ (_ + 0 + 8 > _); omega
      have hDstNotOob : ¬ ((out + UInt32.ofNat headerBytes + UInt32.ofNat (8 * iCur)).toNat +
          (0 : UInt32).toNat + 8 > (writeLimbs64Prefix st.mem out ov iCur).pages * 65536) := by
        have hW : wasmPageBytes = 65536 := rfl
        have hOutIn' : out.toNat + 32 + 8 * cnt ≤ st.mem.pages * 65536 := by
          simpa only [cnt, hB32, hL8, hW] using hOutIn
        rw [hDstAddr, hPages, hB32]
        change ¬ (out.toNat + 32 + 8 * iCur + 0 + 8 > st.mem.pages * 65536)
        have hLe : out.toNat + 32 + 8 * iCur + 0 + 8 ≤ out.toNat + 32 + 8 * cnt := by
          clear * - hiLt; omega
        exact Nat.not_lt.mpr (Nat.le_trans hLe hOutIn')
      have hI1 : (1 : UInt32) + UInt32.ofNat iCur = UInt32.ofNat (iCur + 1) :=
        u32_one_add_ofNat (Nat.lt_of_le_of_lt hiLt hCntFit)
      apply wp_loop_round
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_mk, h10C, h6C,
        Wasm.wp_eq_cons, ifFalse' hNe]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hVC]
      rw [hLsId _ hVC]
      simp only [mulAddrProg, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, h9C, hOC, h10C, Wasm.wp_const_cons, Wasm.wp_add_cons,
        Wasm.wp_shl_cons, show ((3 : UInt32) % 32) = 3 from rfl, hShl3, u32_addr_comm,
        Wasm.wp_load64_cons, hSrcNotOob, ↓reduceIte, UInt32.add_zero,
        hSrcVal, Wasm.wp_store64_cons, hDstNotOob, hI1, Wasm.wp_localSet_cons,
        setMulLocal_set?_mk, hP2, hLC, show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 36 by decide,
        Wasm.wp_br_cons, List.take_zero, List.drop_zero, setMulLocal_values, hVC, List.nil_append]
      exact ih (iCur + 1) _ (by omega) (by omega) hPC (by rw [setMulLocal_len, hLC]) rfl
        (by rw [locals_get_mk, setMulLocal_get_ne hP2 (by decide) (by omega), hOC])
        (by rw [locals_get_mk, setMulLocal_get_ne hP2 (by decide) (by decide), h6C])
        (by rw [locals_get_mk, setMulLocal_get_ne hP2 (by decide) (by decide), h9C])
        (by rw [locals_get_mk]; exact setMulLocal_get_eq hP2 hLC (by decide) (by decide))
  exact hGo cnt 0 ls (Nat.sub_zero _) (Nat.zero_le _) rfl hL hVals hO h6 h9 h10

/-! ### 6d.4. Top-level arbitrary-precision `mulGenericFunction` refinement -/

/-- Minimal transitive helper installation bundle for `Nat.mul` (`JointTable`-ready):
contains ONLY the exact helpers called by `mulFunction` and `mulGenericFunction`
(`validateNatural`, `naturalCount`, `naturalLow`, `naturalHigh`, `makeNatural`,
`allocateOneLimb`, `bigNumeric.allocate`, `allocator.allocate`, `oomTrap`,
`mulGeneric`, `mul`). -/
structure MulFullInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat)
    extends NatDecisionCoreInstalled sm n where
  memory32 : n.memIs64 = false
  allocIdx : Nat
  allocFn : Wasm.Function
  allocAt : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx
  allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn
  allocNotImport : n.imports[allocIdx]? = none
  allocInstalled : n.funcs[allocIdx - n.imports.length]? = some allocFn

  oomTrapIdx : Nat
  oomTrapFn : Wasm.Function
  oomTrapAt : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomTrapIdx
  oomTrapAdapted : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok oomTrapFn
  oomTrapNotImport : n.imports[oomTrapIdx]? = none
  oomTrapInstalled : n.funcs[oomTrapIdx - n.imports.length]? = some oomTrapFn

  oneLimbIdx : Nat
  oneLimbFn : Wasm.Function
  oneLimbAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  oneLimbNotImport : n.imports[oneLimbIdx]? = none
  oneLimbInstalled : n.funcs[oneLimbIdx - n.imports.length]? = some oneLimbFn

  makeNaturalIdx : Nat
  makeNaturalFn : Wasm.Function
  makeNaturalAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNaturalIdx
  makeNaturalAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeNaturalFn
  makeNaturalNotImport : n.imports[makeNaturalIdx]? = none
  makeNaturalInstalled : n.funcs[makeNaturalIdx - n.imports.length]? = some makeNaturalFn

  bigAllocIdx : Nat
  bigAllocFn : Wasm.Function
  bigAllocAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  bigAllocNotImport : n.imports[bigAllocIdx]? = none
  bigAllocInstalled : n.funcs[bigAllocIdx - n.imports.length]? = some bigAllocFn

  mulGenericIdx : Nat
  mulGenericFn : Wasm.Function
  mulGenericAt : FirTalos.callIndex? sm (.declaration ResidentNatArithmetic.mulGenericName) = some mulGenericIdx
  mulGenericAdapted : FirTalos.function sm ResidentNatArithmetic.mulGenericFunction = .ok mulGenericFn
  mulGenericNotImport : n.imports[mulGenericIdx]? = none
  mulGenericInstalled : n.funcs[mulGenericIdx - n.imports.length]? = some mulGenericFn

  mulIdx : Nat
  mulFn : Wasm.Function
  mulAt : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) = some mulIdx
  mulAdapted : FirTalos.function sm ResidentNatArithmetic.mulFunction = .ok mulFn
  mulNotImport : n.imports[mulIdx]? = none
  mulInstalled : n.funcs[mulIdx - n.imports.length]? = some mulFn

/-- Overflow-OOM arm of `ResidentBigNumeric.allocateFunction`: when
`536870908 ≤ limbCount < UInt32.size`, `allocateFunction` invokes `oomTrapFunction`,
trapping with `setFrontierStore b g oomFrontierMark` `"unreachable"`. -/
theorem bigNaturalAllocate_runs_oom_overflow
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (H : MulFullInstalled sm n g) {b : Store Unit} {limbCount : Nat} {tail : List Value}
    (hGlobal : ∃ v, b.globals.globals[g]? = some v)
    (hCountGe : 536870908 ≤ limbCount) (hCountLt : limbCount < UInt32.size) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n H.bigAllocIdx b
        ([.i32 (UInt32.ofNat limbCount), .i32 0, .i32 bigNaturalMarker,
          .i32 ObjectKind.natural.code] ++ tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  obtain ⟨oomIdx, hOomAt, hShape⟩ := adaptedAllocateObjectFunction_eq H.allocAt H.bigAllocAdapted
  have hOomEq : oomIdx = H.oomTrapIdx := by
    rw [H.oomTrapAt] at hOomAt; exact Option.some.inj hOomAt.symm
  subst hOomEq
  have hOomTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n H.oomTrapIdx b [] {} =
      .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
    have hBody : H.oomTrapFn.body = [.const ResidentAllocator.oomFrontierMark, .globalSet g, .unreachable] ++
        FirTalos.functionTerminal sm (ResidentAllocator.oomTrapFunction g) :=
      ResidentPrimitives.adaptedFunction_body_of_exact H.oomTrapAdapted (by
        simp [ResidentAllocator.oomTrapFunction, FirTalos.instructions, FirTalos.instruction,
          Bind.bind, Except.bind, pure, Except.pure])
    refine run_trap_of_wp_body H.oomTrapNotImport H.oomTrapInstalled ?_
    rw [hBody]
    obtain ⟨v, hv⟩ := hGlobal
    simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_globalSet_cons, hv,
      Wasm.wp_unreachable_cons]
    rfl
  have hNotLt : ¬ (UInt32.ofNat limbCount < (536870908 : UInt32)) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCountLt,
      show (536870908 : UInt32).toNat = 536870908 from rfl]
    omega
  refine run_trap_of_wp_body H.bigAllocNotImport H.bigAllocInstalled ?_
  rw [hShape]
  simp only [allocateObjectTargetFunction, allocateObjectProgram,
    Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    show 3 < 4 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    ifFalse' hNotLt]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
  exact wp_call_trap hOomTrap rfl

private theorem natWordRel_eq_one_iff {s : MemoryState} {w : UInt32} {x : Nat}
    (rel : NatWordRel s w x) : w = 1 ↔ x = 0 := by
  cases rel with
  | immediate v hv =>
    rw [← encNat_eq_encodeImmediate hv]
    exact encNat_eq_one_iff hv
  | heap addr v hdr adm =>
    have hBig := adm.heapBacked
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
    have hEven : addr.value % 2 = 0 := by
      have hCl := hFacts.1
      unfold Word32.classify at hCl
      split at hCl
      · cases hCl
      · split at hCl
        · cases hCl
        · omega
    constructor
    · intro h
      have hN := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' addr.isLt] at hN; change addr.value = 1 at hN; omega
    · intro h; omega

private theorem natWordRel_eq_three_iff {s : MemoryState} {w : UInt32} {x : Nat}
    (rel : NatWordRel s w x) : w = 3 ↔ x = 1 := by
  cases rel with
  | immediate v hv =>
    rw [← encNat_eq_encodeImmediate hv]
    have hMax := maxImm_eq; have h32 := u32_size_eq
    constructor
    · intro h
      have hN := congrArg UInt32.toNat h
      rw [encNat_toNat hv] at hN; change 2 * x + 1 = 3 at hN; omega
    · intro h; subst h; rfl
  | heap addr v hdr adm =>
    have hBig := adm.heapBacked
    have hEqMax : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
    have hMax := maxImm_eq
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
    have hEven : addr.value % 2 = 0 := by
      have hCl := hFacts.1
      unfold Word32.classify at hCl
      split at hCl
      · cases hCl
      · split at hCl
        · cases hCl
        · omega
    constructor
    · intro h
      have hN := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' addr.isLt] at hN; change addr.value = 3 at hN; omega
    · intro h; omega

private theorem readsNatural_limbs_lt_pow29 {mem : Wasm.Mem} {w : UInt32} {x : Nat}
    (hr : ReadsNatural mem w x) : (naturalLimbs x).length < 2 ^ 29 := by
  rcases hr with ⟨hImm, _⟩ | ⟨_, _, hFit, _, _⟩
  · rw [immediate_nat_limbs x hImm]; simp
  · have hB : headerBytes = 32 := rfl
    have hL : naturalLimbBytes = 8 := rfl
    have h32 : UInt32.size = 4294967296 := rfl
    rw [hB, hL, h32] at hFit; omega

private theorem natWordRel_odd_iff {s : MemoryState} {w : UInt32} {x : Nat}
    (rel : NatWordRel s w x) : (1 &&& w) = 1 ↔ x ≤ maxImmediatePayload := by
  cases rel with
  | immediate v hv =>
    rw [← encNat_eq_encodeImmediate hv]
    exact ⟨fun _ => hv, fun _ => encNat_odd hv⟩
  | heap addr v hdr adm =>
    have hBig := adm.heapBacked
    have hEqMax : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
    have hEven : addr.value % 2 = 0 := by
      have hCl := hFacts.1
      unfold Word32.classify at hCl
      split at hCl
      · cases hCl
      · split at hCl
        · cases hCl
        · omega
    have h0 : (1 &&& UInt32.ofNat addr.value) = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' addr.isLt]
      change 1 &&& addr.value = 0
      rw [Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [h0]
    exact ⟨fun h => absurd h (by decide), fun h => by omega⟩

private theorem limbPairValue_of_u64 (lo : UInt64) :
    limbPairValue (UInt32.ofNat (lo.toNat % 2 ^ 32))
      (UInt32.ofNat ((lo >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32)) = lo.toNat := by
  unfold limbPairValue
  have hLt := lo.toNat_lt; change lo.toNat < 2 ^ 64 at hLt
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hShr : (lo >>> ((32 : UInt64) % 64)).toNat = lo.toNat / 2 ^ 32 := by
    rw [show ((32 : UInt64) % 64) = 32 from rfl, UInt64.toNat_shiftRight]
    change lo.toNat >>> (32 % 64) = _
    rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hDivLt : lo.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  rw [hShr, Nat.mod_eq_of_lt hDivLt,
    UInt32.toNat_ofNat_of_lt' (by rw [h32]; exact Nat.mod_lt _ (by decide)),
    UInt32.toNat_ofNat_of_lt' (by rw [h32]; exact hDivLt), h32]
  have := Nat.div_add_mod lo.toNat (2 ^ 32)
  omega

/-- Complete non-allocating refinement of `ResidentNatMultiplication.function`
(`mulGenericFunction`) on ALL canonical pairs `(lw, xv), (rw, yv)` (immediate OR
arbitrary-limb heap `BigNat`s!) whose product fits in `maxImmediatePayload`. -/
theorem mulGeneric_runs_immediate
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (H : MulFullInstalled sm n g) {t : MemoryState} {b : Store Unit}
    {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel t b.mem) (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hSmall : xv * yv ≤ maxImmediatePayload) :
    Wasm.TerminatesWith {} n H.mulGenericIdx b (.i32 rw :: .i32 lw :: tail)
      (fun st' vs => st' = b ∧ vs = .i32 (encNat (xv * yv)) :: tail) := by
  obtain ⟨hBody, hP, hL, hR⟩ := mulGeneric_adapted_body
    H.validateNaturalAt H.naturalCountAt H.makeNaturalAt H.bigAllocAt H.mulGenericAdapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at H.mulGenericNotImport H.mulGenericInstalled
  rw [hBody]
  set args := (.i32 rw :: .i32 lw :: tail : List Value)
  set ls0 := H.mulGenericFn.toLocals (args.take H.mulGenericFn.numParams).reverse
  have hLs0P : ls0.params.length = 2 := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0L : ls0.locals.length = 34 := by simp [ls0, Wasm.Function.toLocals, hL]
  have hLs0V : ls0.values = [] := by simp [ls0, Wasm.Function.toLocals]
  have hLs0_0 : ls0.get 0 = some (.i32 lw) := by
    simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0_1 : ls0.get 1 = some (.i32 rw) := by
    simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hRet : ∀ w, w = encNat (xv * yv) →
      FirTalos.Correctness.FunctionBodyPost H.mulGenericFn args
        (fun st' vs => st' = b ∧ vs = .i32 (encNat (xv * yv)) :: tail)
        (.Return b [.i32 w]) := by
    rintro w rfl
    simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  simp only [mulGenericBodyProg, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, hLs0_0]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel lRel)
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, hLs0_1]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel rRel)
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_or_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hZero : xv = 0 ∨ yv = 0
  · have hOr1 : ((if lw = 1 then (1 : UInt32) else 0) ||| (if rw = 1 then 1 else 0)) ≠ 0 := by
      rcases hZero with rfl | rfl
      · rw [ifTrue' ((natWordRel_eq_one_iff lRel).mpr rfl)]; by_cases h : rw = 1 <;> simp [h]
      · rw [ifTrue' ((natWordRel_eq_one_iff rRel).mpr rfl)]; by_cases h : lw = 1 <;> simp [h]
    rw [ifTrue' hOr1]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
    exact hRet 1 (by rcases hZero with rfl | rfl <;> simp [encNat_zero])
  · push Not at hZero; obtain ⟨hx0, hy0⟩ := hZero
    have hLNe1 : lw ≠ 1 := fun h => hx0 ((natWordRel_eq_one_iff lRel).mp h)
    have hRNe1 : rw ≠ 1 := fun h => hy0 ((natWordRel_eq_one_iff rRel).mp h)
    rw [ifFalse' hLNe1, ifFalse' hRNe1, show ((0 : UInt32) ||| 0) = 0 from rfl,
      ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
    rw [hLsId _ hLs0V]
    -- Both `xv` and `yv` are `≥ 1`, and `xv * yv ≤ maxImmediatePayload`, so BOTH are immediate!
    have hMaxEq : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
    have hxImm : xv ≤ maxImmediatePayload :=
      Nat.le_trans (Nat.le_mul_of_pos_right xv (Nat.pos_of_ne_zero hy0)) hSmall
    have hyImm : yv ≤ maxImmediatePayload :=
      Nat.le_trans (Nat.le_mul_of_pos_left yv (Nat.pos_of_ne_zero hx0)) hSmall
    have hLwEq : lw = encNat xv := by
      cases lRel with
      | immediate _ h => exact (encNat_eq_encodeImmediate h).symm
      | heap _ _ _ adm => exact absurd adm.heapBacked (by omega)
    have hRwEq : rw = encNat yv := by
      cases rRel with
      | immediate _ h => exact (encNat_eq_encodeImmediate h).symm
      | heap _ _ _ adm => exact absurd adm.heapBacked (by omega)
    -- Step `copyOtherIfOne a b`
    simp only [mulCopyOtherIfOneProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hx1 : xv = 1
    · subst hx1
      rw [ifTrue' ((natWordRel_eq_three_iff lRel).mpr rfl), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1, Wasm.wp_const_cons, Wasm.wp_and_cons,
        hRwEq, encNat_odd hyImm]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1, Wasm.wp_ret_cons]
      exact hRet rw (by rw [hRwEq, Nat.one_mul])
    · rw [ifFalse' (fun h => hx1 ((natWordRel_eq_three_iff lRel).mp h)),
        ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
      rw [hLsId _ hLs0V]
      -- Step `copyOtherIfOne b a`
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hy1 : yv = 1
      · subst hy1
        rw [ifTrue' ((natWordRel_eq_three_iff rRel).mpr rfl), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, Wasm.wp_const_cons, Wasm.wp_and_cons,
          hLwEq, encNat_odd hxImm]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, Wasm.wp_ret_cons]
        exact hRet lw (by rw [hLwEq, Nat.mul_one])
      · rw [ifFalse' (fun h => hy1 ((natWordRel_eq_three_iff rRel).mp h)),
          ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
        rw [hLsId _ hLs0V]
        -- `na := naturalCount a = 1`, `nb := naturalCount b = 1`
        have hLenX : (naturalLimbs xv).length = 1 := by rw [immediate_nat_limbs xv hxImm]; rfl
        have hLenY : (naturalLimbs yv).length = 1 := by rw [immediate_nat_limbs yv hyImm]; rfl
        simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
        apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        rw [hLenX, show UInt32.ofNat 1 = 1 from rfl]
        simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hLs0P, hLs0L,
          show (2 : Nat) ≤ 2 by decide, show (2 : Nat) < 36 by decide, setMulLocal_with_values]
        set ls1 := setMulLocal ls0 2 (.i32 1)
        have hP1 : ls1.params.length = 2 := hLs0P
        have hL1 : ls1.locals.length = 34 := by rw [setMulLocal_len, hLs0L]
        have h1_1 : ls1.get 1 = some (.i32 rw) := by rw [setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_1]
        simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_1]
        apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        rw [hLenY, show UInt32.ofNat 1 = 1 from rfl]
        simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP1, hL1,
          show (2 : Nat) ≤ 3 by decide, show (3 : Nat) < 36 by decide, setMulLocal_with_values]
        set ls2 := setMulLocal ls1 3 (.i32 1)
        have hP2 : ls2.params.length = 2 := hP1
        have hL2 : ls2.locals.length = 34 := by rw [setMulLocal_len, hL1]
        have h2_2 : ls2.get 2 = some (.i32 1) := by
          rw [setMulLocal_get_ne hP1 (by decide) (by decide)]
          exact setMulLocal_get_eq hLs0P hLs0L (by decide) (by decide)
        have h3_2 : ls2.get 3 = some (.i32 1) := setMulLocal_get_eq hP1 hL1 (by decide) (by decide)
        -- Enter `oneByOnePath`!
        simp only [mulOneByOneProg, List.cons_append, List.nil_append, List.append_assoc,
          Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_const_cons,
          Wasm.wp_eq_cons, ↓reduceIte, Wasm.wp_and_cons, show ((1 : UInt32) &&& 1) = 1 from rfl]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP2, hL2,
          show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide, setMulLocal_with_values]
        set ls3 := setMulLocal ls2 13 (.i32 0)
        have hP3 : ls3.params.length = 2 := hP2
        have hL3 : ls3.locals.length = 34 := by rw [setMulLocal_len, hL2]
        have hRA := ReadsNatural.of_natWordRel memRel lRel hMemFit
        have hRB := ReadsNatural.of_natWordRel memRel rRel hMemFit
        apply wp_mulLoadLimb64 hP3 hL3 (by decide) (by decide)
          (by rw [setMulLocal_get_ne hP2 (by decide) (by decide),
            setMulLocal_get_ne hP1 (by decide) (by decide),
            setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_0])
          (setMulLocal_get_eq hP2 hL2 (by decide) (by decide)) hRA (by rw [hLenX]; decide)
        set ls4 := setMulLocal ls3 16 (.i64 (UInt64.ofNat (natLimb64 xv 0)))
        have hP4 : ls4.params.length = 2 := hP3
        have hL4 : ls4.locals.length = 34 := by rw [setMulLocal_len, hL3]
        apply wp_mulLoadLimb64 hP4 hL4 (by decide) (by decide)
          (by rw [setMulLocal_get_ne hP3 (by decide) (by decide),
            setMulLocal_get_ne hP2 (by decide) (by decide),
            setMulLocal_get_ne hP1 (by decide) (by decide),
            setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_1])
          (by rw [setMulLocal_get_ne hP3 (by decide) (by decide)]
              exact setMulLocal_get_eq hP2 hL2 (by decide) (by decide)) hRB (by rw [hLenY]; decide)
        set ls5 := setMulLocal ls4 17 (.i64 (UInt64.ofNat (natLimb64 yv 0)))
        have hP5 : ls5.params.length = 2 := hP4
        have hL5 : ls5.locals.length = 34 := by rw [setMulLocal_len, hL4]
        apply wp_mul128Top hP5 hL5
          (by rw [setMulLocal_get_ne hP4 (by decide) (by decide)]
              exact setMulLocal_get_eq hP3 hL3 (by decide) (by decide))
          (setMulLocal_get_eq hP4 hL4 (by decide) (by decide))
        intro ls6 lo64 hi64 hP6 hL6 hV6 _ hLo6 hHi6 hMul128
        have hMax := maxImm_eq; have h64 := u64_size_eq
        have hLx : natLimb64 xv 0 = xv := by
          unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
        have hLy : natLimb64 yv 0 = yv := by
          unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
        rw [hLx, hLy, UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at hMul128
        have hHi0 : hi64 = 0 := by
          apply UInt64.toNat_inj.mp; change hi64.toNat = 0; omega
        have hLoNat : lo64.toNat = xv * yv := by
          rw [hHi0] at hMul128; change lo64.toNat + 2 ^ 64 * 0 = xv * yv at hMul128; omega
        have hLowEq : UInt32.ofNat (lo64.toNat % 2 ^ 32) = UInt32.ofNat (xv * yv) := by
          rw [hLoNat, Nat.mod_eq_of_lt (by omega)]
        have hHighEq : UInt32.ofNat ((lo64 >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32) = 0 := by
          have hShr : (lo64 >>> ((32 : UInt64) % 64)).toNat = 0 := by
            rw [show ((32 : UInt64) % 64) = 32 from rfl, UInt64.toNat_shiftRight]
            change lo64.toNat >>> (32 % 64) = 0
            rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow, hLoNat]
            exact Nat.div_eq_of_lt (by omega)
          rw [hShr]; rfl
        simp only [Wasm.wp_localGet_cons, locals_get_mk, hHi6, hHi0, Wasm.wp_eqzI64_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [mulAsObjectProg, List.cons_append, List.nil_append,
          Wasm.wp_localGet_cons, locals_get_mk, hLo6, Wasm.wp_wrapI64_cons, Wasm.wp_constI64_cons,
          Wasm.wp_shrUI64_cons, hLowEq, hHighEq, hV6, ls5, ls4, ls3, ls2, ls1,
          setMulLocal_values, hLs0V]
        have hLowLt : (UInt32.ofNat (xv * yv)).toNat < 2147483648 := by
          have h32 := u32_size_eq
          rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega
        have hMakeRun := makeNatural_immediate (sm := sm) (n := n) (b := b) (tail := [])
          H.makeNaturalAdapted H.oneLimbAt H.makeNaturalNotImport H.makeNaturalInstalled hLowLt
        apply Wasm.wp_call_tw (by simpa only [List.append_nil] using hMakeRun)
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend, Wasm.wp_ret_cons]
        have hLowToNat : (UInt32.ofNat (xv * yv)).toNat = xv * yv := by
          have h32 := u32_size_eq; exact UInt32.toNat_ofNat_of_lt' (by omega)
        refine hRet _ ?_
        rw [encNat_eq_encodeImmediate hSmall]
        congr 1; simp only [Word32.encodeImmediate, hLowToNat]

/-- Writing the low and high 32-bit halves of a `UInt64` at `out + 32` and `out + 36`
is identical to writing the 64-bit word at `out + 32`. -/
private theorem write32_write32_eq_write64 (m : Wasm.Mem) (out low high : UInt32) (val : UInt64)
    (hOutFit : out.toNat + 40 ≤ UInt32.size)
    (hLow : low.toNat = val.toNat % 2 ^ 32)
    (hHigh : high.toNat = val.toNat / 2 ^ 32) :
    ((m.write32 (out + UInt32.ofNat headerBytes) low).write32
      (out + UInt32.ofNat (headerBytes + 4)) high) =
    m.write64 (out + UInt32.ofNat headerBytes) val := by
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hA0 : (out + UInt32.ofNat headerBytes).toNat = out.toNat + 32 := by
    rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by rw [h32] at hOutFit; omega)]
  have hA4 : (out + UInt32.ofNat (headerBytes + 4)).toNat = out.toNat + 36 := by
    rw [UInt32.toNat_add, show (UInt32.ofNat (headerBytes + 4)).toNat = 36 from rfl,
      Nat.mod_eq_of_lt (by rw [h32] at hOutFit; omega)]
  have hByteHi : ∀ (s32 : UInt32) (s64 : UInt64), s32.toNat < 32 → s64.toNat = 32 + s32.toNat →
      (high >>> s32).toUInt8 = (val >>> s64).toUInt8 := by
    intro s32 s64 hs32 hs64
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_shiftRight, hHigh]
    have hM32 : s32.toNat % 32 = s32.toNat := Nat.mod_eq_of_lt hs32
    have hM64 : s64.toNat % 64 = s64.toNat := Nat.mod_eq_of_lt (by omega)
    change ((val.toNat / 2 ^ 32) >>> (s32.toNat % 32)) % 256 = (val.toNat >>> (s64.toNat % 64)) % 256
    rw [hM32, hM64, hs64, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.div_div_eq_div_mul]
  have hByteLo : ∀ (s32 : UInt32) (s64 : UInt64),
      (s32 = 0 ∧ s64 = 0) ∨ (s32 = 8 ∧ s64 = 8) ∨ (s32 = 16 ∧ s64 = 16) ∨ (s32 = 24 ∧ s64 = 24) →
      (low >>> s32).toUInt8 = (val >>> s64).toUInt8 := by
    intro s32 s64 hs
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_shiftRight, hLow]
    have hDecomp : val.toNat = val.toNat % 2 ^ 32 + 2 ^ 32 * (val.toNat / 2 ^ 32) := by omega
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [show (0 : UInt32).toNat % 32 = 0 from rfl, show (0 : UInt64).toNat % 64 = 0 from rfl]
      change (val.toNat % 2 ^ 32 >>> 0) % 256 = (val.toNat >>> 0) % 256
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
      conv_rhs => rw [hDecomp]
      rw [show (2 ^ 32 : Nat) = 256 * 2 ^ 24 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, show (8 : UInt64).toNat % 64 = 8 from rfl]
      change (val.toNat % 2 ^ 32) >>> 8 % 256 = val.toNat >>> 8 % 256
      simp only [Nat.shiftRight_eq_div_pow]
      conv_rhs => rw [hDecomp]
      rw [show (2 ^ 32 : Nat) = 2 ^ 8 * (256 * 2 ^ 16) by decide, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 8), Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · simp only [show (16 : UInt32).toNat % 32 = 16 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl]
      change (val.toNat % 2 ^ 32) >>> 16 % 256 = val.toNat >>> 16 % 256
      simp only [Nat.shiftRight_eq_div_pow]
      conv_rhs => rw [hDecomp]
      rw [show (2 ^ 32 : Nat) = 2 ^ 16 * (256 * 256) by decide, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 16), Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · simp only [show (24 : UInt32).toNat % 32 = 24 from rfl, show (24 : UInt64).toNat % 64 = 24 from rfl]
      change (val.toNat % 2 ^ 32) >>> 24 % 256 = val.toNat >>> 24 % 256
      simp only [Nat.shiftRight_eq_div_pow]
      conv_rhs => rw [hDecomp]
      rw [show (2 ^ 32 : Nat) = 2 ^ 24 * 256 by decide, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 24), Nat.add_mul_mod_self_left]
  have hMask32 : ∀ (x : UInt32), (x &&& 255).toUInt8 = x.toUInt8 := fun x => by
    apply UInt8.toNat_inj.mp; rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and]
    change (x.toNat &&& 255) % 256 = x.toNat % 256
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hMask64 : ∀ (y : UInt64), (y &&& 255).toUInt8 = y.toUInt8 := fun y => by
    apply UInt8.toNat_inj.mp; rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_and]
    change (y.toNat &&& 255) % 256 = y.toNat % 256
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hB0 : low.toUInt8 = val.toUInt8 := by simpa using hByteLo 0 0 (.inl ⟨rfl, rfl⟩)
  have hB1 : (low >>> 8).toUInt8 = (val >>> 8).toUInt8 := hByteLo 8 8 (.inr (.inl ⟨rfl, rfl⟩))
  have hB2 : (low >>> 16).toUInt8 = (val >>> 16).toUInt8 := hByteLo 16 16 (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have hB3 : (low >>> 24).toUInt8 = (val >>> 24).toUInt8 := hByteLo 24 24 (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  have hB4 : high.toUInt8 = (val >>> 32).toUInt8 := by simpa using hByteHi 0 32 (by decide) (by decide)
  have hB5 : (high >>> 8).toUInt8 = (val >>> 40).toUInt8 := hByteHi 8 40 (by decide) (by decide)
  have hB6 : (high >>> 16).toUInt8 = (val >>> 48).toUInt8 := hByteHi 16 48 (by decide) (by decide)
  have hB7 : (high >>> 24).toUInt8 = (val >>> 56).toUInt8 := hByteHi 24 56 (by decide) (by decide)
  cases m with
  | mk pages bytes =>
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hA0, hA4, hMask32, hMask64]
    congr 1; funext p
    by_cases h0 : p = out.toNat + 32
    · subst h0; simp only [show out.toNat + 32 ≠ out.toNat + 36 by omega,
        show out.toNat + 32 ≠ out.toNat + 36 + 1 by omega,
        show out.toNat + 32 ≠ out.toNat + 36 + 2 by omega,
        show out.toNat + 32 ≠ out.toNat + 36 + 3 by omega, ↓reduceIte, hB0]
    · by_cases h1 : p = out.toNat + 32 + 1
      · subst h1; simp only [show out.toNat + 32 + 1 ≠ out.toNat + 36 by omega,
          show out.toNat + 32 + 1 ≠ out.toNat + 36 + 1 by omega,
          show out.toNat + 32 + 1 ≠ out.toNat + 36 + 2 by omega,
          show out.toNat + 32 + 1 ≠ out.toNat + 36 + 3 by omega,
          show out.toNat + 32 + 1 ≠ out.toNat + 32 by omega, ↓reduceIte, hB1]
      · by_cases h2 : p = out.toNat + 32 + 2
        · subst h2; simp only [show out.toNat + 32 + 2 ≠ out.toNat + 36 by omega,
            show out.toNat + 32 + 2 ≠ out.toNat + 36 + 1 by omega,
            show out.toNat + 32 + 2 ≠ out.toNat + 36 + 2 by omega,
            show out.toNat + 32 + 2 ≠ out.toNat + 36 + 3 by omega,
            show out.toNat + 32 + 2 ≠ out.toNat + 32 by omega,
            show out.toNat + 32 + 2 ≠ out.toNat + 32 + 1 by omega, ↓reduceIte, hB2]
        · by_cases h3 : p = out.toNat + 32 + 3
          · subst h3; simp only [show out.toNat + 32 + 3 ≠ out.toNat + 36 by omega,
              show out.toNat + 32 + 3 ≠ out.toNat + 36 + 1 by omega,
              show out.toNat + 32 + 3 ≠ out.toNat + 36 + 2 by omega,
              show out.toNat + 32 + 3 ≠ out.toNat + 36 + 3 by omega,
              show out.toNat + 32 + 3 ≠ out.toNat + 32 by omega,
              show out.toNat + 32 + 3 ≠ out.toNat + 32 + 1 by omega,
              show out.toNat + 32 + 3 ≠ out.toNat + 32 + 2 by omega, ↓reduceIte, hB3]
          · by_cases h4 : p = out.toNat + 32 + 4
            · subst h4; simp only [show out.toNat + 32 + 4 = out.toNat + 36 by omega,
                show out.toNat + 36 ≠ out.toNat + 32 by omega,
                show out.toNat + 36 ≠ out.toNat + 32 + 1 by omega,
                show out.toNat + 36 ≠ out.toNat + 32 + 2 by omega,
                show out.toNat + 36 ≠ out.toNat + 32 + 3 by omega, ↓reduceIte, hB4]
            · by_cases h5 : p = out.toNat + 32 + 5
              · subst h5; simp only [show out.toNat + 32 + 5 = out.toNat + 36 + 1 by omega,
                  show out.toNat + 36 + 1 ≠ out.toNat + 36 by omega,
                  show out.toNat + 36 + 1 ≠ out.toNat + 32 by omega,
                  show out.toNat + 36 + 1 ≠ out.toNat + 32 + 1 by omega,
                  show out.toNat + 36 + 1 ≠ out.toNat + 32 + 2 by omega,
                  show out.toNat + 36 + 1 ≠ out.toNat + 32 + 3 by omega,
                  show out.toNat + 36 + 1 ≠ out.toNat + 32 + 4 by omega, ↓reduceIte, hB5]
              · by_cases h6 : p = out.toNat + 32 + 6
                · subst h6; simp only [show out.toNat + 32 + 6 = out.toNat + 36 + 2 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 36 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 36 + 1 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 32 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 32 + 1 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 32 + 2 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 32 + 3 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 32 + 4 by omega,
                    show out.toNat + 36 + 2 ≠ out.toNat + 32 + 5 by omega, ↓reduceIte, hB6]
                · by_cases h7 : p = out.toNat + 32 + 7
                  · subst h7; simp only [show out.toNat + 32 + 7 = out.toNat + 36 + 3 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 36 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 36 + 1 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 36 + 2 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 32 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 32 + 1 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 32 + 2 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 32 + 3 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 32 + 4 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 32 + 5 by omega,
                      show out.toNat + 36 + 3 ≠ out.toNat + 32 + 6 by omega, ↓reduceIte, hB7]
                  · simp only [h0, h1, h2, h3, h4, h5, h6, h7,
                      show p ≠ out.toNat + 36 by omega,
                      show p ≠ out.toNat + 36 + 1 by omega,
                      show p ≠ out.toNat + 36 + 2 by omega,
                      show p ≠ out.toNat + 36 + 3 by omega, ↓reduceIte]

/-- Master arbitrary-precision allocation refinement of `ResidentNatMultiplication.function`
(`mulGenericFunction`) on ALL canonical pairs `(lw, xv), (rw, yv)` with
`maxImmediatePayload < xv * yv`:
covers `copyOtherIfOne` (fresh heap copy, zero aliasing), `oneByOnePath` (both
1-limb via `makeNatural` and 2-limb via `bigNaturalAllocate 2`), AND general
multi-limb exact-size Comba (`determineExactCount` + `bigNaturalAllocate` + `combaPass true`),
allocating the exact `cellBytes (.natural (xv * yv))` bytes with ZERO scratch! -/
theorem mulGeneric_runs_large_of_alloc
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (H : MulFullInstalled sm n g) {t : MemoryState} {b b1 : Store Unit}
    {lw rw out : UInt32} {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel t b.mem) (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hCountLt : (naturalLimbs (xv * yv)).length < 536870908)
    (hB1Pages : b.mem.pages ≤ b1.mem.pages)
    (hB1AgreeL : maxImmediatePayload < xv →
      ∀ p, lw.toNat + headerBytes ≤ p →
        p < lw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs xv).length →
        b1.mem.bytes p = b.mem.bytes p)
    (hB1AgreeR : maxImmediatePayload < yv →
      ∀ p, rw.toNat + headerBytes ≤ p →
        p < rw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs yv).length →
        b1.mem.bytes p = b.mem.bytes p)
    (hDisjL : OperandDisjoint lw xv out.toNat
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hDisjR : OperandDisjoint rw yv out.toNat
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hOutFit : out.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length ≤ UInt32.size)
    (hOutIn : out.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length ≤
      b1.mem.pages * wasmPageBytes)
    (hAlloc : Wasm.TerminatesWith {} n H.allocIdx b
      [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 out])) :
    Wasm.TerminatesWith {} n H.mulGenericIdx b (.i32 rw :: .i32 lw :: tail)
      (fun st' vs =>
        st' = { b1 with mem := writeNaturalBytes b1.mem out (xv * yv) } ∧
        vs = .i32 out :: tail) := by
  have hxPos : 0 < xv := by
    by_contra h; push Not at h
    have : xv = 0 := by omega
    subst this; simp at hLarge
  have hyPos : 0 < yv := by
    by_contra h; push Not at h
    have : yv = 0 := by omega
    subst this; simp at hLarge
  have hRA0 := ReadsNatural.of_natWordRel memRel lRel hMemFit
  have hRB0 := ReadsNatural.of_natWordRel memRel rRel hMemFit
  have hRA1 : ReadsNatural b1.mem lw xv := ReadsNatural.of_mem_agree hRA0 hB1Pages hB1AgreeL
  have hRB1 : ReadsNatural b1.mem rw yv := ReadsNatural.of_mem_agree hRB0 hB1Pages hB1AgreeR
  have hNaLt29 := readsNatural_limbs_lt_pow29 hRA0
  have hNbLt29 := readsNatural_limbs_lt_pow29 hRB0
  have hB32 : headerBytes = 32 := rfl
  have hL8 : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hAllocHdr := bigNaturalAllocate_runs_of_alloc (tail := []) H.allocAt H.bigAllocAdapted
    H.bigAllocNotImport H.bigAllocInstalled hCountLt hAlloc (by omega) (by omega)
  set hdrMem := writeHeader32 b1.mem out ObjectKind.natural.code bigNaturalMarker
    (UInt32.ofNat (naturalLimbs (xv * yv)).length)
    (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
  have hAlignProd : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) =
      headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length := by
    simp only [align8, hB32, hL8]; omega
  have hHdrDisj : ∀ p, (p < out.toNat ∨ out.toNat + headerBytes ≤ p) →
      hdrMem.bytes p = b1.mem.bytes p := by
    intro p hp
    dsimp only [hdrMem]
    unfold writeHeader32
    have hWOut : ∀ (m : Wasm.Mem) (off : Nat) (v : UInt32), off + 4 ≤ headerBytes →
        (m.write32 (out + UInt32.ofNat off) v).bytes p = m.bytes p := by
      intro m off v hOff
      have hAdd : (out + UInt32.ofNat off).toNat = out.toNat + off := by
        rw [hB32, hL8, h32] at hOutFit; rw [hB32] at hOff
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact FirTalos.Linking.mem_write32_byte_outside (by rw [hAdd]; omega)
    repeat rw [hWOut _ _ _ (by decide)]
  have hHdrPages : hdrMem.pages = b1.mem.pages := by
    simp [hdrMem, writeHeader32, Wasm.Mem.write32]
  have hRAHdr : ReadsNatural hdrMem lw xv := by
    refine ReadsNatural.of_mem_agree hRA1 (by rw [hHdrPages]) fun hBig p h1 h2 => ?_
    have hD := hDisjL hBig
    exact hHdrDisj p (by omega)
  have hRBHdr : ReadsNatural hdrMem rw yv := by
    refine ReadsNatural.of_mem_agree hRB1 (by rw [hHdrPages]) fun hBig p h1 h2 => ?_
    have hD := hDisjR hBig
    exact hHdrDisj p (by omega)
  obtain ⟨hBody, hP, hL, hR⟩ := mulGeneric_adapted_body
    H.validateNaturalAt H.naturalCountAt H.makeNaturalAt H.bigAllocAt H.mulGenericAdapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at H.mulGenericNotImport H.mulGenericInstalled
  rw [hBody]
  set args := (.i32 rw :: .i32 lw :: tail : List Value)
  set ls0 := H.mulGenericFn.toLocals (args.take H.mulGenericFn.numParams).reverse
  have hLs0P : ls0.params.length = 2 := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0L : ls0.locals.length = 34 := by simp [ls0, Wasm.Function.toLocals, hL]
  have hLs0V : ls0.values = [] := by simp [ls0, Wasm.Function.toLocals]
  have hLs0_0 : ls0.get 0 = some (.i32 lw) := by
    simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0_1 : ls0.get 1 = some (.i32 rw) := by
    simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  have hRetOut : ∀ m, m = writeNaturalBytes b1.mem out (xv * yv) →
      FirTalos.Correctness.FunctionBodyPost H.mulGenericFn args
        (fun st' vs => st' = { b1 with mem := writeNaturalBytes b1.mem out (xv * yv) } ∧ vs = .i32 out :: tail)
        (.Return { b1 with mem := m } [.i32 out]) := by
    rintro m rfl
    simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]
  -- Validate both inputs and check non-zero
  simp only [mulGenericBodyProg, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel lRel)
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel rRel)
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  have hLNe1 : lw ≠ 1 := fun h => by have := (natWordRel_eq_one_iff lRel).mp h; omega
  have hRNe1 : rw ≠ 1 := fun h => by have := (natWordRel_eq_one_iff rRel).mp h; omega
  simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ifFalse' hLNe1, ifFalse' hRNe1, Wasm.wp_or_cons,
    show ((0 : UInt32) ||| 0) = 0 from rfl]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
  rw [hLsId _ hLs0V]
  -- Check `copyOtherIfOne a b` (`xv = 1`)
  simp only [mulCopyOtherIfOneProg, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hx1 : xv = 1
  · subst hx1
    have hyBig : maxImmediatePayload < yv := by simpa using hLarge
    have hREven : (1 &&& rw) = 0 := by
      rcases hRB0 with ⟨hI, _⟩ | ⟨_, hE, _⟩
      · omega
      · exact hE
    rw [ifTrue' ((natWordRel_eq_three_iff lRel).mpr rfl), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1, Wasm.wp_const_cons, Wasm.wp_and_cons, hREven]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hLs0P, hLs0L,
      show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide, setMulLocal_with_values]
    set ls1 := setMulLocal ls0 6 (.i32 (UInt32.ofNat (naturalLimbs yv).length))
    have hP1 : ls1.params.length = 2 := hLs0P
    have hL1 : ls1.locals.length = 34 := by rw [setMulLocal_len, hLs0L]
    have h6_1 : ls1.get 6 = some (.i32 (UInt32.ofNat (naturalLimbs yv).length)) :=
      setMulLocal_get_eq hLs0P hLs0L (by decide) (by decide)
    simp only [mulAllocProg, List.cons_append, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, h6_1]
    have hAllocHdr1 : Wasm.TerminatesWith {} n H.bigAllocIdx b
        [.i32 (UInt32.ofNat (naturalLimbs yv).length), .i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code]
        (fun st' vs => st' = { b1 with mem := hdrMem } ∧ vs = [.i32 out]) := by
      simpa only [List.append_nil, Nat.one_mul, hdrMem] using hAllocHdr
    apply Wasm.wp_call_tw hAllocHdr1
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP1, hL1,
      show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 36 by decide,
      Wasm.wp_const_cons, setMulLocal_params_len, setMulLocal_len,
      show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 36 by decide, setMulLocal_with_values]
    set ls2 := setMulLocal (setMulLocal ls1 9 (.i32 out)) 10 (.i32 0)
    have hP2 : ls2.params.length = 2 := hP1
    have hL2 : ls2.locals.length = 34 := by simp [ls2, setMulLocal_len, hL1]
    have hV2 : ls2.values = [] := hLs0V
    apply wp_mulCopyLoop (other := 1) (ov := yv) hP2 hL2 hV2 (by decide)
      (by simp only [ls2]; rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP1]) (by decide) (by decide),
        setMulLocal_get_ne hP1 (by decide) (by decide),
        setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_1])
      hRBHdr hyBig
      (by simpa [Nat.one_mul] using hDisjR)
      (by simp only [ls2]; rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP1]) (by decide) (by decide),
        setMulLocal_get_ne hP1 (by decide) (by decide), h6_1])
      (by simp only [ls2]; rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP1]) (by decide) (by decide)]
          exact setMulLocal_get_eq hP1 hL1 (by decide) (by decide))
      (by simp only [ls2]; exact setMulLocal_get_eq (by simp [setMulLocal_params, hP1]) (by rw [setMulLocal_len, hL1]) (by decide) (by decide))
      (by simpa [Nat.one_mul] using hOutFit)
      (by rw [hHdrPages]; simpa [Nat.one_mul] using hOutIn)
    intro ls3 _ _ hV3 h9_3
    simp only [mulAsObjectProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, h9_3, hV3, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
      u32_wrap_extend, Wasm.wp_ret_cons]
    refine hRetOut _ ?_
    rw [Nat.one_mul]
    rw [writeLimbs64Prefix_eq_writeLimbsWasm hdrMem out yv (by simpa [Nat.one_mul] using hOutFit)]
    have hAlignY : align8 (headerBytes + naturalLimbBytes * (naturalLimbs yv).length) =
        headerBytes + naturalLimbBytes * (naturalLimbs yv).length := by
      simpa only [Nat.one_mul] using hAlignProd
    have hEqNat := writeLimbsWasm_after_header_eq_writeNaturalBytes b1.mem out yv
      (by rw [hAlignY, ← Nat.add_assoc]; simpa only [Nat.one_mul] using hOutFit)
    simpa only [hdrMem, Nat.one_mul, hAlignY] using hEqNat
  · rw [ifFalse' (fun h => hx1 ((natWordRel_eq_three_iff lRel).mp h)),
      ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
    rw [hLsId _ hLs0V]
    -- Check `copyOtherIfOne b a` (`yv = 1`)
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hy1 : yv = 1
    · subst hy1
      have hxBig : maxImmediatePayload < xv := by simpa using hLarge
      have hLEven : (1 &&& lw) = 0 := by
        rcases hRA0 with ⟨hI, _⟩ | ⟨_, hE, _⟩
        · omega
        · exact hE
      rw [ifTrue' ((natWordRel_eq_three_iff rRel).mpr rfl), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, Wasm.wp_const_cons, Wasm.wp_and_cons, hLEven]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
      apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hLs0P, hLs0L,
        show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide, setMulLocal_with_values]
      set ls1 := setMulLocal ls0 6 (.i32 (UInt32.ofNat (naturalLimbs xv).length))
      have hP1 : ls1.params.length = 2 := hLs0P
      have hL1 : ls1.locals.length = 34 := by rw [setMulLocal_len, hLs0L]
      have h6_1 : ls1.get 6 = some (.i32 (UInt32.ofNat (naturalLimbs xv).length)) :=
        setMulLocal_get_eq hLs0P hLs0L (by decide) (by decide)
      simp only [mulAllocProg, List.cons_append, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, h6_1]
      have hAllocHdr1 : Wasm.TerminatesWith {} n H.bigAllocIdx b
          [.i32 (UInt32.ofNat (naturalLimbs xv).length), .i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code]
          (fun st' vs => st' = { b1 with mem := hdrMem } ∧ vs = [.i32 out]) := by
        simpa only [List.append_nil, Nat.mul_one, hdrMem] using hAllocHdr
      apply Wasm.wp_call_tw hAllocHdr1
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP1, hL1,
        show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 36 by decide,
        Wasm.wp_const_cons, setMulLocal_params_len, setMulLocal_len,
        show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 36 by decide, setMulLocal_with_values]
      set ls2 := setMulLocal (setMulLocal ls1 9 (.i32 out)) 10 (.i32 0)
      have hP2 : ls2.params.length = 2 := hP1
      have hL2 : ls2.locals.length = 34 := by simp [ls2, setMulLocal_len, hL1]
      have hV2 : ls2.values = [] := hLs0V
      apply wp_mulCopyLoop (other := 0) (ov := xv) hP2 hL2 hV2 (by decide)
        (by simp only [ls2]; rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP1]) (by decide) (by decide),
          setMulLocal_get_ne hP1 (by decide) (by decide),
          setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_0])
        hRAHdr hxBig
        (by simpa [Nat.mul_one] using hDisjL)
        (by simp only [ls2]; rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP1]) (by decide) (by decide),
          setMulLocal_get_ne hP1 (by decide) (by decide), h6_1])
        (by simp only [ls2]; rw [setMulLocal_get_ne (by simp [setMulLocal_params, hP1]) (by decide) (by decide)]
            exact setMulLocal_get_eq hP1 hL1 (by decide) (by decide))
        (by simp only [ls2]; exact setMulLocal_get_eq (by simp [setMulLocal_params, hP1]) (by rw [setMulLocal_len, hL1]) (by decide) (by decide))
        (by simpa [Nat.mul_one] using hOutFit)
        (by rw [hHdrPages]; simpa [Nat.mul_one] using hOutIn)
      intro ls3 _ _ hV3 h9_3
      simp only [mulAsObjectProg, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_mk, h9_3, hV3, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
        u32_wrap_extend, Wasm.wp_ret_cons]
      refine hRetOut _ ?_
      rw [Nat.mul_one]
      rw [writeLimbs64Prefix_eq_writeLimbsWasm hdrMem out xv (by simpa [Nat.mul_one] using hOutFit)]
      have hAlignX : align8 (headerBytes + naturalLimbBytes * (naturalLimbs xv).length) =
          headerBytes + naturalLimbBytes * (naturalLimbs xv).length := by
        simpa only [Nat.mul_one] using hAlignProd
      have hEqNat := writeLimbsWasm_after_header_eq_writeNaturalBytes b1.mem out xv
        (by rw [hAlignX, ← Nat.add_assoc]; simpa only [Nat.mul_one] using hOutFit)
      simpa only [hdrMem, Nat.mul_one, hAlignX] using hEqNat
    · rw [ifFalse' (fun h => hy1 ((natWordRel_eq_three_iff rRel).mp h)),
        ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
      rw [hLsId _ hLs0V]
      -- Compute `na := naturalCount a`, `nb := naturalCount b`
      set na := (naturalLimbs xv).length
      set nb := (naturalLimbs yv).length
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
      apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hLs0P, hLs0L,
        show (2 : Nat) ≤ 2 by decide, show (2 : Nat) < 36 by decide, setMulLocal_with_values]
      set ls1 := setMulLocal ls0 2 (.i32 (UInt32.ofNat na))
      have hP1 : ls1.params.length = 2 := hLs0P
      have hL1 : ls1.locals.length = 34 := by rw [setMulLocal_len, hLs0L]
      have h1_1 : ls1.get 1 = some (.i32 rw) := by rw [setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_1]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_1]
      apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP1, hL1,
        show (2 : Nat) ≤ 3 by decide, show (3 : Nat) < 36 by decide, setMulLocal_with_values]
      set ls2 := setMulLocal ls1 3 (.i32 (UInt32.ofNat nb))
      have hP2 : ls2.params.length = 2 := hP1
      have hL2 : ls2.locals.length = 34 := by rw [setMulLocal_len, hL1]
      have h0_2 : ls2.get 0 = some (.i32 lw) := by
        rw [setMulLocal_get_ne hP1 (by decide) (by decide),
          setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_0]
      have h1_2 : ls2.get 1 = some (.i32 rw) := by
        rw [setMulLocal_get_ne hP1 (by decide) (by decide), h1_1]
      have h2_2 : ls2.get 2 = some (.i32 (UInt32.ofNat na)) := by
        rw [setMulLocal_get_ne hP1 (by decide) (by decide)]
        exact setMulLocal_get_eq hLs0P hLs0L (by decide) (by decide)
      have h3_2 : ls2.get 3 = some (.i32 (UInt32.ofNat nb)) := setMulLocal_get_eq hP1 hL1 (by decide) (by decide)
      -- Branch on `oneByOnePath`: `na = 1 ∧ nb = 1`
      simp only [mulOneByOneProg, List.cons_append, List.nil_append, List.append_assoc,
        Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hOne : na = 1 ∧ nb = 1
      · obtain ⟨hNa1, hNb1⟩ := hOne
        have hEq1A : UInt32.ofNat na = 1 := by rw [hNa1]; rfl
        have hEq1B : UInt32.ofNat nb = 1 := by rw [hNb1]; rfl
        rw [ifTrue' hEq1A, ifTrue' hEq1B, show ((1 : UInt32) &&& 1) = 1 from rfl,
          ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP2, hL2,
          show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide, setMulLocal_with_values]
        set ls3 := setMulLocal ls2 13 (.i32 0)
        have hP3 : ls3.params.length = 2 := hP2
        have hL3 : ls3.locals.length = 34 := by rw [setMulLocal_len, hL2]
        apply wp_mulLoadLimb64 hP3 hL3 (by decide) (by decide)
          (by rw [setMulLocal_get_ne hP2 (by decide) (by decide), h0_2])
          (setMulLocal_get_eq hP2 hL2 (by decide) (by decide)) hRA0 (by change 0 < na; omega)
        set ls4 := setMulLocal ls3 16 (.i64 (UInt64.ofNat (natLimb64 xv 0)))
        have hP4 : ls4.params.length = 2 := hP3
        have hL4 : ls4.locals.length = 34 := by rw [setMulLocal_len, hL3]
        apply wp_mulLoadLimb64 hP4 hL4 (by decide) (by decide)
          (by rw [setMulLocal_get_ne hP3 (by decide) (by decide),
            setMulLocal_get_ne hP2 (by decide) (by decide), h1_2])
          (by rw [setMulLocal_get_ne hP3 (by decide) (by decide)]
              exact setMulLocal_get_eq hP2 hL2 (by decide) (by decide)) hRB0 (by change 0 < nb; omega)
        set ls5 := setMulLocal ls4 17 (.i64 (UInt64.ofNat (natLimb64 yv 0)))
        have hP5 : ls5.params.length = 2 := hP4
        have hL5 : ls5.locals.length = 34 := by rw [setMulLocal_len, hL4]
        apply wp_mul128Top hP5 hL5
          (by rw [setMulLocal_get_ne hP4 (by decide) (by decide)]
              exact setMulLocal_get_eq hP3 hL3 (by decide) (by decide))
          (setMulLocal_get_eq hP4 hL4 (by decide) (by decide))
        intro ls6 lo64 hi64 hP6 hL6 hV6 _ hLo6 hHi6 hMul128
        have hP6' : ls6.params.length = 2 := by rw [hP6, hP5]
        have hXvLt64 : xv < 2 ^ 64 := by have := nat_lt_pow64_limbs xv; change xv < 2 ^ (64 * na) at this; rw [hNa1] at this; simpa using this
        have hYvLt64 : yv < 2 ^ 64 := by have := nat_lt_pow64_limbs yv; change yv < 2 ^ (64 * nb) at this; rw [hNb1] at this; simpa using this
        have hLx : natLimb64 xv 0 = xv := by
          unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXvLt64]
        have hLy : natLimb64 yv 0 = yv := by
          unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hYvLt64]
        have h64 : UInt64.size = 2 ^ 64 := rfl
        rw [hLx, hLy, UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at hMul128
        simp only [Wasm.wp_localGet_cons, locals_get_mk, hHi6, Wasm.wp_eqzI64_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hHi0 : hi64 = 0
        · subst hHi0
          rw [ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          have hLoNat : lo64.toNat = xv * yv := by
            have : (0 : UInt64).toNat = 0 := rfl; omega
          have hLen1 : (naturalLimbs (xv * yv)).length = 1 := by
            have hLoLt := lo64.toNat_lt; change lo64.toNat < 2 ^ 64 at hLoLt
            have hLt64 : xv * yv < UInt64.size := by rw [h64]; omega
            rw [naturalLimbs]; simp only [hLt64, ↓reduceDIte, List.length_singleton]
          have hAlloc40 : Wasm.TerminatesWith {} n H.allocIdx b [.i32 40]
              (fun st' vs => st' = b1 ∧ vs = [.i32 out]) := by
            simpa [hLen1, hB32, hL8] using hAlloc
          have hOutFit40 : out.toNat + 40 ≤ UInt32.size := by simpa [hLen1, hB32, hL8] using hOutFit
          have hOutIn40 : out.toNat + 40 ≤ b1.mem.pages * wasmPageBytes := by simpa [hLen1, hB32, hL8] using hOutIn
          set lowV := UInt32.ofNat (lo64.toNat % 2 ^ 32)
          set highV := UInt32.ofNat ((lo64 >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32)
          have hPairEq : limbPairValue lowV highV = xv * yv := by
            rw [limbPairValue_of_u64, hLoNat]
          have hOneRun := terminatesWith_allocateOneLimb_of_alloc (low := lowV) (high := highV) (tail := [])
            H.oneLimbAdapted H.allocAt H.oneLimbNotImport H.oneLimbInstalled hAlloc40 hOutIn40 hOutFit40
          have hMakeRun := makeNatural_large_of_oneLimb (tail := []) H.makeNaturalAdapted H.oneLimbAt
            H.makeNaturalNotImport H.makeNaturalInstalled (by rw [hPairEq]; exact hLarge) hOneRun
          simp only [mulAsObjectProg, List.cons_append, List.nil_append,
            Wasm.wp_localGet_cons, locals_get_mk, hLo6, Wasm.wp_wrapI64_cons,
            Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hV6, ls5, ls4, ls3, ls2, ls1,
            setMulLocal_values, hLs0V]
          apply Wasm.wp_call_tw (by simpa only [List.append_nil] using hMakeRun)
          rintro st' _ ⟨hSt', rfl⟩; subst st'
          simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend, Wasm.wp_ret_cons]
          refine hRetOut _ ?_
          -- Show `writeOneLimbNaturalBytes b1.mem out lowV highV = writeNaturalBytes b1.mem out (xv * yv)`
          have hLoEq : UInt64.ofNat (natLimb64 (xv * yv) 0) = lo64 := by
            apply UInt64.toNat_inj.mp
            have hLoLt := lo64.toNat_lt; change lo64.toNat < 2 ^ 64 at hLoLt
            unfold natLimb64
            rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega),
              UInt64.toNat_ofNat_of_lt' (by omega), hLoNat]
          have hW32To64 : ∀ (m : Wasm.Mem),
              ((m.write32 (out + UInt32.ofNat headerBytes) lowV).write32
                (out + UInt32.ofNat (headerBytes + 4)) highV) =
              m.write64 (out + UInt32.ofNat headerBytes) lo64 := by
            intro m
            have hLowN : lowV.toNat = lo64.toNat % 2 ^ 32 :=
              UInt32.toNat_ofNat_of_lt' (by rw [h32]; exact Nat.mod_lt _ (by decide))
            have hHighN : highV.toNat = lo64.toNat / 2 ^ 32 := by
              have hLoLt := lo64.toNat_lt; change lo64.toNat < 2 ^ 64 at hLoLt
              have hShr : (lo64 >>> ((32 : UInt64) % 64)).toNat = lo64.toNat / 2 ^ 32 := by
                rw [show ((32 : UInt64) % 64) = 32 from rfl, UInt64.toNat_shiftRight]
                change lo64.toNat >>> (32 % 64) = _
                rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow]
              have hDivLt : lo64.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
              dsimp only [highV]; rw [hShr, Nat.mod_eq_of_lt hDivLt, UInt32.toNat_ofNat_of_lt' (by rw [h32]; exact hDivLt)]
            exact write32_write32_eq_write64 m out lowV highV lo64 hOutFit40 hLowN hHighN
          have hLimbsEq : naturalLimbs (xv * yv) = [lo64] := by
            have h0 := naturalLimbs_getElem?_eq_natLimb64 (xv * yv) 0 (by omega)
            cases hL : naturalLimbs (xv * yv) with
            | nil => rw [hL] at hLen1; cases hLen1
            | cons l0 rest =>
              rw [hL] at hLen1 h0
              cases rest with
              | cons _ _ => simp at hLen1
              | nil => simp [hLoEq] at h0; subst h0; rfl
          have hEqNat := writeLimbsWasm_after_header_eq_writeNaturalBytes b1.mem out (xv * yv)
            (by rw [hAlignProd, ← Nat.add_assoc]; exact hOutFit)
          rw [← hEqNat]
          unfold FirTalos.Linking.FixedWidthNat.writeOneLimbNaturalBytes
          change ((writeHeader32 b1.mem out ObjectKind.natural.code bigNaturalMarker 1
            (UInt32.ofNat (headerBytes + naturalLimbBytes))).write32 (out + UInt32.ofNat headerBytes) lowV).write32
            (out + UInt32.ofNat (headerBytes + 4)) highV = _
          rw [hW32To64]
          simp only [hLimbsEq, List.length_singleton, writeLimbsWasm, Nat.mul_zero, Nat.add_zero,
            Nat.mul_one, align8, hB32, hL8]
          rfl
        · -- `hi64 ≠ 0`: 2-limb product!
          have hHiPos : 0 < hi64.toNat := by
            by_contra h; push Not at h
            exact hHi0 (UInt64.toNat_inj.mp (by change hi64.toNat = 0; omega))
          have hProdGe64 : 2 ^ 64 ≤ xv * yv := by
            have : 2 ^ 64 ≤ 2 ^ 64 * hi64.toNat := Nat.le_mul_of_pos_right _ hHiPos; omega
          have hProdLt128 : xv * yv < 2 ^ 128 := by
            have : xv * yv ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega); omega
          have hLen2 : (naturalLimbs (xv * yv)).length = 2 :=
            naturalLimbs_length_eq_of_pow_bounds (value := xv * yv) (width := 2) (by decide)
              (by simpa [UInt64.size] using hProdGe64) (by simpa [UInt64.size] using hProdLt128)
          have hLoEq : lo64 = UInt64.ofNat (natLimb64 (xv * yv) 0) := by
            apply UInt64.toNat_inj.mp
            have hLoLt := lo64.toNat_lt; change lo64.toNat < 2 ^ 64 at hLoLt
            unfold natLimb64
            rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, ← hMul128, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hLoLt, UInt64.toNat_ofNat_of_lt' (by omega)]
          have hHiEq : hi64 = UInt64.ofNat (natLimb64 (xv * yv) 1) := by
            apply UInt64.toNat_inj.mp
            have hLoLt := lo64.toNat_lt; change lo64.toNat < 2 ^ 64 at hLoLt
            have hHiLt := hi64.toNat_lt; change hi64.toNat < 2 ^ 64 at hHiLt
            unfold natLimb64
            rw [Nat.mul_one, ← hMul128, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 64),
              Nat.div_eq_of_lt hLoLt, Nat.zero_add, Nat.mod_eq_of_lt hHiLt,
              UInt64.toNat_ofNat_of_lt' (by omega)]
          rw [ifFalse' hHi0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
          simp only [mulAllocProg, mulAsObjectProg, List.cons_append, List.nil_append,
            Wasm.wp_const_cons, Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP6', hL6,
            show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide,
            Wasm.wp_localGet_cons, locals_get_mk, setMulLocal_get_eq]
          set ls7 := setMulLocal ls6 6 (.i32 2)
          have hP7 : ls7.params.length = 2 := hP6'
          have hL7 : ls7.locals.length = 34 := by rw [setMulLocal_len, hL6]
          have hAllocHdr2 : Wasm.TerminatesWith {} n H.bigAllocIdx b
              [.i32 2, .i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code]
              (fun st' vs => st' = { b1 with mem := hdrMem } ∧ vs = [.i32 out]) := by
            simpa only [List.append_nil, hLen2, show UInt32.ofNat 2 = 2 from rfl, hdrMem] using hAllocHdr
          simp only [hV6, ls5, ls4, ls3, ls2, ls1, setMulLocal_values, hLs0V]
          apply Wasm.wp_call_tw hAllocHdr2
          rintro st' _ ⟨hSt', rfl⟩; subst st'
          simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP7, hL7,
            show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 36 by decide]
          set ls8 := setMulLocal ls7 9 (.i32 out)
          have h9_8 : ls8.get 9 = some (.i32 out) := setMulLocal_get_eq hP7 hL7 (by decide) (by decide)
          have h27_8 : ls8.get 27 = some (.i64 lo64) := by
            rw [setMulLocal_get_ne hP7 (by decide) (by decide),
              setMulLocal_get_ne hP6' (by decide) (by decide), hLo6]
          have h28_8 : ls8.get 28 = some (.i64 hi64) := by
            rw [setMulLocal_get_ne hP7 (by decide) (by decide),
              setMulLocal_get_ne hP6' (by decide) (by decide), hHi6]
          have hP0 : ¬ (out.toNat + (UInt32.ofNat headerBytes).toNat + 8 > hdrMem.pages * 65536) := by
            have hW : wasmPageBytes = 65536 := rfl
            rw [hHdrPages]; rw [hLen2, hB32, hL8, hW] at hOutIn
            change ¬ (out.toNat + 32 + 8 > _); omega
          have hP8 : ¬ (out.toNat + (UInt32.ofNat (headerBytes + 8)).toNat + 8 >
              (hdrMem.write64 (out + UInt32.ofNat headerBytes) lo64).pages * 65536) := by
            have hW : wasmPageBytes = 65536 := rfl
            rw [show (hdrMem.write64 (out + UInt32.ofNat headerBytes) lo64).pages = b1.mem.pages
              by simp [Wasm.Mem.write64, hHdrPages]]
            have hOutIn2 : out.toNat + 32 + 8 * 2 ≤ b1.mem.pages * 65536 := by
              simpa only [hLen2, hB32, hL8, hW] using hOutIn
            change ¬ (out.toNat + 40 + 8 > b1.mem.pages * 65536)
            clear * - hOutIn2; omega
          simp only [Wasm.wp_localGet_cons, locals_get_mk, h9_8, h27_8, h28_8,
            Wasm.wp_store64_cons, hP0, hP8, ↓reduceIte,
            Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend, Wasm.wp_ret_cons]
          refine hRetOut _ ?_
          have hLimbsEq : naturalLimbs (xv * yv) = [lo64, hi64] := by
            have h0 := naturalLimbs_getElem?_eq_natLimb64 (xv * yv) 0 (by omega)
            have h1 := naturalLimbs_getElem?_eq_natLimb64 (xv * yv) 1 (by omega)
            cases hL' : naturalLimbs (xv * yv) with
            | nil => rw [hL'] at hLen2; cases hLen2
            | cons l0 r0 =>
              cases r0 with
              | nil => rw [hL'] at hLen2; simp at hLen2
              | cons l1 r1 =>
                cases r1 with
                | cons _ _ => rw [hL'] at hLen2; simp at hLen2
                | nil =>
                  rw [hL'] at h0 h1
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1
                  rw [h0, h1, hLoEq, hHiEq]
          have hEqNat := writeLimbsWasm_after_header_eq_writeNaturalBytes b1.mem out (xv * yv)
            (by rw [hAlignProd, ← Nat.add_assoc]; exact hOutFit)
          rw [← hEqNat]
          simp only [hdrMem, hAlignProd, hLimbsEq, List.length_cons, List.length_nil,
            writeLimbsWasm, Nat.mul_zero, Nat.add_zero, Nat.mul_one, hB32, hL8]
          rfl
      · -- General multi-limb Comba path (`¬ (na = 1 ∧ nb = 1)`)!
        have hNotOne : ((if UInt32.ofNat nb = 1 then (1 : UInt32) else 0) &&&
            (if UInt32.ofNat na = 1 then 1 else 0)) = 0 := by
          by_cases hA1 : na = 1
          · have hBNe : nb ≠ 1 := fun hb => hOne ⟨hA1, hb⟩
            have hBNU : UInt32.ofNat nb ≠ 1 := by
              intro h; have := congrArg UInt32.toNat h
              rw [UInt32.toNat_ofNat_of_lt' (by omega)] at this; exact hBNe this
            rw [ifFalse' hBNU]; simp
          · have hANU : UInt32.ofNat na ≠ 1 := by
              intro h; have := congrArg UInt32.toNat h
              rw [UInt32.toNat_ofNat_of_lt' (by omega)] at this; exact hA1 this
            rw [ifFalse' hANU]; simp
        rw [hNotOne, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, setMulLocal_values, hLs0V]
        have hLs2Eq : ({ params := ls2.params, locals := ls2.locals, values := ls2.values } : Wasm.Locals) = ls2 := rfl
        rw [hLs2Eq]
        have hAddCap : UInt32.ofNat nb + UInt32.ofNat na = UInt32.ofNat (na + nb) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        have hShlNa : UInt32.ofNat na <<< (1 : UInt32) = UInt32.ofNat (2 * na) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          change (na <<< (1 % 32)) % 2 ^ 32 = 2 * na
          rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        have hShlNb : UInt32.ofNat nb <<< (1 : UInt32) = UInt32.ofNat (2 * nb) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          change (nb <<< (1 % 32)) % 2 ^ 32 = 2 * nb
          rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        simp only [Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_add_cons, hAddCap,
          Wasm.wp_const_cons, Wasm.wp_shl_cons, show ((1 : UInt32) % 32) = 1 from rfl, hShlNa, hShlNb,
          Wasm.wp_localSet_cons, setMulLocal_set?_mk, setMulLocal_get_ne, ne_eq, not_false_eq_true,
          setMulLocal_params_len, setMulLocal_len, hP2, hL2,
          show (2 : Nat) ≤ 7 by decide, show (7 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 4 by decide, show (4 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 5 by decide, show (5 : Nat) < 36 by decide,
          show (2 : Nat) ≠ 7 by decide, show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 7 by decide]
        set ls3 := setMulLocal (setMulLocal (setMulLocal ls2 7 (.i32 (UInt32.ofNat (na + nb))))
          4 (.i32 (UInt32.ofNat (2 * na)))) 5 (.i32 (UInt32.ofNat (2 * nb)))
        have hLs3Eq : ({ ls3 with values := ls2.values } : Wasm.Locals) = ls3 := rfl
        rw [hLs3Eq]
        have hP2_7 : (setMulLocal ls2 7 (.i32 (UInt32.ofNat (na + nb)))).params.length = 2 := hP2
        have hP2_4 : (setMulLocal (setMulLocal ls2 7 (.i32 (UInt32.ofNat (na + nb)))) 4
            (.i32 (UInt32.ofNat (2 * na)))).params.length = 2 := hP2
        have hP3 : ls3.params.length = 2 := by simp [ls3, setMulLocal_params, hP2]
        have hL3 : ls3.locals.length = 34 := by simp [ls3, setMulLocal_len, hL2]
        have hV3 : ls3.values = [] := by simp [ls3, ls2, ls1, setMulLocal_values, hLs0V]
        have h0_3 : ls3.get 0 = some (.i32 lw) := by
          simp only [ls3]
          rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
            setMulLocal_get_ne hP2_7 (by decide) (by decide),
            setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h0_2
        have h1_3 : ls3.get 1 = some (.i32 rw) := by
          simp only [ls3]
          rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
            setMulLocal_get_ne hP2_7 (by decide) (by decide),
            setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h1_2
        have h2_3 : ls3.get 2 = some (.i32 (UInt32.ofNat na)) := by
          simp only [ls3]
          rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
            setMulLocal_get_ne hP2_7 (by decide) (by decide),
            setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h2_2
        have h3_3 : ls3.get 3 = some (.i32 (UInt32.ofNat nb)) := by
          simp only [ls3]
          rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
            setMulLocal_get_ne hP2_7 (by decide) (by decide),
            setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h3_2
        have h4_3 : ls3.get 4 = some (.i32 (UInt32.ofNat (2 * na))) := by
          simp only [ls3]; rw [setMulLocal_get_ne hP2_4 (by decide) (by decide)]
          exact setMulLocal_get_eq hP2_7 (by rw [setMulLocal_len, hL2]) (by decide) (by decide)
        have h5_3 : ls3.get 5 = some (.i32 (UInt32.ofNat (2 * nb))) := by
          simp only [ls3]; exact setMulLocal_get_eq hP2_4 (by simp [setMulLocal_len, hL2]) (by decide) (by decide)
        have h7_3 : ls3.get 7 = some (.i32 (UInt32.ofNat (na + nb))) := by
          simp only [ls3]; rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
            setMulLocal_get_ne hP2_7 (by decide) (by decide)]
          exact setMulLocal_get_eq hP2 hL2 (by decide) (by decide)
        -- Step 1: `wp_mulDetermineExactCount` (ZERO allocation!)
        apply wp_mulDetermineExactCount hP3 hL3 hV3 hxPos hyPos h0_3 h1_3 hRA0 hRB0
          h2_3 h3_3 h4_3 h5_3 h7_3 (by omega) (by omega)
        intro ls4 hP4 hL4 hV4 hPres4 h6_4
        have hP4' : ls4.params.length = 2 := by rw [hP4, hP3]
        -- Step 2: `bigNaturalAllocate count`!
        simp only [mulAllocProg, List.cons_append, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, h6_4, hV4]
        apply Wasm.wp_call_tw (by simpa only [List.append_nil] using hAllocHdr)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        have hShlCnt : UInt32.ofNat (naturalLimbs (xv * yv)).length <<< (1 : UInt32) =
            UInt32.ofNat (2 * (naturalLimbs (xv * yv)).length) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          change ((naturalLimbs (xv * yv)).length <<< (1 % 32)) % 2 ^ 32 =
            2 * (naturalLimbs (xv * yv)).length
          rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP4', hL4,
          show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 36 by decide,
          Wasm.wp_localGet_cons, locals_get_mk, setMulLocal_get_ne, ne_eq, not_false_eq_true,
          setMulLocal_params_len, setMulLocal_len,
          show (6 : Nat) ≠ 9 by decide, h6_4, Wasm.wp_const_cons, Wasm.wp_shl_cons,
          show ((1 : UInt32) % 32) = 1 from rfl, hShlCnt,
          show (2 : Nat) ≤ 8 by decide, show (8 : Nat) < 36 by decide, setMulLocal_with_values]
        set ls5 := setMulLocal (setMulLocal ls4 9 (.i32 out)) 8
          (.i32 (UInt32.ofNat (2 * (naturalLimbs (xv * yv)).length)))
        have hP4_9 : (setMulLocal ls4 9 (.i32 out)).params.length = 2 := hP4'
        have hP5 : ls5.params.length = 2 := hP4'
        have hL5 : ls5.locals.length = 34 := by simp [ls5, setMulLocal_len, hL4]
        have hV5 : ls5.values = [] := by simp [ls5, setMulLocal_values, hV4]
        rw [hLsId _ hV5]
        -- Step 3: `wp_mulCombaPass_write`!
        apply wp_mulCombaPass_write hP5 hL5 hV5 hxPos hyPos
          (by simp only [ls5]; rw [setMulLocal_get_ne hP4_9 (by decide) (by decide),
            setMulLocal_get_ne hP4' (by decide) (by decide), hPres4 0 (by decide), h0_3])
          (by simp only [ls5]; rw [setMulLocal_get_ne hP4_9 (by decide) (by decide),
            setMulLocal_get_ne hP4' (by decide) (by decide), hPres4 1 (by decide), h1_3])
          hRAHdr hRBHdr hDisjL hDisjR
          (by simp only [ls5]; rw [setMulLocal_get_ne hP4_9 (by decide) (by decide),
            setMulLocal_get_ne hP4' (by decide) (by decide), hPres4 4 (by decide), h4_3])
          (by simp only [ls5]; rw [setMulLocal_get_ne hP4_9 (by decide) (by decide),
            setMulLocal_get_ne hP4' (by decide) (by decide), hPres4 5 (by decide), h5_3])
          (by simp only [ls5]; exact setMulLocal_get_eq hP4_9 (by rw [setMulLocal_len, hL4]) (by decide) (by decide))
          (by simp only [ls5]; rw [setMulLocal_get_ne hP4_9 (by decide) (by decide)]
              exact setMulLocal_get_eq hP4' hL4 (by decide) (by decide))
          hOutFit (by rw [hHdrPages]; exact hOutIn) (by omega) (by omega) (by omega)
        intro ls6 _ _ hV6 hPres6
        have h9_6 : ls6.get 9 = some (.i32 out) := by
          rw [hPres6 9 (by decide)]; simp only [ls5]
          rw [setMulLocal_get_ne hP4_9 (by decide) (by decide)]
          exact setMulLocal_get_eq hP4' hL4 (by decide) (by decide)
        simp only [mulAsObjectProg, List.cons_append, List.nil_append,
          Wasm.wp_localGet_cons, locals_get_mk, h9_6, hV6, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
          u32_wrap_extend, Wasm.wp_ret_cons]
        refine hRetOut _ ?_
        rw [writeDigits32Wasm_eq_writeLimbsWasm _ out (xv * yv) hOutFit]
        have hEqNat := writeLimbsWasm_after_header_eq_writeNaturalBytes b1.mem out (xv * yv)
          (by rw [hAlignProd, ← Nat.add_assoc]; exact hOutFit)
        simpa only [hdrMem, hAlignProd] using hEqNat

/-- OOM arm of `ResidentNatMultiplication.function` (`mulGenericFunction`) over
`StoreView start g`: covers BOTH `count ≥ 536870908` (overflow trap via `oomTrap`)
AND `count < 536870908` (allocator OOM trap via `makeNatural_large_oom` /
`bigNaturalAllocate_runs_oom_alloc`), trapping cleanly with
`setFrontierStore b g oomFrontierMark` `"unreachable"`! -/
theorem mulGeneric_runs_storeView_oom
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
    (H : MulFullInstalled sm n g) {a : Store Host} {b : Store Unit}
    {t : MemoryState} {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (memRel : ResidentMemoryRel t b.mem) (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hOomCond : 536870908 ≤ (naturalLimbs (xv * yv)).length ∨
      (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = none ∧
       (UInt32.size ≤ a.host.runtime.heap.heapCursor +
          (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) ∨
        (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
            (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)) ∧
         b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
            (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)))))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n H.mulGenericIdx b (.i32 rw :: .i32 lw :: tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hxPos : 0 < xv := by
    by_contra h; push Not at h; have h0 : xv = 0 := by omega
    subst h0; simp at hLarge
  have hyPos : 0 < yv := by
    by_contra h; push Not at h; have h0 : yv = 0 := by omega
    subst h0; simp at hLarge
  have hRA0 := ReadsNatural.of_natWordRel memRel lRel hMemFit
  have hRB0 := ReadsNatural.of_natWordRel memRel rRel hMemFit
  have hNaLt29 := readsNatural_limbs_lt_pow29 hRA0
  have hNbLt29 := readsNatural_limbs_lt_pow29 hRB0
  have hLenLe : (naturalLimbs (xv * yv)).length ≤ (naturalLimbs xv).length + (naturalLimbs yv).length :=
    (mul_limbs_length_cases hxPos hyPos).2.1
  have hCountLt32 : (naturalLimbs (xv * yv)).length < UInt32.size := by
    have h32 : UInt32.size = 4294967296 := rfl; omega
  have hGlobal : ∃ v, b.globals.globals[g]? = some v := ⟨_, sv.frontier⟩
  have hBigOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n H.bigAllocIdx b
        [.i32 (UInt32.ofNat (naturalLimbs (xv * yv)).length), .i32 0, .i32 bigNaturalMarker,
          .i32 ObjectKind.natural.code] {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
    rcases hOomCond with hGe | ⟨hTake, hOom⟩
    · exact bigNaturalAllocate_runs_oom_overflow H hGlobal hGe hCountLt32 (tail := [])
    · by_cases hLt : (naturalLimbs (xv * yv)).length < 536870908
      · exact bigNaturalAllocate_runs_oom_alloc sv hBase H.allocAdapted H.allocNotImport H.allocInstalled
          H.memory32 H.allocAt H.bigAllocAdapted H.bigAllocNotImport H.bigAllocInstalled hLt hTake hOom (tail := [])
      · exact bigNaturalAllocate_runs_oom_overflow H hGlobal (by omega) hCountLt32 (tail := [])
  obtain ⟨hBody, hP, hL, _⟩ := mulGeneric_adapted_body
    H.validateNaturalAt H.naturalCountAt H.makeNaturalAt H.bigAllocAt H.mulGenericAdapted
  refine run_trap_of_wp_body H.mulGenericNotImport H.mulGenericInstalled ?_
  rw [hBody]
  set args := (.i32 rw :: .i32 lw :: tail : List Value)
  set ls0 := H.mulGenericFn.toLocals (args.take H.mulGenericFn.numParams).reverse
  have hLs0P : ls0.params.length = 2 := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0L : ls0.locals.length = 34 := by simp [ls0, Wasm.Function.toLocals, hL]
  have hLs0V : ls0.values = [] := by simp [ls0, Wasm.Function.toLocals]
  have hLs0_0 : ls0.get 0 = some (.i32 lw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0_1 : ls0.get 1 = some (.i32 rw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  simp only [mulGenericBodyProg, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel lRel)
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1]
  apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel rRel)
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  have hLNe1 : lw ≠ 1 := fun h => by have := (natWordRel_eq_one_iff lRel).mp h; omega
  have hRNe1 : rw ≠ 1 := fun h => by have := (natWordRel_eq_one_iff rRel).mp h; omega
  simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ifFalse' hLNe1, ifFalse' hRNe1, Wasm.wp_or_cons,
    show ((0 : UInt32) ||| 0) = 0 from rfl]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
  rw [hLsId _ hLs0V]
  simp only [mulCopyOtherIfOneProg, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hx1 : xv = 1
  · subst hx1
    have hREven : (1 &&& rw) = 0 := by
      rcases hRB0 with ⟨hI, _⟩ | ⟨_, hE, _⟩
      · simp at hLarge; omega
      · exact hE
    rw [ifTrue' ((natWordRel_eq_three_iff lRel).mpr rfl), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1, Wasm.wp_const_cons, Wasm.wp_and_cons, hREven]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hLs0P, hLs0L,
      show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide, setMulLocal_with_values,
      mulAllocProg, List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
      locals_get_mk, setMulLocal_get_eq, setMulLocal_values, hLs0V]
    exact wp_call_trap (by simpa [Nat.one_mul] using hBigOom) rfl
  · rw [ifFalse' (fun h => hx1 ((natWordRel_eq_three_iff lRel).mp h)),
      ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
    rw [hLsId _ hLs0V]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hy1 : yv = 1
    · subst hy1
      have hLEven : (1 &&& lw) = 0 := by
        rcases hRA0 with ⟨hI, _⟩ | ⟨_, hE, _⟩
        · simp at hLarge; omega
        · exact hE
      rw [ifTrue' ((natWordRel_eq_three_iff rRel).mpr rfl), ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, Wasm.wp_const_cons, Wasm.wp_and_cons, hLEven]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
      apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hLs0P, hLs0L,
        show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide, setMulLocal_with_values,
        mulAllocProg, List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
        locals_get_mk, setMulLocal_get_eq, setMulLocal_values, hLs0V]
      exact wp_call_trap (by simpa [Nat.mul_one] using hBigOom) rfl
    · rw [ifFalse' (fun h => hy1 ((natWordRel_eq_three_iff rRel).mp h)),
        ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, hLs0V]
      rw [hLsId _ hLs0V]
      set na := (naturalLimbs xv).length
      set nb := (naturalLimbs yv).length
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
      apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hLs0P, hLs0L,
        show (2 : Nat) ≤ 2 by decide, show (2 : Nat) < 36 by decide, setMulLocal_with_values]
      set ls1 := setMulLocal ls0 2 (.i32 (UInt32.ofNat na))
      have hP1 : ls1.params.length = 2 := hLs0P
      have hL1 : ls1.locals.length = 34 := by rw [setMulLocal_len, hLs0L]
      have h1_1 : ls1.get 1 = some (.i32 rw) := by rw [setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_1]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_1]
      apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP1, hL1,
        show (2 : Nat) ≤ 3 by decide, show (3 : Nat) < 36 by decide, setMulLocal_with_values]
      set ls2 := setMulLocal ls1 3 (.i32 (UInt32.ofNat nb))
      have hP2 : ls2.params.length = 2 := hP1
      have hL2 : ls2.locals.length = 34 := by rw [setMulLocal_len, hL1]
      have h0_2 : ls2.get 0 = some (.i32 lw) := by
        rw [setMulLocal_get_ne hP1 (by decide) (by decide), setMulLocal_get_ne hLs0P (by decide) (by decide), hLs0_0]
      have h1_2 : ls2.get 1 = some (.i32 rw) := by rw [setMulLocal_get_ne hP1 (by decide) (by decide), h1_1]
      have h2_2 : ls2.get 2 = some (.i32 (UInt32.ofNat na)) := by
        rw [setMulLocal_get_ne hP1 (by decide) (by decide)]
        exact setMulLocal_get_eq hLs0P hLs0L (by decide) (by decide)
      have h3_2 : ls2.get 3 = some (.i32 (UInt32.ofNat nb)) := setMulLocal_get_eq hP1 hL1 (by decide) (by decide)
      simp only [mulOneByOneProg, List.cons_append, List.nil_append, List.append_assoc,
        Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hOne : na = 1 ∧ nb = 1
      · obtain ⟨hNa1, hNb1⟩ := hOne
        rw [ifTrue' (show UInt32.ofNat na = 1 by rw [hNa1]; rfl),
          ifTrue' (show UInt32.ofNat nb = 1 by rw [hNb1]; rfl),
          show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP2, hL2,
          show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 36 by decide, setMulLocal_with_values]
        set ls3 := setMulLocal ls2 13 (.i32 0)
        have hP3 : ls3.params.length = 2 := hP2
        have hL3 : ls3.locals.length = 34 := by rw [setMulLocal_len, hL2]
        apply wp_mulLoadLimb64 hP3 hL3 (by decide) (by decide)
          (by rw [setMulLocal_get_ne hP2 (by decide) (by decide), h0_2])
          (setMulLocal_get_eq hP2 hL2 (by decide) (by decide)) hRA0 (by change 0 < na; omega)
        set ls4 := setMulLocal ls3 16 (.i64 (UInt64.ofNat (natLimb64 xv 0)))
        have hP4 : ls4.params.length = 2 := hP3
        have hL4 : ls4.locals.length = 34 := by rw [setMulLocal_len, hL3]
        apply wp_mulLoadLimb64 hP4 hL4 (by decide) (by decide)
          (by rw [setMulLocal_get_ne hP3 (by decide) (by decide),
            setMulLocal_get_ne hP2 (by decide) (by decide), h1_2])
          (by rw [setMulLocal_get_ne hP3 (by decide) (by decide)]
              exact setMulLocal_get_eq hP2 hL2 (by decide) (by decide)) hRB0 (by change 0 < nb; omega)
        set ls5 := setMulLocal ls4 17 (.i64 (UInt64.ofNat (natLimb64 yv 0)))
        have hP5 : ls5.params.length = 2 := hP4
        have hL5 : ls5.locals.length = 34 := by rw [setMulLocal_len, hL4]
        apply wp_mul128Top hP5 hL5
          (by rw [setMulLocal_get_ne hP4 (by decide) (by decide)]
              exact setMulLocal_get_eq hP3 hL3 (by decide) (by decide))
          (setMulLocal_get_eq hP4 hL4 (by decide) (by decide))
        intro ls6 lo64 hi64 hP6 hL6 hV6 _ hLo6 hHi6 hMul128
        have hP6' : ls6.params.length = 2 := by rw [hP6, hP5]
        have hXvLt64 : xv < 2 ^ 64 := by have := nat_lt_pow64_limbs xv; change xv < 2 ^ (64 * na) at this; rw [hNa1] at this; simpa using this
        have hYvLt64 : yv < 2 ^ 64 := by have := nat_lt_pow64_limbs yv; change yv < 2 ^ (64 * nb) at this; rw [hNb1] at this; simpa using this
        have hLx : natLimb64 xv 0 = xv := by
          unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXvLt64]
        have hLy : natLimb64 yv 0 = yv := by
          unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hYvLt64]
        have h64 : UInt64.size = 2 ^ 64 := rfl
        rw [hLx, hLy, UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at hMul128
        simp only [Wasm.wp_localGet_cons, locals_get_mk, hHi6, Wasm.wp_eqzI64_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hHi0 : hi64 = 0
        · subst hHi0
          rw [ifTrue' rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
          have hLoNat : lo64.toNat = xv * yv := by have : (0 : UInt64).toNat = 0 := rfl; omega
          have hLen1 : (naturalLimbs (xv * yv)).length = 1 := by
            have hLoLt := lo64.toNat_lt; change lo64.toNat < 2 ^ 64 at hLoLt
            have hLt64 : xv * yv < UInt64.size := by rw [show UInt64.size = 2 ^ 64 from rfl]; omega
            rw [naturalLimbs]; simp only [hLt64, ↓reduceDIte, List.length_singleton]
          rcases hOomCond with hGe | ⟨hTake, hOom⟩
          · omega
          · have hTake40 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none := by
              simpa [hLen1, headerBytes, naturalLimbBytes] using hTake
            have hOom40 := allocBlock_storeView_oom sv hBase H.allocAdapted H.allocNotImport H.allocInstalled
              H.memory32 hTake40 (by decide) (by decide) (by decide)
              (by simpa [hLen1, headerBytes, naturalLimbBytes] using hOom)
            set lowV := UInt32.ofNat (lo64.toNat % 2 ^ 32)
            set highV := UInt32.ofNat ((lo64 >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32)
            have hPairEq : limbPairValue lowV highV = xv * yv := by rw [limbPairValue_of_u64, hLoNat]
            have hOneOom := allocateOneLimb_oom (low := lowV) (high := highV) (tail := [])
              H.oneLimbAdapted H.allocAt H.oneLimbNotImport H.oneLimbInstalled hOom40
            have hMakeOom := makeNatural_large_oom (tail := []) H.makeNaturalAdapted H.oneLimbAt
              H.makeNaturalNotImport H.makeNaturalInstalled (by rw [hPairEq]; exact hLarge) hOneOom
            simp only [mulAsObjectProg, List.cons_append, List.nil_append,
              Wasm.wp_localGet_cons, locals_get_mk, hLo6, Wasm.wp_wrapI64_cons,
              Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hV6, ls5, ls4, ls3, ls2, ls1,
              setMulLocal_values, hLs0V]
            exact wp_call_trap (by simpa only [List.append_nil] using hMakeOom) rfl
        · have hHiPos : 0 < hi64.toNat := by
            by_contra h; push Not at h
            exact hHi0 (UInt64.toNat_inj.mp (by change hi64.toNat = 0; omega))
          have hProdGe64 : 2 ^ 64 ≤ xv * yv := by
            have : 2 ^ 64 ≤ 2 ^ 64 * hi64.toNat := Nat.le_mul_of_pos_right _ hHiPos; omega
          have hProdLt128 : xv * yv < 2 ^ 128 := by
            have : xv * yv ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega); omega
          have hLen2 : (naturalLimbs (xv * yv)).length = 2 :=
            naturalLimbs_length_eq_of_pow_bounds (value := xv * yv) (width := 2) (by decide)
              (by simpa [UInt64.size] using hProdGe64) (by simpa [UInt64.size] using hProdLt128)
          rw [ifFalse' hHi0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
          simp only [mulAllocProg, List.cons_append, List.nil_append,
            Wasm.wp_const_cons, Wasm.wp_localSet_cons, setMulLocal_set?_mk, hP6', hL6,
            show (2 : Nat) ≤ 6 by decide, show (6 : Nat) < 36 by decide,
            Wasm.wp_localGet_cons, locals_get_mk, setMulLocal_get_eq, hV6, ls5, ls4, ls3, ls2, ls1,
            setMulLocal_values, hLs0V]
          exact wp_call_trap (by simpa [hLen2] using hBigOom) rfl
      · have h32 : UInt32.size = 4294967296 := rfl
        have hNotOne : ((if UInt32.ofNat nb = 1 then (1 : UInt32) else 0) &&&
            (if UInt32.ofNat na = 1 then 1 else 0)) = 0 := by
          by_cases hA1 : na = 1
          · have hBNe : nb ≠ 1 := fun hb => hOne ⟨hA1, hb⟩
            have hBNU : UInt32.ofNat nb ≠ 1 := by
              intro h; have := congrArg UInt32.toNat h
              rw [UInt32.toNat_ofNat_of_lt' (by omega)] at this; exact hBNe this
            rw [ifFalse' hBNU]; simp
          · have hANU : UInt32.ofNat na ≠ 1 := by
              intro h; have := congrArg UInt32.toNat h
              rw [UInt32.toNat_ofNat_of_lt' (by omega)] at this; exact hA1 this
            rw [ifFalse' hANU]; simp
        rw [hNotOne, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, setMulLocal_values, hLs0V]
        have hLs2Eq : ({ params := ls2.params, locals := ls2.locals, values := ls2.values } : Wasm.Locals) = ls2 := rfl
        rw [hLs2Eq]
        have hAddCap : UInt32.ofNat nb + UInt32.ofNat na = UInt32.ofNat (na + nb) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        have hShlNa : UInt32.ofNat na <<< (1 : UInt32) = UInt32.ofNat (2 * na) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          change (na <<< (1 % 32)) % 2 ^ 32 = 2 * na
          rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        have hShlNb : UInt32.ofNat nb <<< (1 : UInt32) = UInt32.ofNat (2 * nb) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          change (nb <<< (1 % 32)) % 2 ^ 32 = 2 * nb
          rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        simp only [Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_add_cons, hAddCap,
          Wasm.wp_const_cons, Wasm.wp_shl_cons, show ((1 : UInt32) % 32) = 1 from rfl, hShlNa, hShlNb,
          Wasm.wp_localSet_cons, setMulLocal_set?_mk, setMulLocal_get_ne, ne_eq, not_false_eq_true,
          setMulLocal_params_len, setMulLocal_len, hP2, hL2,
          show (2 : Nat) ≤ 7 by decide, show (7 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 4 by decide, show (4 : Nat) < 36 by decide,
          show (2 : Nat) ≤ 5 by decide, show (5 : Nat) < 36 by decide,
          show (2 : Nat) ≠ 7 by decide, show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 7 by decide]
        set ls3 := setMulLocal (setMulLocal (setMulLocal ls2 7 (.i32 (UInt32.ofNat (na + nb))))
          4 (.i32 (UInt32.ofNat (2 * na)))) 5 (.i32 (UInt32.ofNat (2 * nb)))
        have hLs3Eq : ({ ls3 with values := ls2.values } : Wasm.Locals) = ls3 := rfl
        rw [hLs3Eq]
        have hP2_7 : (setMulLocal ls2 7 (.i32 (UInt32.ofNat (na + nb)))).params.length = 2 := hP2
        have hP2_4 : (setMulLocal (setMulLocal ls2 7 (.i32 (UInt32.ofNat (na + nb)))) 4
            (.i32 (UInt32.ofNat (2 * na)))).params.length = 2 := hP2
        have hP3 : ls3.params.length = 2 := by simp [ls3, setMulLocal_params, hP2]
        have hL3 : ls3.locals.length = 34 := by simp [ls3, setMulLocal_len, hL2]
        have hV3 : ls3.values = [] := by simp [ls3, ls2, ls1, setMulLocal_values, hLs0V]
        apply wp_mulDetermineExactCount hP3 hL3 hV3 hxPos hyPos
          (by simp only [ls3]
              rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
                setMulLocal_get_ne hP2_7 (by decide) (by decide),
                setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h0_2)
          (by simp only [ls3]
              rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
                setMulLocal_get_ne hP2_7 (by decide) (by decide),
                setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h1_2)
          hRA0 hRB0
          (by simp only [ls3]
              rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
                setMulLocal_get_ne hP2_7 (by decide) (by decide),
                setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h2_2)
          (by simp only [ls3]
              rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
                setMulLocal_get_ne hP2_7 (by decide) (by decide),
                setMulLocal_get_ne hP2 (by decide) (by decide)]; exact h3_2)
          (by simp only [ls3]; rw [setMulLocal_get_ne hP2_4 (by decide) (by decide)]
              exact setMulLocal_get_eq hP2_7 (by rw [setMulLocal_len, hL2]) (by decide) (by decide))
          (by simp only [ls3]; exact setMulLocal_get_eq hP2_4 (by simp [setMulLocal_len, hL2]) (by decide) (by decide))
          (by simp only [ls3]; rw [setMulLocal_get_ne hP2_4 (by decide) (by decide),
              setMulLocal_get_ne hP2_7 (by decide) (by decide)]
              exact setMulLocal_get_eq hP2 hL2 (by decide) (by decide))
          (by omega) (by omega)
        intro ls4 _ _ hV4 _ h6_4
        simp only [mulAllocProg, List.cons_append, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_mk, h6_4, hV4]
        exact wp_call_trap hBigOom rfl

/-- Helper: every canonical heap operand in `t` (with `t.FrontierInvariant` and
`Mirrors start a.host.runtime.heap t`) is automatically disjoint from the bump
region `[a.host.runtime.heap.heapCursor, ...)`, requiring ZERO extra hypotheses! -/
theorem operandDisjoint_of_bump {start bytes : Nat} {s t : MemoryState} {w : UInt32} {x : Nat}
    (hMir : Mirrors start s t) (hRel : NatWordRel t w x) :
    OperandDisjoint w x s.heapCursor bytes := by
  intro hBig
  cases hRel with
  | immediate _ hI =>
    have : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl; omega
  | heap addr _ hdr adm =>
    rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
    left
    have hExt := adm.extent
    rw [adm.allocationBytes, hMir.cursor] at hExt
    omega

/-- Reuse arm of `ResidentNatMultiplication.function` (`mulGenericFunction`) over
`StoreView start g`: matches `allocateIn (allocateNatural · (xv * yv))` with
exact `cellBytes`, preserves `StoreView start g` and all `HostedStoreRel`
invariants! -/
theorem mulGeneric_runs_storeView_reuse
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
    (H : MulFullInstalled sm n g) {a : Store Host} {b : Store Unit}
    {t : MemoryState} {lw rw : UInt32} {xv yv : Nat}
    {blk : ReleasedBlock} {rest : ReleasedBlockIndex} {tail : List Value}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hAboveBlk : ∀ r ∈ a.host.runtime.heap.released, start ≤ r.address.value)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ZeroTail b)
    (memRel : ResidentMemoryRel t b.mem) (hMir : Mirrors start a.host.runtime.heap t)
    (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hOwnL : maxImmediatePayload < xv →
      ∀ p, lw.toNat + headerBytes ≤ p →
        p < lw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs xv).length →
        Own start a.host.runtime.heap.released p)
    (hOwnR : maxImmediatePayload < yv →
      ∀ p, rw.toNat + headerBytes ≤ p →
        p < rw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs yv).length →
        Own start a.host.runtime.heap.released p)
    (hDisjL : OperandDisjoint lw xv blk.address.value
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hDisjR : OperandDisjoint rw yv blk.address.value
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = some (blk, rest)) :
    ∃ s' b',
      allocateIn (allocateNatural · (xv * yv))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, blk.address) ∧
      StoreView start g (setHeap (clearFailure a) s' rest) b' ∧
      s'.FrontierInvariant ∧
      s'.memory.size % wasmPageBytes = 0 ∧
      s'.heapCursor = a.host.runtime.heap.heapCursor ∧
      (∀ r ∈ rest, start ≤ r.address.value) ∧
      ZeroTail b' ∧
      b'.mem.pages = b.mem.pages ∧
      b'.globals = b.globals ∧
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) ∧
      Wasm.TerminatesWith {} n H.mulGenericIdx b (.i32 rw :: .i32 lw :: tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat blk.address.value) :: tail) := by
  set bytes := headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length
  have hB32 : headerBytes = 32 := rfl
  have hL8 : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hBlkMem : blk ∈ a.host.runtime.heap.released := by
    have hP := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
    exact hP.mem_iff.mpr (List.mem_cons_self ..)
  have hDead := sv.lists.dead blk hBlkMem
  obtain ⟨_, _, _, _, _, hBlkBytes⟩ := takeExact_split hTake
  have hLim := hDead.limit
  have hBytesSmall : bytes < UInt32.size := by have := sv.lists.fits; omega
  have hCountLt : (naturalLimbs (xv * yv)).length < 536870908 := by
    have hBS : headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length < UInt32.size := hBytesSmall
    rw [hB32, hL8, h32] at hBS; omega
  have hAlignEq : align8 bytes = bytes := by simp only [bytes, align8, hB32, hL8]; omega
  obtain ⟨place, linkVal, hPlace, _, _, _, _, _, hLists1, hAllocRun⟩ :=
    allocBlock_storeView_reuse sv hBase H.allocAdapted H.allocNotImport H.allocInstalled hTake
  have hSpec := bigNatural_objectWriteSpec hLarge (by omega) (by rw [hAlignEq]; exact hBytesSmall)
  rw [hAlignEq] at hSpec
  obtain ⟨s', hAllocIn, hSv', hF', hPg', hCur', hRelAb', hZero', hLow'⟩ :=
    storeView_alloc_reuse hSpec sv hStartBase hAboveBlk hSF hSPage hZero hTake hPlace hLists1
  have hPlaceDisj : ∀ p, Own start a.host.runtime.heap.released p →
      (b.mem.write32 place linkVal).bytes p = b.mem.bytes p := by
    intro p hOwn
    rcases hPlace with rfl | ⟨y, hyRest, rfl⟩
    · have hSlotLt : (entryAt (slot bytes)).toNat + 4 ≤ heapBase := by
        have hS : slot bytes < 256 := Nat.mod_lt _ (by decide)
        have hBase1024 : heapBase = 1024 := rfl
        unfold entryAt
        rw [UInt32.toNat_ofNat_of_lt' (by rw [h32]; omega), hBase1024]
        omega
      exact FirTalos.Linking.mem_write32_byte_outside (by have := hOwn.1; omega)
    · have hyMem : y ∈ a.host.runtime.heap.released := by
        have hP := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
        exact hP.mem_iff.mpr (List.mem_cons_of_mem _ hyRest)
      have hYDead := sv.lists.dead y hyMem
      have hYLeast : 36 ≤ y.bytes := sv.lists.least y hyMem
      have hLeast : leastReusable = 36 := rfl
      have hLinkNat : (linkAt y).toNat = y.address.value + headerBytes := by
        unfold linkAt
        exact UInt32.toNat_ofNat_of_lt' (by have := hYDead.limit; have := sv.lists.fits; rw [hB32, h32] at *; omega)
      have hNotIn := hOwn.2 y hyMem
      exact FirTalos.Linking.mem_write32_byte_outside (by rw [hLinkNat]; rw [hLeast, hB32] at hNotIn; rw [hB32]; omega)
  have hAddrNat : (UInt32.ofNat blk.address.value).toNat = blk.address.value :=
    UInt32.toNat_ofNat_of_lt' (by have := sv.lists.fits; omega)
  have hCurLePages : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
    rw [← memRel.size_eq, ← hMir.cursor]; exact hMir.frontier.cursorInBounds
  have hRun := mulGeneric_runs_large_of_alloc H memRel hMemFit lRel rRel hLarge hCountLt
    (by simp [Wasm.Mem.write32])
    (fun hB p h1 h2 => hPlaceDisj p (hOwnL hB p h1 h2))
    (fun hB p h1 h2 => hPlaceDisj p (hOwnR hB p h1 h2))
    (by rw [hAddrNat]; exact hDisjL)
    (by rw [hAddrNat]; exact hDisjR)
    (by rw [hAddrNat]; have := sv.lists.fits; omega)
    (by simp only [Wasm.Mem.write32]; rw [hAddrNat]; omega)
    hAllocRun (tail := tail)
  exact ⟨s', _, hAllocIn, hSv', hF', hPg', hCur', hRelAb', hZero',
    by simp [FirTalos.Linking.writeNaturalBytes_pages, Wasm.Mem.write32], rfl, hLow', hRun⟩

/-- Bump arm of `ResidentNatMultiplication.function` (`mulGenericFunction`) over
`StoreView start g`: matches `allocateIn (allocateNatural · (xv * yv))` with
exact `cellBytes`, preserves `StoreView start g` and all `HostedStoreRel`
invariants — with **ZERO `OperandDisjoint` hypothesis** (proved automatically
from `FrontierInvariant`)! -/
theorem mulGeneric_runs_storeView_bump
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
    (H : MulFullInstalled sm n g) {a : Store Host} {b : Store Unit}
    {t : MemoryState} {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ZeroTail b)
    (hCap : b.mem.pages ≤ b.memoryCap n 0)
    (memRel : ResidentMemoryRel t b.mem) (hMir : Mirrors start a.host.runtime.heap t)
    (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = none)
    (hFits : a.host.runtime.heap.heapCursor +
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) < UInt32.size)
    (hRoom : pagesFor (a.host.runtime.heap.heapCursor +
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)) ≤ b.memoryCap n 0) :
    ∃ s' b',
      allocateIn (allocateNatural · (xv * yv))
        a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', a.host.runtime.heap.released,
          ⟨a.host.runtime.heap.heapCursor, by have : wordModulus = UInt32.size := rfl; omega⟩) ∧
      StoreView start g (setHeap (clearFailure a) s' a.host.runtime.heap.released) b' ∧
      s'.FrontierInvariant ∧
      s'.memory.size % wasmPageBytes = 0 ∧
      s'.heapCursor = a.host.runtime.heap.heapCursor +
        (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) ∧
      ZeroTail b' ∧
      b'.mem.pages ≤ b'.memoryCap n 0 ∧
      (∀ j, j ≠ g → b'.globals.globals[j]? = b.globals.globals[j]?) ∧
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) ∧
      Wasm.TerminatesWith {} n H.mulGenericIdx b (.i32 rw :: .i32 lw :: tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat a.host.runtime.heap.heapCursor) :: tail) := by
  set bytes := headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length
  have hB32 : headerBytes = 32 := rfl
  have hL8 : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hStartBase hStartLe
  have hBytesDef : bytes = 32 + 8 * (naturalLimbs (xv * yv)).length := by simp [bytes, hB32, hL8]
  have hCountLt : (naturalLimbs (xv * yv)).length < 536870908 := by rw [hBytesDef, h32] at hFits; omega
  have hAlignEq : align8 bytes = bytes := by simp only [align8, hBytesDef]; omega
  obtain ⟨_, _, hCap1, hAllocRun⟩ :=
    allocBlock_storeView_bump sv hBase hCap H.allocAdapted H.allocNotImport H.allocInstalled H.memory32
      hTake (by rw [hBytesDef]; omega) (by rw [hBytesDef]; omega) hFits hRoom
  have hSpec := bigNatural_objectWriteSpec hLarge (by omega) (by rw [hAlignEq]; omega)
  rw [hAlignEq] at hSpec
  obtain ⟨s', _, hAllocIn, hSv', hF', hPg', hCur', hZero', hLow'⟩ :=
    storeView_alloc_bump hSpec sv hStartBase hStartLe hSF hSPage hZero hTake hFits
  set b1 := bumped b g (a.host.runtime.heap.heapCursor + bytes)
  have hB1Pages : b.mem.pages ≤ b1.mem.pages := Nat.le_max_left ..
  have hB1Agree : ∀ p, b1.mem.bytes p = b.mem.bytes p := fun _ => rfl
  have hAddrNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hOutIn : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat + bytes ≤ b1.mem.pages * wasmPageBytes := by
    rw [hAddrNat]
    have hPf : a.host.runtime.heap.heapCursor + bytes ≤
        pagesFor (a.host.runtime.heap.heapCursor + bytes) * wasmPageBytes := by
      unfold pagesFor wasmPageBytes; omega
    exact Nat.le_trans hPf (Nat.mul_le_mul_right wasmPageBytes (Nat.le_max_right ..))
  have hRun := mulGeneric_runs_large_of_alloc H memRel hMemFit lRel rRel hLarge hCountLt
    hB1Pages (fun _ p _ _ => hB1Agree p) (fun _ p _ _ => hB1Agree p)
    (by rw [hAddrNat]; exact operandDisjoint_of_bump hMir lRel)
    (by rw [hAddrNat]; exact operandDisjoint_of_bump hMir rRel)
    (by rw [hAddrNat]; omega)
    (by simpa only [bytes, Nat.add_assoc] using hOutIn) hAllocRun (tail := tail)
  refine ⟨s', _, hAllocIn, hSv', hF', hPg', hCur', hZero', ?_, ?_, hLow', hRun⟩
  · show (writeNaturalBytes b1.mem (UInt32.ofNat a.host.runtime.heap.heapCursor) (xv * yv)).pages ≤
        ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat a.host.runtime.heap.heapCursor) (xv * yv) }).memoryCap n 0
    rw [FirTalos.Linking.writeNaturalBytes_pages]
    exact hCap1
  · intro j hj
    exact (bumped_globals_frame b g (a.host.runtime.heap.heapCursor + bytes) _).2.2 j hj

/-! ### 6e. Full arbitrary-precision `mulFunction` (`smallMulBody` + `immediateMulBody` + `mulGeneric`) & `mulCallSiteRewrite` -/

/-- Abstract 2-param, 21-local updater for `ResidentNatArithmetic.mulFunction`. -/
private def setMulFnLocal (ls : Wasm.Locals) (idx : Nat) (v : Value) : Wasm.Locals :=
  { ls with locals := ls.locals.set (idx - 2) v }

private theorem setMulFnLocal_set?_mk (ls : Wasm.Locals) (vs : List Value) (idx : Nat) (v : Value)
    (hP : ls.params.length = 2) (hL : ls.locals.length = 21) (hLo : 2 ≤ idx) (hHi : idx < 23) :
    ({ ls with values := vs } : Wasm.Locals).set? idx v = some { setMulFnLocal ls idx v with values := vs } := by
  simp only [Wasm.Locals.set?, hP, hL, show ¬ (idx < 2) by omega,
    show idx < 2 + 21 by omega, ↓reduceIte, setMulFnLocal]

private theorem setMulFnLocal_params (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulFnLocal ls idx v).params = ls.params := rfl

private theorem setMulFnLocal_params_len (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulFnLocal ls idx v).params.length = ls.params.length := rfl

private theorem setMulFnLocal_len (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulFnLocal ls idx v).locals.length = ls.locals.length := by simp [setMulFnLocal]

private theorem setMulFnLocal_values (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    (setMulFnLocal ls idx v).values = ls.values := rfl

private theorem setMulFnLocal_with_values (ls : Wasm.Locals) (idx : Nat) (v : Value) :
    ({ setMulFnLocal ls idx v with values := ls.values } : Wasm.Locals) = setMulFnLocal ls idx v := rfl

private theorem setMulFnLocal_get_eq {ls : Wasm.Locals} {idx : Nat} {v : Value}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 21) (hLo : 2 ≤ idx) (hHi : idx < 23) :
    (setMulFnLocal ls idx v).get idx = some v := by
  simp only [Wasm.Locals.get, setMulFnLocal, hP, List.length_set, hL, show ¬ (idx < 2) by omega,
    show idx < 2 + 21 by omega, ↓reduceIte,
    List.getElem?_set_self (show idx - 2 < ls.locals.length by omega)]

private theorem setMulFnLocal_get_ne {ls : Wasm.Locals} {idx j : Nat} {v : Value}
    (hP : ls.params.length = 2) (hLo : 2 ≤ idx) (hNe : j ≠ idx) :
    (setMulFnLocal ls idx v).get j = ls.get j := by
  simp only [Wasm.Locals.get, setMulFnLocal, hP, List.length_set]
  by_cases hj : j < 2
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    by_cases hjHi : j < 2 + ls.locals.length
    · simp only [hjHi, ↓reduceIte]
      exact List.getElem?_set_ne (by omega)
    · simp [hjHi]

private def mulFnMakeResultProg (makeNatIdx : Nat) : Wasm.Program :=
  [.localGet 12, .localGet 13, .call makeNatIdx] ++
  ResidentNat.retypeRawObjectResultProgram 19 21 22

private def mulFnSmallProg (lowIdx makeNatIdx : Nat) : Wasm.Program := [
  .localGet 0, .const 0, .call lowIdx, .localSet 9,
  .const 0, .localSet 10,
  .localGet 1, .const 0, .call lowIdx, .localSet 8,
  .const 0, .localSet 12,
  .const 0, .localSet 13,
  .loop 0 0 ([
    .localGet 8, .const 0, .eq,
    .iff 0 0 (mulFnMakeResultProg makeNatIdx) [],
    .localGet 8, .const 1, .and,
    .iff 0 0 [
      .localGet 12, .localGet 9, .add, .localSet 11,
      .localGet 11, .localGet 12, .ltU, .localSet 14,
      .localGet 13, .localGet 10, .add, .localGet 14, .add, .localSet 13,
      .localGet 11, .localSet 12] [],
    .localGet 8, .const 1, .shrU, .localSet 8,
    .localGet 9, .const 31, .shrU, .localSet 14,
    .localGet 9, .localGet 9, .add, .localSet 9,
    .localGet 10, .localGet 10, .add, .localGet 14, .add, .localSet 10,
    .br 0])]

private def mulFnImmediateProg (makeNatIdx : Nat) : Wasm.Program :=
  [.localGet 0, .const 1, .shrU, .extendUI32,
   .localGet 1, .const 1, .shrU, .extendUI32,
   .mulI64, .localSet 20,
   .localGet 20, .wrapI64, .localSet 12,
   .localGet 20, .constI64 32, .shrUI64, .wrapI64, .localSet 13] ++
  mulFnMakeResultProg makeNatIdx

private def mulFnCheckedProg (valIdx cntIdx lowIdx highIdx makeNatIdx mulGenIdx : Nat) : Wasm.Program := [
  .localGet 0, .call valIdx,
  .localGet 1, .call valIdx,
  .localGet 0, .call cntIdx, .localSet 2,
  .localGet 1, .call cntIdx, .localSet 3,
  .localGet 2, .const 1, .eq, .localGet 3, .const 1, .eq, .and,
  .iff 0 0 [
    .localGet 0, .const 0, .call highIdx, .const 0, .eq,
    .localGet 1, .const 0, .call highIdx, .const 0, .eq, .and,
    .iff 0 0 (mulFnSmallProg lowIdx makeNatIdx) [.localGet 0, .localGet 1, .call mulGenIdx, .ret]]
    [.localGet 0, .localGet 1, .call mulGenIdx, .ret]]

/-- Complete body adaptation for `ResidentNatArithmetic.mulFunction`. -/
private theorem mulFunction_adapted_body {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    {valIdx cntIdx lowIdx highIdx makeNatIdx mulGenIdx : Nat}
    (hAdapted : FirTalos.function sm ResidentNatArithmetic.mulFunction = .ok fn)
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some cntIdx)
    (hLow : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some lowIdx)
    (hHigh : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some highIdx)
    (hMake : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNatIdx)
    (hGen : FirTalos.callIndex? sm (.declaration ResidentNatArithmetic.mulGenericName) = some mulGenIdx) :
    fn.body = ResidentPrimitives.immediateNaturalPairDispatch 0 1
        (mulFnImmediateProg makeNatIdx)
        (mulFnCheckedProg valIdx cntIdx lowIdx highIdx makeNatIdx mulGenIdx) ++
      FirTalos.functionTerminal sm ResidentNatArithmetic.mulFunction ∧
    fn.params.length = 2 ∧ fn.locals.length = 21 ∧ fn.results.length = 1 := by
  let f := ResidentNatArithmetic.mulFunction
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapted
  have h0 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftCountLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightCountLocal = some 3 := by decide
  have h8 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) wordLocal = some 8 := by decide
  have h9 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftLowLocal = some 9 := by decide
  have h10 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) leftHighLocal = some 10 := by decide
  have h11 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rightLowLocal = some 11 := by decide
  have h12 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) lowLocal = some 12 := by decide
  have h13 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) highLocal = some 13 := by decide
  have h14 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) carryLocal = some 14 := by decide
  have h19 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) rawLocal = some 19 := by decide
  have h20 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) raw64Local = some 20 := by decide
  have h21 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) savedScratchLocal = some 21 := by decide
  have h22 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectResultLocal = some 22 := by decide
  have hMakeRes : ∀ {lbls}, FirTalos.instructions sm f lbls (makeNaturalResult lowLocal highLocal) =
      .ok (mulFnMakeResultProg makeNatIdx) := by
    intro lbls
    simp [makeNaturalResult, retypeRawResult, mulFnMakeResultProg,
      ResidentNat.retypeRawObjectResultProgram, FirTalos.instructions, FirTalos.instruction,
      h12, h13, h19, h21, h22, hMake, Bind.bind, Except.bind, pure, Except.pure]
  have hImmI : FirTalos.instructions sm f [none] immediateMulBody = .ok (mulFnImmediateProg makeNatIdx) := by
    have hp1 : FirTalos.instructions sm f [none]
        (ResidentBigNumeric.immediateNaturalPayload leftParam ++ [.i64ExtendI32U .uint64] ++
         ResidentBigNumeric.immediateNaturalPayload rightParam ++ [
           .i64ExtendI32U .uint64, .i64Mul, .localSet raw64Local,
           .localGet raw64Local, .i32WrapI64 .uint32, .localSet lowLocal,
           .localGet raw64Local, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32, .localSet highLocal]) =
        .ok [.localGet 0, .const 1, .shrU, .extendUI32,
             .localGet 1, .const 1, .shrU, .extendUI32,
             .mulI64, .localSet 20,
             .localGet 20, .wrapI64, .localSet 12,
             .localGet 20, .constI64 32, .shrUI64, .wrapI64, .localSet 13] := by
      simp [ResidentBigNumeric.immediateNaturalPayload, FirTalos.instructions, FirTalos.instruction,
        h0, h1, h12, h13, h20, Bind.bind, Except.bind, pure, Except.pure]
    unfold immediateMulBody mulFnImmediateProg
    have hAll := instructions_append_exact hp1 hMakeRes
    simpa [List.append_assoc] using hAll
  have hSmallI : FirTalos.instructions sm f [none, none, none] smallMulBody =
      .ok (mulFnSmallProg lowIdx makeNatIdx) := by
    have hBr : FirTalos.findLabel? [some mulSmallLoop, none, none, none] mulSmallLoop = some 0 := by
      simp [FirTalos.findLabel?]
    have hIfDone : FirTalos.instructions sm f [some mulSmallLoop, none, none, none]
        [.localGet wordLocal, .i32Const .uint32 0, .i32Eq,
         .ifElse (makeNaturalResult lowLocal highLocal) []] =
        .ok [.localGet 8, .const 0, .eq, .iff 0 0 (mulFnMakeResultProg makeNatIdx) []] := by
      have hp : FirTalos.instructions sm f [some mulSmallLoop, none, none, none]
          [.localGet wordLocal, .i32Const .uint32 0, .i32Eq] = .ok [.localGet 8, .const 0, .eq] := by
        simp [FirTalos.instructions, FirTalos.instruction, h8, Bind.bind, Except.bind, pure, Except.pure]
      have hNil : FirTalos.instructions sm f [none, some mulSmallLoop, none, none, none] [] = .ok [] := by
        simp [FirTalos.instructions, pure, Except.pure]
      have hIf : FirTalos.instructions sm f [some mulSmallLoop, none, none, none]
          [.ifElse (makeNaturalResult lowLocal highLocal) []] =
          .ok [.iff 0 0 (mulFnMakeResultProg makeNatIdx) []] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hMakeRes, hNil,
          Bind.bind, Except.bind, pure, Except.pure]
      exact instructions_append_exact hp hIf
    have hLoopRest : FirTalos.instructions sm f [some mulSmallLoop, none, none, none] [
        .localGet wordLocal, .i32Const .uint32 1, .i32And,
        .ifElse [
          .localGet lowLocal, .localGet leftLowLocal, .i32Add, .localSet rightLowLocal,
          .localGet rightLowLocal, .localGet lowLocal, .i32LtU, .localSet carryLocal,
          .localGet highLocal, .localGet leftHighLocal, .i32Add, .localGet carryLocal, .i32Add, .localSet highLocal,
          .localGet rightLowLocal, .localSet lowLocal] [],
        .localGet wordLocal, .i32Const .uint32 1, .i32ShrU, .localSet wordLocal,
        .localGet leftLowLocal, .i32Const .uint32 31, .i32ShrU, .localSet carryLocal,
        .localGet leftLowLocal, .localGet leftLowLocal, .i32Add, .localSet leftLowLocal,
        .localGet leftHighLocal, .localGet leftHighLocal, .i32Add, .localGet carryLocal, .i32Add, .localSet leftHighLocal,
        .br mulSmallLoop] =
        .ok [.localGet 8, .const 1, .and,
          .iff 0 0 [
            .localGet 12, .localGet 9, .add, .localSet 11,
            .localGet 11, .localGet 12, .ltU, .localSet 14,
            .localGet 13, .localGet 10, .add, .localGet 14, .add, .localSet 13,
            .localGet 11, .localSet 12] [],
          .localGet 8, .const 1, .shrU, .localSet 8,
          .localGet 9, .const 31, .shrU, .localSet 14,
          .localGet 9, .localGet 9, .add, .localSet 9,
          .localGet 10, .localGet 10, .add, .localGet 14, .add, .localSet 10,
          .br 0] := by
      simp [FirTalos.instructions, FirTalos.instruction, h8, h9, h10, h11, h12, h13, h14, hBr,
        Bind.bind, Except.bind, pure, Except.pure]
    have hLoopBody := instructions_append_exact hIfDone hLoopRest
    have hLoop : FirTalos.instructions sm f [none, none, none] [.loop mulSmallLoop _] =
        .ok [.loop 0 0 _] := instructions_loop_singleton hLoopBody
    have hPre : FirTalos.instructions sm f [none, none, none] [
        .localGet leftParam, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalLowName), .localSet leftLowLocal,
        .i32Const .uint32 0, .localSet leftHighLocal,
        .localGet rightParam, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalLowName), .localSet wordLocal,
        .i32Const .uint32 0, .localSet lowLocal, .i32Const .uint32 0, .localSet highLocal] =
        .ok [.localGet 0, .const 0, .call lowIdx, .localSet 9, .const 0, .localSet 10,
             .localGet 1, .const 0, .call lowIdx, .localSet 8, .const 0, .localSet 12, .const 0, .localSet 13] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, h1, h8, h9, h10, h12, h13, hLow,
        Bind.bind, Except.bind, pure, Except.pure]
    unfold smallMulBody mulFnSmallProg
    simpa [List.append_assoc] using instructions_append_exact hPre hLoop
  have hChkI : FirTalos.instructions sm f [none] checkedMulBody =
      .ok (mulFnCheckedProg valIdx cntIdx lowIdx highIdx makeNatIdx mulGenIdx) := by
    have hCallGen : ∀ {lbls}, FirTalos.instructions sm f lbls callGenericMul =
        .ok [.localGet 0, .localGet 1, .call mulGenIdx, .ret] := by
      intro lbls
      simp [callGenericMul, FirTalos.instructions, FirTalos.instruction, h0, h1, hGen,
        Bind.bind, Except.bind, pure, Except.pure]
    have hInnerPre : FirTalos.instructions sm f [none, none] [
        .localGet leftParam, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalHighName),
        .i32Const .uint32 0, .i32Eq,
        .localGet rightParam, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalHighName),
        .i32Const .uint32 0, .i32Eq, .i32And] =
        .ok [.localGet 0, .const 0, .call highIdx, .const 0, .eq,
             .localGet 1, .const 0, .call highIdx, .const 0, .eq, .and] := by
      simp [FirTalos.instructions, FirTalos.instruction, h0, h1, hHigh,
        Bind.bind, Except.bind, pure, Except.pure]
    have hInnerIf : FirTalos.instructions sm f [none, none] [.ifElse smallMulBody callGenericMul] =
        .ok [.iff 0 0 (mulFnSmallProg lowIdx makeNatIdx) [.localGet 0, .localGet 1, .call mulGenIdx, .ret]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hSmallI, hCallGen,
        Bind.bind, Except.bind, pure, Except.pure]
    have hInner := instructions_append_exact hInnerPre hInnerIf
    have hOuterPre : FirTalos.instructions sm f [none]
        (validateInputs ++ naturalCount leftParam leftCountLocal ++ naturalCount rightParam rightCountLocal ++
         [.localGet leftCountLocal, .i32Const .uint32 1, .i32Eq,
          .localGet rightCountLocal, .i32Const .uint32 1, .i32Eq, .i32And]) =
        .ok [.localGet 0, .call valIdx, .localGet 1, .call valIdx,
             .localGet 0, .call cntIdx, .localSet 2, .localGet 1, .call cntIdx, .localSet 3,
             .localGet 2, .const 1, .eq, .localGet 3, .const 1, .eq, .and] := by
      simp [validateInputs, naturalCount, FirTalos.instructions, FirTalos.instruction,
        h0, h1, h2, h3, hVal, hCnt, Bind.bind, Except.bind, pure, Except.pure]
    have hOuterIf : FirTalos.instructions sm f [none]
        [.ifElse ([.localGet leftParam, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalHighName),
            .i32Const .uint32 0, .i32Eq,
            .localGet rightParam, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.naturalHighName),
            .i32Const .uint32 0, .i32Eq, .i32And] ++ [.ifElse smallMulBody callGenericMul]) callGenericMul] =
        .ok [.iff 0 0 ([.localGet 0, .const 0, .call highIdx, .const 0, .eq,
            .localGet 1, .const 0, .call highIdx, .const 0, .eq, .and] ++
            [.iff 0 0 (mulFnSmallProg lowIdx makeNatIdx) [.localGet 0, .localGet 1, .call mulGenIdx, .ret]])
          [.localGet 0, .localGet 1, .call mulGenIdx, .ret]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hInner, hCallGen,
        Bind.bind, Except.bind, pure, Except.pure]
    unfold checkedMulBody mulFnCheckedProg
    simpa [List.append_assoc] using instructions_append_exact hOuterPre hOuterIf
  have hBodyInstrs : FirTalos.instructions sm f [] f.body =
      .ok (ResidentPrimitives.immediateNaturalPairDispatch 0 1
        (mulFnImmediateProg makeNatIdx)
        (mulFnCheckedProg valIdx cntIdx lowIdx highIdx makeNatIdx mulGenIdx)) :=
    ResidentPrimitives.instructions_withImmediateNaturalPair (leftIndex := 0) (rightIndex := 1)
      h0 h1 hImmI hChkI
  refine ⟨ResidentPrimitives.adaptedFunction_body_of_exact hAdapted hBodyInstrs, ?_, ?_, ?_⟩
  · simpa [f, ResidentNatArithmetic.mulFunction] using congrArg List.length hSig.1
  · simpa [f, ResidentNatArithmetic.mulFunction] using congrArg List.length hSig.2.1
  · simpa [f, ResidentNatArithmetic.mulFunction] using congrArg List.length hSig.2.2

/-- Exact WP for the `smallMulBody` shift-and-add loop for ALL `x, y < 2^32`:
terminates with `(low, high)` satisfying `limbPairValue low high = x * y` and
invokes `makeNatural(low, high) ++ retypeRawResult`! -/
private theorem wp_mulFnSmallLoop {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {makeNatIdx xv yv : Nat} {word leftLow leftHigh low high : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 21) (hV : ls.values = [])
    (h8 : ls.get 8 = some (.i32 word))
    (h9 : ls.get 9 = some (.i32 leftLow))
    (h10 : ls.get 10 = some (.i32 leftHigh))
    (h12 : ls.get 12 = some (.i32 low))
    (h13 : ls.get 13 = some (.i32 high))
    (hProdLt : xv * yv < 2 ^ 64)
    (hInv : limbPairValue low high + limbPairValue leftLow leftHigh * word.toNat = xv * yv)
    (hFinish : ∀ lsF lowF highF (K : Wasm.Assertion host),
      lsF.params = ls.params → lsF.locals.length = 21 → lsF.values = [] →
      lsF.get 12 = some (.i32 lowF) → lsF.get 13 = some (.i32 highF) →
      limbPairValue lowF highF = xv * yv →
      (∀ st' vs, K (.Return st' vs) = Q (.Return st' vs)) →
      (∀ st' msg, K (.Trap st' msg) = Q (.Trap st' msg)) →
      Wasm.wp n (mulFnMakeResultProg makeNatIdx) K st lsF env) :
    Wasm.wp n (.loop 0 0 ([
      .localGet 8, .const 0, .eq,
      .iff 0 0 (mulFnMakeResultProg makeNatIdx) [],
      .localGet 8, .const 1, .and,
      .iff 0 0 [
        .localGet 12, .localGet 9, .add, .localSet 11,
        .localGet 11, .localGet 12, .ltU, .localSet 14,
        .localGet 13, .localGet 10, .add, .localGet 14, .add, .localSet 13,
        .localGet 11, .localSet 12] [],
      .localGet 8, .const 1, .shrU, .localSet 8,
      .localGet 9, .const 31, .shrU, .localSet 14,
      .localGet 9, .localGet 9, .add, .localSet 9,
      .localGet 10, .localGet 10, .add, .localGet 14, .add, .localSet 10,
      .br 0]) :: rest) Q st ls env := by
  have hLsId : ∀ (m : Wasm.Locals), m.values = [] → ({ m with values := [] } : Wasm.Locals) = m := by
    intro m hm; cases m; simp at hm; subst hm; rfl
  -- Strong induction on `word.toNat` (strictly halved at every nonzero step!).
  have hGo : ∀ (bound : Nat) (lsC : Wasm.Locals) (w lLo lHi lo hi : UInt32),
      w.toNat ≤ bound →
      lsC.params = ls.params → lsC.locals.length = 21 → lsC.values = [] →
      lsC.get 8 = some (.i32 w) → lsC.get 9 = some (.i32 lLo) → lsC.get 10 = some (.i32 lHi) →
      lsC.get 12 = some (.i32 lo) → lsC.get 13 = some (.i32 hi) →
      limbPairValue lo hi + limbPairValue lLo lHi * w.toNat = xv * yv →
      Wasm.wp n (.loop 0 0 ([
        .localGet 8, .const 0, .eq,
        .iff 0 0 (mulFnMakeResultProg makeNatIdx) [],
        .localGet 8, .const 1, .and,
        .iff 0 0 [
          .localGet 12, .localGet 9, .add, .localSet 11,
          .localGet 11, .localGet 12, .ltU, .localSet 14,
          .localGet 13, .localGet 10, .add, .localGet 14, .add, .localSet 13,
          .localGet 11, .localSet 12] [],
        .localGet 8, .const 1, .shrU, .localSet 8,
        .localGet 9, .const 31, .shrU, .localSet 14,
        .localGet 9, .localGet 9, .add, .localSet 9,
        .localGet 10, .localGet 10, .add, .localGet 14, .add, .localSet 10,
        .br 0]) :: rest) Q st lsC env := by
    intro bound
    induction bound with
    | zero =>
      intro lsC w lLo lHi lo hi hBnd hPC hLC hVC h8C _ _ h12C h13C hInvC
      have hw0 : w = 0 := UInt32.toNat_inj.mp (by change w.toNat = 0; omega)
      subst hw0
      apply wp_loop_round
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_mk, h8C,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      have hFinalEq : limbPairValue lo hi = xv * yv := by
        simpa [show (0 : UInt32).toNat = 0 from rfl] using hInvC
      exact hFinish lsC lo hi _ hPC hLC hVC h12C h13C hFinalEq (fun _ _ => rfl) (fun _ _ => rfl)
    | succ bound ih =>
      intro lsC w lLo lHi lo hi hBnd hPC hLC hVC h8C h9C h10C h12C h13C hInvC
      have hP2 : lsC.params.length = 2 := by rw [hPC, hP]
      by_cases hw0 : w = 0
      · subst hw0
        apply wp_loop_round
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_mk, h8C,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        exact hFinish lsC lo hi _ hPC hLC hVC h12C h13C
          (by simpa [show (0 : UInt32).toNat = 0 from rfl] using hInvC)
          (fun _ _ => rfl) (fun _ _ => rfl)
      · have hwPos : 0 < w.toNat := by by_contra h; push Not at h; exact hw0 (UInt32.toNat_inj.mp (by change w.toNat = 0; omega))
        apply wp_loop_round
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_mk, h8C,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ifFalse' hw0]
        apply Wasm.wp_iff_cons rfl
        rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, hVC]
        rw [hLsId _ hVC]
        simp only [Wasm.wp_localGet_cons, locals_get_mk, h8C, Wasm.wp_const_cons, Wasm.wp_and_cons]
        apply Wasm.wp_iff_cons rfl
        have hBit : (1 &&& w).toNat = w.toNat % 2 := by
          rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_comm,
            show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have hAfterBit : ∀ (ls1 : Wasm.Locals) (lo1 hi1 : UInt32),
            ls1.params = ls.params → ls1.locals.length = 21 → ls1.values = [] →
            ls1.get 8 = some (.i32 w) → ls1.get 9 = some (.i32 lLo) → ls1.get 10 = some (.i32 lHi) →
            ls1.get 12 = some (.i32 lo1) → ls1.get 13 = some (.i32 hi1) →
            limbPairValue lo1 hi1 = limbPairValue lo hi + limbPairValue lLo lHi * (w.toNat % 2) →
            Wasm.wp n [.localGet 8, .const 1, .shrU, .localSet 8,
              .localGet 9, .const 31, .shrU, .localSet 14,
              .localGet 9, .localGet 9, .add, .localSet 9,
              .localGet 10, .localGet 10, .add, .localGet 14, .add, .localSet 10,
              .br 0]
              (fun c => match c with
                | .Fallthrough st' s' => Wasm.wp n rest Q st' { s' with values := [] } env
                | .Break 0 st' s' => Wasm.wp n (.loop 0 0 ([
                    .localGet 8, .const 0, .eq,
                    .iff 0 0 (mulFnMakeResultProg makeNatIdx) [],
                    .localGet 8, .const 1, .and,
                    .iff 0 0 [
                      .localGet 12, .localGet 9, .add, .localSet 11,
                      .localGet 11, .localGet 12, .ltU, .localSet 14,
                      .localGet 13, .localGet 10, .add, .localGet 14, .add, .localSet 13,
                      .localGet 11, .localSet 12] [],
                    .localGet 8, .const 1, .shrU, .localSet 8,
                    .localGet 9, .const 31, .shrU, .localSet 14,
                    .localGet 9, .localGet 9, .add, .localSet 9,
                    .localGet 10, .localGet 10, .add, .localGet 14, .add, .localSet 10,
                    .br 0]) :: rest) Q st' { s' with values := [] } env
                | .Break (m + 1) st' s' => Q (.Break m st' s')
                | other => Q other) st ls1 env := by
          intro ls1 lo1 hi1 hP1 hL1 hV1 h8_1 h9_1 h10_1 h12_1 h13_1 hSum1
          have hP1' : ls1.params.length = 2 := by rw [hP1, hP]
          set wN : UInt32 := w >>> (1 : UInt32)
          set cShift : UInt32 := lLo >>> (31 : UInt32)
          set lLoN : UInt32 := lLo + lLo
          set lHiN : UInt32 := cShift + (lHi + lHi)
          have hWNat : wN.toNat = w.toNat / 2 := by
            dsimp only [wN]; rw [UInt32.toNat_shiftRight]
            change w.toNat >>> (1 % 32) = _
            rw [show (1 % 32 : Nat) = 1 from rfl, Nat.shiftRight_eq_div_pow]
          have hStepInv : limbPairValue lo1 hi1 + limbPairValue lLoN lHiN * wN.toNat = xv * yv := by
            rw [hSum1, hWNat]
            by_cases hwDiv : w.toNat / 2 = 0
            · rw [hwDiv, Nat.mul_zero, Nat.add_zero]
              have hw1 : w.toNat = 1 := by omega
              rw [hw1] at hInvC ⊢; simpa using hInvC
            · have hTwoL : 2 * limbPairValue lLo lHi < 2 ^ 64 := by
                have hGe2 : 2 ≤ w.toNat := by omega
                have : limbPairValue lLo lHi * 2 ≤ limbPairValue lLo lHi * w.toNat :=
                  Nat.mul_le_mul_left _ hGe2
                omega
              have hLoLt := lLo.toNat_lt; change lLo.toNat < 2 ^ 32 at hLoLt
              have hHiLt := lHi.toNat_lt; change lHi.toNat < 2 ^ 32 at hHiLt
              have hCShift : cShift.toNat = lLo.toNat / 2 ^ 31 := by
                dsimp only [cShift]; rw [UInt32.toNat_shiftRight]
                change lLo.toNat >>> (31 % 32) = _
                rw [show (31 % 32 : Nat) = 31 from rfl, Nat.shiftRight_eq_div_pow]
              have hDouble : limbPairValue lLoN lHiN = 2 * limbPairValue lLo lHi := by
                have h32 : UInt32.size = 2 ^ 32 := rfl
                unfold limbPairValue at hTwoL ⊢
                rw [h32] at hTwoL ⊢
                have hHi2 : 2 * lHi.toNat + lLo.toNat / 2 ^ 31 < 2 ^ 32 := by omega
                have hLLoN : lLoN.toNat = (2 * lLo.toNat) % 2 ^ 32 := by
                  dsimp only [lLoN]; rw [UInt32.toNat_add]; congr 1; omega
                have hLHiN : lHiN.toNat = 2 * lHi.toNat + lLo.toNat / 2 ^ 31 := by
                  dsimp only [lHiN]
                  rw [UInt32.toNat_add, UInt32.toNat_add, hCShift,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                rw [hLLoN, hLHiN]; omega
              rw [hDouble]
              have hWDecomp : w.toNat = w.toNat % 2 + 2 * (w.toNat / 2) := by omega
              calc limbPairValue lo hi + limbPairValue lLo lHi * (w.toNat % 2) +
                    2 * limbPairValue lLo lHi * (w.toNat / 2)
                  = limbPairValue lo hi + limbPairValue lLo lHi * (w.toNat % 2 + 2 * (w.toNat / 2)) := by
                    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (limbPairValue lLo lHi) 2]; omega
                _ = xv * yv := by rw [← hWDecomp]; exact hInvC
          simp only [Wasm.wp_localGet_cons, locals_get_mk, h8_1, h9_1, h10_1, Wasm.wp_const_cons,
            Wasm.wp_shrU_cons, show ((1 : UInt32) % 32) = 1 from rfl, show ((31 : UInt32) % 32) = 31 from rfl,
            Wasm.wp_add_cons, Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, setMulFnLocal_get_eq,
            setMulFnLocal_get_ne, ne_eq, not_false_eq_true, setMulFnLocal_params_len, setMulFnLocal_len,
            setMulFnLocal_values, hP1', hL1, hV1,
            show (2 : Nat) ≤ 8 by decide, show (8 : Nat) < 23 by decide,
            show (2 : Nat) ≤ 14 by decide, show (14 : Nat) < 23 by decide,
            show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 23 by decide,
            show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 23 by decide,
            show (9 : Nat) ≠ 8 by decide, show (9 : Nat) ≠ 14 by decide,
            show (10 : Nat) ≠ 9 by decide, show (10 : Nat) ≠ 14 by decide, show (10 : Nat) ≠ 8 by decide,
            show (14 : Nat) ≠ 9 by decide,
            Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
          apply ih _ wN lLoN lHiN lo1 hi1 (by rw [hWNat]; omega)
          · simpa [setMulFnLocal_params] using hP1
          · simp [setMulFnLocal_len, hL1]
          · rfl
          · rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP1']) (by decide) (by decide)]
            exact setMulFnLocal_get_eq hP1' hL1 (by decide) (by decide)
          · rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP1']) (by decide) (by decide)]
            exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP1']) (by simp [setMulFnLocal_len, hL1]) (by decide) (by decide)
          · rw [locals_get_mk]
            exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP1']) (by simp [setMulFnLocal_len, hL1]) (by decide) (by decide)
          · rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP1']) (by decide) (by decide)]
            exact h12_1
          · rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP1']) (by decide) (by decide)]
            exact h13_1
          · exact hStepInv
        by_cases hOdd : w.toNat % 2 = 1
        · have hAndNe : (1 &&& w) ≠ 0 := by intro h; have := congrArg UInt32.toNat h; rw [hBit] at this; change w.toNat % 2 = 0 at this; omega
          rw [ifTrue' hAndNe]
          set loN : UInt32 := lLo + lo
          set cAdd : UInt32 := if loN < lo then 1 else 0
          set hiN : UInt32 := cAdd + (lHi + hi)
          have hSumEq : limbPairValue loN hiN = limbPairValue lo hi + limbPairValue lLo lHi * (w.toNat % 2) := by
            rw [hOdd, Nat.mul_one]
            have h32 : UInt32.size = 2 ^ 32 := rfl
            have hSumLt : limbPairValue lo hi + limbPairValue lLo lHi < 2 ^ 64 := by
              have : limbPairValue lLo lHi * 1 ≤ limbPairValue lLo lHi * w.toNat :=
                Nat.mul_le_mul_left _ hwPos
              omega
            unfold limbPairValue at hSumLt ⊢
            rw [h32] at hSumLt ⊢
            have hLoLt := lo.toNat_lt; change lo.toNat < 2 ^ 32 at hLoLt
            have hLLoLt := lLo.toNat_lt; change lLo.toNat < 2 ^ 32 at hLLoLt
            have hHiLt := hi.toNat_lt; change hi.toNat < 2 ^ 32 at hHiLt
            have hLHiLt := lHi.toNat_lt; change lHi.toNat < 2 ^ 32 at hLHiLt
            have hLoNDef : loN.toNat = (lLo.toNat + lo.toNat) % 2 ^ 32 := UInt32.toNat_add ..
            by_cases hC : 2 ^ 32 ≤ lLo.toNat + lo.toNat
            · have hLoNEq : loN.toNat = lLo.toNat + lo.toNat - 2 ^ 32 := by rw [hLoNDef]; omega
              have hLt : loN < lo := by rw [UInt32.lt_iff_toNat_lt]; omega
              have hHiNEq : hiN.toNat = 1 + (lHi.toNat + hi.toNat) := by
                dsimp only [hiN, cAdd]; rw [ifTrue' hLt, UInt32.toNat_add, UInt32.toNat_add,
                  show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hLoNEq, hHiNEq]; omega
            · have hLoNEq : loN.toNat = lLo.toNat + lo.toNat := by rw [hLoNDef]; exact Nat.mod_eq_of_lt (by omega)
              have hNotLt : ¬ (loN < lo) := by rw [UInt32.lt_iff_toNat_lt]; omega
              have hHiNEq : hiN.toNat = lHi.toNat + hi.toNat := by
                dsimp only [hiN, cAdd]; rw [ifFalse' hNotLt, UInt32.toNat_add, UInt32.toNat_add,
                  show (0 : UInt32).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega), Nat.zero_add,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hLoNEq, hHiNEq]; omega
          have hOddProg : ∀ (K : Wasm.Assertion host),
              K (.Fallthrough st (setMulFnLocal (setMulFnLocal (setMulFnLocal (setMulFnLocal lsC
                11 (.i32 loN)) 14 (.i32 cAdd)) 13 (.i32 hiN)) 12 (.i32 loN))) →
              Wasm.wp n [.localGet 12, .localGet 9, .add, .localSet 11,
                .localGet 11, .localGet 12, .ltU, .localSet 14,
                .localGet 13, .localGet 10, .add, .localGet 14, .add, .localSet 13,
                .localGet 11, .localSet 12] K st lsC env := by
            intro K hK
            simp only [Wasm.wp_localGet_cons, locals_get_mk, h12C, h9C, h13C, h10C,
              Wasm.wp_add_cons, Wasm.wp_ltU_cons, Wasm.wp_localSet_cons,
              setMulFnLocal_set?_mk, setMulFnLocal_get_eq, setMulFnLocal_get_ne, ne_eq, not_false_eq_true,
              setMulFnLocal_params_len, setMulFnLocal_len, setMulFnLocal_values,
              hP2, hLC, hVC,
              show (2 : Nat) ≤ 11 by decide, show (11 : Nat) < 23 by decide,
              show (2 : Nat) ≤ 14 by decide, show (14 : Nat) < 23 by decide,
              show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 23 by decide,
              show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 23 by decide,
              show (12 : Nat) ≠ 11 by decide, show (13 : Nat) ≠ 14 by decide, show (13 : Nat) ≠ 11 by decide,
              show (10 : Nat) ≠ 14 by decide, show (10 : Nat) ≠ 11 by decide,
              show (11 : Nat) ≠ 13 by decide, show (11 : Nat) ≠ 14 by decide]
            rw [Wasm.wp_nil]
            rw [hLsId _ (by simp [setMulFnLocal_values, hVC])]
            exact hK
          apply hOddProg
          simp only [List.take_zero, List.drop_zero, List.nil_append, setMulFnLocal_values, hVC]
          rw [hLsId _ (by simp [setMulFnLocal_values, hVC])]
          apply hAfterBit _ loN hiN
          · simpa [setMulFnLocal_params] using hPC
          · simp [setMulFnLocal_len, hLC]
          · simp [setMulFnLocal_values, hVC]
          · rw [locals_get_mk]
            repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
            exact h8C
          · rw [locals_get_mk]
            repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
            exact h9C
          · rw [locals_get_mk]
            repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
            exact h10C
          · rw [locals_get_mk]
            exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hLC]) (by decide) (by decide)
          · rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
            exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hLC]) (by decide) (by decide)
          · exact hSumEq
        · have hEven : w.toNat % 2 = 0 := by omega
          have hAnd0 : (1 &&& w) = 0 := UInt32.toNat_inj.mp (by rw [hBit, hEven]; rfl)
          rw [hAnd0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, hVC]
          rw [hLsId _ hVC]
          exact hAfterBit lsC lo hi hPC hLC hVC h8C h9C h10C h12C h13C (by rw [hEven]; simp)
  exact hGo word.toNat ls word leftLow leftHigh low high (Nat.le_refl _) rfl hL hV h8 h9 h10 h12 h13 hInv

/-- Helper: runs `mulFnMakeResultProg` (`makeNatural(low, high) ++ retypeRawResult`)
when `makeNatural` returns `resWord` in store `b'` with `0 < b'.mem.pages`. -/
private theorem wp_mulFnMakeResult {n : Wasm.Module} {b b' : Store Unit} {ls : Wasm.Locals}
    {Q : Wasm.Assertion Unit} {makeNatIdx : Nat} {low high resWord : UInt32}
    (hP : ls.params.length = 2) (hL : ls.locals.length = 21) (hV : ls.values = [])
    (h12 : ls.get 12 = some (.i32 low)) (h13 : ls.get 13 = some (.i32 high))
    (hMake : Wasm.TerminatesWith {} n makeNatIdx b [.i32 high, .i32 low]
      (fun st' vs => st' = b' ∧ vs = [.i32 resWord]))
    (hPages' : 0 < b'.mem.pages)
    (hRet : Q (.Return b' [.i32 resWord])) :
    Wasm.wp n (mulFnMakeResultProg makeNatIdx) Q b ls {} := by
  simp only [mulFnMakeResultProg, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_mk, h12, h13, hV]
  apply Wasm.wp_call_tw hMake
  rintro st' _ ⟨hSt, rfl⟩
  subst st'
  exact ResidentNat.wp_retypeRawObjectResultProgram (Q := Q) (tail := [])
    hPages' (by decide) (by decide)
    (setMulFnLocal_set?_mk ls _ 19 (.i32 resWord) hP hL (by decide) (by decide))
    (setMulFnLocal_set?_mk (setMulFnLocal ls 19 (.i32 resWord)) _ 21 (.i32 (b'.mem.read32 0))
      hP (by rw [setMulFnLocal_len, hL]) (by decide) (by decide))
    (setMulFnLocal_set?_mk (setMulFnLocal (setMulFnLocal ls 19 (.i32 resWord)) 21 (.i32 (b'.mem.read32 0))) _
      22 (.i32 resWord) hP (by simp [setMulFnLocal_len, hL]) (by decide) (by decide))
    hRet

/-- Complete arbitrary-precision non-allocating refinement of `ResidentNatArithmetic.mulFunction`
(`fir_ext_Nat_mul`) on ALL canonical pairs `(lw, xv), (rw, yv)` (immediate OR
arbitrary-limb heap `BigNat`s!) with `xv * yv ≤ maxImmediatePayload`. -/
theorem mulFunction_runs_immediate
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (H : MulFullInstalled sm n g) {t : MemoryState} {b : Store Unit}
    {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel t b.mem) (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hSmall : xv * yv ≤ maxImmediatePayload) (hPages : 0 < b.mem.pages) :
    Wasm.TerminatesWith {} n H.mulIdx b (.i32 rw :: .i32 lw :: tail)
      (fun st' vs => st' = b ∧ vs = .i32 (encNat (xv * yv)) :: tail) := by
  obtain ⟨hBody, hP, hL, hR⟩ := mulFunction_adapted_body H.mulAdapted
    H.validateNaturalAt H.naturalCountAt H.naturalLowAt H.naturalHighAt H.makeNaturalAt H.mulGenericAt
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at H.mulNotImport H.mulInstalled
  rw [hBody]
  set args := (.i32 rw :: .i32 lw :: tail : List Value)
  set ls0 := H.mulFn.toLocals (args.take H.mulFn.numParams).reverse
  have hLs0P : ls0.params.length = 2 := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0L : ls0.locals.length = 21 := by simp [ls0, Wasm.Function.toLocals, hL]
  have hLs0V : ls0.values = [] := by simp [ls0, Wasm.Function.toLocals]
  have hLs0_0 : ls0.get 0 = some (.i32 lw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0_1 : ls0.get 1 = some (.i32 rw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hRet : FirTalos.Correctness.FunctionBodyPost H.mulFn args
      (fun st' vs => st' = b ∧ vs = .i32 (encNat (xv * yv)) :: tail)
      (.Return b [.i32 (encNat (xv * yv))]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]
  simp only [List.cons_append, List.nil_append, List.append_assoc,
    ResidentPrimitives.immediateNaturalPairDispatch, ResidentPrimitives.immediateNaturalPairTest,
    Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hBoth : xv ≤ maxImmediatePayload ∧ yv ≤ maxImmediatePayload
  · obtain ⟨hxI, hyI⟩ := hBoth
    have hL1 := (natWordRel_odd_iff lRel).mpr hxI
    have hR1 := (natWordRel_odd_iff rRel).mpr hyI
    rw [hL1, hR1, show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    have hEqMax : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
    have hLwEq : lw = encNat xv := by cases lRel with | immediate _ h => exact (encNat_eq_encodeImmediate h).symm | heap _ _ _ adm => have := adm.heapBacked; omega
    have hRwEq : rw = encNat yv := by cases rRel with | immediate _ h => exact (encNat_eq_encodeImmediate h).symm | heap _ _ _ adm => have := adm.heapBacked; omega
    have hMax := maxImm_eq; have h32 := u32_size_eq; have h64 := u64_size_eq
    have hMul64 : UInt64.ofNat (UInt32.ofNat xv).toNat * UInt64.ofNat (UInt32.ofNat yv).toNat =
        UInt64.ofNat (xv * yv) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
        UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega),
        UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hLowEq : UInt32.ofNat ((UInt64.ofNat (xv * yv)).toNat % 2 ^ 32) = UInt32.ofNat (xv * yv) := by
      rw [UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hHighEq : UInt32.ofNat ((UInt64.ofNat (xv * yv) >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32) = 0 := by
      have hShr : (UInt64.ofNat (xv * yv) >>> ((32 : UInt64) % 64)).toNat = 0 := by
        rw [show ((32 : UInt64) % 64) = 32 from rfl, UInt64.toNat_shiftRight,
          UInt64.toNat_ofNat_of_lt' (by omega)]
        change (xv * yv) >>> (32 % 64) = 0
        rw [show (32 % 64 : Nat) = 32 from rfl, Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (by omega)
      rw [hShr]; rfl
    simp only [mulFnImmediateProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1, hLwEq, hRwEq,
      Wasm.wp_const_cons, Wasm.wp_shrU_cons, encNat_shr1_mod32 hxI, encNat_shr1_mod32 hyI,
      Wasm.wp_extendUI32_cons, Wasm.wp_mulI64_cons, hMul64,
      Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, setMulFnLocal_get_eq, setMulFnLocal_get_ne,
      ne_eq, not_false_eq_true, setMulFnLocal_params_len, setMulFnLocal_len, hLs0P, hLs0L,
      show (2 : Nat) ≤ 20 by decide, show (20 : Nat) < 23 by decide,
      show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 23 by decide,
      show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 23 by decide,
      show (20 : Nat) ≠ 12 by decide, Wasm.wp_wrapI64_cons, Wasm.wp_constI64_cons,
      Wasm.wp_shrUI64_cons, hLowEq, hHighEq]
    have hLowToNat : (UInt32.ofNat (xv * yv)).toNat = xv * yv :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hLowLt : (UInt32.ofNat (xv * yv)).toNat < 2147483648 := by omega
    have hMakeRun := makeNatural_immediate (sm := sm) (n := n) (b := b) (tail := [])
      H.makeNaturalAdapted H.oneLimbAt H.makeNaturalNotImport H.makeNaturalInstalled hLowLt
    have hMakeRun' : Wasm.TerminatesWith {} n H.makeNaturalIdx b [.i32 0, .i32 (UInt32.ofNat (xv * yv))]
        (fun st' vs => st' = b ∧ vs = [.i32 (encNat (xv * yv))]) := by
      have hRes : UInt32.ofNat (Word32.encodeImmediate (UInt32.ofNat (xv * yv)).toNat
          (by omega)).value = encNat (xv * yv) := by
        rw [encNat_eq_encodeImmediate hSmall]; congr 1
        simp only [Word32.encodeImmediate, hLowToNat]
      simpa only [List.append_nil, hRes] using hMakeRun
    exact wp_mulFnMakeResult (by simp [setMulFnLocal_params, hLs0P])
      (by simp [setMulFnLocal_len, hLs0L]) (by simp [setMulFnLocal_values, hLs0V])
      (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hLs0P]) (by decide) (by decide)]
          exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hLs0P]) (by simp [setMulFnLocal_len, hLs0L]) (by decide) (by decide))
      (by rw [locals_get_mk]
          exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hLs0P]) (by simp [setMulFnLocal_len, hLs0L]) (by decide) (by decide))
      hMakeRun' hPages hRet
  · -- At least one operand is heap → `checkedMulBody`!
    have hNotBoth : ((1 &&& rw) &&& (1 &&& lw)) = 0 := by
      by_cases hxI : xv ≤ maxImmediatePayload
      · have hyBig : ¬ (yv ≤ maxImmediatePayload) := fun h => hBoth ⟨hxI, h⟩
        have hR0 : (1 &&& rw) = 0 := by
          rcases ReadsNatural.of_natWordRel memRel rRel hMemFit with ⟨h, _⟩ | ⟨_, hE, _⟩
          · exact (hyBig h).elim
          · exact hE
        rw [hR0]; simp
      · have hL0 : (1 &&& lw) = 0 := by
          rcases ReadsNatural.of_natWordRel memRel lRel hMemFit with ⟨h, _⟩ | ⟨_, hE, _⟩
          · exact (hxI h).elim
          · exact hE
        rw [hL0]; simp
    rw [hNotBoth, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [mulFnCheckedProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel lRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    set na := (naturalLimbs xv).length
    set nb := (naturalLimbs yv).length
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hLs0P, hLs0L,
      show (2 : Nat) ≤ 2 by decide, show (2 : Nat) < 23 by decide, setMulFnLocal_with_values]
    set ls1 := setMulFnLocal ls0 2 (.i32 (UInt32.ofNat na))
    have hP1 : ls1.params.length = 2 := hLs0P
    have hL1 : ls1.locals.length = 21 := by rw [setMulFnLocal_len, hLs0L]
    have h1_1 : ls1.get 1 = some (.i32 rw) := by rw [setMulFnLocal_get_ne hLs0P (by decide) (by decide), hLs0_1]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_1]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hP1, hL1,
      show (2 : Nat) ≤ 3 by decide, show (3 : Nat) < 23 by decide, setMulFnLocal_with_values]
    set ls2 := setMulFnLocal ls1 3 (.i32 (UInt32.ofNat nb))
    have hP2 : ls2.params.length = 2 := hP1
    have hL2 : ls2.locals.length = 21 := by rw [setMulFnLocal_len, hL1]
    have h0_2 : ls2.get 0 = some (.i32 lw) := by
      rw [setMulFnLocal_get_ne hP1 (by decide) (by decide), setMulFnLocal_get_ne hLs0P (by decide) (by decide), hLs0_0]
    have h1_2 : ls2.get 1 = some (.i32 rw) := by rw [setMulFnLocal_get_ne hP1 (by decide) (by decide), h1_1]
    have h2_2 : ls2.get 2 = some (.i32 (UInt32.ofNat na)) := by
      rw [setMulFnLocal_get_ne hP1 (by decide) (by decide)]
      exact setMulFnLocal_get_eq hLs0P hLs0L (by decide) (by decide)
    have h3_2 : ls2.get 3 = some (.i32 (UInt32.ofNat nb)) := setMulFnLocal_get_eq hP1 hL1 (by decide) (by decide)
    have hCallGen : ∀ (Q' : Wasm.Assertion Unit),
        Q' (.Return b [.i32 (encNat (xv * yv))]) →
        Wasm.wp n [.localGet 0, .localGet 1, .call H.mulGenericIdx, .ret] Q' b ls2 {} := by
      intro Q' hQ'
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_2, h1_2]
      apply Wasm.wp_call_tw (mulGeneric_runs_immediate H memRel hMemFit lRel rRel hSmall (tail := []))
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_ret_cons]; exact hQ'
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hOne : UInt32.ofNat na = 1 ∧ UInt32.ofNat nb = 1
    · rw [ifTrue' hOne.1, ifTrue' hOne.2, show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      have hNa1 : na = 1 := by
        have h := congrArg UInt32.toNat hOne.1
        have hLt := readsNatural_limbs_lt_pow29 (ReadsNatural.of_natWordRel memRel lRel hMemFit)
        rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at h; exact h
      have hNb1 : nb = 1 := by
        have h := congrArg UInt32.toNat hOne.2
        have hLt := readsNatural_limbs_lt_pow29 (ReadsNatural.of_natWordRel memRel rRel hMemFit)
        rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at h; exact h
      have hXvLt64 : xv < 2 ^ 64 := by have := nat_lt_pow64_limbs xv; change xv < 2 ^ (64 * na) at this; rw [hNa1] at this; simpa using this
      have hYvLt64 : yv < 2 ^ 64 := by have := nat_lt_pow64_limbs yv; change yv < 2 ^ (64 * nb) at this; rw [hNb1] at this; simpa using this
      have hLx0 : (naturalLimbs xv)[0]? = some (UInt64.ofNat xv) := by
        rw [naturalLimbs_getElem?_eq_natLimb64 xv 0 (by change 0 < na; omega)]
        unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXvLt64]
      have hLy0 : (naturalLimbs yv)[0]? = some (UInt64.ofNat yv) := by
        rw [naturalLimbs_getElem?_eq_natLimb64 yv 0 (by change 0 < nb; omega)]
        unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hYvLt64]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_2, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .high) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel (idx := 0) hLx0)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_localGet_cons, locals_get_mk, h1_2]
      apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .high) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel (idx := 0) hLy0)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      set hiX := FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat xv)
      set hiY := FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat yv)
      by_cases hHi0 : hiX = 0 ∧ hiY = 0
      · rw [ifTrue' hHi0.1, ifTrue' hHi0.2, show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        have hLowXNat : (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat xv)).toNat = xv := by
          have hD := FirTalos.Linking.NatDecision.limb_toNat_decomp (UInt64.ofNat xv)
          rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hXvLt64)] at hD
          have h0 : (FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat xv)).toNat = 0 := by
            change hiX.toNat = 0; rw [hHi0.1]; rfl
          omega
        have hLowYNat : (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat yv)).toNat = yv := by
          have hD := FirTalos.Linking.NatDecision.limb_toNat_decomp (UInt64.ofNat yv)
          rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hYvLt64)] at hD
          have h0 : (FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat yv)).toNat = 0 := by
            change hiY.toNat = 0; rw [hHi0.2]; rfl
          omega
        have hX32 : xv < 2 ^ 32 := by rw [← hLowXNat]; exact (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat xv)).toNat_lt
        have hY32 : yv < 2 ^ 32 := by rw [← hLowYNat]; exact (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat yv)).toNat_lt
        simp only [mulFnSmallProg, List.cons_append, List.nil_append,
          Wasm.wp_localGet_cons, locals_get_mk, h0_2, Wasm.wp_const_cons]
        apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .low) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel (idx := 0) hLx0)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hP2, hL2,
          show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 23 by decide,
          Wasm.wp_const_cons, setMulFnLocal_params_len, setMulFnLocal_len,
          show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 23 by decide,
          Wasm.wp_localGet_cons, locals_get_mk, setMulFnLocal_get_ne, ne_eq, not_false_eq_true,
          show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 9 by decide, h1_2]
        apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .low) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel (idx := 0) hLy0)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, setMulFnLocal_params_len, setMulFnLocal_len,
          hP2, hL2, Wasm.wp_const_cons,
          show (2 : Nat) ≤ 8 by decide, show (8 : Nat) < 23 by decide,
          show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 23 by decide,
          show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 23 by decide]
        apply wp_mulFnSmallLoop (xv := xv) (yv := yv)
          (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) rfl
          (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide),
              setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq hP2 hL2 (by decide) (by decide))
          (by rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq hP2 (by rw [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by have : xv * yv ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega); omega)
          (by unfold limbPairValue; rw [show (0 : UInt32).toNat = 0 from rfl, hLowXNat, hLowYNat]; simp)
        intro lsF lowF highF K hPF hLF hVF h12F h13F hPairF hKRet _
        have hMax := maxImm_eq
        have hHigh0 : highF = 0 := by
          apply UInt32.toNat_inj.mp; unfold limbPairValue at hPairF
          have : UInt32.size = 2 ^ 32 := rfl; rw [this] at hPairF
          change highF.toNat = 0; omega
        subst hHigh0
        have hLowNat : lowF.toNat = xv * yv := by unfold limbPairValue at hPairF; simpa using hPairF
        have hMakeRun := makeNatural_immediate (sm := sm) (n := n) (b := b) (low := lowF) (tail := [])
          H.makeNaturalAdapted H.oneLimbAt H.makeNaturalNotImport H.makeNaturalInstalled (by omega)
        have hMakeRun' : Wasm.TerminatesWith {} n H.makeNaturalIdx b [.i32 0, .i32 lowF]
            (fun st' vs => st' = b ∧ vs = [.i32 (encNat (xv * yv))]) := by
          have hEqMax : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
          have hRes : UInt32.ofNat (Word32.encodeImmediate lowF.toNat
              (by omega)).value = encNat (xv * yv) := by
            rw [encNat_eq_encodeImmediate hSmall]; congr 1; simp only [Word32.encodeImmediate, hLowNat]
          simpa only [List.append_nil, hRes] using hMakeRun
        exact wp_mulFnMakeResult (by rw [hPF]; simp [setMulFnLocal_params, hP2]) hLF hVF h12F h13F
          hMakeRun' hPages (by rw [hKRet]; exact hRet)
      · have hAnd0 : ((if hiY = 0 then (1 : UInt32) else 0) &&& (if hiX = 0 then 1 else 0)) = 0 := by
          by_cases h1 : hiX = 0
          · rw [ifFalse' (fun h2 => hHi0 ⟨h1, h2⟩)]; simp
          · rw [ifFalse' h1]; simp
        rw [hAnd0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
        exact hCallGen _ hRet
    · have hAnd0 : ((if UInt32.ofNat nb = 1 then (1 : UInt32) else 0) &&&
          (if UInt32.ofNat na = 1 then 1 else 0)) = 0 := by
        by_cases h1 : UInt32.ofNat na = 1
        · rw [ifFalse' (fun h2 => hOne ⟨h1, h2⟩)]; simp
        · rw [ifFalse' h1]; simp
      rw [hAnd0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      exact hCallGen _ hRet

/-- Master allocating refinement of `ResidentNatArithmetic.mulFunction`
(`fir_ext_Nat_mul`) on ALL canonical pairs `(lw, xv), (rw, yv)` with
`maxImmediatePayload < xv * yv` (immediate OR arbitrary-limb heap inputs!):
unifies `immediateMulBody`, `smallMulBody` (`x, y < 2^32`), and `mulGenericFunction`! -/
theorem mulFunction_runs_large_of_make_and_generic
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (H : MulFullInstalled sm n g) {t : MemoryState} {b b' : Store Unit}
    {lw rw out : UInt32} {xv yv : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel t b.mem) (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (_hLarge : maxImmediatePayload < xv * yv)
    (hPages' : 0 < b'.mem.pages)
    (hMake : ∀ low high : UInt32, limbPairValue low high = xv * yv →
      Wasm.TerminatesWith {} n H.makeNaturalIdx b [.i32 high, .i32 low]
        (fun st' vs => st' = b' ∧ vs = [.i32 out]))
    (hGen : Wasm.TerminatesWith {} n H.mulGenericIdx b [.i32 rw, .i32 lw]
      (fun st' vs => st' = b' ∧ vs = [.i32 out])) :
    Wasm.TerminatesWith {} n H.mulIdx b (.i32 rw :: .i32 lw :: tail)
      (fun st' vs => st' = b' ∧ vs = .i32 out :: tail) := by
  obtain ⟨hBody, hP, hL, hR⟩ := mulFunction_adapted_body H.mulAdapted
    H.validateNaturalAt H.naturalCountAt H.naturalLowAt H.naturalHighAt H.makeNaturalAt H.mulGenericAt
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at H.mulNotImport H.mulInstalled
  rw [hBody]
  set args := (.i32 rw :: .i32 lw :: tail : List Value)
  set ls0 := H.mulFn.toLocals (args.take H.mulFn.numParams).reverse
  have hLs0P : ls0.params.length = 2 := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0L : ls0.locals.length = 21 := by simp [ls0, Wasm.Function.toLocals, hL]
  have hLs0V : ls0.values = [] := by simp [ls0, Wasm.Function.toLocals]
  have hLs0_0 : ls0.get 0 = some (.i32 lw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0_1 : ls0.get 1 = some (.i32 rw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hRet : FirTalos.Correctness.FunctionBodyPost H.mulFn args
      (fun st' vs => st' = b' ∧ vs = .i32 out :: tail)
      (.Return b' [.i32 out]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]
  simp only [List.cons_append, List.nil_append, List.append_assoc,
    ResidentPrimitives.immediateNaturalPairDispatch, ResidentPrimitives.immediateNaturalPairTest,
    Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hBoth : xv ≤ maxImmediatePayload ∧ yv ≤ maxImmediatePayload
  · obtain ⟨hxI, hyI⟩ := hBoth
    rw [(natWordRel_odd_iff lRel).mpr hxI, (natWordRel_odd_iff rRel).mpr hyI,
      show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    have hEqMax : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
    have hLwEq : lw = encNat xv := by cases lRel with | immediate _ h => exact (encNat_eq_encodeImmediate h).symm | heap _ _ _ adm => have := adm.heapBacked; omega
    have hRwEq : rw = encNat yv := by cases rRel with | immediate _ h => exact (encNat_eq_encodeImmediate h).symm | heap _ _ _ adm => have := adm.heapBacked; omega
    have hMax := maxImm_eq; have h32 := u32_size_eq; have h64 := u64_size_eq
    have hProdLt64 : xv * yv < 2 ^ 64 := by
      have : xv * yv ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) := Nat.mul_le_mul (by omega) (by omega); omega
    have hMul64 : UInt64.ofNat (UInt32.ofNat xv).toNat * UInt64.ofNat (UInt32.ofNat yv).toNat =
        UInt64.ofNat (xv * yv) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
        UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega),
        UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hProdLt64]
    simp only [mulFnImmediateProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1, hLwEq, hRwEq,
      Wasm.wp_const_cons, Wasm.wp_shrU_cons, encNat_shr1_mod32 hxI, encNat_shr1_mod32 hyI,
      Wasm.wp_extendUI32_cons, Wasm.wp_mulI64_cons, hMul64,
      Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, setMulFnLocal_get_eq, setMulFnLocal_get_ne,
      ne_eq, not_false_eq_true, setMulFnLocal_params_len, setMulFnLocal_len, hLs0P, hLs0L,
      show (2 : Nat) ≤ 20 by decide, show (20 : Nat) < 23 by decide,
      show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 23 by decide,
      show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 23 by decide,
      show (20 : Nat) ≠ 12 by decide, Wasm.wp_wrapI64_cons, Wasm.wp_constI64_cons,
      Wasm.wp_shrUI64_cons]
    have hPair : limbPairValue
        (UInt32.ofNat ((UInt64.ofNat (xv * yv)).toNat % 2 ^ 32))
        (UInt32.ofNat ((UInt64.ofNat (xv * yv) >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32)) = xv * yv := by
      rw [limbPairValue_of_u64, UInt64.toNat_ofNat_of_lt' (by omega)]
    exact wp_mulFnMakeResult (by simp [setMulFnLocal_params, hLs0P])
      (by simp [setMulFnLocal_len, hLs0L]) (by simp [setMulFnLocal_values, hLs0V])
      (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hLs0P]) (by decide) (by decide)]
          exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hLs0P]) (by simp [setMulFnLocal_len, hLs0L]) (by decide) (by decide))
      (by rw [locals_get_mk]
          exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hLs0P]) (by simp [setMulFnLocal_len, hLs0L]) (by decide) (by decide))
      (hMake _ _ hPair) hPages' hRet
  · have hNotBoth : ((1 &&& rw) &&& (1 &&& lw)) = 0 := by
      by_cases hxI : xv ≤ maxImmediatePayload
      · have hyBig : ¬ (yv ≤ maxImmediatePayload) := fun h => hBoth ⟨hxI, h⟩
        have hR0 : (1 &&& rw) = 0 := by
          rcases ReadsNatural.of_natWordRel memRel rRel hMemFit with ⟨h, _⟩ | ⟨_, hE, _⟩
          · exact (hyBig h).elim
          · exact hE
        rw [hR0]; simp
      · have hL0 : (1 &&& lw) = 0 := by
          rcases ReadsNatural.of_natWordRel memRel lRel hMemFit with ⟨h, _⟩ | ⟨_, hE, _⟩
          · exact (hxI h).elim
          · exact hE
        rw [hL0]; simp
    rw [hNotBoth, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [mulFnCheckedProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel lRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    set na := (naturalLimbs xv).length
    set nb := (naturalLimbs yv).length
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hLs0P, hLs0L,
      show (2 : Nat) ≤ 2 by decide, show (2 : Nat) < 23 by decide, setMulFnLocal_with_values]
    set ls1 := setMulFnLocal ls0 2 (.i32 (UInt32.ofNat na))
    have hP1 : ls1.params.length = 2 := hLs0P
    have hL1 : ls1.locals.length = 21 := by rw [setMulFnLocal_len, hLs0L]
    have h1_1 : ls1.get 1 = some (.i32 rw) := by rw [setMulFnLocal_get_ne hLs0P (by decide) (by decide), hLs0_1]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_1]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hP1, hL1,
      show (2 : Nat) ≤ 3 by decide, show (3 : Nat) < 23 by decide, setMulFnLocal_with_values]
    set ls2 := setMulFnLocal ls1 3 (.i32 (UInt32.ofNat nb))
    have hP2 : ls2.params.length = 2 := hP1
    have hL2 : ls2.locals.length = 21 := by rw [setMulFnLocal_len, hL1]
    have h0_2 : ls2.get 0 = some (.i32 lw) := by
      rw [setMulFnLocal_get_ne hP1 (by decide) (by decide), setMulFnLocal_get_ne hLs0P (by decide) (by decide), hLs0_0]
    have h1_2 : ls2.get 1 = some (.i32 rw) := by rw [setMulFnLocal_get_ne hP1 (by decide) (by decide), h1_1]
    have h2_2 : ls2.get 2 = some (.i32 (UInt32.ofNat na)) := by
      rw [setMulFnLocal_get_ne hP1 (by decide) (by decide)]
      exact setMulFnLocal_get_eq hLs0P hLs0L (by decide) (by decide)
    have h3_2 : ls2.get 3 = some (.i32 (UInt32.ofNat nb)) := setMulFnLocal_get_eq hP1 hL1 (by decide) (by decide)
    have hCallGen : ∀ (Q' : Wasm.Assertion Unit),
        Q' (.Return b' [.i32 out]) →
        Wasm.wp n [.localGet 0, .localGet 1, .call H.mulGenericIdx, .ret] Q' b ls2 {} := by
      intro Q' hQ'
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_2, h1_2]
      apply Wasm.wp_call_tw hGen
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_ret_cons]; exact hQ'
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hOne : UInt32.ofNat na = 1 ∧ UInt32.ofNat nb = 1
    · rw [ifTrue' hOne.1, ifTrue' hOne.2, show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      have hNa1 : na = 1 := by
        have h := congrArg UInt32.toNat hOne.1
        have hLt := readsNatural_limbs_lt_pow29 (ReadsNatural.of_natWordRel memRel lRel hMemFit)
        rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at h; exact h
      have hNb1 : nb = 1 := by
        have h := congrArg UInt32.toNat hOne.2
        have hLt := readsNatural_limbs_lt_pow29 (ReadsNatural.of_natWordRel memRel rRel hMemFit)
        rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at h; exact h
      have hXvLt64 : xv < 2 ^ 64 := by have := nat_lt_pow64_limbs xv; change xv < 2 ^ (64 * na) at this; rw [hNa1] at this; simpa using this
      have hYvLt64 : yv < 2 ^ 64 := by have := nat_lt_pow64_limbs yv; change yv < 2 ^ (64 * nb) at this; rw [hNb1] at this; simpa using this
      have hLx0 : (naturalLimbs xv)[0]? = some (UInt64.ofNat xv) := by
        rw [naturalLimbs_getElem?_eq_natLimb64 xv 0 (by change 0 < na; omega)]
        unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXvLt64]
      have hLy0 : (naturalLimbs yv)[0]? = some (UInt64.ofNat yv) := by
        rw [naturalLimbs_getElem?_eq_natLimb64 yv 0 (by change 0 < nb; omega)]
        unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hYvLt64]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_2, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .high) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel (idx := 0) hLx0)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_localGet_cons, locals_get_mk, h1_2]
      apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .high) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel (idx := 0) hLy0)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      set hiX := FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat xv)
      set hiY := FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat yv)
      by_cases hHi0 : hiX = 0 ∧ hiY = 0
      · rw [ifTrue' hHi0.1, ifTrue' hHi0.2, show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        have hLowXNat : (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat xv)).toNat = xv := by
          have hD := FirTalos.Linking.NatDecision.limb_toNat_decomp (UInt64.ofNat xv)
          rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hXvLt64)] at hD
          have h0 : (FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat xv)).toNat = 0 := by
            change hiX.toNat = 0; rw [hHi0.1]; rfl
          omega
        have hLowYNat : (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat yv)).toNat = yv := by
          have hD := FirTalos.Linking.NatDecision.limb_toNat_decomp (UInt64.ofNat yv)
          rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hYvLt64)] at hD
          have h0 : (FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat yv)).toNat = 0 := by
            change hiY.toNat = 0; rw [hHi0.2]; rfl
          omega
        have hX32 : xv < 2 ^ 32 := by rw [← hLowXNat]; exact (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat xv)).toNat_lt
        have hY32 : yv < 2 ^ 32 := by rw [← hLowYNat]; exact (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat yv)).toNat_lt
        simp only [mulFnSmallProg, List.cons_append, List.nil_append,
          Wasm.wp_localGet_cons, locals_get_mk, h0_2, Wasm.wp_const_cons]
        apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .low) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel (idx := 0) hLx0)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hP2, hL2,
          show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 23 by decide,
          Wasm.wp_const_cons, setMulFnLocal_params_len, setMulFnLocal_len,
          show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 23 by decide,
          Wasm.wp_localGet_cons, locals_get_mk, setMulFnLocal_get_ne, ne_eq, not_false_eq_true,
          show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 9 by decide, h1_2]
        apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .low) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel (idx := 0) hLy0)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, setMulFnLocal_params_len, setMulFnLocal_len,
          hP2, hL2, Wasm.wp_const_cons,
          show (2 : Nat) ≤ 8 by decide, show (8 : Nat) < 23 by decide,
          show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 23 by decide,
          show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 23 by decide]
        apply wp_mulFnSmallLoop (xv := xv) (yv := yv)
          (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) rfl
          (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide),
              setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq hP2 hL2 (by decide) (by decide))
          (by rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq hP2 (by rw [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by have : xv * yv ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega); omega)
          (by unfold limbPairValue; rw [show (0 : UInt32).toNat = 0 from rfl, hLowXNat, hLowYNat]; simp)
        intro lsF lowF highF K hPF hLF hVF h12F h13F hPairF hKRet _
        exact wp_mulFnMakeResult (by rw [hPF]; simp [setMulFnLocal_params, hP2]) hLF hVF h12F h13F
          (hMake lowF highF hPairF) hPages' (by rw [hKRet]; exact hRet)
      · have hAnd0 : ((if hiY = 0 then (1 : UInt32) else 0) &&& (if hiX = 0 then 1 else 0)) = 0 := by
          by_cases h1 : hiX = 0
          · rw [ifFalse' (fun h2 => hHi0 ⟨h1, h2⟩)]; simp
          · rw [ifFalse' h1]; simp
        rw [hAnd0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
        exact hCallGen _ hRet
    · have hAnd0 : ((if UInt32.ofNat nb = 1 then (1 : UInt32) else 0) &&&
          (if UInt32.ofNat na = 1 then 1 else 0)) = 0 := by
        by_cases h1 : UInt32.ofNat na = 1
        · rw [ifFalse' (fun h2 => hOne ⟨h1, h2⟩)]; simp
        · rw [ifFalse' h1]; simp
      rw [hAnd0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      exact hCallGen _ hRet

/-- Helper: `writeOneLimbNaturalBytes` equals `writeNaturalBytes` whenever
`v = limbPairValue low high` fits in one 64-bit limb (`maxImmediatePayload < v`). -/
private theorem writeOneLimbNaturalBytes_eq_writeNaturalBytes (m : Wasm.Mem) (out low high : UInt32)
    (hOutFit : out.toNat + 40 ≤ UInt32.size) :
    FirTalos.Linking.FixedWidthNat.writeOneLimbNaturalBytes m out low high =
      writeNaturalBytes m out (limbPairValue low high) := by
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have h64 : UInt64.size = 2 ^ 64 := rfl
  have hLoLt := low.toNat_lt; change low.toNat < 2 ^ 32 at hLoLt
  have hHiLt := high.toNat_lt; change high.toNat < 2 ^ 32 at hHiLt
  have hLt64 : limbPairValue low high < UInt64.size := by
    unfold limbPairValue; rw [h32, h64]; omega
  have hLimbs : naturalLimbs (limbPairValue low high) = [UInt64.ofNat (limbPairValue low high)] := by
    rw [naturalLimbs]; simp only [hLt64, ↓reduceDIte]
  have hEqNat := writeLimbsWasm_after_header_eq_writeNaturalBytes m out (limbPairValue low high)
    (by rw [hLimbs]; simp only [List.length_singleton, headerBytes, naturalLimbBytes, align8]; exact hOutFit)
  rw [← hEqNat]
  unfold FirTalos.Linking.FixedWidthNat.writeOneLimbNaturalBytes
  change ((writeHeader32 m out ObjectKind.natural.code bigNaturalMarker 1
    (UInt32.ofNat (headerBytes + naturalLimbBytes))).write32 (out + UInt32.ofNat headerBytes) low).write32
    (out + UInt32.ofNat (headerBytes + 4)) high = _
  simp only [hLimbs, List.length_singleton, writeLimbsWasm, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
    show align8 (headerBytes + naturalLimbBytes) = headerBytes + naturalLimbBytes by decide]
  have hU64 : (UInt64.ofNat (limbPairValue low high)).toNat = low.toNat + 2 ^ 32 * high.toNat := by
    rw [UInt64.toNat_ofNat_of_lt' hLt64]; unfold limbPairValue; rw [h32]
  exact write32_write32_eq_write64 _ out low high (UInt64.ofNat (limbPairValue low high)) hOutFit
    (by rw [hU64]; omega) (by rw [hU64]; omega)

/-- Complete arbitrary-precision **reuse** refinement of `ResidentNatArithmetic.mulFunction`
(`fir_ext_Nat_mul`) over `StoreView start g`! -/
theorem mulFunction_runs_storeView_reuse
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
    (H : MulFullInstalled sm n g) {a : Store Host} {b : Store Unit}
    {t : MemoryState} {lw rw : UInt32} {xv yv : Nat}
    {blk : ReleasedBlock} {rest : ReleasedBlockIndex} {tail : List Value}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hAboveBlk : ∀ r ∈ a.host.runtime.heap.released, start ≤ r.address.value)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ZeroTail b) (hPages : 0 < b.mem.pages)
    (memRel : ResidentMemoryRel t b.mem) (hMir : Mirrors start a.host.runtime.heap t)
    (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hOwnL : maxImmediatePayload < xv →
      ∀ p, lw.toNat + headerBytes ≤ p →
        p < lw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs xv).length →
        Own start a.host.runtime.heap.released p)
    (hOwnR : maxImmediatePayload < yv →
      ∀ p, rw.toNat + headerBytes ≤ p →
        p < rw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs yv).length →
        Own start a.host.runtime.heap.released p)
    (hDisjL : OperandDisjoint lw xv blk.address.value
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hDisjR : OperandDisjoint rw yv blk.address.value
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = some (blk, rest)) :
    ∃ s' b',
      allocateIn (allocateNatural · (xv * yv))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, blk.address) ∧
      StoreView start g (setHeap (clearFailure a) s' rest) b' ∧
      s'.FrontierInvariant ∧
      s'.memory.size % wasmPageBytes = 0 ∧
      s'.heapCursor = a.host.runtime.heap.heapCursor ∧
      (∀ r ∈ rest, start ≤ r.address.value) ∧
      ZeroTail b' ∧
      b'.mem.pages = b.mem.pages ∧
      b'.memoryCap n 0 = b.memoryCap n 0 ∧
      b'.globals = b.globals ∧
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) ∧
      Wasm.TerminatesWith {} n H.mulIdx b (.i32 rw :: .i32 lw :: tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat blk.address.value) :: tail) := by
  set bytes := headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length
  have hB32 : headerBytes = 32 := rfl
  have hL8 : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hBlkMem : blk ∈ a.host.runtime.heap.released := by
    have hP := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
    exact hP.mem_iff.mpr (List.mem_cons_self ..)
  have hDead := sv.lists.dead blk hBlkMem
  obtain ⟨_, _, _, _, _, hBlkBytes⟩ := takeExact_split hTake
  have hLim := hDead.limit
  have hBytesSmall : bytes < UInt32.size := by have := sv.lists.fits; omega
  have hCountLt : (naturalLimbs (xv * yv)).length < 536870908 := by
    have hBS : headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length < UInt32.size := hBytesSmall
    rw [hB32, hL8, h32] at hBS; omega
  have hAlignEq : align8 bytes = bytes := by simp only [bytes, align8, hB32, hL8]; omega
  obtain ⟨place, linkVal, hPlace, _, _, _, _, _, hLists1, hAllocRun⟩ :=
    allocBlock_storeView_reuse sv hBase H.allocAdapted H.allocNotImport H.allocInstalled hTake
  have hSpec := bigNatural_objectWriteSpec hLarge (by omega) (by rw [hAlignEq]; exact hBytesSmall)
  rw [hAlignEq] at hSpec
  obtain ⟨s', hAllocIn, hSv', hF', hPg', hCur', hRelAb', hZero', hLow'⟩ :=
    storeView_alloc_reuse hSpec sv hStartBase hAboveBlk hSF hSPage hZero hTake hPlace hLists1
  have hPlaceDisj : ∀ p, Own start a.host.runtime.heap.released p →
      (b.mem.write32 place linkVal).bytes p = b.mem.bytes p := by
    intro p hOwn
    rcases hPlace with rfl | ⟨y, hyRest, rfl⟩
    · have hSlotLt : (entryAt (slot bytes)).toNat + 4 ≤ heapBase := by
        have hS : slot bytes < 256 := Nat.mod_lt _ (by decide)
        have hBase1024 : heapBase = 1024 := rfl
        unfold entryAt
        rw [UInt32.toNat_ofNat_of_lt' (by rw [h32]; omega), hBase1024]
        omega
      exact FirTalos.Linking.mem_write32_byte_outside (by have := hOwn.1; omega)
    · have hyMem : y ∈ a.host.runtime.heap.released := by
        have hP := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
        exact hP.mem_iff.mpr (List.mem_cons_of_mem _ hyRest)
      have hYDead := sv.lists.dead y hyMem
      have hYLeast : 36 ≤ y.bytes := sv.lists.least y hyMem
      have hLeast : leastReusable = 36 := rfl
      have hLinkNat : (linkAt y).toNat = y.address.value + headerBytes := by
        unfold linkAt
        exact UInt32.toNat_ofNat_of_lt' (by have := hYDead.limit; have := sv.lists.fits; rw [hB32, h32] at *; omega)
      have hNotIn := hOwn.2 y hyMem
      exact FirTalos.Linking.mem_write32_byte_outside (by rw [hLinkNat]; rw [hLeast, hB32] at hNotIn; rw [hB32]; omega)
  set out := UInt32.ofNat blk.address.value
  set b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
  have hAddrNat : out.toNat = blk.address.value :=
    UInt32.toNat_ofNat_of_lt' (by have := sv.lists.fits; omega)
  have hCurLePages : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
    rw [← memRel.size_eq, ← hMir.cursor]; exact hMir.frontier.cursorInBounds
  have hOutFit : out.toNat + bytes ≤ UInt32.size := by rw [hAddrNat]; have := sv.lists.fits; omega
  have hOutIn : out.toNat + bytes ≤ b1.mem.pages * wasmPageBytes := by
    simp only [b1, Wasm.Mem.write32]; rw [hAddrNat]; omega
  have hGenRun := mulGeneric_runs_large_of_alloc H memRel hMemFit lRel rRel hLarge hCountLt
    (by simp [b1, Wasm.Mem.write32])
    (fun hB p h1 h2 => hPlaceDisj p (hOwnL hB p h1 h2))
    (fun hB p h1 h2 => hPlaceDisj p (hOwnR hB p h1 h2))
    (by rw [hAddrNat]; exact hDisjL)
    (by rw [hAddrNat]; exact hDisjR)
    (by simpa only [bytes, Nat.add_assoc] using hOutFit)
    (by simpa only [bytes, Nat.add_assoc] using hOutIn) hAllocRun (tail := [])
  refine ⟨s', { b1 with mem := writeNaturalBytes b1.mem out (xv * yv) },
    hAllocIn, hSv', hF', hPg', hCur', hRelAb', hZero',
    by simp [b1, FirTalos.Linking.writeNaturalBytes_pages, Wasm.Mem.write32], rfl, rfl, hLow', ?_⟩
  refine mulFunction_runs_large_of_make_and_generic H memRel hMemFit lRel rRel hLarge
    (by simp [b1, FirTalos.Linking.writeNaturalBytes_pages, Wasm.Mem.write32]; exact hPages)
    ?_ hGenRun
  intro low high hPair
  have hLt64 : xv * yv < UInt64.size := by
    rw [← hPair]; unfold limbPairValue; have := low.toNat_lt; have := high.toNat_lt
    change low.toNat < 2 ^ 32 at *; change high.toNat < 2 ^ 32 at *
    rw [show UInt32.size = 2 ^ 32 from rfl, show UInt64.size = 2 ^ 64 from rfl]; omega
  have hLen1 : (naturalLimbs (xv * yv)).length = 1 := by
    rw [naturalLimbs]; simp only [hLt64, ↓reduceDIte, List.length_singleton]
  have hBytes40 : bytes = 40 := by simp [bytes, hLen1, hB32, hL8]
  have hAlloc40 : Wasm.TerminatesWith {} n H.allocIdx b [.i32 40] (fun st' vs => st' = b1 ∧ vs = [.i32 out]) := by
    simpa [hBytes40] using hAllocRun
  have hOneRun := terminatesWith_allocateOneLimb_of_alloc (low := low) (high := high) (tail := [])
    H.oneLimbAdapted H.allocAt H.oneLimbNotImport H.oneLimbInstalled hAlloc40
    (by simpa [hBytes40] using hOutIn) (by simpa [hBytes40] using hOutFit)
  have hMakeRun := makeNatural_large_of_oneLimb (tail := []) H.makeNaturalAdapted H.oneLimbAt
    H.makeNaturalNotImport H.makeNaturalInstalled (by rw [hPair]; exact hLarge) hOneRun
  simpa [writeOneLimbNaturalBytes_eq_writeNaturalBytes b1.mem out low high (by simpa [hBytes40] using hOutFit), hPair]
    using hMakeRun

/-- Complete arbitrary-precision **bump** refinement of `ResidentNatArithmetic.mulFunction`
(`fir_ext_Nat_mul`) over `StoreView start g` — with **ZERO `OperandDisjoint` hypothesis**! -/
theorem mulFunction_runs_storeView_bump
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
    (H : MulFullInstalled sm n g) {a : Store Host} {b : Store Unit}
    {t : MemoryState} {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ZeroTail b) (hPages : 0 < b.mem.pages)
    (hCap : b.mem.pages ≤ b.memoryCap n 0)
    (memRel : ResidentMemoryRel t b.mem) (hMir : Mirrors start a.host.runtime.heap t)
    (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = none)
    (hFits : a.host.runtime.heap.heapCursor +
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) < UInt32.size)
    (hRoom : pagesFor (a.host.runtime.heap.heapCursor +
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)) ≤ b.memoryCap n 0) :
    ∃ s' b',
      allocateIn (allocateNatural · (xv * yv))
        a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', a.host.runtime.heap.released,
          ⟨a.host.runtime.heap.heapCursor, by have : wordModulus = UInt32.size := rfl; omega⟩) ∧
      StoreView start g (setHeap (clearFailure a) s' a.host.runtime.heap.released) b' ∧
      s'.FrontierInvariant ∧
      s'.memory.size % wasmPageBytes = 0 ∧
      s'.heapCursor = a.host.runtime.heap.heapCursor +
        (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) ∧
      ZeroTail b' ∧
      b'.mem.pages ≤ b'.memoryCap n 0 ∧
      (∀ j, j ≠ g → b'.globals.globals[j]? = b.globals.globals[j]?) ∧
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) ∧
      Wasm.TerminatesWith {} n H.mulIdx b (.i32 rw :: .i32 lw :: tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat a.host.runtime.heap.heapCursor) :: tail) := by
  set bytes := headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length
  have hB32 : headerBytes = 32 := rfl
  have hL8 : naturalLimbBytes = 8 := rfl
  have h32 : UInt32.size = 4294967296 := rfl
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hStartBase hStartLe
  have hBytesDef : bytes = 32 + 8 * (naturalLimbs (xv * yv)).length := by simp [bytes, hB32, hL8]
  have hCountLt : (naturalLimbs (xv * yv)).length < 536870908 := by rw [hBytesDef, h32] at hFits; omega
  have hAlignEq : align8 bytes = bytes := by simp only [align8, hBytesDef]; omega
  obtain ⟨_, _, hCap1, hAllocRun⟩ :=
    allocBlock_storeView_bump sv hBase hCap H.allocAdapted H.allocNotImport H.allocInstalled H.memory32
      hTake (by rw [hBytesDef]; omega) (by rw [hBytesDef]; omega) hFits hRoom
  have hSpec := bigNatural_objectWriteSpec hLarge (by omega) (by rw [hAlignEq]; omega)
  rw [hAlignEq] at hSpec
  obtain ⟨s', _, hAllocIn, hSv', hF', hPg', hCur', hZero', hLow'⟩ :=
    storeView_alloc_bump hSpec sv hStartBase hStartLe hSF hSPage hZero hTake hFits
  set b1 := bumped b g (a.host.runtime.heap.heapCursor + bytes)
  set out := UInt32.ofNat a.host.runtime.heap.heapCursor
  have hAddrNat : out.toNat = a.host.runtime.heap.heapCursor := UInt32.toNat_ofNat_of_lt' (by omega)
  have hOutIn : out.toNat + bytes ≤ b1.mem.pages * wasmPageBytes := by
    rw [hAddrNat]
    have hPf : a.host.runtime.heap.heapCursor + bytes ≤
        pagesFor (a.host.runtime.heap.heapCursor + bytes) * wasmPageBytes := by
      unfold pagesFor wasmPageBytes; omega
    exact Nat.le_trans hPf (Nat.mul_le_mul_right wasmPageBytes (Nat.le_max_right ..))
  have hGenRun := mulGeneric_runs_large_of_alloc (b1 := b1) H memRel hMemFit lRel rRel hLarge hCountLt
    (Nat.le_max_left ..) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (by rw [hAddrNat]; exact operandDisjoint_of_bump hMir lRel)
    (by rw [hAddrNat]; exact operandDisjoint_of_bump hMir rRel)
    (by rw [hAddrNat]; omega)
    (by simpa only [bytes, Nat.add_assoc] using hOutIn) hAllocRun (tail := [])
  refine ⟨s', { b1 with mem := writeNaturalBytes b1.mem out (xv * yv) },
    hAllocIn, hSv', hF', hPg', hCur', hZero', ?_, ?_, hLow', ?_⟩
  · show (writeNaturalBytes b1.mem out (xv * yv)).pages ≤
        ({ b1 with mem := writeNaturalBytes b1.mem out (xv * yv) }).memoryCap n 0
    rw [FirTalos.Linking.writeNaturalBytes_pages]; exact hCap1
  · intro j hj; exact (bumped_globals_frame b g (a.host.runtime.heap.heapCursor + bytes) _).2.2 j hj
  · refine mulFunction_runs_large_of_make_and_generic H memRel hMemFit lRel rRel hLarge
      (by rw [FirTalos.Linking.writeNaturalBytes_pages]; exact Nat.lt_of_lt_of_le hPages (Nat.le_max_left ..))
      ?_ hGenRun
    intro low high hPair
    have hLt64 : xv * yv < UInt64.size := by
      rw [← hPair]; unfold limbPairValue; have := low.toNat_lt; have := high.toNat_lt
      change low.toNat < 2 ^ 32 at *; change high.toNat < 2 ^ 32 at *
      rw [show UInt32.size = 2 ^ 32 from rfl, show UInt64.size = 2 ^ 64 from rfl]; omega
    have hLen1 : (naturalLimbs (xv * yv)).length = 1 := by
      rw [naturalLimbs]; simp only [hLt64, ↓reduceDIte, List.length_singleton]
    have hBytes40 : bytes = 40 := by simp [bytes, hLen1, hB32, hL8]
    have hAlloc40 : Wasm.TerminatesWith {} n H.allocIdx b [.i32 40] (fun st' vs => st' = b1 ∧ vs = [.i32 out]) := by
      simpa [hBytes40] using hAllocRun
    have hOneRun := terminatesWith_allocateOneLimb_of_alloc (low := low) (high := high) (tail := [])
      H.oneLimbAdapted H.allocAt H.oneLimbNotImport H.oneLimbInstalled hAlloc40
      (by simpa [hBytes40] using hOutIn) (by rw [hAddrNat]; omega)
    have hMakeRun := makeNatural_large_of_oneLimb (tail := []) H.makeNaturalAdapted H.oneLimbAt
      H.makeNaturalNotImport H.makeNaturalInstalled (by rw [hPair]; exact hLarge) hOneRun
    simpa [writeOneLimbNaturalBytes_eq_writeNaturalBytes b1.mem out low high (by rw [hAddrNat]; omega), hPair]
      using hMakeRun

/-- Complete arbitrary-precision **OOM** refinement of `ResidentNatArithmetic.mulFunction`
(`fir_ext_Nat_mul`) over `StoreView start g`! -/
theorem mulFunction_runs_storeView_oom
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
    (H : MulFullInstalled sm n g) {a : Store Host} {b : Store Unit}
    {t : MemoryState} {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (memRel : ResidentMemoryRel t b.mem) (hMemFit : t.memory.size ≤ UInt32.size)
    (lRel : NatWordRel t lw xv) (rRel : NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hOomCond : 536870908 ≤ (naturalLimbs (xv * yv)).length ∨
      (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = none ∧
       (UInt32.size ≤ a.host.runtime.heap.heapCursor +
          (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) ∨
        (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
            (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)) ∧
         b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
            (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)))))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n H.mulIdx b (.i32 rw :: .i32 lw :: tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hMakeOom : ∀ low high : UInt32, limbPairValue low high = xv * yv →
      ∃ N, ∀ fuel ≥ N, Wasm.run fuel n H.makeNaturalIdx b [.i32 high, .i32 low] {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
    intro low high hPair
    have hLt64 : xv * yv < UInt64.size := by
      rw [← hPair]; unfold limbPairValue; have := low.toNat_lt; have := high.toNat_lt
      change low.toNat < 2 ^ 32 at *; change high.toNat < 2 ^ 32 at *
      rw [show UInt32.size = 2 ^ 32 from rfl, show UInt64.size = 2 ^ 64 from rfl]; omega
    have hLen1 : (naturalLimbs (xv * yv)).length = 1 := by
      rw [naturalLimbs]; simp only [hLt64, ↓reduceDIte, List.length_singleton]
    rcases hOomCond with hGe | ⟨hTake, hOom⟩
    · omega
    · have hTake40 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none := by
        simpa [hLen1, headerBytes, naturalLimbBytes] using hTake
      have hOom40 := allocBlock_storeView_oom sv hBase H.allocAdapted H.allocNotImport H.allocInstalled
        H.memory32 hTake40 (by decide) (by decide) (by decide)
        (by simpa [hLen1, headerBytes, naturalLimbBytes] using hOom)
      have hOneOom := allocateOneLimb_oom (low := low) (high := high) (tail := [])
        H.oneLimbAdapted H.allocAt H.oneLimbNotImport H.oneLimbInstalled hOom40
      exact makeNatural_large_oom (tail := []) H.makeNaturalAdapted H.oneLimbAt
        H.makeNaturalNotImport H.makeNaturalInstalled (by rw [hPair]; exact hLarge) hOneOom
  have hGenOom := mulGeneric_runs_storeView_oom H sv hBase memRel hMemFit lRel rRel hLarge hOomCond (tail := [])
  obtain ⟨hBody, hP, hL, _⟩ := mulFunction_adapted_body H.mulAdapted
    H.validateNaturalAt H.naturalCountAt H.naturalLowAt H.naturalHighAt H.makeNaturalAt H.mulGenericAt
  refine run_trap_of_wp_body H.mulNotImport H.mulInstalled ?_
  rw [hBody]
  set args := (.i32 rw :: .i32 lw :: tail : List Value)
  set ls0 := H.mulFn.toLocals (args.take H.mulFn.numParams).reverse
  have hLs0P : ls0.params.length = 2 := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0L : ls0.locals.length = 21 := by simp [ls0, Wasm.Function.toLocals, hL]
  have hLs0_0 : ls0.get 0 = some (.i32 lw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLs0_1 : ls0.get 1 = some (.i32 rw) := by simp [ls0, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  simp only [List.cons_append, List.nil_append, List.append_assoc,
    ResidentPrimitives.immediateNaturalPairDispatch, ResidentPrimitives.immediateNaturalPairTest,
    Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hBoth : xv ≤ maxImmediatePayload ∧ yv ≤ maxImmediatePayload
  · obtain ⟨hxI, hyI⟩ := hBoth
    rw [(natWordRel_odd_iff lRel).mpr hxI, (natWordRel_odd_iff rRel).mpr hyI,
      show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
    have hEqMax : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
    have hLwEq : lw = encNat xv := by cases lRel with | immediate _ h => exact (encNat_eq_encodeImmediate h).symm | heap _ _ _ adm => have := adm.heapBacked; omega
    have hRwEq : rw = encNat yv := by cases rRel with | immediate _ h => exact (encNat_eq_encodeImmediate h).symm | heap _ _ _ adm => have := adm.heapBacked; omega
    have hMax := maxImm_eq; have h32 := u32_size_eq; have h64 := u64_size_eq
    have hProdLt64 : xv * yv < 2 ^ 64 := by
      have : xv * yv ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) := Nat.mul_le_mul (by omega) (by omega); omega
    have hMul64 : UInt64.ofNat (UInt32.ofNat xv).toNat * UInt64.ofNat (UInt32.ofNat yv).toNat =
        UInt64.ofNat (xv * yv) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
        UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega),
        UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hProdLt64]
    simp only [mulFnImmediateProg, mulFnMakeResultProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hLs0_0, hLs0_1, hLwEq, hRwEq,
      Wasm.wp_const_cons, Wasm.wp_shrU_cons, encNat_shr1_mod32 hxI, encNat_shr1_mod32 hyI,
      Wasm.wp_extendUI32_cons, Wasm.wp_mulI64_cons, hMul64,
      Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, setMulFnLocal_get_eq, setMulFnLocal_get_ne,
      ne_eq, not_false_eq_true, setMulFnLocal_params_len, setMulFnLocal_len, hLs0P, hLs0L,
      show (2 : Nat) ≤ 20 by decide, show (20 : Nat) < 23 by decide,
      show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 23 by decide,
      show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 23 by decide,
      show (20 : Nat) ≠ 12 by decide, show (12 : Nat) ≠ 13 by decide,
      Wasm.wp_wrapI64_cons, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons]
    have hPair : limbPairValue
        (UInt32.ofNat ((UInt64.ofNat (xv * yv)).toNat % 2 ^ 32))
        (UInt32.ofNat ((UInt64.ofNat (xv * yv) >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32)) = xv * yv := by
      rw [limbPairValue_of_u64, UInt64.toNat_ofNat_of_lt' (by omega)]
    exact wp_call_trap (hMakeOom _ _ hPair) rfl
  · have hNotBoth : ((1 &&& rw) &&& (1 &&& lw)) = 0 := by
      by_cases hxI : xv ≤ maxImmediatePayload
      · have hyBig : ¬ (yv ≤ maxImmediatePayload) := fun h => hBoth ⟨hxI, h⟩
        have hR0 : (1 &&& rw) = 0 := by
          rcases ReadsNatural.of_natWordRel memRel rRel hMemFit with ⟨h, _⟩ | ⟨_, hE, _⟩
          · exact (hyBig h).elim
          · exact hE
        rw [hR0]; simp
      · have hL0 : (1 &&& lw) = 0 := by
          rcases ReadsNatural.of_natWordRel memRel lRel hMemFit with ⟨h, _⟩ | ⟨_, hE, _⟩
          · exact (hxI h).elim
          · exact hE
        rw [hL0]; simp
    rw [hNotBoth, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [mulFnCheckedProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel lRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_1]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural H.toNatDecisionCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    set na := (naturalLimbs xv).length
    set nb := (naturalLimbs yv).length
    simp only [Wasm.wp_localGet_cons, locals_get_mk, hLs0_0]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hLs0P, hLs0L,
      show (2 : Nat) ≤ 2 by decide, show (2 : Nat) < 23 by decide, setMulFnLocal_with_values]
    set ls1 := setMulFnLocal ls0 2 (.i32 (UInt32.ofNat na))
    have hP1 : ls1.params.length = 2 := hLs0P
    have hL1 : ls1.locals.length = 21 := by rw [setMulFnLocal_len, hLs0L]
    have h1_1 : ls1.get 1 = some (.i32 rw) := by rw [setMulFnLocal_get_ne hLs0P (by decide) (by decide), hLs0_1]
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h1_1]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel)
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hP1, hL1,
      show (2 : Nat) ≤ 3 by decide, show (3 : Nat) < 23 by decide, setMulFnLocal_with_values]
    set ls2 := setMulFnLocal ls1 3 (.i32 (UInt32.ofNat nb))
    have hP2 : ls2.params.length = 2 := hP1
    have hL2 : ls2.locals.length = 21 := by rw [setMulFnLocal_len, hL1]
    have h0_2 : ls2.get 0 = some (.i32 lw) := by
      rw [setMulFnLocal_get_ne hP1 (by decide) (by decide), setMulFnLocal_get_ne hLs0P (by decide) (by decide), hLs0_0]
    have h1_2 : ls2.get 1 = some (.i32 rw) := by rw [setMulFnLocal_get_ne hP1 (by decide) (by decide), h1_1]
    have h2_2 : ls2.get 2 = some (.i32 (UInt32.ofNat na)) := by
      rw [setMulFnLocal_get_ne hP1 (by decide) (by decide)]
      exact setMulFnLocal_get_eq hLs0P hLs0L (by decide) (by decide)
    have h3_2 : ls2.get 3 = some (.i32 (UInt32.ofNat nb)) := setMulFnLocal_get_eq hP1 hL1 (by decide) (by decide)
    have hCallGen : ∀ (Q' : Wasm.Assertion Unit),
        Q' (.Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") →
        Wasm.wp n [.localGet 0, .localGet 1, .call H.mulGenericIdx, .ret] Q' b ls2 {} := by
      intro Q' hQ'
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_2, h1_2]
      exact wp_call_trap hGenOom hQ'
    simp only [Wasm.wp_localGet_cons, locals_get_mk, h2_2, h3_2, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hOne : UInt32.ofNat na = 1 ∧ UInt32.ofNat nb = 1
    · rw [ifTrue' hOne.1, ifTrue' hOne.2, show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      have hNa1 : na = 1 := by
        have h := congrArg UInt32.toNat hOne.1
        have hLt := readsNatural_limbs_lt_pow29 (ReadsNatural.of_natWordRel memRel lRel hMemFit)
        rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at h; exact h
      have hNb1 : nb = 1 := by
        have h := congrArg UInt32.toNat hOne.2
        have hLt := readsNatural_limbs_lt_pow29 (ReadsNatural.of_natWordRel memRel rRel hMemFit)
        rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at h; exact h
      have hXvLt64 : xv < 2 ^ 64 := by have := nat_lt_pow64_limbs xv; change xv < 2 ^ (64 * na) at this; rw [hNa1] at this; simpa using this
      have hYvLt64 : yv < 2 ^ 64 := by have := nat_lt_pow64_limbs yv; change yv < 2 ^ (64 * nb) at this; rw [hNb1] at this; simpa using this
      have hLx0 : (naturalLimbs xv)[0]? = some (UInt64.ofNat xv) := by
        rw [naturalLimbs_getElem?_eq_natLimb64 xv 0 (by change 0 < na; omega)]
        unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXvLt64]
      have hLy0 : (naturalLimbs yv)[0]? = some (UInt64.ofNat yv) := by
        rw [naturalLimbs_getElem?_eq_natLimb64 yv 0 (by change 0 < nb; omega)]
        unfold natLimb64; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hYvLt64]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, h0_2, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .high) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel (idx := 0) hLx0)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_localGet_cons, locals_get_mk, h1_2]
      apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .high) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel (idx := 0) hLy0)
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      set hiX := FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat xv)
      set hiY := FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat yv)
      by_cases hHi0 : hiX = 0 ∧ hiY = 0
      · rw [ifTrue' hHi0.1, ifTrue' hHi0.2, show ((1 : UInt32) &&& 1) = 1 from rfl, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
        have hLowXNat : (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat xv)).toNat = xv := by
          have hD := FirTalos.Linking.NatDecision.limb_toNat_decomp (UInt64.ofNat xv)
          rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hXvLt64)] at hD
          have h0 : (FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat xv)).toNat = 0 := by
            change hiX.toNat = 0; rw [hHi0.1]; rfl
          omega
        have hLowYNat : (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat yv)).toNat = yv := by
          have hD := FirTalos.Linking.NatDecision.limb_toNat_decomp (UInt64.ofNat yv)
          rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hYvLt64)] at hD
          have h0 : (FirTalos.Linking.NatDecision.limbHigh (UInt64.ofNat yv)).toNat = 0 := by
            change hiY.toNat = 0; rw [hHi0.2]; rfl
          omega
        have hX32 : xv < 2 ^ 32 := by rw [← hLowXNat]; exact (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat xv)).toNat_lt
        have hY32 : yv < 2 ^ 32 := by rw [← hLowYNat]; exact (FirTalos.Linking.NatDecision.limbLow (UInt64.ofNat yv)).toNat_lt
        simp only [mulFnSmallProg, List.cons_append, List.nil_append,
          Wasm.wp_localGet_cons, locals_get_mk, h0_2, Wasm.wp_const_cons]
        apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .low) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel lRel (idx := 0) hLx0)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, hP2, hL2,
          show (2 : Nat) ≤ 9 by decide, show (9 : Nat) < 23 by decide,
          Wasm.wp_const_cons, setMulFnLocal_params_len, setMulFnLocal_len,
          show (2 : Nat) ≤ 10 by decide, show (10 : Nat) < 23 by decide,
          Wasm.wp_localGet_cons, locals_get_mk, setMulFnLocal_get_ne, ne_eq, not_false_eq_true,
          show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 9 by decide, h1_2]
        apply Wasm.wp_call_tw (terminatesWith_naturalLimb (part := .low) H.toNatDecisionCoreInstalled.toCompareCoreInstalled memRel rRel (idx := 0) hLy0)
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_localSet_cons, setMulFnLocal_set?_mk, setMulFnLocal_params_len, setMulFnLocal_len,
          hP2, hL2, Wasm.wp_const_cons,
          show (2 : Nat) ≤ 8 by decide, show (8 : Nat) < 23 by decide,
          show (2 : Nat) ≤ 12 by decide, show (12 : Nat) < 23 by decide,
          show (2 : Nat) ≤ 13 by decide, show (13 : Nat) < 23 by decide]
        apply wp_mulFnSmallLoop (xv := xv) (yv := yv)
          (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) rfl
          (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide),
              setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq hP2 hL2 (by decide) (by decide))
          (by rw [locals_get_mk]; repeat rw [setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq hP2 (by rw [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk, setMulFnLocal_get_ne (by simp [setMulFnLocal_params, hP2]) (by decide) (by decide)]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by rw [locals_get_mk]
              exact setMulFnLocal_get_eq (by simp [setMulFnLocal_params, hP2]) (by simp [setMulFnLocal_len, hL2]) (by decide) (by decide))
          (by have : xv * yv ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega); omega)
          (by unfold limbPairValue; rw [show (0 : UInt32).toNat = 0 from rfl, hLowXNat, hLowYNat]; simp)
        intro lsF lowF highF K _ _ hVF h12F h13F hPairF _ hKTrap
        simp only [mulFnMakeResultProg, List.cons_append, List.nil_append,
          Wasm.wp_localGet_cons, locals_get_mk, h12F, h13F, hVF]
        exact wp_call_trap (hMakeOom lowF highF hPairF) (by rw [hKTrap])
      · have hAnd0 : ((if hiY = 0 then (1 : UInt32) else 0) &&& (if hiX = 0 then 1 else 0)) = 0 := by
          by_cases h1 : hiX = 0
          · rw [ifFalse' (fun h2 => hHi0 ⟨h1, h2⟩)]; simp
          · rw [ifFalse' h1]; simp
        rw [hAnd0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
        exact hCallGen _ rfl
    · have hAnd0 : ((if UInt32.ofNat nb = 1 then (1 : UInt32) else 0) &&&
          (if UInt32.ofNat na = 1 then 1 else 0)) = 0 := by
        by_cases h1 : UInt32.ofNat na = 1
        · rw [ifFalse' (fun h2 => hOne ⟨h1, h2⟩)]; simp
        · rw [ifFalse' h1]; simp
      rw [hAnd0, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      exact hCallGen _ rfl

/-- Cold fallback path of `mulCallSiteProgram` (complements `wp_mulCallSite_fast`):
whenever either operand is heap-backed OR the two-immediate product exceeds
`maxImmediatePayload`, `mulCallSiteProgram` delegates directly to `fallbackIdx`
(`fir_ext_Nat_mul`) with identical arguments `(.i32 rw :: .i32 lw :: tail)`. -/
theorem wp_mulCallSite_cold
    {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {store store' : Wasm.Store host} {Q : Wasm.Assertion host}
    {fallbackIdx leftIdx rightIdx prodIdx resIdx : Nat}
    {loc l1 l2 l3 l4 : Wasm.Locals} {lw rw resWord : UInt32} {tail : List Value}
    (hNeLR : leftIdx ≠ rightIdx) (hNeLP : leftIdx ≠ prodIdx) (hNeRP : rightIdx ≠ prodIdx)
    (hCold : ((1 &&& rw) &&& (1 &&& lw)) = 0 ∨
      (((1 &&& rw) &&& (1 &&& lw)) = 1 ∧
        2147483648 ≤ (UInt64.ofNat (lw >>> (1 : UInt32)).toNat *
          UInt64.ofNat (rw >>> (1 : UInt32)).toNat).toNat))
    (hVals : loc.values = .i32 rw :: .i32 lw :: tail)
    (hSetR : loc.set? rightIdx (.i32 rw) = some l1)
    (hSetL : ({ l1 with values := .i32 lw :: tail }).set? leftIdx (.i32 lw) = some l2)
    (hSetP : (((1 &&& rw) &&& (1 &&& lw)) = 1) →
      ({ l2 with values := .i64 (UInt64.ofNat (lw >>> (1 : UInt32)).toNat *
        UInt64.ofNat (rw >>> (1 : UInt32)).toNat) :: tail }).set? prodIdx
        (.i64 (UInt64.ofNat (lw >>> (1 : UInt32)).toNat *
          UInt64.ofNat (rw >>> (1 : UInt32)).toNat)) = some l3)
    (hCall : Wasm.TerminatesWith env n fallbackIdx store (.i32 rw :: .i32 lw :: tail)
      (fun st' vs => st' = store' ∧ vs = .i32 resWord :: tail))
    (hSetResCold : ((1 &&& rw) &&& (1 &&& lw)) = 0 →
      ({ l2 with values := .i32 resWord :: tail }).set? resIdx (.i32 resWord) = some l4)
    (hSetResOvf : ((1 &&& rw) &&& (1 &&& lw)) = 1 →
      ({ l3 with values := .i32 resWord :: tail }).set? resIdx (.i32 resWord) = some l4)
    (hPost : Q (.Fallthrough store' { l4 with values := .i32 resWord :: tail })) :
    Wasm.wp n (mulCallSiteProgram fallbackIdx leftIdx rightIdx prodIdx resIdx) Q store loc env := by
  have u1 := FirTalos.Correctness.localUpdate_of_set? hSetR
  have u2 := FirTalos.Correctness.localUpdate_of_set? hSetL
  have hGetL2 : l2.get leftIdx = some (.i32 lw) := u2.1
  have hGetR2 : l2.get rightIdx = some (.i32 rw) := by rw [u2.2 hNeLR.symm]; exact u1.1
  unfold mulCallSiteProgram
  cases loc with
  | mk ps ls vs =>
    simp only at hVals; subst hVals
    simp only [Wasm.wp_localSet_cons, hSetR, hSetL, Wasm.wp_localGet_cons, locals_get_mk,
      hGetL2, hGetR2, Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rcases hCold with hZero | ⟨hOne, hGe⟩
    · rw [hZero, ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hGetL2, hGetR2]
      apply Wasm.wp_call_tw hCall
      rintro _ _ ⟨rfl, rfl⟩
      have hSR := hSetResCold hZero
      have u4 := FirTalos.Correctness.localUpdate_of_set? hSR
      simp only [Wasm.wp_localSet_cons, hSR, Wasm.wp_nil, List.take_zero, List.drop_zero,
        List.nil_append, locals_get_mk, u4.1]
      exact hPost
    · rw [hOne, ifTrue' (by decide : (1 : UInt32) ≠ 0)]
      have hSP := hSetP hOne
      have u3 := FirTalos.Correctness.localUpdate_of_set? hSP
      have hNotLt : ¬ (UInt64.ofNat (lw >>> (1 : UInt32)).toNat *
          UInt64.ofNat (rw >>> (1 : UInt32)).toNat < (2147483648 : UInt64)) := by
        rw [UInt64.lt_iff_toNat_lt]; change ¬ (_ < 2147483648); omega
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hGetL2, hGetR2, Wasm.wp_const_cons,
        Wasm.wp_shrU_cons, show ((1 : UInt32) % 32) = 1 from rfl, Wasm.wp_extendUI32_cons,
        Wasm.wp_mulI64_cons, Wasm.wp_localSet_cons, hSP, u3.1, Wasm.wp_constI64_cons,
        Wasm.wp_ltUI64_cons, ifFalse' hNotLt]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse' (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hGetL3 : l3.get leftIdx = some (.i32 lw) := by rw [u3.2 hNeLP]; exact hGetL2
      have hGetR3 : l3.get rightIdx = some (.i32 rw) := by rw [u3.2 hNeRP]; exact hGetR2
      simp only [Wasm.wp_localGet_cons, locals_get_mk, hGetL3, hGetR3]
      apply Wasm.wp_call_tw hCall
      rintro _ _ ⟨rfl, rfl⟩
      have hSR := hSetResOvf hOne
      have u4 := FirTalos.Correctness.localUpdate_of_set? hSR
      simp only [Wasm.wp_localSet_cons, hSR, Wasm.wp_nil, List.take_zero, List.drop_zero,
        List.nil_append, locals_get_mk, u4.1]
      exact hPost

/-! ### 6f. `HostedStoreRel` arbitrary-precision `Nat.mul` refinement & `JointTable` shipping -/

/-- `allocateNatural` preserves `MemoryState.released` (it only allocates via
`MemoryState.allocate` and writes limbs). -/
private theorem allocateNatural_released {s s' : MemoryState} {v : Nat} {a : Word32}
    (h : allocateNatural s v = .ok (s', a)) : s'.released = s.released := by
  unfold allocateNatural at h
  dsimp only at h
  split at h
  · unfold encodeTagged at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.1.symm ▸ rfl
    · cases h
  · simp only [Bind.bind, Except.bind, liftMemory] at h
    cases h1 : checkedPayloadCount s (naturalLimbBytes * (naturalLimbs v).length)
        "natural limb count" (naturalLimbs v).length with
    | error _ => rw [h1] at h; cases h
    | ok c =>
      rw [h1] at h; dsimp only at h
      cases h2 : s.allocateObject .natural (naturalLimbBytes * (naturalLimbs v).length) false bigNaturalMarker c with
      | error _ => rw [h2] at h; cases h
      | ok sa =>
        rcases sa with ⟨s1, addr⟩
        rw [h2] at h; dsimp only at h
        cases h3 : writeNaturalLimbs s1.memory addr.value 0 (naturalLimbs v) with
        | error _ => rw [h3] at h; cases h
        | ok mem' =>
          rw [h3] at h; dsimp only at h; simp [pure, Except.pure] at h
          rcases h with ⟨rfl, _⟩
          change s1.released = s.released
          unfold MemoryState.allocateObject at h2
          simp only [Bind.bind, Except.bind] at h2
          cases h4 : s.allocate (align8 (headerBytes + naturalLimbBytes * (naturalLimbs v).length)) with
          | error _ => rw [h4] at h2; cases h2
          | ok sa0 =>
            rcases sa0 with ⟨s0, addr0⟩
            rw [h4] at h2; dsimp only at h2
            cases h5 : (Header.forAllocation ObjectKind.natural (align8 (headerBytes + naturalLimbBytes * (naturalLimbs v).length)) false bigNaturalMarker c 0 0).write s0.memory addr0 with
            | error _ => rw [h5] at h2; cases h2
            | ok m0 =>
              rw [h5] at h2; dsimp only at h2; simp [pure, Except.pure] at h2
              rcases h2 with ⟨rfl, _⟩
              change s0.released = s.released
              unfold MemoryState.allocate at h4
              split at h4
              · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h4
              · dsimp only at h4
                split at h4
                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h4
                · cases hOf : Word32.ofNat? (align8 s.heapCursor) with
                  | none => rw [hOf] at h4; simp [throw, throwThe, MonadExceptOf.throw] at h4
                  | some ad =>
                    rw [hOf] at h4; dsimp only at h4
                    split at h4
                    · simp [pure, Except.pure] at h4; rcases h4 with ⟨rfl, _⟩; rfl
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h4

/-- Exact return characterization of `externalStep` for `Nat.mul` under
`Pinned (hostedServices.externals (scalarTargetOracle mod))` when
`maxImmediatePayload < x * y`: allocates via `allocateNatural` with
`reservedBytes = 0` and pushes one silent (`observe = none`) event. -/
theorem externalStep_pinned_natMul_alloc
    {mod : Spec.Module} {start : Nat} {t : MemoryState}
    {extOp : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : extOp.name = ``Nat.mul)
    (hNotPanic : extOp.isPanicCore = false)
    (hPriv : (mod.metaOf extOp.name).publicIO = false)
    (hParams : extOp.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep extOp resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      NatWordRel t lw x ∧ NatWordRel t rw y ∧
      hostedServices.observe (scalarTargetOracle mod) e = none ∧
      (maxImmediatePayload < x * y →
        ∃ (s' : MemoryState) (addr : Word32),
          allocateNatural a.host.runtime.heap (x * y) = .ok (s', addr) ∧
          s'.released = a.host.runtime.heap.released ∧
          out = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime a { a.host.runtime with
            heap := s'
            trace := a.host.runtime.trace.push e }) := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hDec] at hRet; dsimp only at hRet; rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest extOp resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable extOp.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest, ConcreteValue.ofLaneValue]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte,
      hReply, Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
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
                obtain ⟨cL, cR, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_natMulDiv_some (op := .mul) hTab
                obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
                have hLW : NatWordRel t lw x := by
                  simpa [Word32.ofUInt32] using decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 lw)) hDecL hRL
                have hRW : NatWordRel t rw y := by
                  simpa [Word32.ofUInt32] using decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 rw)) hDecR hRR
                rw [hLH] at hRet; simp only [] at hRet
                cases hTy : (retVal.toLaneValue.valueType == resultKind.valueType) with
                | false => rw [hTy] at hRet; simp [trap] at hRet
                | true =>
                  rw [hTy] at hRet; simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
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
                  · intro hBig
                    have hNotSmall : ¬ x * y ≤ WordSize.bits32.maxTaggedPayload := by
                      change ¬ x * y ≤ maxImmediatePayload; omega
                    have hGive : Leaf.give (NatMulDivOp.mul.specFn x y) = Content.leaf (.natural (x * y)) := by
                      show (if h : x * y ≤ WordSize.bits32.maxTaggedPayload then
                        Content.tagged (x * y) h else Content.leaf (.natural (x * y))) = _
                      exact dite_eq_right hNotSmall
                    rw [hGive] at hLH'
                    simp only [answer, allocateLeaf] at hLH'
                    split at hLH'
                    · cases hLH'
                    · cases hAlloc : allocateNatural a.host.runtime.heap (x * y) with
                      | error e => rw [hAlloc] at hLH'; cases hLH'
                      | ok pair =>
                        rcases pair with ⟨s', addr⟩
                        rw [hAlloc] at hLH'
                        simp only [TargetReply.ok.injEq] at hLH'
                        obtain ⟨rfl, rfl, rfl, _⟩ := hLH'
                        refine ⟨s', addr, rfl, allocateNatural_released hAlloc, ?_, ?_⟩
                        · simp [ConcreteValue.toLaneValue, physicalOfLane]
                        · simp [ConcreteRuntimeState.applyExternalResponse]

/-- End-to-end arbitrary-precision `HostedStoreRel` refinement for `Nat.mul`
(`H.mulIdx`) when `x * y ≤ maxImmediatePayload` (including `0 * bigNat` and
`bigNat * 0`!): zero heap allocation, preserves `Pinned ... HostedStoreRel`
(including `ReportImage`) and `CanonicalBigNums`! -/
theorem hosted_natMul_refines_immediate
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {extOp : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {a a' : Store Host} {b : Store Unit} {lw rw : UInt32} {out tail : List Value}
    (H : MulFullInstalled sm n g)
    (hRel : Pinned (hostedServices.externals (scalarTargetOracle mod))
      (HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hMemFit : b.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hName : extOp.name = ``Nat.mul)
    (hNotPanic : extOp.isPanicCore = false)
    (hPriv : (mod.metaOf extOp.name).publicIO = false)
    (hParams : extOp.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep extOp resultKind a [.i32 lw, .i32 rw] = .Return out a')
    (hSmall : ∀ t x y, Mirrors start a.host.runtime.heap t →
      NatWordRel t lw x → NatWordRel t rw y → x * y ≤ maxImmediatePayload) :
    TerminatesWith {} n H.mulIdx b (.i32 rw :: .i32 lw :: tail)
      (fun b' vs =>
        vs = out ++ tail ∧
        Pinned (hostedServices.externals (scalarTargetOracle mod))
          (HostedStoreRel n T start g world0 dispatch descriptors
            (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a' b' ∧
        CanonicalBigNums start a'.host.runtime.heap) := by
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.1.store.memory
  obtain ⟨lw', rw', x, y, e, hArgsEq, hLW, hRW, hSilent, hSm⟩ :=
    externalStep_pinned_natMulDiv_smallResult (op := .mul) hRel.2 hMir hCanon hName hNotPanic hPriv
      hParams hK0 hK1 hRet
  simp only [List.cons.injEq, Value.i32.injEq, and_true] at hArgsEq
  obtain ⟨rfl, rfl⟩ := hArgsEq
  have hXY := hSmall tMem x y hMir hLW hRW
  obtain ⟨rfl, rfl⟩ := hSm hXY
  have hRun := mulFunction_runs_immediate H hMemRel (by rw [hMemRel.size_eq]; exact hMemFit)
    hLW hRW hXY (hostedStoreRel_pages_pos hRel.1) (tail := tail)
  obtain ⟨N, hN⟩ := hRun
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEval, hSt, rfl⟩ := hN fuel hle
  rw [hSt] at hEval
  exact ⟨_, b, hEval, rfl, pinned_hostedStoreRel_silent_event hRel hSilent, hCanon⟩

/-- End-to-end arbitrary-precision `HostedStoreRel` **reuse** refinement for `Nat.mul`
(`H.mulIdx`) on ALL canonical inputs (immediate OR arbitrary-limb heap `BigNat`s!)
with `maxImmediatePayload < xv * yv`, exact `cellBytes`, matching reuse-aware
`allocateIn (allocateNatural · (xv * yv))` and preserving `HostedStoreRel`! -/
theorem hosted_natMul_refines_reuse
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {a : Store Host} {b : Store Unit} {tMem : MemoryState}
    {lw rw : UInt32} {xv yv : Nat}
    {blk : ReleasedBlock} {rest : ReleasedBlockIndex}
    {e : ConcreteExternalEvent} {tail : List Value}
    (H : MulFullInstalled sm n g)
    (hRel : Pinned (hostedServices.externals (scalarTargetOracle mod))
      (HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b)
    (hMemFit : b.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hRepLow : heapBase ≤ (reportDescriptor n).start)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size)
    (hMemRel : ResidentMemoryRel tMem b.mem) (hMir : Mirrors start a.host.runtime.heap tMem)
    (hLW : NatWordRel tMem lw xv) (hRW : NatWordRel tMem rw yv)
    (hBig : maxImmediatePayload < xv * yv)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = some (blk, rest))
    (hOwnL : maxImmediatePayload < xv →
      ∀ p, lw.toNat + headerBytes ≤ p →
        p < lw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs xv).length →
        Own start a.host.runtime.heap.released p)
    (hOwnR : maxImmediatePayload < yv →
      ∀ p, rw.toNat + headerBytes ≤ p →
        p < rw.toNat + headerBytes + naturalLimbBytes * (naturalLimbs yv).length →
        Own start a.host.runtime.heap.released p)
    (hDisjL : OperandDisjoint lw xv blk.address.value
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hDisjR : OperandDisjoint rw yv blk.address.value
      (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length))
    (hSilent : hostedServices.observe (scalarTargetOracle mod) e = none) :
    ∃ s',
      allocateIn (allocateNatural · (xv * yv))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, blk.address) ∧
      TerminatesWith {} n H.mulIdx b (.i32 rw :: .i32 lw :: tail)
        (fun b' vs =>
          vs = .i32 (UInt32.ofNat blk.address.value) :: tail ∧
          Pinned (hostedServices.externals (scalarTargetOracle mod))
            (HostedStoreRel n T start g world0 dispatch descriptors
              (ReportImage n (hostedServices.observe (scalarTargetOracle mod))))
            (replaceRuntime a { a.host.runtime with
              heap := { s' with released := rest }
              trace := a.host.runtime.trace.push e }) b') := by
  obtain ⟨s', b', hAllocReuse, hSv', hF', hPg', hCur', hRelAb', hZero', hPages', hCapEq, hGlob', hReport, hRun⟩ :=
    mulFunction_runs_storeView_reuse H hRel.1.store hRel.1.startBase
      (Nat.le_trans hRel.1.startBase hRel.1.startLe) hRel.1.releasedAbove hRel.1.frontier
      hRel.1.pageAlign hRel.1.zeroTail (hostedStoreRel_pages_pos hRel.1)
      hMemRel hMir (by rw [hMemRel.size_eq]; exact hMemFit)
      hLW hRW hBig hOwnL hOwnR hDisjL hDisjR hTake (tail := tail)
  refine ⟨s', hAllocReuse, ?_⟩
  obtain ⟨N, hN⟩ := hRun
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEval, hSt, rfl⟩ := hN fuel hle
  subst st'
  refine ⟨_, b', hEval, rfl, ?_, hRel.2⟩
  refine {
    store := ⟨hSv'.memory, hSv'.lists, hSv'.frontier⟩
    startBase := hRel.1.startBase
    startLe := by show start ≤ s'.heapCursor; rw [hCur']; exact hRel.1.startLe
    releasedAbove := hRelAb'
    frontier := MemoryState.FrontierInvariant.congr hF' rfl rfl
    pageAlign := hPg'
    zeroTail := hZero'
    cap := by show b'.mem.pages ≤ b'.memoryCap n 0; rw [hPages', hCapEq]; exact hRel.1.cap
    separate := hRel.1.separate
    distinct := hRel.1.distinct
    globals := fun i v alive hAt => by rw [hGlob']; exact hRel.1.globals i v alive hAt
    world := hRel.1.world
    low := (reportImage_lowCongr hRepLow hRepHigh hStartFits b.mem.bytes b'.mem.bytes
      a.host.runtime.trace hReport hRel.1.low).silent hSilent
    dispatchEq := hRel.1.dispatchEq
    descriptorsEq := hRel.1.descriptorsEq
    noFailure := rfl }

/-- End-to-end arbitrary-precision `HostedStoreRel` **bump** refinement for `Nat.mul`
(`H.mulIdx`) on ALL canonical inputs (immediate OR arbitrary-limb heap `BigNat`s!)
with `maxImmediatePayload < x * y`, exact `cellBytes`, `reservedBytes = 0`,
and **ZERO `OperandDisjoint` or alignment hypotheses**! -/
theorem hosted_natMul_refines_bump
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {extOp : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {a a' : Store Host} {b : Store Unit} {lw rw : UInt32} {out tail : List Value}
    (H : MulFullInstalled sm n g)
    (hRel : Pinned (hostedServices.externals (scalarTargetOracle mod))
      (HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hMemFit : b.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hRepLow : heapBase ≤ (reportDescriptor n).start)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size)
    (hName : extOp.name = ``Nat.mul)
    (hNotPanic : extOp.isPanicCore = false)
    (hPriv : (mod.metaOf extOp.name).publicIO = false)
    (hParams : extOp.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep extOp resultKind a [.i32 lw, .i32 rw] = .Return out a')
    (hBumpInfo : ∀ t x y, Mirrors start a.host.runtime.heap t →
      NatWordRel t lw x → NatWordRel t rw y →
      maxImmediatePayload < x * y ∧
      ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length) = none ∧
      a.host.runtime.heap.heapCursor +
        (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length) < UInt32.size ∧
      pagesFor (a.host.runtime.heap.heapCursor +
        (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length)) ≤ b.memoryCap n 0) :
    TerminatesWith {} n H.mulIdx b (.i32 rw :: .i32 lw :: tail)
      (fun b' vs =>
        vs = out ++ tail ∧
        Pinned (hostedServices.externals (scalarTargetOracle mod))
          (HostedStoreRel n T start g world0 dispatch descriptors
            (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a' b') := by
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.1.store.memory
  obtain ⟨lw', rw', x, y, e, hArgsEq, hLW, hRW, hSilent, hAllocCase⟩ :=
    externalStep_pinned_natMul_alloc hRel.2 hMir hCanon hName hNotPanic hPriv hParams hK0 hK1 hRet
  simp only [List.cons.injEq, Value.i32.injEq, and_true] at hArgsEq
  obtain ⟨rfl, rfl⟩ := hArgsEq
  obtain ⟨hBig, hTake, hFits, hRoom⟩ := hBumpInfo tMem x y hMir hLW hRW
  obtain ⟨sHost, addrHost, hAllocHost, hRelPres, rfl, rfl⟩ := hAllocCase hBig
  obtain ⟨s', b', hAllocBump, hSv', hF', hPg', hCur', hZero', hCap', hGOther, hReport, hRun⟩ :=
    mulFunction_runs_storeView_bump H hRel.1.store hRel.1.startBase hRel.1.startLe hRel.1.frontier
      hRel.1.pageAlign hRel.1.zeroTail (hostedStoreRel_pages_pos hRel.1) hRel.1.cap
      hMemRel hMir (by rw [hMemRel.size_eq]; exact hMemFit) hLW hRW hBig hTake hFits hRoom (tail := tail)
  have hWM : wordModulus = UInt32.size := by decide
  have hBumpEq : s' = sHost ∧
      (⟨a.host.runtime.heap.heapCursor, by omega⟩ : Word32) = addrHost := by
    have hB32 : headerBytes = 32 := rfl
    have hL8 : naturalLimbBytes = 8 := rfl
    have hAlignEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length) =
        headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length := by
      simp only [align8, hB32, hL8]; omega
    have h32 : UInt32.size = 4294967296 := rfl
    have hFitsN : a.host.runtime.heap.heapCursor + (32 + 8 * (naturalLimbs (x * y)).length) < 4294967296 := by
      simpa only [hB32, hL8, h32] using hFits
    have hSpec := bigNatural_objectWriteSpec hBig (by rw [h32]; omega) (by rw [hAlignEq, hB32, hL8, h32]; omega)
    have hInitFit : MemoryState.initial.heapCursor +
        align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length) ≤ UInt32.size := by
      have : MemoryState.initial.heapCursor = heapBase := rfl
      have : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hRel.1.startBase hRel.1.startLe
      rw [hAlignEq, hB32, hL8, h32]; omega
    obtain ⟨t0, hInit, hCur0, _⟩ := hSpec.alloc_ok MemoryState.initial
      MemoryState.initial_frontierInvariant (Nat.le_refl _) hInitFit
    have hTakeAlign : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x * y)).length)) = none := by
      rw [hAlignEq]; exact hTake
    unfold allocateIn at hAllocBump
    dsimp only at hAllocBump
    rw [hInit] at hAllocBump; dsimp only at hAllocBump
    rw [hCur0, Nat.add_sub_cancel_left, hTakeAlign, hAllocHost] at hAllocBump
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAllocBump
    exact ⟨hAllocBump.1.symm, hAllocBump.2.2.symm⟩
  obtain ⟨rfl, hAddrEq⟩ := hBumpEq
  rw [← hAddrEq]
  have hHeapEq : ({ s' with released := a.host.runtime.heap.released } : MemoryState) = s' := by
    cases s'; simp only at hRelPres; subst hRelPres; rfl
  obtain ⟨N, hN⟩ := hRun
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEval, hSt, rfl⟩ := hN fuel hle
  subst st'
  refine ⟨_, b', hEval, rfl, ?_, hRel.2⟩
  refine {
    store := ⟨by simpa only [replaceRuntime, replaceHeap, setHeap, clearFailure, hHeapEq] using hSv'.memory,
              by simpa only [replaceRuntime, replaceHeap, setHeap, clearFailure, hHeapEq] using hSv'.lists,
              by simpa only [replaceRuntime, replaceHeap, setHeap, clearFailure, hHeapEq] using hSv'.frontier⟩
    startBase := hRel.1.startBase
    startLe := by show start ≤ s'.heapCursor; rw [hCur']; have := hRel.1.startLe; omega
    releasedAbove := by show ∀ r ∈ s'.released, start ≤ r.address.value; rw [hRelPres]; exact hRel.1.releasedAbove
    frontier := hF'
    pageAlign := hPg'
    zeroTail := hZero'
    cap := hCap'
    separate := hRel.1.separate
    distinct := hRel.1.distinct
    globals := fun i v alive hAt => by
      have hOld := hRel.1.globals i v alive hAt
      rw [hGOther (T.global i) (hRel.1.separate i alive (List.getElem?_eq_some_iff.mp hAt).1)]
      exact hOld
    world := hRel.1.world
    low := (reportImage_lowCongr hRepLow hRepHigh hStartFits b.mem.bytes b'.mem.bytes
      a.host.runtime.trace hReport hRel.1.low).silent hSilent
    dispatchEq := hRel.1.dispatchEq
    descriptorsEq := hRel.1.descriptorsEq
    noFailure := rfl }

/-- End-to-end arbitrary-precision `HostedStoreRel` **OOM** refinement for `Nat.mul`
(`H.mulIdx`): traps with `ReadableMarked n g` and identical `observer` view! -/
theorem hosted_natMul_refines_oom
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {slots : List Name} {init : TargetInit} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {a : Store Host} {b : Store Unit} {lw rw : UInt32} {xv yv : Nat} {tail : List Value}
    (H : MulFullInstalled sm n g)
    (hRel : HostedStoreRel n T start g init.world dispatch descriptors
      (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a b)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hMemFit : b.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hOomAt : ∀ t, Mirrors start a.host.runtime.heap t → ResidentMemoryRel t b.mem →
      NatWordRel t lw xv ∧ NatWordRel t rw yv)
    (hLarge : maxImmediatePayload < xv * yv)
    (hOomCond : 536870908 ≤ (naturalLimbs (xv * yv)).length ∨
      (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) = none ∧
       (UInt32.size ≤ a.host.runtime.heap.heapCursor +
          (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length) ∨
        (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
            (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)) ∧
         b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
            (headerBytes + naturalLimbBytes * (naturalLimbs (xv * yv)).length)))))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n H.mulIdx b (.i32 rw :: .i32 lw :: tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" ∧
      ReadableMarked n g (setFrontierStore b g ResidentAllocator.oomFrontierMark) ∧
      shows (observer n slots init) (setFrontierStore b g ResidentAllocator.oomFrontierMark) =
        shows (observer n slots init) b := by
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
  obtain ⟨hLW, hRW⟩ := hOomAt tMem hMir hMemRel
  obtain ⟨N, hN⟩ := mulFunction_runs_storeView_oom H hRel.store (Nat.le_trans hRel.startBase hRel.startLe)
    hMemRel (by rw [hMemRel.size_eq]; exact hMemFit) hLW hRW hLarge hOomCond (tail := tail)
  obtain ⟨hMark, hView⟩ := hRel.store.mark_readable hRel.startLe hRel.low hRepHigh init
  exact ⟨N, fun fuel hle => ⟨hN fuel hle, hMark, hView⟩⟩

/-- Transitive shipping closure for `Nat.mul` (`JointTable`-ready):
`.natArithmeticAvailable` installs BOTH `mulFunction` (`fir_ext_Nat_mul`) AND
`mulGenericFunction` (`fir_nat_mul_generic`), and both survive every later
linker step and dead-code pruning with identical signature and body! -/
theorem natMul_closure_shipped
    {m mid after pruned : Fir.Wasm.Module}
    {laterSteps : List ResidentLinker.Step} {exports : Array Name}
    (hInst : applyStep false .natArithmeticAvailable m = .ok mid)
    (hImp : m.imports.any (·.declaration? == some ``Nat.mul) = true)
    (hAfter : applySteps false laterSteps mid = .ok after)
    (hPrune : ResidentDeadCode.pruneToExports after exports false = .ok pruned) :
    (ResidentNatArithmetic.mulFunction ∈ mid.functions ∧
     ResidentNatArithmetic.mulGenericFunction ∈ mid.functions) ∧
    ((∃ g ∈ after.functions, Same ResidentNatArithmetic.mulFunction g) ∧
     (∃ g ∈ after.functions, Same ResidentNatArithmetic.mulGenericFunction g)) ∧
    ((∀ h ∈ pruned.functions, h.name = ResidentNatArithmetic.mulFunction.name →
        ∃ k ∈ pruned.functions, Same ResidentNatArithmetic.mulFunction k) ∧
     (∀ h ∈ pruned.functions, h.name = ResidentNatArithmetic.mulGenericFunction.name →
        ∃ k ∈ pruned.functions, Same ResidentNatArithmetic.mulGenericFunction k)) := by
  have hMulMid : ResidentNatArithmetic.mulFunction ∈ mid.functions :=
    (natArithmeticAvailable_installs_op .mul hImp hInst).1
  have hGenMid : ResidentNatArithmetic.mulGenericFunction ∈ mid.functions := by
    have hAll := natArithmeticAvailable_installs_op .mul hImp hInst
    exact hAll.2.2.1 rfl
  obtain ⟨gMul, hGMul, hSameGMul⟩ := steps_keeps_natMulDivHelper
    (by simp [natMulDivHelpers]) hMulMid (Same.refl _) hAfter
  obtain ⟨gGen, hGGen, hSameGGen⟩ := steps_keeps_natMulDivHelper
    (by simp [natMulDivHelpers]) hGenMid (Same.refl _) hAfter
  refine ⟨⟨hMulMid, hGenMid⟩, ⟨⟨gMul, hGMul, hSameGMul⟩, ⟨gGen, hGGen, hSameGGen⟩⟩, ?_, ?_⟩
  · intro h hIn hNm
    exact prune_keeps_natMulDivHelper (by simp [natMulDivHelpers]) hGMul hSameGMul hIn hNm hPrune
  · intro h hIn hNm
    exact prune_keeps_natMulDivHelper (by simp [natMulDivHelpers]) hGGen hSameGGen hIn hNm hPrune

end ArbitraryPrecisionMul

end FirTalos.Linking.NatMulDiv
