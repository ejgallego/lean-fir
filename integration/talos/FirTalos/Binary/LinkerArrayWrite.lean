import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentArray
import FirTalos.Binary.LinkerStringRead
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.LinkerAllocBlock
import FirTalos.Binary.HostedRelease
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.ExternalArrayHeader
import FirTalos.Binary.ArrayTail
import FirTalos.Binary.ContainerTail

/-!
# Resident Binary Linker Placement, Headroom, and `HostedStoreRel` Refinement for `Array` Writes

Provides clean, self-contained table-entry lemmas (no standalone per-family
`MeetsContract` end theorem) for the `Array` allocation and mutation helpers
emitted by `Fir.Wasm.Emit.ResidentArray`:

## Covered `Array` Write / Allocation Declarations (`ArrayWriteDecl`)

1. **Out-of-line linked (`ArrayWriteOutOfLineDecl`, 6 ops):**
   - `Array.emptyWithCapacity` (`emptyWithCapacityFn`, calls `allocateEmptyFn` → `allocateName`, `oomTrapName`)
   - `Array.mkEmpty` (`mkEmptyFn`, calls `allocateEmptyFn` → `allocateName`, `oomTrapName`)
   - `Array.push` (`pushTrustedFn`, calls `allocateName`, `oomTrapName`, `recycleName`, `incrementOnceName`)
   - `Array.uset` (`usetTrustedFn`, calls `allocateName`, `oomTrapName`, `incrementOnceName`, `decrementOnceName`)
   - `Array.pop` (`popTrustedFn`, calls `allocateName`, `oomTrapName`, `incrementOnceName`, `decrementOnceName`)
   - `Array.swap` (`swapTrustedFn`, calls `swapElementsFn`, `allocateName`, `oomTrapName`, `incrementOnceName`)
2. **Inline-cold call-site rewritten (`ArrayWriteInlineColdDecl`, 2 ops):**
   - `Array.set` (`setTrustedFn` + `trustedSetCallSiteRewrite`)
   - `Array.set!` (`setBangTrustedFn` / `trustedReportingSetBangFunction` + `trustedSetBangCallSiteRewrite`)

## Semantic Audit Summary

- **Memory / capacity headroom:** All 8 operations satisfy `arrayAllocBytes ≤ objectBytes + reservedBytes`
  (proved in Section 3):
  - `Array.mkEmpty` / `Array.emptyWithCapacity` with capacity `c`: `align8 (32 + 4 * c) ≤ 48 + 4 * c`.
  - `Array.push` on a full exclusive or shared array of size `n`: `align8 (32 + 4 * (2 * (n + 1))) ≤ 48 + 8 * (n + 1)`.
  - Shared `Array.uset` / `Array.set` / `Array.set!` / `Array.swap` on size `n`: `align8 (32 + 4 * n) ≤ 48 + 8 * n`.
  - Shared `Array.pop` on size `n`: `align8 (32 + 4 * (n - 1)) ≤ 48 + 8 * (n - 1)`.
- **Exclusive release ordering (`FIR-BUG-wasm-none-array-exclusive-release-order`,
  `FIR-BUG-wasm-none-array-trusted-set-callsite-release-order`):**
  Both the cold helpers (`usetTrustedFn`, `setTrustedFn`, `setBangTrustedFn`) and the inline
  call-site fast paths (`trustedSetCallSiteRewrite`, `trustedSetBangCallSiteRewrite`) load the
  displaced element and invoke `ResidentRelease.checkedDecrementLocal` *before* emitting
  `storeObjectWord` (matching Lean's `lean_array_uset` release-before-store order; proved structurally
  by `trustedSetCallSiteRewrite_dec_before_store` / `trustedSetBangCallSiteRewrite_dec_before_store`
  and dynamically by `wp_trustedSetCallSiteProg_exclusive` / `wp_trustedSetBangCallSiteProg_exclusive`).
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerArrayWrite

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Resident.Reuse FirTalos.ResidentArrayReads
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.HelperStays
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.LinkerStringRead
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Linker (Code Free Falls flows flowsOne bind_ok regl reglOne)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

open private internalizeSelected functionsFor trustedCalls checkedCalls rewriteInstruction
  InputValidation ProofIndexValidation
  pushFunctionFor popFunctionFor swapFunctionFor swapDecodedElementsFunction
  trustedSetCallSiteRewrite trustedSetBangCallSiteRewrite
  inlineSetErasedLocal inlineSetArrayLocal inlineSetIndexParamLocal inlineSetValueLocal
  inlineSetIndexLocal inlineSetCursorLocal inlineSetElementLocal inlineSetResultLocal
  inlineSetBangErasedLocal inlineSetBangArrayLocal inlineSetBangIndexParamLocal inlineSetBangValueLocal
  inlineSetBangIndexLocal inlineSetBangCursorLocal inlineSetBangElementLocal
  inlineSetBangEligibleLocal inlineSetBangResultLocal
  decodeTrustedNaturalIndex elementAddressFor u32
  from Fir.Wasm.Emit.ResidentArray

open private isHelper_of_name free_of_name extName_from_bytes name_toString_2 noSelfTail_of_callsNe
  from FirTalos.Binary.LinkerStringPosRaw

/-! ## Section 1: Public Aliases, Helper Invariants, and Call-Site Audit Witnesses -/

/-- Production resident empty-array allocator (`fir_array_allocate_empty`). -/
def allocateEmptyFn : Fir.Wasm.Function := ResidentArray.allocateEmptyFunction

/-- Successful evidence for the actual resident allocator call. The extent
facts come from its reuse/bump block proof and are carried with the run, so
array initializers can safely clear through the complete allocation boundary. -/
structure ArrayAllocationRun (n : Wasm.Module) (allocIdx : Nat)
    (before after : Wasm.Store Unit) (extent : Nat) (addr : UInt32) : Prop where
  run : Wasm.TerminatesWith {} n allocIdx before [.i32 (UInt32.ofNat extent)]
    (fun st' vs => st' = after ∧ vs = [.i32 addr])
  extentNoWrap : addr.toNat + extent ≤ UInt32.size
  extentInMemory : addr.toNat + extent ≤ after.mem.pages * wasmPageBytes

/-- Production resident element-swap helper (`fir_array_swap_elements`). -/
def swapElementsFn : Fir.Wasm.Function := swapDecodedElementsFunction

/-- Production resident `Array.emptyWithCapacity` helper (`fir_ext_Array_emptyWithCapacity`). -/
def emptyWithCapacityFn : Fir.Wasm.Function := ResidentArray.emptyWithCapacityFunction

/-- Production resident `Array.mkEmpty` helper (`fir_ext_Array_mkEmpty`). -/
def mkEmptyFn : Fir.Wasm.Function := ResidentArray.mkEmptyFunction

/-- Production trusted `Array.push` helper (`fir_ext_Array_push`). -/
def pushTrustedFn : Fir.Wasm.Function := pushFunctionFor InputValidation.trusted

/-- Production trusted `Array.pop` helper (`fir_ext_Array_pop`). -/
def popTrustedFn : Fir.Wasm.Function := popFunctionFor InputValidation.trusted

/-- Production trusted `Array.uset` helper (`fir_ext_Array_uset`). -/
def usetTrustedFn : Fir.Wasm.Function := ResidentArray.trustedUsetFunction

/-- Production trusted cold `Array.set` helper (`fir_ext_Array_set`). -/
def setTrustedFn : Fir.Wasm.Function := ResidentArray.trustedSetFunction

/-- Production trusted cold `Array.set!` helper without report (`fir_ext_Array_set!`). -/
def setBangTrustedFn : Fir.Wasm.Function := ResidentArray.trustedSetBangFunction

/-- Production trusted `Array.swap` helper (`fir_ext_Array_swap`). -/
def swapTrustedFn : Fir.Wasm.Function :=
  swapFunctionFor InputValidation.trusted ProofIndexValidation.trusted

/-- The 6 out-of-line `Array` write/allocation externals linked by `.arraysTrustedAvailable`. -/
def ArrayWriteOutOfLineDecl (n : Name) : Prop :=
  n = ``Array.emptyWithCapacity ∨
  n = ``Array.mkEmpty ∨
  n = ``Array.push ∨
  n = ``Array.uset ∨
  n = ``Array.pop ∨
  n = ``Array.swap

/-- The 2 inline-cold call-site-rewritten `Array` write externals in `.arraysTrustedAvailable`. -/
def ArrayWriteInlineColdDecl (n : Name) : Prop :=
  n = ``Array.set ∨ n = ``Array.set!

/-- All 8 `Array` write/allocation externals emitted by `ResidentArray`. -/
def ArrayWriteDecl (n : Name) : Prop :=
  ArrayWriteOutOfLineDecl n ∨ ArrayWriteInlineColdDecl n

/-- Primary resident helper function for each `ArrayWriteDecl`. -/
def arrayWriteHelper (n : Name) : Fir.Wasm.Function :=
  if n == ``Array.emptyWithCapacity then emptyWithCapacityFn
  else if n == ``Array.mkEmpty then mkEmptyFn
  else if n == ``Array.push then pushTrustedFn
  else if n == ``Array.uset then usetTrustedFn
  else if n == ``Array.pop then popTrustedFn
  else if n == ``Array.swap then swapTrustedFn
  else if n == ``Array.set then setTrustedFn
  else setBangTrustedFn

/-- All `ResidentArray`-owned helper functions shipped by `.arraysTrustedAvailable` for `n`
(the primary helper plus `allocateEmptyFn` for `emptyWithCapacity`/`mkEmpty`, or
`swapElementsFn` for `swap`). Runtime dependencies (`allocateName`, `oomTrapName`,
`recycleName`, `incrementOnceName`, `decrementOnceName`) are installed by earlier core steps. -/
def arrayWriteOwnHelpers (n : Name) : List Fir.Wasm.Function :=
  if n == ``Array.emptyWithCapacity then [emptyWithCapacityFn, allocateEmptyFn]
  else if n == ``Array.mkEmpty then [mkEmptyFn, allocateEmptyFn]
  else if n == ``Array.push then [pushTrustedFn]
  else if n == ``Array.uset then [usetTrustedFn]
  else if n == ``Array.pop then [popTrustedFn]
  else if n == ``Array.swap then [swapTrustedFn, swapElementsFn]
  else if n == ``Array.set then [setTrustedFn]
  else [setBangTrustedFn]

/-! ### Decidable `Still` / `Calls` / `isHelper` / `Free` checks -/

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

private theorem isHelper_allocateName : isHelper ResidentAllocator.allocateName = true :=
  isHelper_of_name _ "fir_heap_alloc" rfl (by decide) (by decide)

private theorem isHelper_recycleName : isHelper ResidentAllocator.recycleName = true :=
  isHelper_of_name _ "fir_heap_recycle" rfl (by decide) (by decide)

private theorem isHelper_incrementOnceName :
    isHelper ResidentReferenceCount.incrementOnceName = true :=
  isHelper_of_name _ "fir_inc_once" rfl (by decide) (by decide)

private theorem isHelper_decrementOnceName :
    isHelper ResidentRelease.decrementOnceName = true :=
  isHelper_of_name _ "fir_dec_once" rfl (by decide) (by decide)

private theorem isHelper_allocateEmptyName :
    isHelper ResidentArray.allocateEmptyName = true :=
  isHelper_of_name _ "fir_array_allocate_empty" rfl (by decide) (by decide)

private theorem isHelper_swapElementsName :
    isHelper ResidentArray.swapElementsName = true :=
  isHelper_of_name _ "fir_array_swap_elements" rfl (by decide) (by decide)

private theorem arrayExtName_eq (b res : String)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hB : ("Array." ++ b).toByteArray.data.toList.all (fun x => x.toNat < 128) = true)
    (hR : "fir_ext_" ++ String.ofList
        ((("Array." ++ b).toByteArray.data.toList.map fun x => Char.ofNat x.toNat).map
          fun c => if c == '.' then '_' else c) = res) :
    ResidentArray.externalName (Name.str (Name.str .anonymous "Array") b) = Name.mkSimple res :=
  extName_from_bytes (Name.str (Name.str .anonymous "Array") b) ("Array." ++ b) res
    (name_toString_2 "Array" b (by decide) (by decide) (by decide) hbP hbF hbR) hB hR

theorem extName_emptyWithCapacity :
    ResidentArray.externalName ``Array.emptyWithCapacity = `fir_ext_Array_emptyWithCapacity :=
  arrayExtName_eq "emptyWithCapacity" "fir_ext_Array_emptyWithCapacity"
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extName_mkEmpty :
    ResidentArray.externalName ``Array.mkEmpty = `fir_ext_Array_mkEmpty :=
  arrayExtName_eq "mkEmpty" "fir_ext_Array_mkEmpty"
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extName_push :
    ResidentArray.externalName ``Array.push = `fir_ext_Array_push :=
  arrayExtName_eq "push" "fir_ext_Array_push"
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extName_pop :
    ResidentArray.externalName ``Array.pop = `fir_ext_Array_pop :=
  arrayExtName_eq "pop" "fir_ext_Array_pop"
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extName_uset :
    ResidentArray.externalName ``Array.uset = `fir_ext_Array_uset :=
  arrayExtName_eq "uset" "fir_ext_Array_uset"
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extName_set :
    ResidentArray.externalName ``Array.set = `fir_ext_Array_set :=
  arrayExtName_eq "set" "fir_ext_Array_set"
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extName_setBang :
    ResidentArray.externalName ``Array.set! = `fir_ext_Array_set! :=
  arrayExtName_eq "set!" "fir_ext_Array_set!"
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extName_swap :
    ResidentArray.externalName ``Array.swap = `fir_ext_Array_swap :=
  arrayExtName_eq "swap" "fir_ext_Array_swap"
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem helper_name_free_checks {f : Fir.Wasm.Function} {s : String}
    (hName : f.name = .str .anonymous s)
    (hPref : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !([
      `fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (.str .anonymous s) = true)
    (h1 : Name.str .anonymous s ≠ ResidentAllocator.rewindName)
    (h2 : Name.str .anonymous s ≠ ResidentPanicReport.appendBoundsName)
    (h3 : (([`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] : List Name).all
      fun g => g != .str .anonymous s) = true) :
    isHelper f.name = true ∧ Free f.name :=
  ⟨isHelper_of_name f.name s hName hPref hNotNum, free_of_name f.name s hName h1 h2 h3⟩

private theorem noSelfTail_of_name_ne {f : Fir.Wasm.Function}
    (hCalls : Calls (fun n => n ≠ f.name) f.body) :
    containsDirectSelfTailCall f f.body = false :=
  noSelfTail_of_callsNe f.body hCalls

theorem allocateEmptyFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentAllocator.allocateName)
      allocateEmptyFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls allocateEmptyFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentAllocator.allocateName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem allocateEmptyFn_invariants : ReadHelperInvariants allocateEmptyFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := allocateEmptyFn) (s := "fir_array_allocate_empty")
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateName) _ allocateEmptyFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by rcases hn with rfl | rfl <;> decide) _
        allocateEmptyFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem swapElementsFn_callees :
    Calls (fun _ => False) swapElementsFn.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ hn => by
    have hL : declCalls swapElementsFn.body = [] := by decide +kernel
    rw [hL] at hn; cases hn)

theorem swapElementsFn_invariants : ReadHelperInvariants swapElementsFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := swapElementsFn) (s := "fir_array_swap_elements")
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun _ h => h.elim) _ swapElementsFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun _ h => h.elim) _ swapElementsFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem emptyWithCapacityFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentArray.allocateEmptyName)
      emptyWithCapacityFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls emptyWithCapacityFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentArray.allocateEmptyName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem emptyWithCapacityFn_invariants : ReadHelperInvariants emptyWithCapacityFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := emptyWithCapacityFn)
    (s := "fir_ext_Array_emptyWithCapacity")
    extName_emptyWithCapacity (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateEmptyName) _ emptyWithCapacityFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        show n ≠ emptyWithCapacityFn.name; rw [show emptyWithCapacityFn.name = `fir_ext_Array_emptyWithCapacity from extName_emptyWithCapacity]
        rcases hn with rfl | rfl <;> decide) _ emptyWithCapacityFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem mkEmptyFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentArray.allocateEmptyName)
      mkEmptyFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls mkEmptyFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentArray.allocateEmptyName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem mkEmptyFn_invariants : ReadHelperInvariants mkEmptyFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := mkEmptyFn)
    (s := "fir_ext_Array_mkEmpty")
    extName_mkEmpty (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateEmptyName) _ mkEmptyFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        show n ≠ mkEmptyFn.name; rw [show mkEmptyFn.name = `fir_ext_Array_mkEmpty from extName_mkEmpty]
        rcases hn with rfl | rfl <;> decide) _ mkEmptyFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem pushTrustedFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentAllocator.allocateName ∨
      n = ResidentAllocator.recycleName ∨ n = ResidentReferenceCount.incrementOnceName)
      pushTrustedFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls pushTrustedFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentAllocator.allocateName ||
        x == ResidentAllocator.recycleName || x == ResidentReferenceCount.incrementOnceName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem pushTrustedFn_invariants : ReadHelperInvariants pushTrustedFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := pushTrustedFn)
    (s := "fir_ext_Array_push")
    extName_push (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl | rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateName
      · exact isHelper_recycleName
      · exact isHelper_incrementOnceName) _ pushTrustedFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        show n ≠ pushTrustedFn.name; rw [show pushTrustedFn.name = `fir_ext_Array_push from extName_push]
        rcases hn with rfl | rfl | rfl | rfl <;> decide) _ pushTrustedFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem popTrustedFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentAllocator.allocateName ∨
      n = ResidentReferenceCount.incrementOnceName ∨ n = ResidentRelease.decrementOnceName)
      popTrustedFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls popTrustedFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentAllocator.allocateName ||
        x == ResidentReferenceCount.incrementOnceName || x == ResidentRelease.decrementOnceName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem popTrustedFn_invariants : ReadHelperInvariants popTrustedFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := popTrustedFn)
    (s := "fir_ext_Array_pop")
    extName_pop (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl | rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateName
      · exact isHelper_incrementOnceName
      · exact isHelper_decrementOnceName) _ popTrustedFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        show n ≠ popTrustedFn.name; rw [show popTrustedFn.name = `fir_ext_Array_pop from extName_pop]
        rcases hn with rfl | rfl | rfl | rfl <;> decide) _ popTrustedFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem usetTrustedFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentAllocator.allocateName ∨
      n = ResidentReferenceCount.incrementOnceName ∨ n = ResidentRelease.decrementOnceName)
      usetTrustedFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls usetTrustedFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentAllocator.allocateName ||
        x == ResidentReferenceCount.incrementOnceName || x == ResidentRelease.decrementOnceName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem usetTrustedFn_invariants : ReadHelperInvariants usetTrustedFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := usetTrustedFn)
    (s := "fir_ext_Array_uset")
    extName_uset (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl | rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateName
      · exact isHelper_incrementOnceName
      · exact isHelper_decrementOnceName) _ usetTrustedFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        show n ≠ usetTrustedFn.name; rw [show usetTrustedFn.name = `fir_ext_Array_uset from extName_uset]
        rcases hn with rfl | rfl | rfl | rfl <;> decide) _ usetTrustedFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem setTrustedFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentAllocator.allocateName ∨
      n = ResidentReferenceCount.incrementOnceName ∨ n = ResidentRelease.decrementOnceName)
      setTrustedFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls setTrustedFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentAllocator.allocateName ||
        x == ResidentReferenceCount.incrementOnceName || x == ResidentRelease.decrementOnceName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem setTrustedFn_invariants : ReadHelperInvariants setTrustedFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := setTrustedFn)
    (s := "fir_ext_Array_set")
    extName_set (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl | rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateName
      · exact isHelper_incrementOnceName
      · exact isHelper_decrementOnceName) _ setTrustedFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        show n ≠ setTrustedFn.name; rw [show setTrustedFn.name = `fir_ext_Array_set from extName_set]
        rcases hn with rfl | rfl | rfl | rfl <;> decide) _ setTrustedFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

theorem setBangTrustedFn_callees :
    Calls (fun n => n = ResidentAllocator.oomTrapName ∨ n = ResidentAllocator.allocateName ∨
      n = ResidentReferenceCount.incrementOnceName ∨ n = ResidentRelease.decrementOnceName)
      setBangTrustedFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls setBangTrustedFn.body).all
      (fun x => x == ResidentAllocator.oomTrapName || x == ResidentAllocator.allocateName ||
        x == ResidentReferenceCount.incrementOnceName || x == ResidentRelease.decrementOnceName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- `setBangTrustedFn` satisfies `Still`, `Settled`, `isHelper`, and non-empty body
(note `Free` intentionally does not hold because `ResidentPanicReport` may rewrite it
to `trustedReportingSetBangFunction report`). -/
theorem setBangTrustedFn_settled :
    Still setBangTrustedFn.body ∧ Settled setBangTrustedFn ∧
    isHelper setBangTrustedFn.name = true ∧ setBangTrustedFn.body ≠ [] := by
  have hName : setBangTrustedFn.name = `fir_ext_Array_set! := extName_setBang
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨by rw [hName]; decide, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl | rfl | rfl
      · exact isHelper_oomTrapName
      · exact isHelper_allocateName
      · exact isHelper_incrementOnceName
      · exact isHelper_decrementOnceName) _ setBangTrustedFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        rw [hName]; rcases hn with rfl | rfl | rfl | rfl <;> decide) _
        setBangTrustedFn_callees)⟩,
    isHelper_of_name _ "fir_ext_Array_set!" hName (by decide) (by decide), by intro h; cases h⟩

theorem swapTrustedFn_callees :
    Calls (fun n => n = ResidentArray.swapElementsName ∨ n = ResidentAllocator.oomTrapName ∨
      n = ResidentAllocator.allocateName ∨ n = ResidentReferenceCount.incrementOnceName)
      swapTrustedFn.body := by
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : (declCalls swapTrustedFn.body).all
      (fun x => x == ResidentArray.swapElementsName || x == ResidentAllocator.oomTrapName ||
        x == ResidentAllocator.allocateName || x == ResidentReferenceCount.incrementOnceName) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hL n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem swapTrustedFn_invariants : ReadHelperInvariants swapTrustedFn := by
  have ⟨hH, hF⟩ := helper_name_free_checks (f := swapTrustedFn)
    (s := "fir_ext_Array_swap")
    extName_swap (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hF.1, Calls.imp (fun n hn => by
      rcases hn with rfl | rfl | rfl | rfl
      · exact isHelper_swapElementsName
      · exact isHelper_oomTrapName
      · exact isHelper_allocateName
      · exact isHelper_incrementOnceName) _ swapTrustedFn_callees,
      noSelfTail_of_name_ne (Calls.imp (fun n hn => by
        show n ≠ swapTrustedFn.name; rw [show swapTrustedFn.name = `fir_ext_Array_swap from extName_swap]
        rcases hn with rfl | rfl | rfl | rfl <;> decide) _ swapTrustedFn_callees)⟩,
    hH, hF, by intro h; cases h⟩

/-- Every `ResidentArray`-owned helper for any out-of-line `Array` write op or `Array.set`
satisfies full `ReadHelperInvariants` (`Still`, `Settled`, `isHelper`, `Free`, `body ≠ []`). -/
theorem arrayWriteOwnHelpers_invariants {n : Name}
    (hDecl : ArrayWriteOutOfLineDecl n ∨ n = ``Array.set) :
    ∀ f ∈ arrayWriteOwnHelpers n, ReadHelperInvariants f := by
  rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  · intro f hf
    change f ∈ [emptyWithCapacityFn, allocateEmptyFn] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact emptyWithCapacityFn_invariants
    · exact allocateEmptyFn_invariants
  · intro f hf
    change f ∈ [mkEmptyFn, allocateEmptyFn] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact mkEmptyFn_invariants
    · exact allocateEmptyFn_invariants
  · intro f hf
    change f ∈ [pushTrustedFn] at hf
    rw [List.mem_singleton.mp hf]; exact pushTrustedFn_invariants
  · intro f hf
    change f ∈ [usetTrustedFn] at hf
    rw [List.mem_singleton.mp hf]; exact usetTrustedFn_invariants
  · intro f hf
    change f ∈ [popTrustedFn] at hf
    rw [List.mem_singleton.mp hf]; exact popTrustedFn_invariants
  · intro f hf
    change f ∈ [swapTrustedFn, swapElementsFn] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact swapTrustedFn_invariants
    · exact swapElementsFn_invariants
  · intro f hf
    change f ∈ [setTrustedFn] at hf
    rw [List.mem_singleton.mp hf]; exact setTrustedFn_invariants

/-- **Structural release-order theorem (`FIR-BUG-wasm-none-array-trusted-set-callsite-release-order`):**
`trustedSetCallSiteRewrite` emits `ResidentRelease.checkedDecrementLocal` *before*
`storeObjectWord` on its inline exclusive fast path, matching Lean 4's `lean_array_uset`
and the cold helper `setTrustedFn`. -/
theorem trustedSetCallSiteRewrite_dec_before_store :
    ∃ pre mid post,
      trustedSetCallSiteRewrite.body = pre ++ [
        .ifElse
          (mid ++ ResidentRelease.checkedDecrementLocal inlineSetElementLocal ++
            ResidentArray.storeObjectWord inlineSetCursorLocal inlineSetValueLocal ++
            [.localGet inlineSetArrayLocal, .localSet inlineSetResultLocal])
          post,
        .localGet inlineSetResultLocal] := by
  refine ⟨trustedSetCallSiteRewrite.body.take 9,
    match trustedSetCallSiteRewrite.body[9]? with
    | some (Fir.Wasm.Instruction.ifElse t _) => t.take 23
    | _ => [],
    match trustedSetCallSiteRewrite.body[9]? with
    | some (Fir.Wasm.Instruction.ifElse _ e) => e
    | _ => [],
    rfl⟩

/-- **Structural release-order theorem (`FIR-BUG-wasm-none-array-trusted-set-callsite-release-order`):**
`trustedSetBangCallSiteRewrite` likewise emits `ResidentRelease.checkedDecrementLocal`
*before* `storeObjectWord` on its inline exclusive fast path. -/
theorem trustedSetBangCallSiteRewrite_dec_before_store :
    ∃ pre mid post,
      trustedSetBangCallSiteRewrite.body = pre ++ [
        .ifElse
          (mid ++ ResidentRelease.checkedDecrementLocal inlineSetBangElementLocal ++
            ResidentArray.storeObjectWord inlineSetBangCursorLocal inlineSetBangValueLocal ++
            [.localGet inlineSetBangArrayLocal, .localSet inlineSetBangResultLocal])
          post,
        .localGet inlineSetBangResultLocal] := by
  refine ⟨trustedSetBangCallSiteRewrite.body.take 12,
    match trustedSetBangCallSiteRewrite.body[12]? with
    | some (Fir.Wasm.Instruction.ifElse t _) => t.take 19
    | _ => [],
    match trustedSetBangCallSiteRewrite.body[12]? with
    | some (Fir.Wasm.Instruction.ifElse _ e) => e
    | _ => [],
    rfl⟩

end StructuralInvariants

/-! ## Section 2: Linker Step Placement (`Slots`, `Has`, `Kept`) -/

section LinkerPlacement

open private callSite_slots_id not_contains_of_not_mem
  not_contains_filter
  getTag_slots_id isShared_slots_id getObjTagNat_slots_id readProj_slots_id
  closureProj_slots_id closureMatch_slots_id allocator_slots_id constructors_slots_id
  literals_slots_id partialApps_slots_id setters_slots_id tagSetters_slots_id
  inc_slots_id releases_slots_id scalarBox_slots_id numericStrict_slots_id
  numericAvailable_slots_id bigNumeric_slots_id natArith_slots_id fixedWidth_slots_id
  hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id natModStrict_slots_id
  natModAvailable_slots_id natShift_slots_id platform_slots_id usize_slots_id
  string_selected_slots byteArray_selected_slots
  from FirTalos.Binary.LinkerStringRead

private theorem callTarget_ne_of_beq_false {a b : CallTarget} (h : (a == b) = false) : a ≠ b :=
  fun hEq => by subst hEq; simp at h

private def selectedHelperNames (ds : Array Name) : Array Name :=
  let needsEmpty := ds.contains `Array.emptyWithCapacity ||
    ds.contains `Array.mkEmpty || ds.contains `Array.mk
  let needsListCons := ds.contains `Array.toList
  let needsSwap := ds.contains `Array.swap
  let names := ds.map ResidentArray.externalName
  let names := if needsEmpty then #[ResidentArray.allocateEmptyName] ++ names else names
  let names := if needsListCons then #[ResidentArray.allocateListConsName] ++ names else names
  if needsSwap then names.push ResidentArray.swapElementsName else names

private theorem except_mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {e : Except ε₁ α} {a : α}
    (h : e.mapError f = .ok a) : e = .ok a := by
  cases e with
  | error _ => cases h
  | ok _ => cases h; rfl

private theorem internalizeSelected_trusted_decomp (x : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out =>
      ∃ fs,
        ResidentCallSite.rewriteModuleFunctions
          (ResidentArray.trustedCallSiteRewrites.filter fun rewrite =>
            match rewrite.target with
            | .declaration declaration => ds.contains declaration
            | .runtime _ => false) x = .ok fs ∧
        out.functions =
          (fs.map fun function =>
            { function with body := function.body.map (rewriteInstruction ds) }) ++
          ((functionsFor trustedCalls).filter fun function =>
            (selectedHelperNames ds).contains function.name))
      (internalizeSelected x ds trustedCalls false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  generalize functionsFor trustedCalls = arrFns
  post
  all_goals
    exact ⟨_, except_mapError_ok (by assumption), by simp only [selectedHelperNames, *]; rfl⟩

private theorem array_selected_slots {n : Name}
    (hNoCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n)
    (x : Fir.Wasm.Module) (ds : Array Name) (out : Fir.Wasm.Module)
    (ok : internalizeSelected x ds trustedCalls false = .ok out) :
    Slots n (if ds.contains n then ResidentArray.externalName n else n) x.functions out.functions ∧
    (∀ f ∈ functionsFor trustedCalls,
      (selectedHelperNames ds).contains f.name = true → f ∈ out.functions) := by
  obtain ⟨fs, hRW, hOutFns⟩ := internalizeSelected_trusted_decomp x ds out ok
  constructor
  · have hCS : Slots n n x.functions fs :=
      callSite_slots_id (fun y hy =>
        hNoCS y (Array.mem_toList_iff.mpr (Array.mem_filter.mp hy).1)) hRW
    have hMap : Slots n (if ds.contains n then ResidentArray.externalName n else n)
        fs (fs.map fun function =>
          { function with body := function.body.map (rewriteInstruction ds) }) :=
      Slots.map fun f => Slot.map (φ := rewriteInstruction ds)
        (Rewriter.mapCalls _ _).block (by rw [rewriteInstruction, Instruction.mapCalls]) f
    have hTrans := hCS.trans hMap
    intro i f hAt
    obtain ⟨g, hGAt, hSlot⟩ := hTrans i f hAt
    refine ⟨g, ?_, hSlot⟩
    rw [hOutFns, Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hGAt).1]
    exact hGAt
  · intro f hMem hNameC
    rw [hOutFns]
    exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, hNameC⟩)

private theorem mem_selectedHelperNames_of_mem {ds : Array Name} {n : Name}
    (hC : ds.contains n = true) :
    (selectedHelperNames ds).contains (ResidentArray.externalName n) = true := by
  have hMem : n ∈ ds := Array.mem_of_contains_eq_true hC
  have hInBase : ResidentArray.externalName n ∈ ds.map ResidentArray.externalName :=
    Array.mem_map_of_mem hMem
  apply Array.contains_iff_exists_mem_beq.mpr
  refine ⟨ResidentArray.externalName n, ?_, beq_self_eq_true _⟩
  unfold selectedHelperNames
  dsimp only
  have h1 : ResidentArray.externalName n ∈
      (if (ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty || ds.contains `Array.mk) = true
        then #[ResidentArray.allocateEmptyName] ++ ds.map ResidentArray.externalName
        else ds.map ResidentArray.externalName) := by
    split
    · exact Array.mem_append_right _ hInBase
    · exact hInBase
  set a1 := (if (ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty || ds.contains `Array.mk) = true
    then #[ResidentArray.allocateEmptyName] ++ ds.map ResidentArray.externalName
    else ds.map ResidentArray.externalName)
  have h2 : ResidentArray.externalName n ∈
      (if ds.contains `Array.toList = true
        then #[ResidentArray.allocateListConsName] ++ a1
        else a1) := by
    split
    · exact Array.mem_append_right _ h1
    · exact h1
  set a2 := (if ds.contains `Array.toList = true
    then #[ResidentArray.allocateListConsName] ++ a1
    else a1)
  split
  · exact Array.mem_push_of_mem _ h2
  · exact h2

private theorem mem_selectedHelperNames_allocateEmpty {ds : Array Name}
    (hE : ds.contains `Array.emptyWithCapacity = true ∨ ds.contains `Array.mkEmpty = true) :
    (selectedHelperNames ds).contains ResidentArray.allocateEmptyName = true := by
  have hNeed : (ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty ||
      ds.contains `Array.mk) = true := by
    rcases hE with h | h
    · rw [h]; rfl
    · rw [h]; simp
  apply Array.contains_iff_exists_mem_beq.mpr
  refine ⟨ResidentArray.allocateEmptyName, ?_, beq_self_eq_true _⟩
  unfold selectedHelperNames
  dsimp only
  rw [ite_eq_left hNeed]
  have h1 : ResidentArray.allocateEmptyName ∈
      #[ResidentArray.allocateEmptyName] ++ ds.map ResidentArray.externalName :=
    Array.mem_append_left _ (by simp)
  set a1 := #[ResidentArray.allocateEmptyName] ++ ds.map ResidentArray.externalName
  have h2 : ResidentArray.allocateEmptyName ∈
      (if ds.contains `Array.toList = true then #[ResidentArray.allocateListConsName] ++ a1 else a1) := by
    split
    · exact Array.mem_append_right _ h1
    · exact h1
  split
  · exact Array.mem_push_of_mem _ h2
  · exact h2

private theorem mem_selectedHelperNames_swapElements {ds : Array Name}
    (hS : ds.contains `Array.swap = true) :
    (selectedHelperNames ds).contains ResidentArray.swapElementsName = true := by
  apply Array.contains_iff_exists_mem_beq.mpr
  refine ⟨ResidentArray.swapElementsName, ?_, beq_self_eq_true _⟩
  unfold selectedHelperNames
  dsimp only
  rw [ite_eq_left hS]
  exact Array.mem_push_self

/-- **Out-of-line `.arraysTrustedAvailable` placement theorem:**
For every `ArrayWriteOutOfLineDecl n` (`emptyWithCapacity`, `mkEmpty`, `push`, `uset`, `pop`, `swap`),
running `.arraysTrustedAvailable` either leaves `n`'s probe slots untouched (when `n` is not imported)
or rewrites `n`'s probe slots to `ResidentArray.externalName n` AND installs every helper in
`arrayWriteOwnHelpers n` into `out.functions`. -/
theorem arraysTrustedAvailable_outOfLine_installs {n : Name}
    (hDecl : ArrayWriteOutOfLineDecl n)
    {m out : Fir.Wasm.Module}
    (ok : applyStep false .arraysTrustedAvailable m = .ok out) :
    (Slots n n m.functions out.functions ∧ m.imports.any (·.declaration? == some n) = false) ∨
    (Slots n (ResidentArray.externalName n) m.functions out.functions ∧
      Has out.functions (arrayWriteOwnHelpers n)) := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  unfold ResidentArray.internalizeAvailableTrusted at ok'
  set ds := ResidentArray.availableExternalDeclarations.filter
    (fun declaration => m.imports.any (·.declaration? == some declaration))
  have hNoCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      (rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  obtain ⟨hSl, hFns⟩ := array_selected_slots hNoCS m ds out ok'
  cases hC : ds.contains n with
  | false =>
      rw [ite_eq_right (by rw [hC]; decide)] at hSl
      refine .inl ⟨hSl, ?_⟩
      have avail : n ∈ ResidentArray.availableExternalDeclarations := by
        rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      cases used : m.imports.any (·.declaration? == some n) with
      | false => rfl
      | true =>
        have selected : ds.contains n = true :=
          Array.contains_iff_exists_mem_beq.mpr
            ⟨n, Array.mem_filter.mpr ⟨avail, used⟩, beq_self_eq_true n⟩
        rw [selected] at hC
        cases hC
  | true =>
      rw [ite_eq_left hC] at hSl
      refine Or.inr ⟨hSl, ?_⟩
      intro f hf
      have hOwn := mem_selectedHelperNames_of_mem hC
      rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl
      · change f ∈ [emptyWithCapacityFn, allocateEmptyFn] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact ⟨emptyWithCapacityFn, hFns emptyWithCapacityFn
            (by simp [functionsFor, emptyWithCapacityFn]) hOwn, .refl _⟩
        · exact ⟨allocateEmptyFn, hFns allocateEmptyFn
            (by simp [functionsFor, allocateEmptyFn])
            (mem_selectedHelperNames_allocateEmpty (.inl hC)), .refl _⟩
      · change f ∈ [mkEmptyFn, allocateEmptyFn] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact ⟨mkEmptyFn, hFns mkEmptyFn (by simp [functionsFor, mkEmptyFn]) hOwn, .refl _⟩
        · exact ⟨allocateEmptyFn, hFns allocateEmptyFn
            (by simp [functionsFor, allocateEmptyFn])
            (mem_selectedHelperNames_allocateEmpty (.inr hC)), .refl _⟩
      · change f ∈ [pushTrustedFn] at hf
        rw [List.mem_singleton.mp hf]
        exact ⟨pushTrustedFn, hFns pushTrustedFn
          (by simp [functionsFor, pushTrustedFn, trustedCalls]) hOwn, .refl _⟩
      · change f ∈ [usetTrustedFn] at hf
        rw [List.mem_singleton.mp hf]
        exact ⟨usetTrustedFn, hFns usetTrustedFn
          (by simp [functionsFor, usetTrustedFn, ResidentArray.trustedUsetFunction, trustedCalls]) hOwn, .refl _⟩
      · change f ∈ [popTrustedFn] at hf
        rw [List.mem_singleton.mp hf]
        exact ⟨popTrustedFn, hFns popTrustedFn
          (by simp [functionsFor, popTrustedFn, trustedCalls]) hOwn, .refl _⟩
      · change f ∈ [swapTrustedFn, swapElementsFn] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact ⟨swapTrustedFn, hFns swapTrustedFn
            (by simp [functionsFor, swapTrustedFn, trustedCalls]) hOwn, .refl _⟩
        · exact ⟨swapElementsFn, hFns swapElementsFn
            (by simp [functionsFor, swapElementsFn])
            (mem_selectedHelperNames_swapElements hC), .refl _⟩

/-- **Cold helper shipping for inline-cold `Array.set` and `Array.set!`:**
Whenever `Array.set` (resp. `Array.set!`) is imported in `m` and `.arraysTrustedAvailable`
succeeds, its cold helper `setTrustedFn` (resp. `setBangTrustedFn`) is installed in `out.functions`. -/
theorem arraysTrustedAvailable_inlineCold_helpers_installed {n : Name}
    (hDecl : ArrayWriteInlineColdDecl n)
    {m out : Fir.Wasm.Module}
    (hImp : m.imports.any (·.declaration? == some n) = true)
    (ok : applyStep false .arraysTrustedAvailable m = .ok out) :
    Has out.functions [arrayWriteHelper n] := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  unfold ResidentArray.internalizeAvailableTrusted at ok'
  set ds := ResidentArray.availableExternalDeclarations.filter
    (fun declaration => m.imports.any (·.declaration? == some declaration))
  have hInAv : n ∈ ResidentArray.availableExternalDeclarations := by
    rcases hDecl with rfl | rfl <;> decide +kernel
  have hInDs : ds.contains n = true :=
    Array.contains_iff_exists_mem_beq.mpr ⟨n, Array.mem_filter.mpr ⟨hInAv, hImp⟩, beq_self_eq_true n⟩
  have hOwn := mem_selectedHelperNames_of_mem hInDs
  obtain ⟨fs, _, hOutFns⟩ := internalizeSelected_trusted_decomp m ds out ok'
  intro f hf
  rw [List.mem_singleton.mp hf]
  rcases hDecl with rfl | rfl
  · change ∃ g ∈ out.functions, Same setTrustedFn g
    exact ⟨setTrustedFn, by
      rw [hOutFns]
      exact Array.mem_append_right _ (Array.mem_filter.mpr
        ⟨by simp [functionsFor, setTrustedFn, ResidentArray.trustedSetFunction, trustedCalls], hOwn⟩),
      .refl _⟩
  · change ∃ g ∈ out.functions, Same setBangTrustedFn g
    exact ⟨setBangTrustedFn, by
      rw [hOutFns]
      exact Array.mem_append_right _ (Array.mem_filter.mpr
        ⟨by simp [functionsFor, setBangTrustedFn, ResidentArray.trustedSetBangFunction, trustedCalls], hOwn⟩),
      .refl _⟩

/-- Every non-Array, non-cache, non-tail `ResidentLinker.Step` preserves probe slots
`Slots n n` for every `ArrayWriteDecl n`. -/
theorem arrayWrite_other_step_slots_id {n : Name} (hDecl : ArrayWriteDecl n)
    {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoArr1 : s ≠ .arraysStrict)
    (hNoArr2 : s ≠ .arraysTrustedStrict)
    (hNoArr3 : s ≠ .arraysAvailable)
    (hNoArr4 : s ≠ .arraysTrustedAvailable)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions := by
  have hNonFlat : ∀ str : String, n ≠ .str .anonymous str := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> (intro _ h; cases h)
  have hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotNum : n ∉ ResidentNumeric.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotArith : n ∉ ResidentNatArithmetic.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotFW : n ∉ ResidentFixedWidth.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotHash : n ∉ ResidentHash.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotName : n ≠ ResidentName.declaration := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotFall : n ∉ ResidentFallback.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotFloat : n ∉ ResidentFloat.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotMod : n ≠ ResidentNatMod.declaration := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotShiftR : n ≠ ResidentNatShift.declaration := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotLog2 : n ≠ ResidentNatShift.log2Declaration := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotPlat : n ≠ ResidentPlatform.declaration := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotUSize : n ∉ ResidentUSize.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotStr : n ∉ ResidentString.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotStrAv : n ∉ ResidentString.availableExternalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hNotBA : n ∉ ResidentByteArray.externalDeclarations.toList := by
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
  have hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentRuntime.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
      exact callTarget_ne_of_beq_false (by decide +kernel)
  have hArithCS : ∀ x ∈ ResidentNatArithmetic.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentNatArithmetic.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      (rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentNatShift.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
      exact callTarget_ne_of_beq_false (by decide +kernel)
  have hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentUSize.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      (rcases hDecl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hPost : Post (fun y => Slots n n m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case arraysStrict => exact absurd rfl hNoArr1
    case arraysTrustedStrict => exact absurd rfl hNoArr2
    case arraysAvailable => exact absurd rfl hNoArr3
    case arraysTrustedAvailable => exact absurd rfl hNoArr4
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
    case numericStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id hNotNum m)
    case numericAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id hNotNum m)
    case bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id hNonFlat m)
    case natArithmeticAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natArith_slots_id hNotArith hArithCS m)
    case fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id hNotFW m)
    case hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id hNotHash m)
    case nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id hNotName m)
    case fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id hNotFall m)
    case fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id hNotFall m)
    case floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id hNotFloat m)
    case floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id hNotFloat m)
    case natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id hNotMod m)
    case natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id hNotMod m)
    case natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id hNotShiftR hNotLog2 hShiftCS m)
    case platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id hNotPlat m)
    case usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id hNotUSize hUSizeCS m)
    case stringOperations =>
      intro y ok'
      have hSl := string_selected_slots hNotBox m ResidentString.externalDeclarations y (CompiledAbi.mapError_ok ok')
      rw [not_contains_of_not_mem hNotStr] at hSl
      exact hSl
    case stringOperationsAvailable =>
      intro y ok'
      have ok'' := CompiledAbi.mapError_ok ok'
      unfold ResidentString.internalizeAvailable at ok''
      dsimp only at ok''
      split at ok''
      · cases ok''; exact .refl _ _
      · have hSl := string_selected_slots hNotBox m
          (ResidentString.availableExternalDeclarations.filter fun d => m.imports.any (·.declaration? == some d))
          y ok''
        rw [not_contains_filter hNotStrAv] at hSl
        exact hSl
    case byteArraysAvailable =>
      intro y ok'
      have ok'' := CompiledAbi.mapError_ok ok'
      unfold ResidentByteArray.internalizeAvailable at ok''
      dsimp only at ok''
      split at ok''
      · cases ok''; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        split at ok''
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok''
          cases hPure
          have hSl := byteArray_selected_slots (n := n) m ds _ y hSelOk
          rw [not_contains_filter hNotBA] at hSl
          exact hSl
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok''
          have hMidSlots := scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
            (CompiledAbi.mapError_ok hMid)
          have hSl := byteArray_selected_slots (n := n) mid ds _ y hSelOk
          rw [not_contains_filter hNotBA] at hSl
          exact hMidSlots.trans hSl
    case byteArraysTrustedAvailable =>
      intro y ok'
      have ok'' := CompiledAbi.mapError_ok ok'
      unfold ResidentByteArray.internalizeAvailableTrusted at ok''
      dsimp only at ok''
      split at ok''
      · cases ok''; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        split at ok''
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok''
          cases hPure
          have hSl := byteArray_selected_slots (n := n) m ds _ y hSelOk
          rw [not_contains_filter hNotBA] at hSl
          exact hSl
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok''
          have hMidSlots := scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
            (CompiledAbi.mapError_ok hMid)
          have hSl := byteArray_selected_slots (n := n) mid ds _ y hSelOk
          rw [not_contains_filter hNotBA] at hSl
          exact hMidSlots.trans hSl
  exact hPost out ok

/-- Any installed `Array` write helpers (satisfying `ReadHelperInvariants`) stay intact (`Has`)
across ANY sequence of `ResidentLinker.Step` values. -/
theorem arrayWriteHelpers_stay_steps {fs : List Fir.Wasm.Function}
    (hInv : ∀ f ∈ fs, ReadHelperInvariants f)
    {xs : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (has : Has m.functions fs)
    (ok : applySteps false xs m = .ok out) :
    Has out.functions fs :=
  readHelpers_stay_steps hInv has ok

/-- Any installed `Array` write helper list satisfying `ReadHelperInvariants`
passes through both `ResidentDeadCode.pruneToExports` and
`ResidentPanicReport.installBounds` + `reserveRange` as `Kept`. -/
theorem arrayWriteHelpers_kept_prune_and_report
    {m pruned out : Fir.Wasm.Module} {exports : Array Name}
    {d : ResidentPanicReport.Descriptor} {fs : List Fir.Wasm.Function}
    (hInv : ∀ f ∈ fs, ReadHelperInvariants f)
    (has : Has m.functions fs)
    (hPrune : ResidentDeadCode.pruneToExports m exports false = .ok pruned)
    (hRep : ResidentPanicReport.reserveRange d
      (ResidentPanicReport.installBounds d pruned) = .ok out) :
    Kept out.functions fs :=
  kept_of_panic_report
    (kept_of_prune_still has (fun f hf => (hInv f hf).still) hPrune)
    (fun f hf => (hInv f hf).free) hRep

/-- `closedApplicationAvailablePolicy` never schedules `.arraysStrict`,
`.arraysTrustedStrict`, or `.arraysAvailable` (only `.arraysTrustedAvailable`). -/
theorem closedApplicationAvailablePolicy_no_other_array_steps
    (m : Fir.Wasm.Module) (exports : Array Name) :
    .arraysStrict ∉ (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList ∧
    .arraysTrustedStrict ∉ (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList ∧
    .arraysAvailable ∉ (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList := by
  have hMem : ∀ s, s ∈ (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList →
      s ∈ ResidentLinker.commonSteps.toList ∨
      s ∈ ResidentLinker.closedApplicationFamilySteps.toList := by
    intro s hs
    change s ∈ (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).toList at hs
    rw [Array.toList_append, List.mem_append] at hs
    rcases hs with hC | hF
    · left
      exact Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
    · exact Or.inr hF
  have hNoCommon : ResidentLinker.commonSteps.toList.all (fun s =>
      s != .arraysStrict && s != .arraysTrustedStrict && s != .arraysAvailable) = true := by
    decide
  have hNoFamily : ResidentLinker.closedApplicationFamilySteps.toList.all (fun s =>
      s != .arraysStrict && s != .arraysTrustedStrict && s != .arraysAvailable) = true := by
    decide
  have hBad : ∀ (s : ResidentLinker.Step),
      (s != .arraysStrict && s != .arraysTrustedStrict && s != .arraysAvailable) = true →
      s ≠ .arraysStrict ∧ s ≠ .arraysTrustedStrict ∧ s ≠ .arraysAvailable := by
    intro s hs
    cases s <;> first
      | exact absurd hs (by decide)
      | exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hMem _ h with hC | hF
    · exact (hBad _ (List.all_eq_true.mp hNoCommon _ hC)).1 rfl
    · exact (hBad _ (List.all_eq_true.mp hNoFamily _ hF)).1 rfl
  · rcases hMem _ h with hC | hF
    · exact (hBad _ (List.all_eq_true.mp hNoCommon _ hC)).2.1 rfl
    · exact (hBad _ (List.all_eq_true.mp hNoFamily _ hF)).2.1 rfl
  · rcases hMem _ h with hC | hF
    · exact (hBad _ (List.all_eq_true.mp hNoCommon _ hC)).2.2 rfl
    · exact (hBad _ (List.all_eq_true.mp hNoFamily _ hF)).2.2 rfl

end LinkerPlacement

/-! ## Section 3: Exact Memory & Capacity Headroom Bounds -/

section HeadroomBounds

/-- Exact byte block size allocated by `ResidentArray.allocationBytesBody` for an array
of `cap` object slots: `align8 (32 + 4 * cap)`. -/
def arrayAllocBytes (cap : Nat) : Nat :=
  align8 (headerBytes + objectSlotBytes * cap)

theorem arrayAllocBytes_aligned (cap : Nat) : arrayAllocBytes cap % 8 = 0 := by
  unfold arrayAllocBytes align8 headerBytes objectSlotBytes target
  omega

theorem arrayAllocBytes_least (cap : Nat) : headerBytes ≤ arrayAllocBytes cap := by
  unfold arrayAllocBytes align8 headerBytes objectSlotBytes target
  omega

theorem arrayAllocBytes_coversCapacity (cap : Nat) :
    headerBytes + 4 * cap ≤ arrayAllocBytes cap := by
  change 32 + 4 * cap ≤ (32 + 4 * cap + 7) / 8 * 8
  omega

/-- Exact post-state memory of `allocateEmptyFn`: install the complete Array
header, then clear the full spare-capacity and alignment tail. -/
def allocateEmptyMemory (mem : Wasm.Mem) (addr : UInt32) (cap : Nat) : Wasm.Mem :=
  ArrayTail.afterHeader
    (writeHeader32Aux2 mem addr ObjectKind.opaque.code ResidentArray.arrayMarker 0
      (UInt32.ofNat cap) (UInt32.ofNat (arrayAllocBytes cap)))
    addr (arrayAllocBytes cap)

@[simp] theorem allocateEmptyMemory_pages (mem : Wasm.Mem) (addr : UInt32) (cap : Nat) :
    (allocateEmptyMemory mem addr cap).pages = mem.pages := by
  simp [allocateEmptyMemory]

theorem allocateEmptyMemory_tail_zero {mem : Wasm.Mem} {addr : UInt32} {cap off : Nat}
    (hFits : arrayAllocBytes cap < UInt32.size)
    (hTail : headerBytes ≤ off ∧ off < arrayAllocBytes cap) :
    (allocateEmptyMemory mem addr cap).bytes (addr.toNat + off) = 0 := by
  unfold allocateEmptyMemory
  exact ArrayTail.afterHeader_tail_zero hFits hTail

theorem allocateEmptyMemory_header_preserved {mem : Wasm.Mem} {addr : UInt32} {cap x : Nat}
    (hBefore : x < addr.toNat + headerBytes) :
    (allocateEmptyMemory mem addr cap).bytes x =
      (writeHeader32Aux2 mem addr ObjectKind.opaque.code ResidentArray.arrayMarker 0
        (UInt32.ofNat cap) (UInt32.ofNat (arrayAllocBytes cap))).bytes x := by
  unfold allocateEmptyMemory
  exact ArrayTail.afterHeader_header_preserved hBefore

theorem allocateEmptyMemory_outside {mem : Wasm.Mem} {addr : UInt32} {cap x : Nat}
    (hEndFits : addr.toNat + arrayAllocBytes cap ≤ UInt32.size)
    (hOutside : x < addr.toNat ∨ addr.toNat + arrayAllocBytes cap ≤ x) :
    (allocateEmptyMemory mem addr cap).bytes x = mem.bytes x := by
  unfold allocateEmptyMemory
  rw [ArrayTail.afterHeader_outside hOutside]
  exact writeHeader32Aux2_outside mem
    (by exact Nat.le_trans (by have := arrayAllocBytes_least cap; omega) hEndFits)
    (by
      rcases hOutside with h | h
      · exact Or.inl h
      · exact Or.inr (by
          have := arrayAllocBytes_least cap
          omega))

theorem arrayAllocBytes_le (cap : Nat) : arrayAllocBytes cap ≤ headerBytes + 4 * cap + 4 := by
  change (32 + 4 * cap + 7) / 8 * 8 ≤ 32 + 4 * cap + 4
  omega

theorem arrayAllocBytes_eq_of_even (k : Nat) :
    arrayAllocBytes (2 * k) = headerBytes + 8 * k := by
  change (32 + 4 * (2 * k) + 7) / 8 * 8 = 32 + 8 * k
  omega

/-- `Array.mkEmpty cap` allocates at most `objectBytes (.array #[]) + reservedBytes`. -/
theorem mkEmpty_allocBytes_le_charge (cap : Nat) :
    arrayAllocBytes cap ≤
      objectBytes (.array #[]) + reservedBytes ``Array.mkEmpty #[.erased, .tagged cap] := by
  have hRes : reservedBytes ``Array.mkEmpty #[.erased, .tagged cap] = 4 * cap := rfl
  rw [hRes]
  change (32 + 4 * cap + 7) / 8 * 8 ≤ 32 + 8 * 0 + 16 + 4 * cap
  omega

/-- `Array.emptyWithCapacity cap` allocates at most `objectBytes (.array #[]) + reservedBytes`. -/
theorem emptyWithCapacity_allocBytes_le_charge (cap : Nat) :
    arrayAllocBytes cap ≤
      objectBytes (.array #[]) + reservedBytes ``Array.emptyWithCapacity #[.erased, .tagged cap] := by
  have hRes : reservedBytes ``Array.emptyWithCapacity #[.erased, .tagged cap] = 4 * cap := rfl
  rw [hRes]
  change (32 + 4 * cap + 7) / 8 * 8 ≤ 32 + 8 * 0 + 16 + 4 * cap
  omega

/-- `Array.push` (exclusive grow or shared copy, capacity `2 * (xs.size + 1)`) allocates at most
`objectBytes (.array (xs.push v))`. -/
theorem push_allocBytes_le_charge (xs : Array (Spec.Value .bits32)) (v : Spec.Value .bits32) :
    arrayAllocBytes (2 * (xs.size + 1)) ≤ objectBytes (.array (xs.push v)) := by
  rw [arrayAllocBytes_eq_of_even]
  simp only [objectBytes, Array.size_push]
  omega

/-- Shared copy for `Array.uset` / `Array.set` / `Array.set!` / `Array.swap` (capacity `xs.size`)
allocates at most `objectBytes (.array xs)`. -/
theorem copy_allocBytes_le_charge (xs : Array (Spec.Value .bits32)) :
    arrayAllocBytes xs.size ≤ objectBytes (.array xs) := by
  have h := arrayAllocBytes_le xs.size
  simp only [objectBytes]
  omega

/-- Shared copy for `Array.pop` (capacity `xs.pop.size`) allocates at most
`objectBytes (.array xs.pop)`. -/
theorem pop_allocBytes_le_charge (xs : Array (Spec.Value .bits32)) :
    arrayAllocBytes xs.pop.size ≤ objectBytes (.array xs.pop) :=
  copy_allocBytes_le_charge xs.pop

/-- Exact arithmetic threshold for `ResidentArray.allocationBytesBody`:
the 4 additions (`2*c`, `4*c`, `4*c + 32`, `align8`) succeed without `UInt32` overflow
iff `arrayAllocBytes cap < UInt32.size`. -/
theorem arrayAllocBytes_lt_uint32_iff (cap : Nat) :
    arrayAllocBytes cap < UInt32.size ↔ 4 * cap + 32 + (if (4 * cap + 32) % 8 = 0 then 0 else 4) < UInt32.size := by
  change (32 + 4 * cap + 7) / 8 * 8 < UInt32.size ↔ _
  split <;> omega

end HeadroomBounds

/-! ## Section 4: Concrete Wasm Execution Refinement, OOM Traps, & `StoreView` Transport -/

section ExecutionRefinement

open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Concrete.ResidentRelease (releaseHeaderMemory)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction oomTrapFunction oomFrontierMark)

/-! ### 4A. Structural Adapter (including `i64ExtendI32U` / `i32WrapI64`) & Shared WP Subprograms -/

mutual
private def adaptArrInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : Fir.Wasm.Instruction → Option Wasm.Instruction
  | .i32Const _ v => some (.const v)
  | .localGet fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
  | .globalGet i _ => some (.globalGet i)
  | .globalSet i _ => some (.globalSet i)
  | .call (.declaration n) => (calls.lookup n).map .call
  | .i32Eqz => some .eqz
  | .i32Eq => some .eq
  | .i32Ne => some .ne
  | .i32LtU => some .ltU
  | .i32GtU => some .gtU
  | .i32Add => some .add
  | .i32Sub => some .sub
  | .i32And => some .and
  | .i32ShrU => some .shrU
  | .i32Load _ off => some (.load32 off)
  | .i32Load8U _ off => some (.load8U off)
  | .i32Store _ off => some (.store32 off)
  | .i32Store8 _ off => some (.store8 off)
  | .i64Const _ v => some (.constI64 v)
  | .i64Store _ off => some (.store64 off)
  | .i64ExtendI32U _ => some .extendUI32
  | .i32WrapI64 _ => some .wrapI64
  | .block l body => (adaptArrInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (adaptArrInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match adaptArrInstrs locals calls (none :: labels) t, adaptArrInstrs locals calls (none :: labels) e with
      | some t', some e' => some (.iff 0 0 t' e')
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | .unreachable => some .unreachable
  | _ => none

private def adaptArrInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match adaptArrInstr locals calls labels i, adaptArrInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

private theorem arrLookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
      simp only [List.lookup] at h
      by_cases hk : (k == a) = true
      · simp only [hk, Option.some.injEq] at h
        have ha : k = a := eq_of_beq hk
        subst ha; subst h; exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (arrLookup_mem xs k v h)

mutual
private theorem adaptArrInstr_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (i : Fir.Wasm.Instruction) (w : Wasm.Instruction),
    adaptArrInstr (f.params.toList ++ f.locals.toList) calls L i = some w →
    FirTalos.instruction sm f L i = .ok w
  | .i32Const _ v, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .localGet fv, w, h => by
      simp only [adaptArrInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localGetObject fv, w, h => by
      simp only [adaptArrInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localSet fv, w, h => by
      simp only [adaptArrInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .globalGet i _, w, h => by cases h; unfold FirTalos.instruction; rfl
  | .globalSet i _, w, h => by cases h; unfold FirTalos.instruction; rfl
  | .call (.declaration n), w, h => by
      simp only [adaptArrInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hLk, rfl⟩ := h
      have hMem : (n, idx) ∈ calls := arrLookup_mem calls n idx hLk
      simp [FirTalos.instruction, hCalls _ hMem, pure, Except.pure]
  | .i32Eqz, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Eq, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Ne, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32LtU, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32GtU, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Add, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Sub, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32And, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32ShrU, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load8U _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store8 _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Const _ _, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Store _ _, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64ExtendI32U _, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32WrapI64 _, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .block l body, w, h => by
      simp only [adaptArrInstr, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [FirTalos.instruction, adaptArrInstrs_sound sm f calls hCalls (some l :: L) body b' hb,
        Bind.bind, Except.bind, pure, Except.pure]
  | .loop l body, w, h => by
      simp only [adaptArrInstr, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [FirTalos.instruction, adaptArrInstrs_sound sm f calls hCalls (some l :: L) body b' hb,
        Bind.bind, Except.bind, pure, Except.pure]
  | .ifElse t e, w, h => by
      simp only [adaptArrInstr] at h
      cases ht : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) t with
      | none => simp [ht] at h
      | some t' =>
        cases he : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) e with
        | none => simp [ht, he] at h
        | some e' =>
          simp only [ht, he, Option.some.injEq] at h; subst h
          simp [FirTalos.instruction,
            adaptArrInstrs_sound sm f calls hCalls (none :: L) t t' ht,
            adaptArrInstrs_sound sm f calls hCalls (none :: L) e e' he,
            Bind.bind, Except.bind, pure, Except.pure]
  | .br l, w, h => by
      simp only [adaptArrInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .ret, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .unreachable, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .f32Const _, _, h | .f64Const _, _, h | .call (.runtime _), _, h
  | .i32LtS, _, h | .i32GtS, _, h | .i32LeS, _, h | .i32LeU, _, h | .i32GeS, _, h | .i32GeU, _, h
  | .i32Clz, _, h | .i32Ctz, _, h | .i32Popcnt, _, h | .i32Mul, _, h | .i32DivS, _, h | .i32DivU, _, h
  | .i32RemS, _, h | .i32RemU, _, h | .i32Or, _, h | .i32Xor, _, h | .i32Shl, _, h | .i32ShrS, _, h
  | .i32Rotl, _, h | .i32Rotr, _, h | .i64Eqz, _, h | .i64Eq, _, h | .i64Ne, _, h | .i64LtS, _, h
  | .i64LtU, _, h | .i64GtS, _, h | .i64GtU, _, h | .i64LeS, _, h | .i64LeU, _, h | .i64GeS, _, h
  | .i64GeU, _, h | .i64Clz, _, h | .i64Ctz, _, h | .i64Popcnt, _, h | .i64Add, _, h | .i64Sub, _, h
  | .i64Mul, _, h | .i64DivS, _, h | .i64DivU, _, h | .i64RemS, _, h | .i64RemU, _, h | .i64And, _, h
  | .i64Or, _, h | .i64Xor, _, h | .i64Shl, _, h | .i64ShrS, _, h | .i64ShrU, _, h | .i64Rotl, _, h
  | .i64Rotr, _, h | .f32Eq, _, h | .f32Ne, _, h | .f32Lt, _, h | .f32Gt, _, h | .f32Le, _, h
  | .f32Ge, _, h | .f32Abs, _, h | .f32Neg, _, h | .f32Ceil, _, h | .f32Floor, _, h | .f32Trunc, _, h
  | .f32Nearest, _, h | .f32Sqrt, _, h | .f32Add, _, h | .f32Sub, _, h | .f32Mul, _, h | .f32Div, _, h
  | .f32Min, _, h | .f32Max, _, h | .f32Copysign, _, h | .f64Eq, _, h | .f64Ne, _, h | .f64Lt, _, h
  | .f64Gt, _, h | .f64Le, _, h | .f64Ge, _, h | .f64Abs, _, h | .f64Neg, _, h | .f64Ceil, _, h
  | .f64Floor, _, h | .f64Trunc, _, h | .f64Nearest, _, h | .f64Sqrt, _, h | .f64Add, _, h
  | .f64Sub, _, h | .f64Mul, _, h | .f64Div, _, h | .f64Min, _, h | .f64Max, _, h | .f64Copysign, _, h
  | .i32Load8S _ _, _, h | .i32Load16S _ _, _, h | .i32Load16U _ _, _, h | .i64Load _ _, _, h
  | .i64Load8S _ _, _, h | .i64Load8U _ _, _, h | .i64Load16S _ _, _, h | .i64Load16U _ _, _, h
  | .i64Load32S _ _, _, h | .i64Load32U _ _, _, h | .f32Load _, _, h | .f64Load _, _, h
  | .i32Store16 _ _, _, h | .i64Store8 _ _, _, h | .i64Store16 _ _, _, h
  | .i64Store32 _ _, _, h | .f32Store _, _, h | .f64Store _, _, h | .memorySize, _, h | .memoryGrow, _, h
  | .i64ExtendI32S _, _, h | .i32Extend8S _, _, h
  | .i32Extend16S _, _, h | .i64Extend8S _, _, h | .i64Extend16S _, _, h | .i64Extend32S _, _, h
  | .f32ConvertI32S, _, h | .f32ConvertI32U, _, h | .f32ConvertI64S, _, h | .f32ConvertI64U, _, h
  | .f64ConvertI32S, _, h | .f64ConvertI32U, _, h | .f64ConvertI64S, _, h | .f64ConvertI64U, _, h
  | .i32TruncF32S _, _, h | .i32TruncF32U _, _, h | .i32TruncF64S _, _, h | .i32TruncF64U _, _, h
  | .i64TruncF32S _, _, h | .i64TruncF32U _, _, h | .i64TruncF64S _, _, h | .i64TruncF64U _, _, h
  | .i32TruncSatF32S _, _, h | .i32TruncSatF32U _, _, h | .i32TruncSatF64S _, _, h
  | .i32TruncSatF64U _, _, h | .i64TruncSatF32S _, _, h | .i64TruncSatF32U _, _, h
  | .i64TruncSatF64S _, _, h | .i64TruncSatF64U _, _, h | .f32DemoteF64, _, h | .f64PromoteF32, _, h
  | .i32ReinterpretF32 _, _, h | .i64ReinterpretF64 _, _, h | .f32ReinterpretI32 _, _, h
  | .f64ReinterpretI64 _, _, h => by cases h

private theorem adaptArrInstrs_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (xs : List Fir.Wasm.Instruction) (ws : Wasm.Program),
    adaptArrInstrs (f.params.toList ++ f.locals.toList) calls L xs = some ws →
    FirTalos.instructions sm f L xs = .ok ws
  | [], ws, h => by cases h; simp [FirTalos.instructions, pure, Except.pure]
  | i :: is, ws, h => by
      simp only [adaptArrInstrs] at h
      cases hi : adaptArrInstr (f.params.toList ++ f.locals.toList) calls L i with
      | none => simp [hi] at h
      | some w =>
        cases his : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls L is with
        | none => simp [hi, his] at h
        | some ws' =>
          simp only [hi, his, Option.some.injEq] at h; subst h
          simp [FirTalos.instructions, adaptArrInstr_sound sm f calls hCalls L i w hi,
            adaptArrInstrs_sound sm f calls hCalls L is ws' his,
            Bind.bind, Except.bind, pure, Except.pure]
end

private theorem adaptedArr_body_of_map {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {prog : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hEq : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] f.body = some prog) :
    g.body = prog ++ FirTalos.functionTerminal sm f :=
  adapted_body_eq hAdapt (adaptArrInstrs_sound sm f calls hCalls [] f.body prog hEq)

/-- Adapt ONLY a short prefix `f.body.take k` via `adaptArrInstrs`, leaving `f.body.drop k`
existential. Keeps exclusive-path proofs fast (avoiding recursion-depth blowups on shared tails)
and independent of shared-path helper call indices. -/
private theorem adaptedArr_body_prefix {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {k : Nat} {prog : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hEq : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] (f.body.take k) = some prog) :
    ∃ tail, g.body = prog ++ tail := by
  unfold FirTalos.function at hAdapt
  cases hBody : FirTalos.instructions sm f [] f.body with
  | error e => simp [hBody, Bind.bind, Except.bind] at hAdapt
  | ok allProg =>
    simp only [hBody, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst g
    have hSplit : f.body = f.body.take k ++ f.body.drop k := (List.take_append_drop k f.body).symm
    rw [hSplit, FirTalos.Correctness.instructions_append,
      adaptArrInstrs_sound sm f calls hCalls [] (f.body.take k) prog hEq] at hBody
    cases hPost : FirTalos.instructions sm f [] (f.body.drop k) with
    | error e => simp [hPost, Bind.bind, Except.bind] at hBody
    | ok postProg =>
      simp only [hPost, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hBody
      exact ⟨postProg ++ FirTalos.functionTerminal sm f, by rw [← hBody, List.append_assoc]⟩

/-- Adapt a function body split as `pre ++ [.ifElse thenB elseB] ++ post`, adapting `pre`,
`thenB`, and `post` via `adaptArrInstrs` while leaving `elseB` existential. -/
private theorem adaptedArr_body_ifElse_then {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {pre thenB elseB post : List Fir.Wasm.Instruction}
    {preP thenP postP : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hSplit : f.body = pre ++ (.ifElse thenB elseB :: post))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hPre : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] pre = some preP)
    (hThen : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [none] thenB = some thenP)
    (hPost : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] post = some postP) :
    ∃ elseP, g.body = (preP ++ (.iff 0 0 thenP elseP :: postP)) ++ FirTalos.functionTerminal sm f := by
  unfold FirTalos.function at hAdapt
  cases hBody : FirTalos.instructions sm f [] f.body with
  | error e => simp [hBody, Bind.bind, Except.bind] at hAdapt
  | ok allProg =>
    simp only [hBody, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst g
    rw [hSplit, FirTalos.Correctness.instructions_append,
      adaptArrInstrs_sound sm f calls hCalls [] pre preP hPre] at hBody
    simp only [FirTalos.instructions, FirTalos.instruction,
      adaptArrInstrs_sound sm f calls hCalls [none] thenB thenP hThen,
      adaptArrInstrs_sound sm f calls hCalls [] post postP hPost,
      Bind.bind, Except.bind, pure, Except.pure] at hBody
    cases hElse : FirTalos.instructions sm f [none] elseB with
    | error e => simp [hElse] at hBody
    | ok elseP =>
      simp only [hElse, Except.ok.injEq] at hBody
      exact ⟨elseP, by rw [← hBody]⟩

/-- Compiled Wasm program corresponding to `ResidentArray.allocationBytesBody`. -/
def allocationBytesProg (capIdx cntIdx bytesIdx oomIdx : Nat) : Wasm.Program := [
  .localGet capIdx, .localGet capIdx, .add, .localSet bytesIdx,
  .localGet bytesIdx, .localGet capIdx, .ltU, .iff 0 0 [.call oomIdx] [],
  .localGet bytesIdx, .localSet cntIdx,
  .localGet cntIdx, .localGet cntIdx, .add, .localSet bytesIdx,
  .localGet bytesIdx, .localGet cntIdx, .ltU, .iff 0 0 [.call oomIdx] [],
  .localGet bytesIdx, .localSet cntIdx,
  .localGet bytesIdx, .const (UInt32.ofNat headerBytes), .add, .localSet bytesIdx,
  .localGet bytesIdx, .localGet cntIdx, .ltU, .iff 0 0 [.call oomIdx] [],
  .localGet bytesIdx, .const 7, .and,
  .iff 0 0 [
    .localGet bytesIdx, .localSet cntIdx,
    .localGet bytesIdx, .const 4, .add, .localSet bytesIdx,
    .localGet bytesIdx, .localGet cntIdx, .ltU, .iff 0 0 [.call oomIdx] []] []]

/-- Compiled Wasm program corresponding to `ResidentArray.retypeAddressValue`. -/
def retypeAddressValueProg (addrIdx savedIdx resIdx : Nat) : Wasm.Program := [
  .const 0, .load32 0, .localSet savedIdx,
  .const 0, .localGet addrIdx, .store32 0,
  .const 0, .load32 0, .localSet resIdx,
  .const 0, .localGet savedIdx, .store32 0,
  .localGet resIdx]

/-- Compiled Wasm program corresponding to `ResidentArray.elementAddressFor`. -/
def elementAddressProg (arrIdx idxIdx curIdx : Nat) : Wasm.Program := [
  .localGet idxIdx, .localSet curIdx,
  .localGet curIdx, .localGet curIdx, .add, .localSet curIdx,
  .localGet curIdx, .localGet curIdx, .add, .localSet curIdx,
  .localGet arrIdx, .const (UInt32.ofNat headerBytes), .add,
  .localGet curIdx, .add, .localSet curIdx]

/-- Set the scratch cursor to `headerBytes + 4 * sizeProg`, matching the
cursor setup at the end of `ResidentArray.initializeHeader`. -/
def arrayTailStartProg (cursorIdx : Nat) (sizeProg : Wasm.Program) : Wasm.Program :=
  sizeProg ++ [.localSet cursorIdx,
    .localGet cursorIdx, .localGet cursorIdx, .add, .localSet cursorIdx,
    .localGet cursorIdx, .localGet cursorIdx, .add,
    .const (UInt32.ofNat headerBytes), .add, .localSet cursorIdx]

/-- Compiled Wasm program corresponding to the eight header stores in
`ResidentArray.initializeHeader`. -/
def initArrayHeaderWordsProg (addrIdx bytesIdx : Nat)
    (newSizeProg newCapProg : Wasm.Program) : Wasm.Program :=
  [.localGet addrIdx, .const ObjectKind.opaque.code, .store32 (UInt32.ofNat headerKindOffset),
   .localGet addrIdx, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
   .localGet addrIdx, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
   .localGet addrIdx, .localGet bytesIdx, .store32 (UInt32.ofNat headerAllocationBytesOffset),
   .localGet addrIdx, .const ResidentArray.arrayMarker, .store32 (UInt32.ofNat headerAux0Offset),
   .localGet addrIdx] ++ newSizeProg ++ [.store32 (UInt32.ofNat headerAux1Offset),
   .localGet addrIdx] ++ newCapProg ++ [.store32 (UInt32.ofNat headerAux2Offset),
   .localGet addrIdx, .const 0, .store32 (UInt32.ofNat headerAux3Offset)]

/-- Compiled Wasm program corresponding to `ResidentArray.initializeHeader` with
constant/local operands, including its spare-slot and alignment tail clear. -/
def initArrayHeaderProg (addrIdx cursorIdx bytesIdx : Nat)
    (newSizeProg newCapProg : Wasm.Program) : Wasm.Program :=
  initArrayHeaderWordsProg addrIdx bytesIdx newSizeProg newCapProg ++
   arrayTailStartProg cursorIdx newSizeProg ++
   ContainerTail.zeroTailWords32Program addrIdx cursorIdx bytesIdx

/-- Initialize the `Array` zero-tail cursor to the end of its fixed header. -/
def arrayEmptyTailStartProg (cursorIdx : Nat) : Wasm.Program :=
  arrayTailStartProg cursorIdx [.const 0]

private theorem locals_set?_values {l l' : Wasm.Locals} {i : Nat} {v : Wasm.Value}
    (h : l.set? i v = some l') : l'.values = l.values := by
  unfold Wasm.Locals.set? at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · injection h with h; subst h; rfl
    · cases h

private theorem locals_set?_withValues {l l' : Wasm.Locals} {i : Nat} {v : Wasm.Value}
    (vs : List Wasm.Value) (h : l.set? i v = some l') :
    ({ l with values := vs } : Wasm.Locals).set? i v = some { l' with values := vs } := by
  unfold Wasm.Locals.set? at h ⊢
  split at h
  · injection h with h; subst h; simp_all
  · split at h
    · injection h with h; subst h; simp_all
    · cases h

private theorem locals_get_withValues {l : Wasm.Locals} {i : Nat} {v : Wasm.Value}
    (vs : List Wasm.Value) (h : l.get i = some v) :
    ({ l with values := vs } : Wasm.Locals).get i = some v := h

private theorem locals_withValues_eq_self {l : Wasm.Locals} (h : l.values = []) :
    ({ l with values := [] } : Wasm.Locals) = l := by
  cases l; simp_all

private theorem u32_and_7_eq_mod (x : UInt32) : (x &&& 7).toNat = x.toNat % 8 := by
  rw [UInt32.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

private theorem u32_ofNat_lt_iff {a b : Nat} (ha : a < UInt32.size) (hb : b < UInt32.size) :
    UInt32.ofNat a < UInt32.ofNat b ↔ a < b := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' ha, UInt32.toNat_ofNat_of_lt' hb]

/-- When `arrayAllocBytes cap < UInt32.size`, `allocationBytesProg` stores
`UInt32.ofNat (arrayAllocBytes cap)` into `bytesIdx` without touching memory or trapping. -/
theorem wp_allocationBytesProg_ok {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit}
    {l l1 l2 l3 l4 l5 l6 l7 : Wasm.Locals}
    {capIdx cntIdx bytesIdx oomIdx cap : Nat}
    (hFits : arrayAllocBytes cap < UInt32.size)
    (hVal : l.values = [])
    (hGetCap0 : l.get capIdx = some (.i32 (UInt32.ofNat cap)))
    (hSet1 : l.set? bytesIdx (.i32 (UInt32.ofNat (2 * cap))) = some l1)
    (hGetBytes1 : l1.get bytesIdx = some (.i32 (UInt32.ofNat (2 * cap))))
    (hGetCap1 : l1.get capIdx = some (.i32 (UInt32.ofNat cap)))
    (hSet2 : l1.set? cntIdx (.i32 (UInt32.ofNat (2 * cap))) = some l2)
    (hGetCnt2 : l2.get cntIdx = some (.i32 (UInt32.ofNat (2 * cap))))
    (hSet3 : l2.set? bytesIdx (.i32 (UInt32.ofNat (4 * cap))) = some l3)
    (hGetBytes3 : l3.get bytesIdx = some (.i32 (UInt32.ofNat (4 * cap))))
    (hGetCnt3 : l3.get cntIdx = some (.i32 (UInt32.ofNat (2 * cap))))
    (hSet4 : l3.set? cntIdx (.i32 (UInt32.ofNat (4 * cap))) = some l4)
    (hGetBytes4 : l4.get bytesIdx = some (.i32 (UInt32.ofNat (4 * cap))))
    (hSet5 : l4.set? bytesIdx (.i32 (UInt32.ofNat (4 * cap + headerBytes))) = some l5)
    (hGetBytes5 : l5.get bytesIdx = some (.i32 (UInt32.ofNat (4 * cap + headerBytes))))
    (hGetCnt5 : l5.get cntIdx = some (.i32 (UInt32.ofNat (4 * cap))))
    (hSet6 : l5.set? cntIdx (.i32 (UInt32.ofNat (4 * cap + headerBytes))) = some l6)
    (hGetBytes6 : l6.get bytesIdx = some (.i32 (UInt32.ofNat (4 * cap + headerBytes))))
    (hSet7 : l6.set? bytesIdx (.i32 (UInt32.ofNat (4 * cap + headerBytes + 4))) = some l7)
    (hGetBytes7 : l7.get bytesIdx = some (.i32 (UInt32.ofNat (4 * cap + headerBytes + 4))))
    (hGetCnt7 : l7.get cntIdx = some (.i32 (UInt32.ofNat (4 * cap + headerBytes))))
    (hCont : ∀ lOut,
      (if (4 * cap + headerBytes) % 8 = 0 then lOut = l5 else lOut = l7) →
      lOut.get bytesIdx = some (.i32 (UInt32.ofNat (arrayAllocBytes cap))) →
      Wasm.wp n rest Q st lOut {}) :
    Wasm.wp n (allocationBytesProg capIdx cntIdx bytesIdx oomIdx ++ rest) Q st l {} := by
  have hB : headerBytes = 32 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hDef : arrayAllocBytes cap = (32 + 4 * cap + 7) / 8 * 8 := rfl
  have hCapLt : cap < UInt32.size := by omega
  have h2Lt : 2 * cap < UInt32.size := by omega
  have h4Lt : 4 * cap < UInt32.size := by omega
  have hRawLt : 4 * cap + headerBytes < UInt32.size := by omega
  have hAdd1 : UInt32.ofNat cap + UInt32.ofNat cap = UInt32.ofNat (2 * cap) := by
    rw [← UInt32.ofNat_add]; congr 1; omega
  have hAdd2 : UInt32.ofNat (2 * cap) + UInt32.ofNat (2 * cap) = UInt32.ofNat (4 * cap) := by
    rw [← UInt32.ofNat_add]; congr 1; omega
  have hAdd3 : UInt32.ofNat headerBytes + UInt32.ofNat (4 * cap) = UInt32.ofNat (4 * cap + headerBytes) := by
    rw [← UInt32.ofNat_add]; congr 1; omega
  have hAdd4 : (4 : UInt32) + UInt32.ofNat (4 * cap + headerBytes) = UInt32.ofNat (4 * cap + headerBytes + 4) := by
    change UInt32.ofNat 4 + UInt32.ofNat (4 * cap + headerBytes) = _
    rw [← UInt32.ofNat_add]; congr 1; omega
  have hNotLt1 : ¬ (UInt32.ofNat (2 * cap) < UInt32.ofNat cap) := by
    rw [u32_ofNat_lt_iff h2Lt hCapLt]; omega
  have hNotLt2 : ¬ (UInt32.ofNat (4 * cap) < UInt32.ofNat (2 * cap)) := by
    rw [u32_ofNat_lt_iff h4Lt h2Lt]; omega
  have hNotLt3 : ¬ (UInt32.ofNat (4 * cap + headerBytes) < UInt32.ofNat (4 * cap)) := by
    rw [u32_ofNat_lt_iff hRawLt h4Lt]; omega
  have hV1 : l1.values = [] := (locals_set?_values hSet1).trans hVal
  have hV2 : l2.values = [] := (locals_set?_values hSet2).trans hV1
  have hV3 : l3.values = [] := (locals_set?_values hSet3).trans hV2
  have hV4 : l4.values = [] := (locals_set?_values hSet4).trans hV3
  have hV5 : l5.values = [] := (locals_set?_values hSet5).trans hV4
  have hV6 : l6.values = [] := (locals_set?_values hSet6).trans hV5
  have hV7 : l7.values = [] := (locals_set?_values hSet7).trans hV6
  rw [← locals_withValues_eq_self hVal]
  unfold allocationBytesProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetCap0,
    Wasm.wp_add_cons, hAdd1, Wasm.wp_localSet_cons, locals_set?_withValues _ hSet1,
    locals_get_withValues _ hGetBytes1, locals_get_withValues _ hGetCap1,
    Wasm.wp_ltU_cons, ite_eq_right hNotLt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, hV1, locals_withValues_eq_self hV1,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes1,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSet2,
    locals_get_withValues _ hGetCnt2, Wasm.wp_add_cons, hAdd2,
    locals_set?_withValues _ hSet3, locals_get_withValues _ hGetBytes3,
    locals_get_withValues _ hGetCnt3, Wasm.wp_ltU_cons, ite_eq_right hNotLt2]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, hV3, locals_withValues_eq_self hV3,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes3,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSet4,
    locals_get_withValues _ hGetBytes4, Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd3,
    locals_set?_withValues _ hSet5, locals_get_withValues _ hGetBytes5,
    locals_get_withValues _ hGetCnt5, Wasm.wp_ltU_cons, ite_eq_right hNotLt3]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, hV5, locals_withValues_eq_self hV5,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes5,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  have hAndMod : (UInt32.ofNat (4 * cap + headerBytes) &&& 7).toNat = (4 * cap + headerBytes) % 8 := by
    rw [u32_and_7_eq_mod, UInt32.toNat_ofNat_of_lt' hRawLt]
  by_cases hMod0 : (4 * cap + headerBytes) % 8 = 0
  · have hAndZero : (7 : UInt32) &&& UInt32.ofNat (4 * cap + headerBytes) = 0 := by
      rw [UInt32.and_comm]
      apply UInt32.toNat_inj.mp
      rw [hAndMod, hMod0]; rfl
    rw [hAndZero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hArrEq : arrayAllocBytes cap = 4 * cap + headerBytes := by omega
    exact (locals_withValues_eq_self hV5) ▸ hCont l5 (by simp [hMod0]) (by rw [hArrEq]; exact hGetBytes5)
  · have hAndNz : (7 : UInt32) &&& UInt32.ofNat (4 * cap + headerBytes) ≠ 0 := by
      rw [UInt32.and_comm]
      intro hZ
      have hT := congrArg UInt32.toNat hZ
      rw [hAndMod] at hT
      exact hMod0 hT
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left hAndNz]
    have hArrEq : arrayAllocBytes cap = 4 * cap + headerBytes + 4 := by omega
    have hAlLt : 4 * cap + headerBytes + 4 < UInt32.size := by omega
    have hNotLt4 : ¬ (UInt32.ofNat (4 * cap + headerBytes + 4) < UInt32.ofNat (4 * cap + headerBytes)) := by
      rw [u32_ofNat_lt_iff hAlLt hRawLt]; omega
    simp only [List.take_zero, List.drop_zero, List.nil_append, hV5, locals_withValues_eq_self hV5,
      Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes5,
      Wasm.wp_localSet_cons, locals_set?_withValues _ hSet6,
      locals_get_withValues _ hGetBytes6, Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd4,
      locals_set?_withValues _ hSet7, locals_get_withValues _ hGetBytes7,
      locals_get_withValues _ hGetCnt7, Wasm.wp_ltU_cons, ite_eq_right hNotLt4]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    rw [Wasm.wp_nil]; dsimp only
    exact (locals_withValues_eq_self hV7) ▸ hCont l7 (by simp [hMod0]) (by rw [hArrEq]; exact hGetBytes7)

/-- When `cap < UInt32.size` and `UInt32.size ≤ arrayAllocBytes cap`, one of the four
checked additions in `allocationBytesProg` wraps and calls `oomIdx`, trapping in `bOom`. -/
theorem wp_allocationBytesProg_oom {n : Wasm.Module} {rest : Wasm.Program}
    {st bOom : Wasm.Store Unit} {l l1 l2 l3 l4 l5 l6 l7 : Wasm.Locals}
    {capIdx cntIdx bytesIdx oomIdx cap : Nat}
    (hCapLt : cap < UInt32.size)
    (hOverflow : UInt32.size ≤ arrayAllocBytes cap)
    (hOomTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n oomIdx st [] {} = .Trap bOom "unreachable")
    (hVal : l.values = [])
    (hGetCap0 : l.get capIdx = some (.i32 (UInt32.ofNat cap)))
    (hSet1 : l.set? bytesIdx (.i32 (UInt32.ofNat cap + UInt32.ofNat cap)) = some l1)
    (hGetBytes1 : l1.get bytesIdx = some (.i32 (UInt32.ofNat cap + UInt32.ofNat cap)))
    (hGetCap1 : l1.get capIdx = some (.i32 (UInt32.ofNat cap)))
    (hSet2 : l1.set? cntIdx (.i32 (UInt32.ofNat cap + UInt32.ofNat cap)) = some l2)
    (hGetCnt2 : l2.get cntIdx = some (.i32 (UInt32.ofNat cap + UInt32.ofNat cap)))
    (hSet3 : l2.set? bytesIdx (.i32 ((UInt32.ofNat cap + UInt32.ofNat cap) +
        (UInt32.ofNat cap + UInt32.ofNat cap))) = some l3)
    (hGetBytes3 : l3.get bytesIdx = some (.i32 ((UInt32.ofNat cap + UInt32.ofNat cap) +
        (UInt32.ofNat cap + UInt32.ofNat cap))))
    (hGetCnt3 : l3.get cntIdx = some (.i32 (UInt32.ofNat cap + UInt32.ofNat cap)))
    (hSet4 : l3.set? cntIdx (.i32 ((UInt32.ofNat cap + UInt32.ofNat cap) +
        (UInt32.ofNat cap + UInt32.ofNat cap))) = some l4)
    (hGetBytes4 : l4.get bytesIdx = some (.i32 ((UInt32.ofNat cap + UInt32.ofNat cap) +
        (UInt32.ofNat cap + UInt32.ofNat cap))))
    (hSet5 : l4.set? bytesIdx (.i32 (UInt32.ofNat headerBytes +
        ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)))) = some l5)
    (hGetBytes5 : l5.get bytesIdx = some (.i32 (UInt32.ofNat headerBytes +
        ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)))))
    (hGetCnt5 : l5.get cntIdx = some (.i32 ((UInt32.ofNat cap + UInt32.ofNat cap) +
        (UInt32.ofNat cap + UInt32.ofNat cap))))
    (hSet6 : l5.set? cntIdx (.i32 (UInt32.ofNat headerBytes +
        ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)))) = some l6)
    (hGetBytes6 : l6.get bytesIdx = some (.i32 (UInt32.ofNat headerBytes +
        ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)))))
    (hSet7 : l6.set? bytesIdx (.i32 (4 + (UInt32.ofNat headerBytes +
        ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap))))) = some l7)
    (hGetBytes7 : l7.get bytesIdx = some (.i32 (4 + (UInt32.ofNat headerBytes +
        ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap))))))
    (hGetCnt7 : l7.get cntIdx = some (.i32 (UInt32.ofNat headerBytes +
        ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap))))) :
    Wasm.wp n (allocationBytesProg capIdx cntIdx bytesIdx oomIdx ++ rest)
      (fun c => c = .Trap bOom "unreachable") st l {} := by
  have hB : headerBytes = 32 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hDef : arrayAllocBytes cap = (32 + 4 * cap + 7) / 8 * 8 := rfl
  have hV1 : l1.values = [] := (locals_set?_values hSet1).trans hVal
  have hV2 : l2.values = [] := (locals_set?_values hSet2).trans hV1
  have hV3 : l3.values = [] := (locals_set?_values hSet3).trans hV2
  have hV4 : l4.values = [] := (locals_set?_values hSet4).trans hV3
  have hV5 : l5.values = [] := (locals_set?_values hSet5).trans hV4
  have hV6 : l6.values = [] := (locals_set?_values hSet6).trans hV5
  have hV7 : l7.values = [] := (locals_set?_values hSet7).trans hV6
  rw [← locals_withValues_eq_self hVal]
  unfold allocationBytesProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetCap0,
    Wasm.wp_add_cons, Wasm.wp_localSet_cons, locals_set?_withValues _ hSet1,
    locals_get_withValues _ hGetBytes1, locals_get_withValues _ hGetCap1, Wasm.wp_ltU_cons]
  by_cases h1 : UInt32.size ≤ 2 * cap
  · have hLt1 : UInt32.ofNat cap + UInt32.ofNat cap < UInt32.ofNat cap := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCapLt]; omega
    rw [ite_eq_left hLt1]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    exact wp_call_trap hOomTrap rfl
  · have h2Lt : 2 * cap < UInt32.size := by omega
    have hNotLt1 : ¬ (UInt32.ofNat cap + UInt32.ofNat cap < UInt32.ofNat cap) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCapLt]; omega
    rw [ite_eq_right hNotLt1]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hV1,
      Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes1,
      Wasm.wp_localSet_cons, locals_set?_withValues _ hSet2,
      locals_get_withValues _ hGetCnt2, Wasm.wp_add_cons,
      locals_set?_withValues _ hSet3, locals_get_withValues _ hGetBytes3,
      locals_get_withValues _ hGetCnt3, Wasm.wp_ltU_cons, hV1]
    have h2Eq : (UInt32.ofNat cap + UInt32.ofNat cap).toNat = 2 * cap := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCapLt]; omega
    by_cases h2 : UInt32.size ≤ 4 * cap
    · have hLt2 : (UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap) <
          UInt32.ofNat cap + UInt32.ofNat cap := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, h2Eq]; omega
      rw [ite_eq_left hLt2]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      exact wp_call_trap hOomTrap rfl
    · have h4Lt : 4 * cap < UInt32.size := by omega
      have hNotLt2 : ¬ ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap) <
          UInt32.ofNat cap + UInt32.ofNat cap) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, h2Eq]; omega
      rw [ite_eq_right hNotLt2]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
      simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hV3,
        Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes3,
        Wasm.wp_localSet_cons, locals_set?_withValues _ hSet4,
        locals_get_withValues _ hGetBytes4, Wasm.wp_const_cons, Wasm.wp_add_cons,
        locals_set?_withValues _ hSet5, locals_get_withValues _ hGetBytes5,
        locals_get_withValues _ hGetCnt5, Wasm.wp_ltU_cons, hV3]
      have h4Eq : ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)).toNat = 4 * cap := by
        rw [UInt32.toNat_add, h2Eq]; omega
      by_cases h3 : UInt32.size ≤ 4 * cap + headerBytes
      · have hLt3 : UInt32.ofNat headerBytes +
            ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)) <
            (UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, h4Eq, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
        rw [ite_eq_left hLt3]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        exact wp_call_trap hOomTrap rfl
      · have hRawLt : 4 * cap + headerBytes < UInt32.size := by omega
        have hNotLt3 : ¬ (UInt32.ofNat headerBytes +
            ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)) <
            (UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, h4Eq, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
        rw [ite_eq_right hNotLt3]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
        simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hV5,
          Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes5,
          Wasm.wp_const_cons, Wasm.wp_and_cons, hV5]
        have hRawEq : (UInt32.ofNat headerBytes +
            ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap))).toNat =
            4 * cap + headerBytes := by
          rw [UInt32.toNat_add, h4Eq, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
        have hModNz : (4 * cap + headerBytes) % 8 ≠ 0 := by omega
        have hAndNz : (7 : UInt32) &&& (UInt32.ofNat headerBytes +
            ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap))) ≠ 0 := by
          rw [UInt32.and_comm]
          intro hZ
          have hT := congrArg UInt32.toNat hZ
          rw [u32_and_7_eq_mod, hRawEq] at hT
          exact hModNz hT
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left hAndNz]
        have hLt4 : (4 + (UInt32.ofNat headerBytes +
            ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap)))) <
            (UInt32.ofNat headerBytes +
              ((UInt32.ofNat cap + UInt32.ofNat cap) + (UInt32.ofNat cap + UInt32.ofNat cap))) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, hRawEq]
          change (4 + (4 * cap + headerBytes)) % UInt32.size < 4 * cap + headerBytes
          rw [hU, hB]; omega
        simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hV5,
          Wasm.wp_localGet_cons, locals_get_withValues _ hGetBytes5,
          Wasm.wp_localSet_cons, locals_set?_withValues _ hSet6,
          locals_get_withValues _ hGetBytes6, Wasm.wp_const_cons, Wasm.wp_add_cons,
          locals_set?_withValues _ hSet7, locals_get_withValues _ hGetBytes7,
          locals_get_withValues _ hGetCnt7, Wasm.wp_ltU_cons, ite_eq_left hLt4, hV5]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        exact wp_call_trap hOomTrap rfl

/-- Executing `retypeAddressValueProg` pushes `addr` onto the operand stack and restores
scratch word `0` bit-for-bit whenever `0 < st.mem.pages`. -/
theorem wp_retypeAddressValueProg {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit}
    {l l1 l2 : Wasm.Locals} {addrIdx savedIdx resIdx : Nat} {addr : UInt32}
    (hPages : 0 < st.mem.pages)
    (hVal : l.values = [])
    (hSetSaved : l.set? savedIdx (.i32 (st.mem.read32 0)) = some l1)
    (hGetAddr : l1.get addrIdx = some (.i32 addr))
    (hSetRes : l1.set? resIdx (.i32 addr) = some l2)
    (hGetSaved : l2.get savedIdx = some (.i32 (st.mem.read32 0)))
    (hGetRes : l2.get resIdx = some (.i32 addr))
    (hCont : Wasm.wp n rest Q st { l2 with values := [.i32 addr] } {}) :
    Wasm.wp n (retypeAddressValueProg addrIdx savedIdx resIdx ++ rest) Q st l {} := by
  have hBound0 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
    simp; omega
  have hBoundW : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > (st.mem.write32 0 addr).pages * 65536) := by
    simpa [Wasm.Mem.write32] using hBound0
  have hReadSelf : (st.mem.write32 0 addr).read32 0 = addr :=
    ResidentMemoryRel.read32_write32_self st.mem 0 addr
  have hRestore : ((st.mem.write32 0 addr).write32 0 (st.mem.read32 0)) = st.mem :=
    ResidentMemoryRel.write32_restore st.mem 0 addr
  rw [← locals_withValues_eq_self hVal]
  unfold retypeAddressValueProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_load32_cons, ite_eq_right hBound0, UInt32.add_zero,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSetSaved,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetAddr,
    Wasm.wp_store32_cons, ite_eq_right hBoundW, hReadSelf,
    locals_set?_withValues _ hSetRes,
    locals_get_withValues _ hGetSaved, hRestore, locals_get_withValues _ hGetRes]
  exact hCont

/-- Exact element slot address `a + 32 + 4 * idx` computed by `elementAddressFor`. -/
def arraySlotAddr (a idx : UInt32) : UInt32 :=
  ((idx + idx) + (idx + idx)) + (UInt32.ofNat headerBytes + a)

/-- Executing `elementAddressProg` stores `arraySlotAddr arr idx` into `curIdx`
without touching memory. -/
theorem wp_elementAddressProg {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit}
    {l l1 l2 l3 l4 : Wasm.Locals} {arrIdx idxIdx curIdx : Nat} {arr idx : UInt32}
    (hVal : l.values = [])
    (hGetIdx : l.get idxIdx = some (.i32 idx))
    (hSet1 : l.set? curIdx (.i32 idx) = some l1)
    (hGetCur1 : l1.get curIdx = some (.i32 idx))
    (hSet2 : l1.set? curIdx (.i32 (idx + idx)) = some l2)
    (hGetCur2 : l2.get curIdx = some (.i32 (idx + idx)))
    (hSet3 : l2.set? curIdx (.i32 ((idx + idx) + (idx + idx))) = some l3)
    (hGetArr3 : l3.get arrIdx = some (.i32 arr))
    (hGetCur3 : l3.get curIdx = some (.i32 ((idx + idx) + (idx + idx))))
    (hSet4 : l3.set? curIdx (.i32 (arraySlotAddr arr idx)) = some l4)
    (hCont : Wasm.wp n rest Q st l4 {}) :
    Wasm.wp n (elementAddressProg arrIdx idxIdx curIdx ++ rest) Q st l {} := by
  unfold arraySlotAddr at hSet4
  have hV1 : l1.values = [] := (locals_set?_values hSet1).trans hVal
  have hV2 : l2.values = [] := (locals_set?_values hSet2).trans hV1
  have hV3 : l3.values = [] := (locals_set?_values hSet3).trans hV2
  have hV4 : l4.values = [] := (locals_set?_values hSet4).trans hV3
  rw [← locals_withValues_eq_self hVal]
  unfold elementAddressProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetIdx,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSet1,
    locals_get_withValues _ hGetCur1, Wasm.wp_add_cons,
    locals_set?_withValues _ hSet2, locals_get_withValues _ hGetCur2,
    locals_set?_withValues _ hSet3, locals_get_withValues _ hGetArr3,
    Wasm.wp_const_cons, locals_get_withValues _ hGetCur3,
    locals_set?_withValues _ hSet4, locals_withValues_eq_self hV4]
  exact hCont

private theorem u32_wrap_extend (x : UInt32) :
    UInt32.ofNat ((UInt64.ofNat x.toNat).toNat % 2 ^ 32) = x := by
  apply UInt32.toNat_inj.mp
  have hLt : x.toNat < 2 ^ 32 := x.toNat_lt
  rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]

private theorem wp_load_hdr {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {st : Wasm.Store Unit} {ps ls vs : List Wasm.Value} {hdr : Header} {a w : UInt32} {i : Nat}
    (at_ : HeaderAt st.mem a hdr) (word : hdr.words[i]? = some w)
    (next : Wasm.wp n rest Q st { params := ps, locals := ls, values := .i32 w :: vs } {}) :
    Wasm.wp n (.load32 (UInt32.ofNat (4 * i)) :: rest) Q st
      { params := ps, locals := ls, values := .i32 a :: vs } {} := by
  have hi : i < 8 := by
    by_contra hGe
    have hNone : hdr.words[i]? = none := List.getElem?_eq_none (by simp [Header.words]; omega)
    rw [hNone] at word; cases word
  have hB : ¬ (a.toNat + (UInt32.ofNat (4 * i)).toNat + 4 > st.mem.pages * 65536) := by
    have hBound := at_.bound
    have hH : headerBytes = 32 := rfl
    rw [UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    unfold wasmPageBytes at hBound; omega
  have hRead : st.mem.read32 (a + UInt32.ofNat (4 * i)) = w := at_.word i w word
  simp only [Wasm.wp_load32_cons, ite_eq_right hB, hRead]
  exact next

private theorem u32_double_double (x : UInt32) : (x + x) + (x + x) = 4 * x := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_mul, show (4 : UInt32).toNat = 4 by rfl,
    Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

/-! ### 4B. `allocateEmptyFn`, `emptyWithCapacityFn`, and `mkEmptyFn` -/

set_option maxRecDepth 8192
/-- `allocateEmptyFn` (`fir_array_allocate_empty`) allocates a block of `arrayAllocBytes cap`
bytes via `ResidentAllocator.allocateFunction`, writes the exact 8-word Array header
(`kind = opaque, aux0 = arrayMarker, aux1 = 0, aux2 = cap, aux3 = 0`), clears the entire
post-header interval through the aligned allocation extent, restores scratch word `0` bit-for-bit,
and returns `addr`. Tagged `program-instance` / `retain-control`. -/
theorem allocateEmpty_runs_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {cap : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm allocateEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hFits : arrayAllocBytes cap < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1 (arrayAllocBytes cap) addr) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat cap) :: tail)
      (fun b' out =>
        b' = { b1 with mem := allocateEmptyMemory b1.mem addr cap } ∧
        out = .i32 addr :: tail) := by
  have hBody : gf.body =
      ([.localGet 0, .localSet 2] ++
        allocationBytesProg 2 3 4 oomIdx ++
        [.localGet 4, .call allocIdx, .localSet 1] ++
        initArrayHeaderProg 1 3 4 [.const 0] [.localGet 2] ++
        retypeAddressValueProg 1 5 6 ++ [.ret]) ++
      FirTalos.functionTerminal sm allocateEmptyFn :=
    adaptedArr_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, allocateEmptyFn, ResidentArray.allocateEmptyFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, allocateEmptyFn, ResidentArray.allocateEmptyFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, allocateEmptyFn, ResidentArray.allocateEmptyFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hAddrEndFit := hAllocRun.extentNoWrap
  have hAddrEndIn := hAllocRun.extentInMemory
  have hPages : 0 < b1.mem.pages := by
    have hExtent : 0 < arrayAllocBytes cap := by
      have hLeast := arrayAllocBytes_least cap
      omega
    have hPageBytes : 0 < wasmPageBytes := by decide
    have hAddressExtent : 0 < addr.toNat + arrayAllocBytes cap := by omega
    have hPagePos : 0 < b1.mem.pages * wasmPageBytes :=
      Nat.lt_of_lt_of_le hAddressExtent hAddrEndIn
    by_contra hNot
    have hPagesZero : b1.mem.pages = 0 := Nat.eq_zero_of_not_pos hNot
    rw [hPagesZero] at hPagePos
    omega
  have hIn : ∀ off : Nat, off ≤ 28 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := fun off ho => by
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    have hLeast := arrayAllocBytes_least cap
    unfold wasmPageBytes at hAddrEndIn
    unfold headerBytes at hLeast
    omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat cap) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat cap)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 0 < 1 by decide, show ¬ (2 < 1) by decide,
    show 2 < 1 + 6 by decide, show 2 - 1 = 1 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  rw [← List.append_assoc]
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (l1 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 0, .i32 (UInt32.ofNat (2 * cap)), .i32 0, .i32 0], values := [] })
    (l2 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (2 * cap)), .i32 (UInt32.ofNat (2 * cap)), .i32 0, .i32 0], values := [] })
    (l3 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (2 * cap)), .i32 (UInt32.ofNat (4 * cap)), .i32 0, .i32 0], values := [] })
    (l4 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap)), .i32 (UInt32.ofNat (4 * cap)), .i32 0, .i32 0], values := [] })
    (l5 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap)), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 0, .i32 0], values := [] })
    (l6 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 0, .i32 0], values := [] })
    (l7 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 (UInt32.ofNat (4 * cap + headerBytes + 4)), .i32 0, .i32 0], values := [] }) ?_
  intro lOut hLOut hBytesOut
  have hOutShape : ∃ cntW, lOut =
      { params := [.i32 (UInt32.ofNat cap)],
        locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 cntW, .i32 (UInt32.ofNat (arrayAllocBytes cap)), .i32 0, .i32 0],
        values := [] } := by
    have hDef : arrayAllocBytes cap = (32 + 4 * cap + 7) / 8 * 8 := rfl
    split at hLOut
    · next hM0 =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * cap), by
        have hEq : 4 * cap + headerBytes = arrayAllocBytes cap := by rw [hDef, hB]; rw [hB] at hM0; omega
        rw [hEq]⟩
    · next hMNz =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * cap + headerBytes), by
        have hEq : 4 * cap + headerBytes + 4 = arrayAllocBytes cap := by rw [hDef, hB]; rw [hB] at hMNz; omega
        rw [hEq]⟩
  obtain ⟨cntW, rfl⟩ := hOutShape
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (4 < 1) by decide, show 4 - 1 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hAllocRun.run ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [initArrayHeaderProg, initArrayHeaderWordsProg,
    List.cons_append, List.nil_append,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_store32_cons,
    List.length_cons, List.length_nil,
    show ¬ (1 < 1) by decide, show 1 < 1 + 6 by decide, show 1 - 1 = 0 by decide,
    show ¬ (2 < 1) by decide, show 2 < 1 + 6 by decide, show 2 - 1 = 1 by decide,
    show ¬ (4 < 1) by decide, show 4 < 1 + 6 by decide, show 4 - 1 = 3 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8,
    ite_eq_right hIn12, ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24, ite_eq_right hIn28]
  set memH := writeHeader32Aux2 b1.mem addr ObjectKind.opaque.code
    ResidentArray.arrayMarker 0 (UInt32.ofNat cap) (UInt32.ofNat (arrayAllocBytes cap))
  let stH : Wasm.Store Unit := { b1 with mem := memH }
  let lHdr : Wasm.Locals :=
    { params := [.i32 (UInt32.ofNat cap)],
      locals := [.i32 addr, .i32 (UInt32.ofNat cap), .i32 cntW,
        .i32 (UInt32.ofNat (arrayAllocBytes cap)), .i32 0, .i32 0], values := [] }
  let lStart : Wasm.Locals :=
    { params := [.i32 (UInt32.ofNat cap)],
      locals := [.i32 addr, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat headerBytes),
        .i32 (UInt32.ofNat (arrayAllocBytes cap)), .i32 0, .i32 0], values := [] }
  let lTail : Wasm.Locals :=
    { params := [.i32 (UInt32.ofNat cap)],
      locals := [.i32 addr, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (arrayAllocBytes cap)),
        .i32 (UInt32.ofNat (arrayAllocBytes cap)), .i32 0, .i32 0], values := [] }
  let stTail : Wasm.Store Unit := { b1 with mem := allocateEmptyMemory b1.mem addr cap }
  let post : Wasm.Store Unit → List Wasm.Value → Prop := fun b' out =>
    b' = { b1 with mem := allocateEmptyMemory b1.mem addr cap } ∧ out = .i32 addr :: tail
  have hStart : Wasm.wp n (arrayEmptyTailStartProg 3)
      (fun result => result = .Fallthrough stH lStart) stH lHdr {} := by
    simp [arrayEmptyTailStartProg, arrayTailStartProg, lHdr, lStart,
      Wasm.Locals.get, Wasm.Locals.set?]
  have hSetTail : lStart.set? 3 (.i32 (UInt32.ofNat (arrayAllocBytes cap))) = some lTail := by
    simp [lStart, lTail, Wasm.Locals.set?]
  have hEnd : (UInt32.ofNat (arrayAllocBytes cap)).toNat = arrayAllocBytes cap :=
    UInt32.toNat_ofNat_of_lt' hFits
  have hWordsWp := ArrayTail.wp_zeroTailWords32AtHeader
      (module := n) (env := {}) (initial := stH) (locals := lStart)
      (addressIndex := 1) (cursorIndex := 3) (endIndex := 4)
      (address := addr) (endOffset := UInt32.ofNat (arrayAllocBytes cap))
      (by simp [lStart, Wasm.Locals.get])
      (by simp [lStart, Wasm.Locals.get])
      (by simp [lStart, Wasm.Locals.get])
      (by omega)
      rfl
      hSetTail
      (by rw [hEnd]; exact arrayAllocBytes_least cap)
      (by rw [hEnd]; exact arrayAllocBytes_aligned cap)
      (by rw [hEnd]; exact hAddrEndFit)
      (by rw [hEnd]; exact hAddrEndIn)
  have hWords : Wasm.wp n (ContainerTail.zeroTailWords32Program 1 3 4)
      (fun result => result = .Fallthrough stTail lTail) stH lStart {} := by
    simpa [stTail, allocateEmptyMemory, ArrayTail.afterHeader, memH] using hWordsWp
  let scratch : UInt32 := stTail.mem.read32 0
  let lSaved : Wasm.Locals :=
    { params := [.i32 (UInt32.ofNat cap)],
      locals := [.i32 addr, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (arrayAllocBytes cap)),
        .i32 (UInt32.ofNat (arrayAllocBytes cap)), .i32 scratch, .i32 0], values := [] }
  let lResult : Wasm.Locals :=
    { params := [.i32 (UInt32.ofNat cap)],
      locals := [.i32 addr, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (arrayAllocBytes cap)),
        .i32 (UInt32.ofNat (arrayAllocBytes cap)), .i32 scratch, .i32 addr], values := [] }
  have hSuffix : Wasm.wp n
      (retypeAddressValueProg 1 5 6 ++ (.ret :: FirTalos.functionTerminal sm allocateEmptyFn))
      (FunctionBodyPost gf (.i32 (UInt32.ofNat cap) :: tail) post) stTail lTail {} := by
    have hPagesTail : 0 < stTail.mem.pages := by
      simpa [stTail, allocateEmptyMemory_pages] using hPages
    refine wp_retypeAddressValueProg (addrIdx := 1) (savedIdx := 5) (resIdx := 6)
      (addr := addr) (l1 := lSaved) (l2 := lResult) hPagesTail rfl ?_ ?_ ?_ ?_ ?_ ?_
    · simp [lTail, lSaved, scratch, Wasm.Locals.set?]
    · simp [lSaved, Wasm.Locals.get]
    · simp [lSaved, lResult, Wasm.Locals.set?]
    · simp [lResult, scratch, Wasm.Locals.get]
    · simp [lResult, Wasm.Locals.get]
    · simp only [Wasm.wp_ret_cons, FunctionBodyPost, post, stTail, hNP, hNR, List.drop_succ_cons,
        List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact ⟨trivial, trivial⟩
  have hAfterTail : Wasm.wp n
      (ContainerTail.zeroTailWords32Program 1 3 4 ++
        retypeAddressValueProg 1 5 6 ++ (.ret :: FirTalos.functionTerminal sm allocateEmptyFn))
      (FunctionBodyPost gf (.i32 (UInt32.ofNat cap) :: tail) post) stH lStart {} := by
    apply ContainerTail.wp_append_exact_fallthrough hWords
    exact hSuffix
  have hAll : Wasm.wp n
      (arrayEmptyTailStartProg 3 ++
        ContainerTail.zeroTailWords32Program 1 3 4 ++
        retypeAddressValueProg 1 5 6 ++ (.ret :: FirTalos.functionTerminal sm allocateEmptyFn))
      (FunctionBodyPost gf (.i32 (UInt32.ofNat cap) :: tail) post) stH lHdr {} := by
    simpa only [List.append_assoc] using
      (ContainerTail.wp_append_exact_fallthrough hStart hAfterTail)
  change Wasm.wp n
    (arrayEmptyTailStartProg 3 ++
      ContainerTail.zeroTailWords32Program 1 3 4 ++
      retypeAddressValueProg 1 5 6 ++ (.ret :: FirTalos.functionTerminal sm allocateEmptyFn))
    (FunctionBodyPost gf (.i32 (UInt32.ofNat cap) :: tail) post) stH lHdr {}
  exact hAll

/-- Marked OOM trap of `allocateEmptyFn` when `cap < UInt32.size` overflows `allocationBytesBody`. -/
theorem allocateEmpty_runs_oom_overflow {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm allocateEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hCapLt : cap < UInt32.size)
    (hOverflow : UInt32.size ≤ arrayAllocBytes cap) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b (.i32 (UInt32.ofNat cap) :: tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hBody : gf.body =
      ([.localGet 0, .localSet 2] ++
        allocationBytesProg 2 3 4 oomIdx ++
        [.localGet 4, .call allocIdx, .localSet 1] ++
        initArrayHeaderProg 1 3 4 [.const 0] [.localGet 2] ++
        retypeAddressValueProg 1 5 6 ++ [.ret]) ++
      FirTalos.functionTerminal sm allocateEmptyFn :=
    adaptedArr_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, allocateEmptyFn, ResidentArray.allocateEmptyFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, allocateEmptyFn, ResidentArray.allocateEmptyFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat cap) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat cap)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 0 < 1 by decide, show ¬ (2 < 1) by decide,
    show 2 < 1 + 6 by decide, show 2 - 1 = 1 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  rw [← List.append_assoc]
  exact wp_allocationBytesProg_oom hCapLt hOverflow hOomTrap rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- OOM trap propagation through `allocateEmptyFn` when `ResidentAllocator.allocateFunction` traps. -/
theorem allocateEmpty_runs_oom_alloc {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm allocateEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hFits : arrayAllocBytes cap < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes cap))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b (.i32 (UInt32.ofNat cap) :: tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body =
      ([.localGet 0, .localSet 2] ++
        allocationBytesProg 2 3 4 oomIdx ++
        [.localGet 4, .call allocIdx, .localSet 1] ++
        initArrayHeaderProg 1 3 4 [.const 0] [.localGet 2] ++
        retypeAddressValueProg 1 5 6 ++ [.ret]) ++
      FirTalos.functionTerminal sm allocateEmptyFn :=
    adaptedArr_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, allocateEmptyFn, ResidentArray.allocateEmptyFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, allocateEmptyFn, ResidentArray.allocateEmptyFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat cap) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat cap)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 0 < 1 by decide, show ¬ (2 < 1) by decide,
    show 2 < 1 + 6 by decide, show 2 - 1 = 1 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  rw [← List.append_assoc]
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (l1 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 0, .i32 (UInt32.ofNat (2 * cap)), .i32 0, .i32 0], values := [] })
    (l2 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (2 * cap)), .i32 (UInt32.ofNat (2 * cap)), .i32 0, .i32 0], values := [] })
    (l3 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (2 * cap)), .i32 (UInt32.ofNat (4 * cap)), .i32 0, .i32 0], values := [] })
    (l4 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap)), .i32 (UInt32.ofNat (4 * cap)), .i32 0, .i32 0], values := [] })
    (l5 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap)), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 0, .i32 0], values := [] })
    (l6 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 0, .i32 0], values := [] })
    (l7 := { params := [.i32 (UInt32.ofNat cap)], locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (4 * cap + headerBytes)), .i32 (UInt32.ofNat (4 * cap + headerBytes + 4)), .i32 0, .i32 0], values := [] }) ?_
  intro lOut hLOut _
  have hOutShape : ∃ cntW, lOut =
      { params := [.i32 (UInt32.ofNat cap)],
        locals := [.i32 0, .i32 (UInt32.ofNat cap), .i32 cntW, .i32 (UInt32.ofNat (arrayAllocBytes cap)), .i32 0, .i32 0],
        values := [] } := by
    have hDef : arrayAllocBytes cap = (32 + 4 * cap + 7) / 8 * 8 := rfl
    have hB : headerBytes = 32 := rfl
    split at hLOut
    · next hM0 =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * cap), by
        have hEq : 4 * cap + headerBytes = arrayAllocBytes cap := by rw [hDef, hB]; rw [hB] at hM0; omega
        rw [hEq]⟩
    · next hMNz =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * cap + headerBytes), by
        have hEq : 4 * cap + headerBytes + 4 = arrayAllocBytes cap := by rw [hDef, hB]; rw [hB] at hMNz; omega
        rw [hEq]⟩
  obtain ⟨cntW, rfl⟩ := hOutShape
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (4 < 1) by decide, show 4 - 1 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact wp_call_trap hAllocOom rfl

set_option maxRecDepth 1000

/-- Shared execution theorem for BOTH `emptyWithCapacityFn` and `mkEmptyFn` on an
immediate `Nat` capacity `cap ≤ maxImmediatePayload` (which automatically satisfies
`arrayAllocBytes cap < UInt32.size` whenever `4 * cap + 36 < UInt32.size`). -/
private theorem emptyWrapper_runs_immediate_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {decl : Name} {idx allocEmptyIdx oomIdx : Nat} {gf : Wasm.Function}
    {b b' : Wasm.Store Unit} {cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {erasedW : UInt32} {addr : UInt32} {tail : List Wasm.Value}
    (_hDecl : decl = `Array.emptyWithCapacity ∨ decl = `Array.mkEmpty)
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm (if decl == `Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAERun : Wasm.TerminatesWith {} n allocEmptyIdx b
      [.i32 (UInt32.ofNat cap)]
      (fun st' vs => st' = b' ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 addr :: tail) := by
  have hBodyEq : ∀ (fn : Fir.Wasm.Function),
      (fn = emptyWithCapacityFn ∨ fn = mkEmptyFn) →
      FirTalos.function sm fn = .ok gf →
      ∃ elseProg,
        gf.body = [
          .localGet 1, .const 1, .and,
          .iff 0 0 [.localGet 1, .const 1, .shrU, .localSet 2] elseProg,
          .localGet 2, .call allocEmptyIdx, .ret] ++ FirTalos.functionTerminal sm fn ∧
        gf.numParams = 2 ∧ gf.results.length = 1 ∧ gf.locals = [.i32] := by
    intro fn hFn hA
    have hSig := FirTalos.Correctness.function_preserves_signature hA
    rcases hFn with rfl | rfl
    · refine ⟨_, adaptedArr_body_of_map [
          (ResidentAllocator.oomTrapName, oomIdx),
          (ResidentArray.allocateEmptyName, allocEmptyIdx)] hA
          (by simp [hOomCall, hAECall]) rfl,
        by simp [Wasm.Function.numParams, hSig.1]; rfl,
        by simp [hSig.2.2]; rfl,
        by rw [hSig.2.1]; rfl⟩
    · refine ⟨_, adaptedArr_body_of_map [
          (ResidentAllocator.oomTrapName, oomIdx),
          (ResidentArray.allocateEmptyName, allocEmptyIdx)] hA
          (by simp [hOomCall, hAECall]) rfl,
        by simp [Wasm.Function.numParams, hSig.1]; rfl,
        by simp [hSig.2.2]; rfl,
        by rw [hSig.2.1]; rfl⟩
  have hFnChoice : (if decl == `Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = emptyWithCapacityFn ∨
      (if decl == `Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = mkEmptyFn := by
    split <;> simp
  obtain ⟨elseProg, hBody, hNP, hNR, hLoc⟩ := hBodyEq _ hFnChoice hAdapt
  have hEncVal : (Word32.encodeImmediate cap hImm).value = 2 * cap + 1 := by
    simp [Word32.encodeImmediate]; omega
  have hEncLt : 2 * cap + 1 < UInt32.size := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    omega
  have hBit1 : (1 : UInt32) &&& UInt32.ofNat (Word32.encodeImmediate cap hImm).value ≠ 0 := by
    rw [hEncVal, UInt32.and_comm]
    intro hZ
    have hT := congrArg UInt32.toNat hZ
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hEncLt] at hT
    have hMod := Nat.and_one_is_mod (2 * cap + 1)
    change (2 * cap + 1) &&& 1 = 0 at hT
    omega
  have hShr : UInt32.ofNat (Word32.encodeImmediate cap hImm).value >>> (1 % 32) = UInt32.ofNat cap := by
    apply UInt32.toNat_inj.mp
    rw [hEncVal, UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' hEncLt,
      UInt32.toNat_ofNat_of_lt' (by omega)]
    change (2 * cap + 1) >>> 1 = cap
    rw [Nat.shiftRight_eq_div_pow]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value),
      Wasm.Value.i32 erasedW] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 erasedW, Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value)],
        locals := [Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left hBit1]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, show ¬ (2 < 2) by decide,
    show 2 < 2 + 1 by decide, show 2 - 2 = 0 by decide, List.set_cons_zero]
  rw [Wasm.wp_nil]; dsimp only
  refine Wasm.wp_call_tw hAERun ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `Array.emptyWithCapacity` on an immediate `Nat` capacity delegates to `allocateEmptyFn`. -/
theorem emptyWithCapacity_runs_immediate_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocEmptyIdx oomIdx : Nat} {gf : Wasm.Function}
    {b b' : Wasm.Store Unit} {cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {erasedW addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm emptyWithCapacityFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAERun : Wasm.TerminatesWith {} n allocEmptyIdx b
      [.i32 (UInt32.ofNat cap)]
      (fun st' vs => st' = b' ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 addr :: tail) :=
  emptyWrapper_runs_immediate_ok (decl := `Array.emptyWithCapacity) (Or.inl rfl)
    hClosed hOomCall hAECall hAdapt hFound hAERun

/-- `Array.mkEmpty` on an immediate `Nat` capacity delegates to `allocateEmptyFn`. -/
theorem mkEmpty_runs_immediate_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocEmptyIdx oomIdx : Nat} {gf : Wasm.Function}
    {b b' : Wasm.Store Unit} {cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {erasedW addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm mkEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAERun : Wasm.TerminatesWith {} n allocEmptyIdx b
      [.i32 (UInt32.ofNat cap)]
      (fun st' vs => st' = b' ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 addr :: tail) :=
  emptyWrapper_runs_immediate_ok (decl := `Array.mkEmpty) (Or.inr rfl)
    hClosed hOomCall hAECall hAdapt hFound hAERun

/-- Shared OOM propagation for BOTH `emptyWithCapacityFn` and `mkEmptyFn` on an immediate `Nat`
capacity whenever `allocateEmptyFn` traps (either overflow or allocator exhaustion). -/
private theorem emptyWrapper_runs_immediate_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {decl : Name} {idx allocEmptyIdx oomIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {erasedW : UInt32} {tail : List Wasm.Value}
    (_hDecl : decl = `Array.emptyWithCapacity ∨ decl = `Array.mkEmpty)
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm (if decl == `Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocEmptyIdx b [.i32 (UInt32.ofNat cap)] {} = .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBodyEq : ∀ (fn : Fir.Wasm.Function),
      (fn = emptyWithCapacityFn ∨ fn = mkEmptyFn) →
      FirTalos.function sm fn = .ok gf →
      ∃ elseProg,
        gf.body = [
          .localGet 1, .const 1, .and,
          .iff 0 0 [.localGet 1, .const 1, .shrU, .localSet 2] elseProg,
          .localGet 2, .call allocEmptyIdx, .ret] ++ FirTalos.functionTerminal sm fn ∧
        gf.numParams = 2 ∧ gf.locals = [.i32] := by
    intro fn hFn hA
    have hSig := FirTalos.Correctness.function_preserves_signature hA
    rcases hFn with rfl | rfl
    · refine ⟨_, adaptedArr_body_of_map [
          (ResidentAllocator.oomTrapName, oomIdx),
          (ResidentArray.allocateEmptyName, allocEmptyIdx)] hA
          (by simp [hOomCall, hAECall]) rfl,
        by simp [Wasm.Function.numParams, hSig.1]; rfl,
        by rw [hSig.2.1]; rfl⟩
    · refine ⟨_, adaptedArr_body_of_map [
          (ResidentAllocator.oomTrapName, oomIdx),
          (ResidentArray.allocateEmptyName, allocEmptyIdx)] hA
          (by simp [hOomCall, hAECall]) rfl,
        by simp [Wasm.Function.numParams, hSig.1]; rfl,
        by rw [hSig.2.1]; rfl⟩
  have hFnChoice : (if decl == `Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = emptyWithCapacityFn ∨
      (if decl == `Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = mkEmptyFn := by
    split <;> simp
  obtain ⟨elseProg, hBody, hNP, hLoc⟩ := hBodyEq _ hFnChoice hAdapt
  have hEncVal : (Word32.encodeImmediate cap hImm).value = 2 * cap + 1 := by
    simp [Word32.encodeImmediate]; omega
  have hEncLt : 2 * cap + 1 < UInt32.size := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    omega
  have hBit1 : (1 : UInt32) &&& UInt32.ofNat (Word32.encodeImmediate cap hImm).value ≠ 0 := by
    rw [hEncVal, UInt32.and_comm]
    intro hZ
    have hT := congrArg UInt32.toNat hZ
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hEncLt] at hT
    have hMod := Nat.and_one_is_mod (2 * cap + 1)
    change (2 * cap + 1) &&& 1 = 0 at hT
    omega
  have hShr : UInt32.ofNat (Word32.encodeImmediate cap hImm).value >>> (1 % 32) = UInt32.ofNat cap := by
    apply UInt32.toNat_inj.mp
    rw [hEncVal, UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' hEncLt,
      UInt32.toNat_ofNat_of_lt' (by omega)]
    change (2 * cap + 1) >>> 1 = cap
    rw [Nat.shiftRight_eq_div_pow]; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value),
      Wasm.Value.i32 erasedW] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 erasedW, Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value)],
        locals := [Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left hBit1]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, show ¬ (2 < 2) by decide,
    show 2 < 2 + 1 by decide, show 2 - 2 = 0 by decide, List.set_cons_zero]
  rw [Wasm.wp_nil]; dsimp only
  exact wp_call_trap hAEOom rfl

theorem emptyWithCapacity_runs_immediate_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocEmptyIdx oomIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {erasedW : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm emptyWithCapacityFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocEmptyIdx b [.i32 (UInt32.ofNat cap)] {} = .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail) {} =
        .Trap bOom "unreachable" :=
  emptyWrapper_runs_immediate_oom (decl := `Array.emptyWithCapacity) (Or.inl rfl)
    hClosed hOomCall hAECall hAdapt hFound hAEOom

theorem mkEmpty_runs_immediate_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocEmptyIdx oomIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {erasedW : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm mkEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocEmptyIdx b [.i32 (UInt32.ofNat cap)] {} = .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail) {} =
        .Trap bOom "unreachable" :=
  emptyWrapper_runs_immediate_oom (decl := `Array.mkEmpty) (Or.inr rfl)
    hClosed hOomCall hAECall hAdapt hFound hAEOom

/-- `StoreView` + `ZeroTail` + report-bytes frame lemma for `allocateEmptyFn` on the **free-list reuse**
path: given a reused block `blk` of size `arrayAllocBytes cap`, the empty-array header and complete
post-header clear preserve `StoreView start g`, re-establish `ZeroTail`, and preserve every
panic-report byte in `[heapBase, start)`. -/
theorem allocateEmpty_storeView_reuse {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx allocIdx cap : Nat} {gf gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {blk : ReleasedBlock} {rest : ReleasedBlockIndex}
    {tInit : MemoryState} {aInit : Word32} {tail : List Wasm.Value}
    (sv : StoreView start g a b)
    (hZeroTail : ZeroTail b)
    (hStartBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hRelAbove : ∀ y ∈ a.host.runtime.heap.released, start ≤ y.address.value)
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm allocateEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hFits : arrayAllocBytes cap < UInt32.size)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (arrayAllocBytes cap) = some (blk, rest))
    (hInitBound : aInit.value + arrayAllocBytes cap ≤ tInit.memory.size)
    (hInitHeader : ∀ j (hj : j < 8) r, r < 4 →
      tInit.memory[aInit.value + 4 * j + r]? =
        some (LinearMemory.byte32
          ([ObjectKind.opaque.code, liveFlag, 1, UInt32.ofNat (arrayAllocBytes cap),
            ResidentArray.arrayMarker, 0, UInt32.ofNat cap, 0][j]'(by simp; exact hj)) (8 * r)))
    (hInitZero : ∀ off, headerBytes ≤ off → off < arrayAllocBytes cap →
      tInit.memory[aInit.value + off]? = some 0) :
    ∃ b',
      StoreView start g
        (setHeap a (a.host.runtime.heap.moveTo tInit aInit blk) rest) b' ∧
      ZeroTail b' ∧
      b' = { b with mem := b'.mem } ∧
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) ∧
      Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat cap) :: tail)
        (fun st' out => st' = b' ∧ out = .i32 (UInt32.ofNat blk.address.value) :: tail) := by
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hStartBase hStartLe
  have hAllocNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
  have hAllocAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
    rw [hClosed]; simpa using hAllocFound
  obtain ⟨place, value, hPlace, hBlkBytes, _, hBlkLim, _, hAt1, hLists1, hAllocRun⟩ :=
    allocBlock_storeView_reuse sv hBase hAllocAdapt hAllocNotImp hAllocAt hTake
  obtain ⟨before, after, hBlocksEq, hRestEq, _, _⟩ := takeExact_split hTake
  have hBlkMem : blk ∈ a.host.runtime.heap.released := by simp [hBlocksEq]
  have hBlkStart : start ≤ blk.address.value := hRelAbove blk hBlkMem
  have hRestMem : ∀ y ∈ rest, y ∈ a.host.runtime.heap.released := fun y hy => by
    rw [hBlocksEq]; rw [hRestEq, List.mem_append] at hy; rcases hy with hy | hy <;> simp [hy]
  have hFitsF : a.host.runtime.heap.heapCursor < UInt32.size := sv.lists.fits
  have hBlkAddrNat : (UInt32.ofNat blk.address.value).toNat = blk.address.value :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hB1MemPages : (b.mem.write32 place value).pages = b.mem.pages := rfl
  have hBlockEnd : blk.address.value + arrayAllocBytes cap ≤ a.host.runtime.heap.heapCursor := by
    exact hBlkLim
  have hAddrEndFit : (UInt32.ofNat blk.address.value).toNat + arrayAllocBytes cap ≤ UInt32.size := by
    rw [hBlkAddrNat]
    exact Nat.le_trans hBlockEnd (Nat.le_of_lt hFitsF)
  have hAddrEndIn : (UInt32.ofNat blk.address.value).toNat + arrayAllocBytes cap ≤
      (b.mem.write32 place value).pages * wasmPageBytes := by
    rw [hBlkAddrNat, hB1MemPages]
    exact Nat.le_trans hBlockEnd hAt1.inside
  let mem2 := allocateEmptyMemory (b.mem.write32 place value)
    (UInt32.ofNat blk.address.value) cap
  have hMem2Pages : mem2.pages = b.mem.pages := by
    dsimp only [mem2]; simp
  have hAddrEndFitU : (UInt32.ofNat blk.address.value).toNat + arrayAllocBytes cap ≤ UInt32.size := hAddrEndFit
  have hMem2Out : ∀ x, x < blk.address.value ∨ blk.address.value + arrayAllocBytes cap ≤ x →
      mem2.bytes x = (b.mem.write32 place value).bytes x := by
    intro x hx
    dsimp only [mem2]
    apply allocateEmptyMemory_outside hAddrEndFitU
    simpa [hBlkAddrNat] using hx
  have hMem2In : ∀ off, off < arrayAllocBytes cap →
      tInit.memory[aInit.value + off]? = some (mem2.bytes (blk.address.value + off)) := by
    intro off hOff
    by_cases hHdr : off < headerBytes
    · have hj : off / 4 < 8 := by unfold headerBytes at hHdr; omega
      have hr : off % 4 < 4 := Nat.mod_lt off (by decide)
      have hDecomp : 4 * (off / 4) + off % 4 = off := by omega
      have hHdrEq := hInitHeader (off / 4) hj (off % 4) hr
      rw [Nat.add_assoc, hDecomp] at hHdrEq
      have hInW := writeHeader32Aux2_inside (b.mem.write32 place value)
        (addr := UInt32.ofNat blk.address.value) (kindCode := ObjectKind.opaque.code)
        (aux0 := ResidentArray.arrayMarker) (aux1 := 0) (aux2 := UInt32.ofNat cap)
        (allocBytes := UInt32.ofNat (arrayAllocBytes cap))
        (j := off / 4) (r := off % 4) (by rw [hBlkAddrNat]; have := arrayAllocBytes_least cap; omega) hj hr
      rw [hBlkAddrNat, Nat.add_assoc, hDecomp] at hInW
      have hHeaderBefore : blk.address.value + off <
          (UInt32.ofNat blk.address.value).toNat + headerBytes := by
        have hNat : blk.address.value + off < blk.address.value + headerBytes :=
          Nat.add_lt_add_left hHdr blk.address.value
        simpa [hBlkAddrNat] using hNat
      have hFinalHeader := allocateEmptyMemory_header_preserved
        (mem := b.mem.write32 place value) (addr := UInt32.ofNat blk.address.value)
        (cap := cap) (x := blk.address.value + off) hHeaderBefore
      dsimp only [mem2]
      rw [hFinalHeader, hHdrEq, hInW]
    · have hGe : headerBytes ≤ off := Nat.le_of_not_lt hHdr
      have hFinalZero : mem2.bytes (blk.address.value + off) = 0 := by
        dsimp only [mem2]
        simpa [hBlkAddrNat] using
          (allocateEmptyMemory_tail_zero (mem := b.mem.write32 place value)
            (addr := UInt32.ofNat blk.address.value) (cap := cap) hFits ⟨hGe, hOff⟩)
      rw [hInitZero off hGe hOff, hFinalZero]
  have hWriteEnd : place.toNat + 4 ≤ a.host.runtime.heap.heapCursor := by
    rcases hPlace with rfl | ⟨y, hy, rfl⟩
    · have hSlotLt : slot (arrayAllocBytes cap) < 256 := slot_lt (arrayAllocBytes cap)
      have hEnt := entry_toNat hSlotLt
      have hFrontierBase := hAt1.base
      unfold heapBase at hFrontierBase
      rw [hEnt]
      omega
    · have hYDead := sv.lists.dead y (hRestMem y hy)
      have hYLeast := sv.lists.least y (hRestMem y hy)
      have hYLim := hYDead.limit
      have hYMin : headerBytes + 4 ≤ y.bytes := by
        change headerBytes + 4 ≤ y.bytes at hYLeast
        exact hYLeast
      have hLinkFit : y.address.value + headerBytes < UInt32.size := by
        have hMin : headerBytes ≤ y.bytes := by omega
        have hBlockEndLe : y.address.value + headerBytes ≤ y.address.value + y.bytes :=
          Nat.add_le_add_left hMin y.address.value
        exact Nat.lt_of_le_of_lt (Nat.le_trans hBlockEndLe hYLim) hFitsF
      have hLink : (linkAt y).toNat = y.address.value + headerBytes := by
        unfold linkAt
        exact UInt32.toNat_ofNat_of_lt' hLinkFit
      calc
        (linkAt y).toNat + 4 = y.address.value + headerBytes + 4 := by rw [hLink]
        _ ≤ y.address.value + y.bytes := Nat.add_le_add_left hYMin y.address.value
        _ ≤ a.host.runtime.heap.heapCursor := hYLim
  have hAddrEndMem : blk.address.value + arrayAllocBytes cap ≤ b.mem.pages * wasmPageBytes := by
    simpa [hBlkAddrNat, hB1MemPages] using hAddrEndIn
  have hWriteOutside : ∀ x, b.mem.pages * wasmPageBytes ≤ x → place.toNat + 4 ≤ x := by
    intro x hx
    have hFrontierBound := hAt1.inside
    rw [hB1MemPages] at hFrontierBound
    exact Nat.le_trans hWriteEnd (Nat.le_trans hFrontierBound hx)
  have hZeroTail' : ZeroTail { b with mem := mem2 } := by
    intro x hx
    have hxB : b.mem.pages * wasmPageBytes ≤ x := by simpa [hMem2Pages] using hx
    have hAllocOut : blk.address.value + arrayAllocBytes cap ≤ x := Nat.le_trans hAddrEndMem hxB
    have hOut := hMem2Out x (Or.inr hAllocOut)
    rw [hOut, mem_write32_byte_outside (Or.inr (hWriteOutside x hxB))]
    exact hZeroTail x hxB
  have hSV' := storeView_after_block_reuse sv hStartBase hBlkStart hTake hPlace hLists1
    hMem2Pages hMem2Out hInitBound hMem2In
  have hRep := reportBytes_after_block_reuse hStartBase hBlkStart hPlace
    (fun y hy => hRelAbove y (hRestMem y hy))
    (fun y hy => (sv.lists.dead y (hRestMem y hy)).limit)
    (fun y hy => sv.lists.least y (hRestMem y hy))
    hFitsF hMem2Out
  have hAllocEvidence : ArrayAllocationRun n allocIdx b
      { b with mem := b.mem.write32 place value }
      (arrayAllocBytes cap) (UInt32.ofNat blk.address.value) :=
    ⟨hAllocRun, hAddrEndFit, hAddrEndIn⟩
  have hRun := allocateEmpty_runs_ok (tail := tail) hClosed hOomCall hAllocCall hAdapt hFound hFits
    hAllocEvidence
  exact ⟨{ b with mem := mem2 }, hSV', hZeroTail', rfl, hRep, hRun⟩

/-- `StoreView` + `ZeroTail` + globals/report-bytes frame lemma for `allocateEmptyFn` on the
**frontier bump** path! -/
theorem allocateEmpty_storeView_bump {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx allocIdx cap : Nat} {gf gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {s' : MemoryState} {tail : List Wasm.Value}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hInvS : a.host.runtime.heap.FrontierInvariant)
    (hPageAligned : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZeroTail : ZeroTail b)
    (hCap : b.mem.pages ≤ b.memoryCap n 0)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm allocateEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (arrayAllocBytes cap) = none)
    (hFits : a.host.runtime.heap.heapCursor + arrayAllocBytes cap < UInt32.size)
    (hRoom : pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) ≤ b.memoryCap n 0)
    (hCur' : s'.heapCursor = a.host.runtime.heap.heapCursor + arrayAllocBytes cap)
    (hSz' : s'.memory.size = (a.host.runtime.heap.memory.growToFit
      (a.host.runtime.heap.heapCursor + arrayAllocBytes cap)).size)
    (hBelow' : ∀ x, x < a.host.runtime.heap.heapCursor →
      s'.memory[x]? = a.host.runtime.heap.memory[x]?)
    (hAbove' : ∀ x, a.host.runtime.heap.heapCursor + arrayAllocBytes cap ≤ x → x < s'.memory.size →
      s'.memory[x]? = some 0)
    (hHdr' : ∀ j (hj : j < 8) r, r < 4 →
      s'.memory[a.host.runtime.heap.heapCursor + 4 * j + r]? =
        some (LinearMemory.byte32
          ([ObjectKind.opaque.code, liveFlag, 1, UInt32.ofNat (arrayAllocBytes cap),
            ResidentArray.arrayMarker, 0, UInt32.ofNat cap, 0][j]'(by simp; exact hj)) (8 * r)))
    (hPayload' : ∀ off, headerBytes ≤ off → off < arrayAllocBytes cap →
      s'.memory[a.host.runtime.heap.heapCursor + off]? = some 0) :
    let frontier := a.host.runtime.heap.heapCursor
    ∃ b',
      s'.memory.size % wasmPageBytes = 0 ∧
      ZeroTail b' ∧
      StoreView start g (setHeap a s' a.host.runtime.heap.released) b' ∧
      b'.mem.pages ≤ b'.memoryCap n 0 ∧
      b' = { b with mem := b'.mem, globals := b'.globals } ∧
      b'.globals.globals.length = b.globals.globals.length ∧
      (∀ j, j ≠ g → b'.globals.globals[j]? = b.globals.globals[j]?) ∧
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) ∧
      Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat cap) :: tail)
        (fun st' out => st' = b' ∧ out = .i32 (UInt32.ofNat frontier) :: tail) := by
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hStartBase hStartLe
  have hAllocNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
  have hAllocAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
    rw [hClosed]; simpa using hAllocFound
  obtain ⟨hAt1, hLists1, hCap1, hAllocRun⟩ :=
    allocBlock_storeView_bump sv hBase hCap hAllocAdapt hAllocNotImp hAllocAt hMem32
      hTake (arrayAllocBytes_least cap) (arrayAllocBytes_aligned cap) hFits hRoom
  let frontier := a.host.runtime.heap.heapCursor
  let b1 := bumped b g (frontier + arrayAllocBytes cap)
  have hExtentFits : arrayAllocBytes cap < UInt32.size := by
    omega
  have hFAddrNat : (UInt32.ofNat frontier).toNat = frontier :=
    UInt32.toNat_ofNat_of_lt' (by dsimp only [frontier]; omega)
  have hAddrEndFit : (UInt32.ofNat frontier).toNat + arrayAllocBytes cap ≤ UInt32.size := by
    rw [hFAddrNat]
    omega
  have hAddrEndIn : (UInt32.ofNat frontier).toNat + arrayAllocBytes cap ≤
      b1.mem.pages * wasmPageBytes := by
    rw [hFAddrNat]
    exact hAt1.inside
  let mem2 := allocateEmptyMemory b1.mem (UInt32.ofNat frontier) cap
  have hMem2Pages : mem2.pages = b1.mem.pages := by
    dsimp only [mem2]; simp
  have hB1Bytes : ∀ x, b1.mem.bytes x = b.mem.bytes x := fun _ => rfl
  have hMem2Out : ∀ x, x < frontier ∨ frontier + arrayAllocBytes cap ≤ x →
      mem2.bytes x = b.mem.bytes x := by
    intro x hx
    have hOut := allocateEmptyMemory_outside (mem := b1.mem) (addr := UInt32.ofNat frontier)
      (cap := cap) (x := x) hAddrEndFit (by simpa [hFAddrNat] using hx)
    exact hOut.trans (hB1Bytes x)
  have hMem2ZeroAboveFrontier : ∀ off, headerBytes ≤ off → off < arrayAllocBytes cap →
      mem2.bytes (frontier + off) = 0 := by
    intro off hLo hHi
    dsimp only [mem2]
    simpa [hFAddrNat] using
      (allocateEmptyMemory_tail_zero (mem := b1.mem) (addr := UInt32.ofNat frontier)
        (cap := cap) hExtentFits ⟨hLo, hHi⟩)
  have hIn' : ∀ off, off < arrayAllocBytes cap →
      s'.memory[frontier + off]? = some (mem2.bytes (frontier + off)) := by
    intro off hOff
    by_cases hHdr : off < headerBytes
    · have hj : off / 4 < 8 := by unfold headerBytes at hHdr; omega
      have hr : off % 4 < 4 := Nat.mod_lt off (by decide)
      have hDecomp : 4 * (off / 4) + off % 4 = off := by omega
      have hInW := writeHeader32Aux2_inside b1.mem
        (addr := UInt32.ofNat frontier) (kindCode := ObjectKind.opaque.code)
        (aux0 := ResidentArray.arrayMarker) (aux1 := 0) (aux2 := UInt32.ofNat cap)
        (allocBytes := UInt32.ofNat (arrayAllocBytes cap))
        (j := off / 4) (r := off % 4) (by rw [hFAddrNat]; have := arrayAllocBytes_least cap; omega) hj hr
      rw [hFAddrNat, Nat.add_assoc, hDecomp] at hInW
      have hHdrEq := hHdr' (off / 4) hj (off % 4) hr
      rw [Nat.add_assoc, hDecomp] at hHdrEq
      have hHeaderBefore : frontier + off <
          (UInt32.ofNat frontier).toNat + headerBytes := by
        have hNat : frontier + off < frontier + headerBytes :=
          Nat.add_lt_add_left hHdr frontier
        simpa [hFAddrNat] using hNat
      have hFinalHeader := allocateEmptyMemory_header_preserved
        (mem := b1.mem) (addr := UInt32.ofNat frontier) (cap := cap)
        (x := frontier + off) hHeaderBefore
      dsimp only [mem2]
      rw [hFinalHeader, hHdrEq, hInW]
    · have hGe : headerBytes ≤ off := Nat.le_of_not_lt hHdr
      rw [hPayload' off hGe hOff]
      rw [hMem2ZeroAboveFrontier off hGe hOff]
  obtain ⟨hPA', hZT', hSV'⟩ := storeView_after_block_bump sv hBase hStartLe hInvS hPageAligned
    hZeroTail (arrayAllocBytes_aligned cap) hFits hAt1 hLists1 hMem2Pages hMem2Out
    hCur' hSz' hBelow' hAbove' hIn'
  obtain ⟨hBFrame, hGLen, hGOther⟩ := bumped_globals_frame b g (frontier + arrayAllocBytes cap) mem2
  have hCap' : ({ b1 with mem := mem2 } : Store Unit).mem.pages ≤
      ({ b1 with mem := mem2 } : Store Unit).memoryCap n 0 := by
    simpa [Wasm.Store.memoryCap, hMem2Pages] using hCap1
  have hRep : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x := fun x _ hLt =>
    hMem2Out x (Or.inl (Nat.lt_of_lt_of_le hLt hStartLe))
  have hAllocEvidence : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes cap) (UInt32.ofNat frontier) :=
    ⟨hAllocRun, hAddrEndFit, hAddrEndIn⟩
  have hRun := allocateEmpty_runs_ok (tail := tail) hClosed hOomCall hAllocCall hAdapt hFound
    (by omega) hAllocEvidence
  exact ⟨{ b1 with mem := mem2 }, hPA', hZT', hSV', hCap', hBFrame, hGLen, hGOther, hRep, hRun⟩

/-! ### 4C. `swapElementsFn` (`fir_array_swap_elements`) and `Array.swap` (`swapTrustedFn`) -/

theorem arraySlotAddr_eq (a idx : UInt32) :
    arraySlotAddr a idx = a + UInt32.ofNat headerBytes + 4 * idx := by
  unfold arraySlotAddr
  rw [u32_double_double, UInt32.add_comm (4 * idx), UInt32.add_comm (UInt32.ofNat headerBytes) a]

theorem arraySlotAddr_toNat {a idx : UInt32} (hFit : a.toNat + headerBytes + 4 * idx.toNat < UInt32.size) :
    (arraySlotAddr a idx).toNat = a.toNat + headerBytes + 4 * idx.toNat := by
  rw [arraySlotAddr_eq]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_mul,
    UInt32.toNat_ofNat_of_lt' (by omega), show (4 : UInt32).toNat = 4 by rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `swapElementsFn` (`fir_array_swap_elements`) swaps the two 4-byte object slots at
`arraySlotAddr a i` and `arraySlotAddr a j` (working uniformly for both `i ≠ j` and `i = j`). -/
theorem swapElements_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx : Nat} {gf : Wasm.Function} {b : Wasm.Store Unit}
    {a i j : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm swapElementsFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hIn1 : (arraySlotAddr a i).toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hIn2 : (arraySlotAddr a j).toNat + 4 ≤ b.mem.pages * wasmPageBytes) :
    let s1 := arraySlotAddr a i
    let s2 := arraySlotAddr a j
    Wasm.TerminatesWith {} n idx b ([.i32 j, .i32 i, .i32 a] ++ tail)
      (fun b' out =>
        b' = { b with mem := (b.mem.write32 s1 (b.mem.read32 s2)).write32 s2 (b.mem.read32 s1) } ∧
        out = tail) := by
  have hBody : gf.body =
      (elementAddressProg 0 1 4 ++
        elementAddressProg 0 2 5 ++
        [.localGet 4, .load32 0, .localSet 6,
         .localGet 5, .load32 0, .localSet 7,
         .localGet 4, .localGet 7, .store32 0,
         .localGet 5, .localGet 6, .store32 0,
         .ret]) ++
      FirTalos.functionTerminal sm swapElementsFn :=
    adaptedArr_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 0 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  have hBound1 : ¬ ((arraySlotAddr a i).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hIn1; simp; omega
  have hBound2 : ¬ ((arraySlotAddr a j).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hIn2; simp; omega
  have hBound2W : ¬ ((arraySlotAddr a j).toNat + (0 : UInt32).toNat + 4 >
      (b.mem.write32 (arraySlotAddr a i) (b.mem.read32 (arraySlotAddr a j))).pages * 65536) := by
    simpa [Wasm.Mem.write32] using hBound2
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 j, Wasm.Value.i32 i, Wasm.Value.i32 a] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 a, Wasm.Value.i32 i, Wasm.Value.i32 j],
        locals := [Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq, List.append_assoc, List.append_assoc]
  refine wp_elementAddressProg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine wp_elementAddressProg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  change Wasm.wp n
    (.localGet 4 :: .load32 0 :: .localSet 6 ::
      .localGet 5 :: .load32 0 :: .localSet 7 ::
      .localGet 4 :: .localGet 7 :: .store32 0 ::
      .localGet 5 :: .localGet 6 :: .store32 0 ::
      .ret :: FirTalos.functionTerminal sm swapElementsFn) _ b
    { params := [.i32 a, .i32 i, .i32 j],
      locals := [.i32 0, .i32 (arraySlotAddr a i), .i32 (arraySlotAddr a j), .i32 0, .i32 0],
      values := [] } {}
  simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons,
    Wasm.wp_store32_cons, Wasm.wp_ret_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (4 < 3) by decide, show 4 < 3 + 5 by decide, show 4 - 3 = 1 by decide,
    show ¬ (5 < 3) by decide, show 5 < 3 + 5 by decide, show 5 - 3 = 2 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 5 by decide, show 6 - 3 = 3 by decide,
    show ¬ (7 < 3) by decide, show 7 < 3 + 5 by decide, show 7 - 3 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, UInt32.add_zero,
    ite_eq_right hBound1, ite_eq_right hBound2, ite_eq_right hBound2W,
    FunctionBodyPost, hNP, hNR, List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- Frame properties of the memory produced by `swapElements_runs`: preserves `pages`,
`SameTail`, and every byte outside `[s1, s1 + 4) ∪ [s2, s2 + 4)`. -/
theorem swapElements_frame (mem : Wasm.Mem) (s1 s2 : UInt32)
    (hIn1 : s1.toNat + 4 ≤ mem.pages * wasmPageBytes)
    (hIn2 : s2.toNat + 4 ≤ mem.pages * wasmPageBytes) :
    let mem' := (mem.write32 s1 (mem.read32 s2)).write32 s2 (mem.read32 s1)
    mem'.pages = mem.pages ∧
    FirTalos.ResidentIncrement.SameTail mem mem' ∧
    (∀ x, (x < s1.toNat ∨ s1.toNat + 4 ≤ x) → (x < s2.toNat ∨ s2.toNat + 4 ≤ x) →
      mem'.bytes x = mem.bytes x) := by
  refine ⟨rfl, (FirTalos.ResidentIncrement.SameTail.write32 hIn1).trans
    (FirTalos.ResidentIncrement.SameTail.write32 (by simpa [Wasm.Mem.write32] using hIn2)),
    fun x h1 h2 => ?_⟩
  rw [mem_write32_byte_outside h2, mem_write32_byte_outside h1]

/-- Exclusive (`refCount = 1`) execution refinement for `swapTrustedFn` (`fir_ext_Array_swap`):
decodes immediate indices `i, j`, delegates to `swapElementsFn`, returns `a` in place with
0 bytes allocated. -/
theorem swapTrusted_runs_exclusive {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx swapElemIdx : Nat} {gf : Wasm.Function}
    {b b' : Wasm.Store Unit} {a : UInt32} {hdr : Header}
    {i j : Nat} {hi : i ≤ maxImmediatePayload} {hj : j ≤ maxImmediatePayload}
    {e0 p1 p2 : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSwapCall : FirTalos.callIndex? sm (.declaration ResidentArray.swapElementsName) = some swapElemIdx)
    (hAdapt : FirTalos.function sm swapTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hSwapRun : Wasm.TerminatesWith {} n swapElemIdx b
      [.i32 (UInt32.ofNat j), .i32 (UInt32.ofNat i), .i32 a]
      (fun st' vs => st' = b' ∧ vs = [])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 p2, .i32 p1,
        .i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
        .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
        .i32 a, .i32 e0] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 a :: tail) := by
  obtain ⟨sharedTail, hBody⟩ := adaptedArr_body_prefix (k := 22)
    [(ResidentArray.swapElementsName, swapElemIdx)] hAdapt (by simp [hSwapCall])
    (prog := [
      .localGet 1, .extendUI32, .wrapI64, .localSet 8,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 7,
      .localGet 2, .const 1, .shrU, .localSet 12,
      .localGet 3, .const 1, .shrU, .localSet 13,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 10,
      .localGet 10,
      .iff 0 0 [.localGet 8, .localGet 12, .localGet 13, .call swapElemIdx, .localGet 1, .ret] []]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hShr : ∀ (k : Nat) (hk : k ≤ maxImmediatePayload),
      UInt32.ofNat (Word32.encodeImmediate k hk).value >>> (1 % 32) = UInt32.ofNat k := by
    intro k hk
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    have hV : (Word32.encodeImmediate k hk).value = 2 * k + 1 := by simp [Word32.encodeImmediate]; omega
    apply UInt32.toNat_inj.mp
    rw [hV, UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    change (2 * k + 1) >>> 1 = k
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      (([Wasm.Value.i32 p2, Wasm.Value.i32 p1,
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
         Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          Wasm.Value.i32 p1, Wasm.Value.i32 p2],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide, show 8 - 6 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    hShr i hi, hShr j hj, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show 2 < 6 by decide, show 3 < 6 by decide,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide, show 7 - 6 = 1 by decide,
    show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide, show 12 - 6 = 6 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, show 13 - 6 = 7 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, show 10 - 6 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide, show 8 - 6 = 2 by decide,
    show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide, show 12 - 6 = 6 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, show 13 - 6 = 7 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hSwapRun ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 6 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-! ### 4D. Reusable WP Lemmas: `retireTransferredArray`, `consumeSharedArray`, & Copy Loops -/

/-- Compiled Wasm program corresponding to `ResidentArray.retireTransferredArray`. -/
def retireTransferredArrayProg (inAddrIdx recycleIdx : Nat) : Wasm.Program := [
  .localGet inAddrIdx, .const ObjectKind.freed.code, .store32 (UInt32.ofNat headerKindOffset),
  .localGet inAddrIdx, .const 0, .store32 (UInt32.ofNat headerFlagsOffset),
  .localGet inAddrIdx, .const 0, .store32 (UInt32.ofNat headerRefCountOffset),
  .localGet inAddrIdx, .const 0, .store32 (UInt32.ofNat headerAux0Offset),
  .localGet inAddrIdx, .const 0, .store32 (UInt32.ofNat headerAux1Offset),
  .localGet inAddrIdx, .const 0, .store32 (UInt32.ofNat headerAux2Offset),
  .localGet inAddrIdx, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
  .localGet inAddrIdx, .call recycleIdx]

/-- `retireTransferredArrayProg` writes `releaseHeaderMemory st.mem a` (leaving `allocationBytes`
intact) and invokes `ResidentAllocator.recycleName`, connecting directly to `StoreView.markDead`
and `Reuse.recycle_push` / `StoreView.push`. -/
theorem wp_retireTransferredArrayProg {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st st' : Wasm.Store Unit} {l : Wasm.Locals}
    {inAddrIdx recycleIdx : Nat} {a : UInt32}
    (hVal : l.values = [])
    (hGet : l.get inAddrIdx = some (.i32 a))
    (hBound : a.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hRecycle : Wasm.TerminatesWith {} n recycleIdx { st with mem := releaseHeaderMemory st.mem a }
      [.i32 a] (fun next vs => next = st' ∧ vs = []))
    (hCont : Wasm.wp n rest Q st' l {}) :
    Wasm.wp n (retireTransferredArrayProg inAddrIdx recycleIdx ++ rest) Q st l {} := by
  have hU : UInt32.size = 4294967296 := rfl
  have hIn : ∀ off : Nat, off ≤ 28 →
      ¬ (a.toNat + (UInt32.ofNat off).toNat + 4 > st.mem.pages * 65536) := fun off ho => by
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    unfold wasmPageBytes headerBytes at hBound; omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  have hWrPages : ∀ (m : Wasm.Mem) (p v : UInt32), (m.write32 p v).pages = m.pages := fun _ _ _ => rfl
  rw [← locals_withValues_eq_self hVal]
  unfold retireTransferredArrayProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGet,
    Wasm.wp_const_cons, Wasm.wp_store32_cons, hWrPages,
    ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8,
    ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24, ite_eq_right hIn28]
  refine Wasm.wp_call_tw hRecycle ?_
  rintro next _ ⟨rfl, rfl⟩
  rw [locals_withValues_eq_self hVal]
  exact hCont

/-- Compiled Wasm program corresponding to `ResidentArray.consumeSharedArray`. -/
def consumeSharedArrayProg (arrIdx inAddrIdx rcIdx : Nat) : Wasm.Program := [
  .localGet arrIdx, .load32 (UInt32.ofNat headerFlagsOffset),
  .const persistentFlag, .and, .const persistentFlag, .eq,
  .iff 0 0 [] [
    .localGet inAddrIdx, .load32 (UInt32.ofNat headerRefCountOffset), .localSet rcIdx,
    .const 1, .localGet rcIdx, .ltU, .iff 0 0 [] [.unreachable],
    .const stickyRefCountThresholdU32, .localGet rcIdx, .ltU,
    .iff 0 0 [] [
      .localGet inAddrIdx, .localGet rcIdx, .const 1, .sub,
      .store32 (UInt32.ofNat headerRefCountOffset)]]]

/-- `consumeSharedArrayProg` is a no-op on a persistent array (`hdr.flags &&& persistentFlag = persistentFlag`). -/
theorem wp_consumeSharedArray_persistent {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l : Wasm.Locals}
    {arrIdx inAddrIdx rcIdx : Nat} {a : UInt32} {hdr : Header}
    (hVal : l.values = [])
    (hHdr : HeaderAt st.mem a hdr)
    (hGetArr : l.get arrIdx = some (.i32 a))
    (hPers : hdr.flags &&& persistentFlag = persistentFlag)
    (hCont : Wasm.wp n rest Q st l {}) :
    Wasm.wp n (consumeSharedArrayProg arrIdx inAddrIdx rcIdx ++ rest) Q st l {} := by
  have hW1 : hdr.words[1]? = some hdr.flags := rfl
  rw [← locals_withValues_eq_self hVal]
  unfold consumeSharedArrayProg
  simp only [List.cons_append, List.nil_append]
  refine wp_field_eq (i := 1) hHdr (locals_get_withValues _ hGetArr) hW1 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, UInt32.and_comm persistentFlag hdr.flags,
    hPers, Wasm.wp_eq_cons, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hVal]
  exact hCont

/-- `consumeSharedArrayProg` decrements `headerRefCountOffset` by 1 for an ordinary shared array
(`1 < hdr.refCount ≤ stickyRefCountThresholdU32`), or leaves memory unchanged when sticky
(`stickyRefCountThresholdU32 < hdr.refCount`). -/
theorem wp_consumeSharedArray_shared {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l l1 : Wasm.Locals}
    {arrIdx inAddrIdx rcIdx : Nat} {a : UInt32} {hdr : Header}
    (hVal : l.values = [])
    (hHdr : HeaderAt st.mem a hdr)
    (hGetArr : l.get arrIdx = some (.i32 a))
    (hGetIn0 : l.get inAddrIdx = some (.i32 a))
    (hSetRc : l.set? rcIdx (.i32 hdr.refCount) = some l1)
    (hGetRc1 : l1.get rcIdx = some (.i32 hdr.refCount))
    (hGetIn1 : l1.get inAddrIdx = some (.i32 a))
    (hNotPers : hdr.flags &&& persistentFlag ≠ persistentFlag)
    (hShared : (1 : UInt32) < hdr.refCount)
    (hCont : Wasm.wp n rest Q
      (if stickyRefCountThresholdU32 < hdr.refCount then st
       else { st with mem := st.mem.write32 (a + UInt32.ofNat headerRefCountOffset) (hdr.refCount - 1) })
      l1 {}) :
    Wasm.wp n (consumeSharedArrayProg arrIdx inAddrIdx rcIdx ++ rest) Q st l {} := by
  have hV1 : l1.values = [] := (locals_set?_values hSetRc).trans hVal
  have hW1 : hdr.words[1]? = some hdr.flags := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hIn8 : ¬ (a.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > st.mem.pages * 65536) := by
    have hBound := hHdr.bound
    have hH : headerBytes = 32 := rfl
    have hO : (UInt32.ofNat headerRefCountOffset).toNat = 8 := by decide
    unfold wasmPageBytes at hBound; omega
  rw [← locals_withValues_eq_self hVal]
  unfold consumeSharedArrayProg
  simp only [List.cons_append, List.nil_append]
  refine wp_field_eq (i := 1) hHdr (locals_get_withValues _ hGetArr) hW1 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, UInt32.and_comm persistentFlag hdr.flags,
    Wasm.wp_eq_cons, ite_eq_right hNotPers]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hVal]
  refine wp_field_eq (i := 2) hHdr hGetIn0 hW2 ?_
  simp only [Wasm.wp_localSet_cons, locals_set?_withValues _ hSetRc,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_withValues _ hGetRc1,
    Wasm.wp_ltU_cons, ite_eq_left hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, locals_get_withValues _ hGetRc1, Wasm.wp_ltU_cons]
  by_cases hSticky : stickyRefCountThresholdU32 < hdr.refCount
  · rw [ite_eq_left hSticky]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    rw [Wasm.wp_nil]; dsimp only
    have hE : ({ params := l1.params, locals := l1.locals, values := [] } : Wasm.Locals) = l1 :=
      locals_withValues_eq_self hV1
    rw [hE]
    simpa [hSticky] using hCont
  · rw [ite_eq_right hSticky]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_withValues _ hGetIn1, locals_get_withValues _ hGetRc1,
      Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_store32_cons, ite_eq_right hIn8]
    rw [Wasm.wp_nil]; dsimp only
    rw [Wasm.wp_nil]; dsimp only
    have hE : ({ params := l1.params, locals := l1.locals, values := [] } : Wasm.Locals) = l1 :=
      locals_withValues_eq_self hV1
    rw [hE]
    simpa [hSticky] using hCont

/-- Sequential copy of `k` 4-byte object slots from `f 0, ..., f (k - 1)` into `dst, dst + 4, ...`. -/
def copyMemWords (mem : Wasm.Mem) (dst : UInt32) (f : Nat → UInt32) : Nat → Wasm.Mem
  | 0 => mem
  | k + 1 => (copyMemWords mem dst f k).write32 (dst + UInt32.ofNat (4 * k)) (f k)

theorem copyMemWords_pages (mem : Wasm.Mem) (dst : UInt32) (f : Nat → UInt32) (k : Nat) :
    (copyMemWords mem dst f k).pages = mem.pages := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [copyMemWords, Wasm.Mem.write32] using ih

theorem copyMemWords_outside (mem : Wasm.Mem) {dst : UInt32} {f : Nat → UInt32} {k x : Nat}
    (hFit : dst.toNat + 4 * k ≤ UInt32.size)
    (hOut : x < dst.toNat ∨ dst.toNat + 4 * k ≤ x) :
    (copyMemWords mem dst f k).bytes x = mem.bytes x := by
  have hU : UInt32.size = 4294967296 := rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [copyMemWords]
    have hK : (dst + UInt32.ofNat (4 * k)).toNat = dst.toNat + 4 * k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [mem_write32_byte_outside (by omega)]
    exact ih (by omega) (by omega)

theorem copyMemWords_read32_inside (mem : Wasm.Mem) {dst : UInt32} {f : Nat → UInt32} {k j : Nat}
    (hFit : dst.toNat + 4 * k ≤ UInt32.size) (hj : j < k) :
    (copyMemWords mem dst f k).read32 (dst + UInt32.ofNat (4 * j)) = f j := by
  have hU : UInt32.size = 4294967296 := rfl
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [copyMemWords]
    have hK : (dst + UInt32.ofNat (4 * k)).toNat = dst.toNat + 4 * k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hJ : (dst + UInt32.ofNat (4 * j)).toNat = dst.toNat + 4 * j := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hEq : j = k
    · subst hEq
      exact ResidentMemoryRel.read32_write32_self _ _ _
    · have hLt : j < k := by omega
      have hReadEq : ∀ m1 m2 : Wasm.Mem, ∀ p : UInt32,
          (∀ r < 4, m1.bytes (p.toNat + r) = m2.bytes (p.toNat + r)) →
          m1.read32 p = m2.read32 p := by
        intro m1 m2 p hB
        have h0 := hB 0 (by decide)
        rw [Nat.add_zero] at h0
        simp only [Wasm.Mem.read32, h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
      rw [hReadEq _ _ _ fun r hr => mem_write32_byte_outside (by omega)]
      exact ih (by omega) hLt

/-- Compiled Wasm program corresponding to `ResidentArray.copyElementsBody false`. -/
def copyElementsNoRetainProg (arrIdx addrIdx sizeIdx cntIdx srcIdx dstIdx elemIdx : Nat) : Wasm.Program := [
  .localGet arrIdx, .const (UInt32.ofNat headerBytes), .add, .localSet srcIdx,
  .localGet addrIdx, .const (UInt32.ofNat headerBytes), .add, .localSet dstIdx,
  .const 0, .localSet cntIdx,
  .loop 0 0 [
    .localGet cntIdx, .localGet sizeIdx, .ltU,
    .iff 0 0 [
      .localGet srcIdx, .load32 0, .localSet elemIdx,
      .localGet dstIdx, .localGet elemIdx, .store32 0,
      .localGet srcIdx, .const (UInt32.ofNat objectSlotBytes), .add, .localSet srcIdx,
      .localGet dstIdx, .const (UInt32.ofNat objectSlotBytes), .add, .localSet dstIdx,
      .localGet cntIdx, .const 1, .add, .localSet cntIdx,
      .br 1] []]]

/-- Compiled Wasm program corresponding to `ResidentArray.copyElementsBody true`. -/
def copyElementsRetainProg (arrIdx addrIdx sizeIdx cntIdx srcIdx dstIdx elemIdx incIdx : Nat) : Wasm.Program := [
  .localGet arrIdx, .const (UInt32.ofNat headerBytes), .add, .localSet srcIdx,
  .localGet addrIdx, .const (UInt32.ofNat headerBytes), .add, .localSet dstIdx,
  .const 0, .localSet cntIdx,
  .loop 0 0 [
    .localGet cntIdx, .localGet sizeIdx, .ltU,
    .iff 0 0 [
      .localGet srcIdx, .load32 0, .localSet elemIdx,
      .localGet elemIdx, .call incIdx,
      .localGet dstIdx, .localGet elemIdx, .store32 0,
      .localGet srcIdx, .const (UInt32.ofNat objectSlotBytes), .add, .localSet srcIdx,
      .localGet dstIdx, .const (UInt32.ofNat objectSlotBytes), .add, .localSet dstIdx,
      .localGet cntIdx, .const 1, .add, .localSet cntIdx,
      .br 1] []]]

/-- Compiled Wasm program corresponding to `ResidentRelease.checkedDecrementLocal`. -/
def checkedDecrementProg (valIdx decIdx : Nat) : Wasm.Program := [
  .localGet valIdx, .const 1, .and,
  .iff 0 0 [] [
    .localGet valIdx, .const 0, .eq,
    .iff 0 0 [] [
      .localGet valIdx, .const 1, .call decIdx]]]

/-- Unified WP rule for `checkedDecrementProg`: no-op on tagged scalars (`elem &&& 1 ≠ 0`)
and erased sentinel (`elem = 0`); calls `decIdx` with `[.i32 1, .i32 elem]` on heap addresses. -/
theorem wp_checkedDecrementProg {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st st' : Wasm.Store Unit} {l : Wasm.Locals}
    {valIdx decIdx : Nat} {elem : UInt32}
    (hVal : l.values = [])
    (hGet : l.get valIdx = some (.i32 elem))
    (hDec :
      (((1 : UInt32) &&& elem ≠ 0 ∨ elem = 0) ∧ st' = st) ∨
      ((1 : UInt32) &&& elem = 0 ∧ elem ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx st [.i32 1, .i32 elem]
          (fun next vs => next = st' ∧ vs = [])))
    (hCont : Wasm.wp n rest Q st' l {}) :
    Wasm.wp n (checkedDecrementProg valIdx decIdx ++ rest) Q st l {} := by
  rw [← locals_withValues_eq_self hVal]
  unfold checkedDecrementProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGet,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  rcases hDec with ⟨hTag | hZero, rfl⟩ | ⟨hEven, hNz, hCall⟩
  · apply Wasm.wp_iff_cons rfl; rw [ite_eq_left hTag]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hVal]
    exact hCont
  · subst hZero
    have hAnd0 : (1 : UInt32) &&& 0 = 0 := by decide
    rw [hAnd0]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hVal,
      Wasm.wp_localGet_cons, locals_get_withValues _ hGet,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    rw [Wasm.wp_nil]; dsimp only
    rw [locals_withValues_eq_self hVal]
    exact hCont
  · rw [hEven]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hVal,
      Wasm.wp_localGet_cons, locals_get_withValues _ hGet,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNz]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, locals_get_withValues _ hGet, Wasm.wp_const_cons, hVal]
    refine Wasm.wp_call_tw hCall ?_
    rintro next _ ⟨rfl, rfl⟩
    rw [Wasm.wp_nil]; dsimp only
    rw [Wasm.wp_nil]; dsimp only
    rw [locals_withValues_eq_self hVal]
    exact hCont

/-- Parametric WP loop theorem for `copyElementsNoRetainProg` (`copyElementsBody false`):
copies `sz` object slots from `src0 = a + 32` to `dst0 = dst + 32` into `copyMemWords`,
assuming disjoint source and destination payload ranges inside memory. -/
theorem wp_copyElements_noRetain {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit}
    {arrIdx addrIdx sizeIdx cntIdx srcIdx dstIdx elemIdx : Nat}
    {a dst : UInt32} {sz : Nat}
    {lInit lA lB : Wasm.Locals} {lLoop : Nat → UInt32 → Wasm.Locals}
    (hValInit : lInit.values = [])
    (hSzLt : sz < UInt32.size)
    (hSrcFit : a.toNat + headerBytes + 4 * sz ≤ st.mem.pages * wasmPageBytes)
    (hDstFit : dst.toNat + headerBytes + 4 * sz ≤ st.mem.pages * wasmPageBytes)
    (hSrcStrict : a.toNat + headerBytes + 4 * sz < UInt32.size)
    (hDstStrict : dst.toNat + headerBytes + 4 * sz < UInt32.size)
    (hDisj : dst.toNat + headerBytes + 4 * sz ≤ a.toNat + headerBytes ∨
      a.toNat + headerBytes + 4 * sz ≤ dst.toNat + headerBytes)
    (hGetArr : lInit.get arrIdx = some (.i32 a))
    (hSetSrc0 : lInit.set? srcIdx (.i32 (UInt32.ofNat headerBytes + a)) = some lA)
    (hGetAddr : lA.get addrIdx = some (.i32 dst))
    (hSetDst0 : lA.set? dstIdx (.i32 (UInt32.ofNat headerBytes + dst)) = some lB)
    (hSetCnt0 : lB.set? cntIdx (.i32 0) = some (lLoop 0 (0 : UInt32)))
    (hLoopVal : ∀ k e, (lLoop k e).values = [])
    (hLoopCnt : ∀ k e, (lLoop k e).get cntIdx = some (.i32 (UInt32.ofNat k)))
    (hLoopSize : ∀ k e, (lLoop k e).get sizeIdx = some (.i32 (UInt32.ofNat sz)))
    (hLoopSrc : ∀ k e, (lLoop k e).get srcIdx = some (.i32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))))
    (hLoopStep : ∀ k e e', k < sz →
      ∃ l1 l2 l3,
        (lLoop k e).set? elemIdx (.i32 e') = some l1 ∧
        l1.get dstIdx = some (.i32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l1.get elemIdx = some (.i32 e') ∧
        l1.get srcIdx = some (.i32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l1.set? srcIdx (.i32 (UInt32.ofNat objectSlotBytes + (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))) = some l2 ∧
        l2.get dstIdx = some (.i32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l2.set? dstIdx (.i32 (UInt32.ofNat objectSlotBytes + (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))) = some l3 ∧
        l3.get cntIdx = some (.i32 (UInt32.ofNat k)) ∧
        l3.set? cntIdx (.i32 (1 + UInt32.ofNat k)) = some (lLoop (k + 1) e'))
    (hCont : ∀ eFin,
      Wasm.wp n rest Q
        { st with mem := (copyMemWords st.mem (dst + UInt32.ofNat headerBytes)
            (fun k => st.mem.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) sz) }
        (lLoop sz eFin) {}) :
    Wasm.wp n (copyElementsNoRetainProg arrIdx addrIdx sizeIdx cntIdx srcIdx dstIdx elemIdx ++ rest)
      Q st lInit {} := by
  let src0 := a + UInt32.ofNat headerBytes
  let dst0 := dst + UInt32.ofNat headerBytes
  let f : Nat → UInt32 := fun k => st.mem.read32 (src0 + UInt32.ofNat (4 * k))
  have hB : headerBytes = 32 := rfl
  have hO : objectSlotBytes = 4 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hSrc0Nat : (a + UInt32.ofNat headerBytes).toNat = a.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hDst0Nat : (dst + UInt32.ofNat headerBytes).toNat = dst.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hVA : lA.values = [] := (locals_set?_values hSetSrc0).trans hValInit
  have hVB : lB.values = [] := (locals_set?_values hSetDst0).trans hVA
  rw [← locals_withValues_eq_self hValInit]
  unfold copyElementsNoRetainProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetArr,
    Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSetSrc0,
    locals_get_withValues _ hGetAddr, locals_set?_withValues _ hSetDst0,
    locals_set?_withValues _ hSetCnt0, locals_withValues_eq_self (hLoopVal 0 0)]
  let Inv : Wasm.AssertionF Unit := fun s loc =>
    ∃ k e, k ≤ sz ∧ s = { st with mem := copyMemWords st.mem dst0 f k } ∧ loc = lLoop k e
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ loc =>
    match loc.get cntIdx with
    | some (.i32 c) => sz - c.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨0, 0, Nat.zero_le _, rfl, rfl⟩ ?_
  rintro s loc ⟨k, e, hkLe, rfl, rfl⟩
  rw [← locals_withValues_eq_self (hLoopVal k e)]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ (hLoopCnt k e),
    locals_get_withValues _ (hLoopSize k e), Wasm.wp_ltU_cons]
  by_cases hk : k < sz
  · have hLt : UInt32.ofNat k < UInt32.ofNat sz := by
      rw [u32_ofNat_lt_iff (by omega) hSzLt]; exact hk
    rw [ite_eq_left hLt]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    have hSrcKNat : (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat = a.toNat + headerBytes + 4 * k := by
      rw [UInt32.toNat_add, hSrc0Nat, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hDstKNat : (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat = dst.toNat + headerBytes + 4 * k := by
      rw [UInt32.toNat_add, hDst0Nat, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hInSrc : ¬ ((a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
        (copyMemWords st.mem dst0 f k).pages * 65536) := by
      rw [copyMemWords_pages, hSrcKNat]; unfold wasmPageBytes at hSrcFit; simp; omega
    have hInDst : ¬ ((dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
        (copyMemWords st.mem dst0 f k).pages * 65536) := by
      rw [copyMemWords_pages, hDstKNat]; unfold wasmPageBytes at hDstFit; simp; omega
    have hReadSrc : (copyMemWords st.mem dst0 f k).read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)) = f k := by
      have hReadEq : ∀ m1 m2 : Wasm.Mem, ∀ p : UInt32,
          (∀ r < 4, m1.bytes (p.toNat + r) = m2.bytes (p.toNat + r)) →
          m1.read32 p = m2.read32 p := by
        intro m1 m2 p hEq
        have h0 := hEq 0 (by decide); rw [Nat.add_zero] at h0
        simp only [Wasm.Mem.read32, h0, hEq 1 (by decide), hEq 2 (by decide), hEq 3 (by decide)]
      refine hReadEq _ _ _ fun r hr => copyMemWords_outside st.mem (by dsimp only [dst0]; omega) ?_
      dsimp only [dst0]; rw [hSrcKNat, hDst0Nat]; omega
    obtain ⟨l1, l2, l3, hS1, hG1d, hG1e, hG1s, hS2, hG2d, hS3, hG3c, hS4⟩ := hLoopStep k e (f k) hk
    have hV1 : l1.values = [] := (locals_set?_values hS1).trans (hLoopVal k e)
    have hV2 : l2.values = [] := (locals_set?_values hS2).trans hV1
    have hV3 : l3.values = [] := (locals_set?_values hS3).trans hV2
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self (hLoopVal k e),
      Wasm.wp_localGet_cons, locals_get_withValues _ (hLoopSrc k e),
      Wasm.wp_load32_cons, ite_eq_right hInSrc, UInt32.add_zero, hReadSrc,
      Wasm.wp_localSet_cons, locals_set?_withValues _ hS1,
      locals_get_withValues _ hG1d, locals_get_withValues _ hG1e,
      Wasm.wp_store32_cons, ite_eq_right hInDst,
      locals_get_withValues _ hG1s, Wasm.wp_const_cons, Wasm.wp_add_cons,
      locals_set?_withValues _ hS2, locals_get_withValues _ hG2d,
      locals_set?_withValues _ hS3, locals_get_withValues _ hG3c,
      locals_set?_withValues _ hS4, hLoopVal k e,
      locals_withValues_eq_self (hLoopVal (k + 1) (f k))]
    rw [Wasm.wp_br_cons]
    dsimp only
    refine ⟨⟨k + 1, f k, by omega, rfl, locals_withValues_eq_self (hLoopVal (k + 1) (f k))⟩, ?_⟩
    simp only [μ, locals_withValues_eq_self (hLoopVal (k + 1) (f k)),
      hLoopCnt k e, hLoopCnt (k + 1) (f k),
      UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
    omega
  · have hEq : k = sz := by omega
    subst k
    have hNotLt : ¬ (UInt32.ofNat sz < UInt32.ofNat sz) := by
      rw [u32_ofNat_lt_iff hSzLt hSzLt]; omega
    rw [ite_eq_right hNotLt]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      locals_withValues_eq_self (hLoopVal sz e)]
    rw [Wasm.wp_nil]; dsimp only
    exact (locals_withValues_eq_self (hLoopVal sz e)) ▸ hCont e

/-- Parametric WP loop theorem for `copyElementsRetainProg` (`copyElementsBody true`):
copies `sz` object slots from `a + 32` to `dst + 32`, invoking `incIdx` on each loaded element
and threading an arbitrary step-preserving invariant `Inv k st` (plugs directly into
`ResidentIncrement.increment_copy_runs` and `HostedStoreRel`). -/
theorem wp_copyElements_retain {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st0 : Wasm.Store Unit}
    {arrIdx addrIdx sizeIdx cntIdx srcIdx dstIdx elemIdx incIdx : Nat}
    {a dst : UInt32} {sz : Nat}
    {lInit lA lB : Wasm.Locals} {lLoop : Nat → UInt32 → Wasm.Locals}
    {Inv : Nat → Wasm.Store Unit → Prop}
    (hValInit : lInit.values = [])
    (hSzLt : sz < UInt32.size)
    (hInv0 : Inv 0 st0)
    (hGetArr : lInit.get arrIdx = some (.i32 a))
    (hSetSrc0 : lInit.set? srcIdx (.i32 (UInt32.ofNat headerBytes + a)) = some lA)
    (hGetAddr : lA.get addrIdx = some (.i32 dst))
    (hSetDst0 : lA.set? dstIdx (.i32 (UInt32.ofNat headerBytes + dst)) = some lB)
    (hSetCnt0 : lB.set? cntIdx (.i32 0) = some (lLoop 0 (0 : UInt32)))
    (hLoopVal : ∀ k e, (lLoop k e).values = [])
    (hLoopCnt : ∀ k e, (lLoop k e).get cntIdx = some (.i32 (UInt32.ofNat k)))
    (hLoopSize : ∀ k e, (lLoop k e).get sizeIdx = some (.i32 (UInt32.ofNat sz)))
    (hLoopSrc : ∀ k e, (lLoop k e).get srcIdx = some (.i32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))))
    (hLoopStep : ∀ k e e', k < sz →
      ∃ l1 l2 l3,
        (lLoop k e).set? elemIdx (.i32 e') = some l1 ∧
        l1.get elemIdx = some (.i32 e') ∧
        l1.get dstIdx = some (.i32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l1.get srcIdx = some (.i32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l1.set? srcIdx (.i32 (UInt32.ofNat objectSlotBytes + (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))) = some l2 ∧
        l2.get dstIdx = some (.i32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l2.set? dstIdx (.i32 (UInt32.ofNat objectSlotBytes + (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))) = some l3 ∧
        l3.get cntIdx = some (.i32 (UInt32.ofNat k)) ∧
        l3.set? cntIdx (.i32 (1 + UInt32.ofNat k)) = some (lLoop (k + 1) e'))
    (hIncStep : ∀ k s, k < sz → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      ∃ s1,
        Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
        dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem })
    (hCont : ∀ sFin eFin, Inv sz sFin → Wasm.wp n rest Q sFin (lLoop sz eFin) {}) :
    Wasm.wp n (copyElementsRetainProg arrIdx addrIdx sizeIdx cntIdx srcIdx dstIdx elemIdx incIdx ++ rest)
      Q st0 lInit {} := by
  have hB : headerBytes = 32 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hVA : lA.values = [] := (locals_set?_values hSetSrc0).trans hValInit
  have hVB : lB.values = [] := (locals_set?_values hSetDst0).trans hVA
  rw [← locals_withValues_eq_self hValInit]
  unfold copyElementsRetainProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetArr,
    Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSetSrc0,
    locals_get_withValues _ hGetAddr, locals_set?_withValues _ hSetDst0,
    locals_set?_withValues _ hSetCnt0, locals_withValues_eq_self (hLoopVal 0 0)]
  let LInv : Wasm.AssertionF Unit := fun s loc =>
    ∃ k e, k ≤ sz ∧ Inv k s ∧ loc = lLoop k e
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ loc =>
    match loc.get cntIdx with
    | some (.i32 c) => sz - c.toNat
    | _ => 0
  refine Wasm.wp_loop_cons LInv μ ⟨0, 0, Nat.zero_le _, hInv0, rfl⟩ ?_
  rintro s loc ⟨k, e, hkLe, hInvK, rfl⟩
  rw [← locals_withValues_eq_self (hLoopVal k e)]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ (hLoopCnt k e),
    locals_get_withValues _ (hLoopSize k e), Wasm.wp_ltU_cons]
  by_cases hk : k < sz
  · have hLt : UInt32.ofNat k < UInt32.ofNat sz := by
      rw [u32_ofNat_lt_iff (by omega) hSzLt]; exact hk
    rw [ite_eq_left hLt]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    obtain ⟨hSrcIn, s1, hIncCall, hDstIn, hInvNext⟩ := hIncStep k s hk hInvK
    have hInSrc : ¬ ((a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
        s.mem.pages * 65536) :=
      Nat.not_lt.mpr (by simpa only [show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero, wasmPageBytes] using hSrcIn)
    have hInDst : ¬ ((dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
        s1.mem.pages * 65536) :=
      Nat.not_lt.mpr (by simpa only [show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero, wasmPageBytes] using hDstIn)
    obtain ⟨l1, l2, l3, hS1, hG1e, hG1d, hG1s, hS2, hG2d, hS3, hG3c, hS4⟩ :=
      hLoopStep k e (s.mem.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) hk
    have hV1 : l1.values = [] := (locals_set?_values hS1).trans (hLoopVal k e)
    have hV2 : l2.values = [] := (locals_set?_values hS2).trans hV1
    have hV3 : l3.values = [] := (locals_set?_values hS3).trans hV2
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self (hLoopVal k e),
      Wasm.wp_localGet_cons, locals_get_withValues _ (hLoopSrc k e),
      Wasm.wp_load32_cons, ite_eq_right hInSrc, UInt32.add_zero,
      Wasm.wp_localSet_cons, locals_set?_withValues _ hS1,
      locals_get_withValues _ hG1e, hLoopVal k e]
    refine Wasm.wp_call_tw hIncCall ?_
    rintro s1' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hG1d, locals_get_withValues _ hG1e,
      Wasm.wp_store32_cons, ite_eq_right hInDst, UInt32.add_zero,
      locals_get_withValues _ hG1s, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_localSet_cons, locals_set?_withValues _ hS2,
      locals_get_withValues _ hG2d, locals_set?_withValues _ hS3,
      locals_get_withValues _ hG3c, locals_set?_withValues _ hS4]
    rw [Wasm.wp_br_cons]
    dsimp only
    refine ⟨⟨k + 1, s.mem.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)),
      by omega, hInvNext, locals_withValues_eq_self (hLoopVal (k + 1) _)⟩, ?_⟩
    simp only [μ, locals_withValues_eq_self (hLoopVal (k + 1) _),
      hLoopCnt k e, hLoopCnt (k + 1) _,
      UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
    omega
  · have hEq : k = sz := by omega
    subst k
    have hNotLt : ¬ (UInt32.ofNat sz < UInt32.ofNat sz) := by
      rw [u32_ofNat_lt_iff hSzLt hSzLt]; omega
    rw [ite_eq_right hNotLt]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      locals_withValues_eq_self (hLoopVal sz e)]
    rw [Wasm.wp_nil]; dsimp only
    exact (locals_withValues_eq_self (hLoopVal sz e)) ▸ hCont s e hInvK

/-! ### 4E. `Array.push` (in-place), `Array.pop` (exclusive), `Array.uset` & cold `Array.set` (exclusive) -/

/-- Exclusive in-place execution refinement for `pushTrustedFn` (`fir_ext_Array_push`) when
`hdr.refCount = 1` and `hdr.aux1 < hdr.aux2` (`size < capacity`):
writes `val` at `arraySlotAddr a hdr.aux1`, writes `hdr.aux1 + 1` at `headerAux1Offset`,
and returns `a` with 0 bytes allocated! -/
theorem pushTrusted_runs_inPlace {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {a val e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hRoom : hdr.aux1 < hdr.aux2)
    (hSlotIn : (arraySlotAddr a hdr.aux1).toNat + 4 ≤ b.mem.pages * wasmPageBytes) :
    let slot := arraySlotAddr a hdr.aux1
    Wasm.TerminatesWith {} n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail)
      (fun b' out =>
        b' = { b with mem := ((b.mem.write32 slot val).write32
          (a + UInt32.ofNat headerAux1Offset) (1 + hdr.aux1)) } ∧
        out = .i32 a :: tail) := by
  have hSplit : pushTrustedFn.body =
      pushTrustedFn.body.take 20 ++
        (.ifElse
          (match pushTrustedFn.body[20]? with | some (Fir.Wasm.Instruction.ifElse t _) => t | _ => [])
          (match pushTrustedFn.body[20]? with | some (Fir.Wasm.Instruction.ifElse _ e) => e | _ => []) ::
          pushTrustedFn.body.drop 21) := rfl
  obtain ⟨allocProg, hBody⟩ := adaptedArr_body_ifElse_then [] hAdapt hSplit (by simp)
    (preP := [
      .localGet 1, .extendUI32, .wrapI64, .localSet 5,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 4,
      .localGet 1, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 8,
      .const 0, .localSet 9,
      .localGet 8, .iff 0 0 [.localGet 4, .localGet 6, .ltU, .iff 0 0 [.const 1, .localSet 9] []] [],
      .localGet 9])
    (thenP :=
      [.localGet 4, .localSet 11] ++ elementAddressProg 1 11 13 ++
      [.localGet 13, .localGet 2, .store32 0,
       .localGet 5, .localGet 4, .const 1, .add, .store32 (UInt32.ofNat headerAux1Offset),
       .localGet 1, .localSet 17])
    (postP := [.localGet 17, .ret]) rfl rfl rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hBoundSlot : ¬ ((arraySlotAddr a hdr.aux1).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn; simp; omega
  have hBoundAux1 : ¬ (a.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
      (b.mem.write32 (arraySlotAddr a hdr.aux1) val).pages * 65536) := by
    have hB := hHdr.bound
    have hH : headerBytes = 32 := rfl
    have hO : (UInt32.ofNat headerAux1Offset).toNat = 20 := by decide
    change ¬ (a.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536)
    unfold wasmPageBytes at hB; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val, Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 val],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ltU_cons, ite_eq_left hRoom]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  rw [Wasm.wp_nil]; dsimp only
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    show ¬ (11 < 3) by decide, show 11 < 3 + 16 by decide, show 11 - 3 = 8 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_elementAddressProg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_store32_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show 2 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    show ¬ (13 < 3) by decide, show 13 < 3 + 16 by decide, show 13 - 3 = 10 by decide,
    show ¬ (17 < 3) by decide, show 17 < 3 + 16 by decide, show 17 - 3 = 14 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, UInt32.add_zero,
    ite_eq_right hBoundSlot, ite_eq_right hBoundAux1]
  rw [Wasm.wp_nil]; dsimp only
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- Frame properties of `pushTrusted_runs_inPlace`: preserves `pages`, `SameTail`, and every byte
outside `[a + 20, a + 24) ∪ [slot, slot + 4)`. -/
theorem pushTrusted_inPlace_frame (mem : Wasm.Mem) (a val newSize slot : UInt32)
    (hAuxIn : (a + UInt32.ofNat headerAux1Offset).toNat + 4 ≤ mem.pages * wasmPageBytes)
    (hSlotIn : slot.toNat + 4 ≤ mem.pages * wasmPageBytes) :
    let mem' := (mem.write32 slot val).write32 (a + UInt32.ofNat headerAux1Offset) newSize
    mem'.pages = mem.pages ∧
    FirTalos.ResidentIncrement.SameTail mem mem' ∧
    (∀ x, (x < (a + UInt32.ofNat headerAux1Offset).toNat ∨
          (a + UInt32.ofNat headerAux1Offset).toNat + 4 ≤ x) →
      (x < slot.toNat ∨ slot.toNat + 4 ≤ x) →
      mem'.bytes x = mem.bytes x) := by
  refine ⟨rfl, (FirTalos.ResidentIncrement.SameTail.write32 hSlotIn).trans
    (FirTalos.ResidentIncrement.SameTail.write32 (by simpa [Wasm.Mem.write32] using hAuxIn)),
    fun x h1 h2 => ?_⟩
  rw [mem_write32_byte_outside h1, mem_write32_byte_outside h2]

/-- Exclusive empty execution refinement for `popTrustedFn` (`fir_ext_Array_pop`) when
`hdr.refCount = 1` and `hdr.aux1 = 0`: returns `a` leaving memory and globals completely unchanged! -/
theorem popTrusted_runs_exclusiveEmpty {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx decIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {a e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hEmpty : hdr.aux1 = 0) :
    Wasm.TerminatesWith {} n idx b ([.i32 a, .i32 e0] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 a :: tail) := by
  obtain ⟨sharedTail, hBody⟩ := adaptedArr_body_prefix (k := 14)
    [(ResidentRelease.decrementOnceName, decIdx)] hAdapt (by simp [hDecCall])
    (prog := [
      .localGet 1, .extendUI32, .wrapI64, .localSet 4,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 3,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 6,
      .localGet 6,
      .iff 0 0
        ([.localGet 3, .const 0, .eq, .iff 0 0 [.localGet 1, .ret] [],
          .localGet 3, .const 1, .sub, .localSet 3,
          .localGet 3, .localSet 8] ++ elementAddressProg 1 8 10 ++
         [.localGet 10, .load32 0, .localSet 15,
          .localGet 4, .localGet 3, .store32 (UInt32.ofNat headerAux1Offset)] ++
         checkedDecrementProg 15 decIdx ++ [.localGet 1, .ret])
        []]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 2 by decide, show ¬ (4 < 2) by decide, show 4 < 2 + 14 by decide, show 4 - 2 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [hEmpty, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 2) by decide, show 6 < 2 + 14 by decide, show 6 - 2 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
    List.take_succ_cons, List.cons_append]
  exact ⟨trivial, trivial⟩

/-- Exclusive non-empty execution refinement for `popTrustedFn` (`fir_ext_Array_pop`) when
`hdr.refCount = 1` and `hdr.aux1 ≠ 0`:
loads displaced element `elem = b.mem.read32 (arraySlotAddr a (hdr.aux1 - 1))`, decrements
`headerAux1Offset` to `hdr.aux1 - 1`, runs `checkedDecrement` on `elem`, and returns `a`! -/
theorem popTrusted_runs_exclusiveNonempty {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx decIdx : Nat} {gf : Wasm.Function}
    {b b' : Wasm.Store Unit} {a e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hNonempty : hdr.aux1 ≠ 0)
    (hSlotIn : (arraySlotAddr a (hdr.aux1 - 1)).toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hDec :
      let elem := b.mem.read32 (arraySlotAddr a (hdr.aux1 - 1))
      let b1 := { b with mem := b.mem.write32 (a + UInt32.ofNat headerAux1Offset) (hdr.aux1 - 1) }
      (((1 : UInt32) &&& elem ≠ 0 ∨ elem = 0) ∧ b' = b1) ∨
      ((1 : UInt32) &&& elem = 0 ∧ elem ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b1 [.i32 1, .i32 elem]
          (fun next vs => next = b' ∧ vs = []))) :
    Wasm.TerminatesWith {} n idx b ([.i32 a, .i32 e0] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 a :: tail) := by
  obtain ⟨sharedTail, hBody⟩ := adaptedArr_body_prefix (k := 14)
    [(ResidentRelease.decrementOnceName, decIdx)] hAdapt (by simp [hDecCall])
    (prog := [
      .localGet 1, .extendUI32, .wrapI64, .localSet 4,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 3,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 6,
      .localGet 6,
      .iff 0 0
        ([.localGet 3, .const 0, .eq, .iff 0 0 [.localGet 1, .ret] [],
          .localGet 3, .const 1, .sub, .localSet 3,
          .localGet 3, .localSet 8] ++ elementAddressProg 1 8 10 ++
         [.localGet 10, .load32 0, .localSet 15,
          .localGet 4, .localGet 3, .store32 (UInt32.ofNat headerAux1Offset)] ++
         checkedDecrementProg 15 decIdx ++ [.localGet 1, .ret])
        []]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hBoundSlot : ¬ ((arraySlotAddr a (hdr.aux1 - 1)).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn; simp; omega
  have hBoundAux1 : ¬ (a.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    have hB := hHdr.bound
    have hH : headerBytes = 32 := rfl
    have hO : (UInt32.ofNat headerAux1Offset).toNat = 20 := by decide
    unfold wasmPageBytes at hB; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 2 by decide, show ¬ (4 < 2) by decide, show 4 < 2 + 14 by decide, show 4 - 2 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 2) by decide, show 6 < 2 + 14 by decide, show 6 - 2 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNonempty]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    show ¬ (8 < 2) by decide, show 8 < 2 + 14 by decide, show 8 - 2 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_elementAddressProg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons,
    Wasm.wp_store32_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    show ¬ (4 < 2) by decide, show 4 < 2 + 14 by decide, show 4 - 2 = 2 by decide,
    show ¬ (10 < 2) by decide, show 10 < 2 + 14 by decide, show 10 - 2 = 8 by decide,
    show ¬ (15 < 2) by decide, show 15 < 2 + 14 by decide, show 15 - 2 = 13 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, UInt32.add_zero,
    ite_eq_right hBoundSlot, ite_eq_right hBoundAux1]
  refine wp_checkedDecrementProg rfl rfl hDec ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Exclusive (`refCount = 1`) execution refinement for `usetTrustedFn` (`fir_ext_Array_uset`):
loads displaced element `elem = b.mem.read32 (arraySlotAddr a i)`, runs `checkedDecrement` on
`elem` **BEFORE** storing `val` at `arraySlotAddr a i` (matching Lean's `lean_array_uset`),
and returns `a`! -/
theorem usetTrusted_runs_exclusive {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx decIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a i val e0 p0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm usetTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hSlotIn : (arraySlotAddr a i).toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hSlotIn1 : (arraySlotAddr a i).toNat + 4 ≤ b1.mem.pages * wasmPageBytes)
    (hDec :
      let elem := b.mem.read32 (arraySlotAddr a i)
      (((1 : UInt32) &&& elem ≠ 0 ∨ elem = 0) ∧ b1 = b) ∨
      ((1 : UInt32) &&& elem = 0 ∧ elem ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 elem]
          (fun next vs => next = b1 ∧ vs = []))) :
    Wasm.TerminatesWith {} n idx b ([.i32 p0, .i32 val, .i32 i, .i32 a, .i32 e0] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := b1.mem.write32 (arraySlotAddr a i) val } ∧
        out = .i32 a :: tail) := by
  obtain ⟨sharedTail, hBody⟩ := adaptedArr_body_prefix (k := 16)
    [(ResidentRelease.decrementOnceName, decIdx)] hAdapt (by simp [hDecCall])
    (prog := [
      .localGet 1, .extendUI32, .wrapI64, .localSet 7,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 6,
      .localGet 2, .extendUI32, .wrapI64, .localSet 11,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq,
      .iff 0 0
        (elementAddressProg 1 11 13 ++
         [.localGet 13, .load32 0, .localSet 18] ++
         checkedDecrementProg 18 decIdx ++
         [.localGet 13, .localGet 3, .store32 0, .localGet 1, .ret])
        []]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hBoundSlot : ¬ ((arraySlotAddr a i).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn; simp; omega
  have hBoundSlot1 : ¬ ((arraySlotAddr a i).toNat + (0 : UInt32).toNat + 4 > b1.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn1; simp; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val, Wasm.Value.i32 i,
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 i,
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc]
  refine wp_elementAddressProg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (13 < 5) by decide, show 13 < 5 + 14 by decide, show 13 - 5 = 8 by decide,
    show ¬ (18 < 5) by decide, show 18 < 5 + 14 by decide, show 18 - 5 = 13 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, UInt32.add_zero, ite_eq_right hBoundSlot]
  refine wp_checkedDecrementProg rfl rfl hDec ?_
  simp only [Wasm.wp_localGet_cons, Wasm.wp_store32_cons, Wasm.wp_ret_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 3 < 5 by decide,
    show ¬ (13 < 5) by decide, show 13 < 5 + 14 by decide, show 13 - 5 = 8 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, UInt32.add_zero,
    ite_eq_right hBoundSlot1, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Exclusive (`refCount = 1`) execution refinement for cold `setTrustedFn` (`fir_ext_Array_set`):
decodes immediate index `i ≤ maxImmediatePayload`, loads displaced `elem`, runs `checkedDecrement`
on `elem` **BEFORE** storing `val` at `arraySlotAddr a (UInt32.ofNat i)`, and returns `a`!
(Matching the fixed inline call-site fast path proved in `wp_trustedSetCallSiteProg_exclusive`.) -/
theorem setTrusted_runs_exclusive {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx decIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a val e0 p0 : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm setTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hSlotIn : (arraySlotAddr a (UInt32.ofNat i)).toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hSlotIn1 : (arraySlotAddr a (UInt32.ofNat i)).toNat + 4 ≤ b1.mem.pages * wasmPageBytes)
    (hDec :
      let elem := b.mem.read32 (arraySlotAddr a (UInt32.ofNat i))
      (((1 : UInt32) &&& elem ≠ 0 ∨ elem = 0) ∧ b1 = b) ∨
      ((1 : UInt32) &&& elem = 0 ∧ elem ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 elem]
          (fun next vs => next = b1 ∧ vs = []))) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 p0, .i32 val, .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
        .i32 a, .i32 e0] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := b1.mem.write32 (arraySlotAddr a (UInt32.ofNat i)) val } ∧
        out = .i32 a :: tail) := by
  obtain ⟨sharedTail, hBody⟩ := adaptedArr_body_prefix (k := 16)
    [(ResidentRelease.decrementOnceName, decIdx)] hAdapt (by simp [hDecCall])
    (prog := [
      .localGet 1, .extendUI32, .wrapI64, .localSet 7,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 6,
      .localGet 2, .const 1, .shrU, .localSet 11,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq,
      .iff 0 0
        (elementAddressProg 1 11 13 ++
         [.localGet 13, .load32 0, .localSet 18] ++
         checkedDecrementProg 18 decIdx ++
         [.localGet 13, .localGet 3, .store32 0, .localGet 1, .ret])
        []]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hShr : UInt32.ofNat (Word32.encodeImmediate i hi).value >>> (1 % 32) = UInt32.ofNat i := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    have hV : (Word32.encodeImmediate i hi).value = 2 * i + 1 := by simp [Word32.encodeImmediate]; omega
    apply UInt32.toNat_inj.mp
    rw [hV, UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    change (2 * i + 1) >>> 1 = i
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hBoundSlot : ¬ ((arraySlotAddr a (UInt32.ofNat i)).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn; simp; omega
  have hBoundSlot1 : ¬ ((arraySlotAddr a (UInt32.ofNat i)).toNat + (0 : UInt32).toNat + 4 > b1.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn1; simp; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val,
      Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    hShr, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc]
  refine wp_elementAddressProg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (13 < 5) by decide, show 13 < 5 + 14 by decide, show 13 - 5 = 8 by decide,
    show ¬ (18 < 5) by decide, show 18 < 5 + 14 by decide, show 18 - 5 = 13 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, UInt32.add_zero, ite_eq_right hBoundSlot]
  refine wp_checkedDecrementProg rfl rfl hDec ?_
  simp only [Wasm.wp_localGet_cons, Wasm.wp_store32_cons, Wasm.wp_ret_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 3 < 5 by decide,
    show ¬ (13 < 5) by decide, show 13 < 5 + 14 by decide, show 13 - 5 = 8 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, UInt32.add_zero,
    ite_eq_right hBoundSlot1, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-! ### Inline Exclusive Call-Site Execution Refinement (`trustedSetCallSiteRewrite`, `trustedSetBangCallSiteRewrite`) -/

/-- Compiled Wasm program corresponding to `ResidentArray.trustedSetCallSiteRewrite.body`. -/
def trustedSetCallSiteProg (eL aL ipL vL iL cL elL rL decIdx setIdx : Nat) : Wasm.Program := [
  .localSet eL,
  .localSet vL,
  .localSet ipL,
  .localSet aL,
  .localSet eL,
  .localGet aL,
  .load32 (UInt32.ofNat headerRefCountOffset),
  .const 1,
  .eq,
  .iff 0 0
    ([.localGet ipL, .const 1, .shrU, .localSet iL] ++
     elementAddressProg aL iL cL ++
     [.localGet cL, .load32 0, .localSet elL] ++
     checkedDecrementProg elL decIdx ++
     [.localGet cL, .localGet vL, .store32 0, .localGet aL, .localSet rL])
    [.localGet eL, .localGet aL, .localGet ipL, .localGet vL, .localGet eL,
     .call setIdx, .localSet rL],
  .localGet rL]

/-- Compiled Wasm program corresponding to `ResidentArray.trustedSetBangCallSiteRewrite.body`. -/
def trustedSetBangCallSiteProg
    (eL aL ipL vL iL cL elL elgL rL decIdx setBangIdx : Nat) : Wasm.Program := [
  .localSet vL,
  .localSet ipL,
  .localSet aL,
  .localSet eL,
  .const 0,
  .localSet elgL,
  .localGet aL,
  .load32 (UInt32.ofNat headerRefCountOffset),
  .const 1,
  .eq,
  .iff 0 0 [
    .localGet ipL,
    .const 1,
    .and,
    .iff 0 0
      [.localGet ipL, .const 1, .shrU, .localSet iL,
       .localGet iL,
       .localGet aL,
       .load32 (UInt32.ofNat headerAux1Offset),
       .ltU,
       .iff 0 0 [.const 1, .localSet elgL] []]
      []] [],
  .localGet elgL,
  .iff 0 0
    (elementAddressProg aL iL cL ++
     [.localGet cL, .load32 0, .localSet elL] ++
     checkedDecrementProg elL decIdx ++
     [.localGet cL, .localGet vL, .store32 0, .localGet aL, .localSet rL])
    [.localGet eL, .localGet aL, .localGet ipL, .localGet vL,
     .call setBangIdx, .localSet rL],
  .localGet rL]

private theorem checkedDecrementLocal_eq (v : FVarId) :
    ResidentRelease.checkedDecrementLocal v =
      [.localGet v, .i32Const .uint32 1, .i32And,
       .ifElse [] [.localGet v, .i32Const .tobject 0, .i32Eq,
         .ifElse [] [.localGet v, .i32Const .uint32 1,
           .call (.declaration ResidentRelease.decrementOnceName)]]] := rfl

private theorem elementAddressFor_eq (arr idx cur : FVarId) :
    elementAddressFor arr idx cur =
      [.localGet idx, .localSet cur,
       .localGet cur, .localGet cur, .i32Add, .localSet cur,
       .localGet cur, .localGet cur, .i32Add, .localSet cur,
       .localGet arr, .i32Const .uint32 (UInt32.ofNat headerBytes), .i32Add,
       .localGet cur, .i32Add, .localSet cur] := rfl

/-- Symbolic-to-Talos instruction adaptation for `trustedSetCallSiteRewrite.body`
inside any caller function `fn` whose local table binds the 8 inline locals. -/
theorem instructions_trustedSetCallSiteRewrite {sm : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {eL aL ipL vL iL cL elL rL decIdx setIdx : Nat}
    (hE : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetErasedLocal = some eL)
    (hA : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetArrayLocal = some aL)
    (hIP : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetIndexParamLocal = some ipL)
    (hV : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetValueLocal = some vL)
    (hI : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetIndexLocal = some iL)
    (hC : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetCursorLocal = some cL)
    (hEl : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetElementLocal = some elL)
    (hR : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetResultLocal = some rL)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hSetCall : FirTalos.callIndex? sm (.declaration (ResidentArray.externalName `Array.set)) = some setIdx) :
    FirTalos.instructions sm fn labels trustedSetCallSiteRewrite.body =
      .ok (trustedSetCallSiteProg eL aL ipL vL iL cL elL rL decIdx setIdx) := by
  simp [trustedSetCallSiteRewrite, trustedSetCallSiteProg, decodeTrustedNaturalIndex,
    elementAddressFor_eq, elementAddressProg, checkedDecrementLocal_eq,
    checkedDecrementProg, ResidentArray.storeObjectWord,
    FirTalos.instructions, FirTalos.instruction, u32,
    hE, hA, hIP, hV, hI, hC, hEl, hR, hDecCall, hSetCall,
    bind, Except.bind, pure, Except.pure]

/-- Symbolic-to-Talos instruction adaptation for `trustedSetBangCallSiteRewrite.body`
inside any caller function `fn` whose local table binds the 9 inline locals. -/
theorem instructions_trustedSetBangCallSiteRewrite {sm : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {eL aL ipL vL iL cL elL elgL rL decIdx setBangIdx : Nat}
    (hE : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangErasedLocal = some eL)
    (hA : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangArrayLocal = some aL)
    (hIP : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangIndexParamLocal = some ipL)
    (hV : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangValueLocal = some vL)
    (hI : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangIndexLocal = some iL)
    (hC : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangCursorLocal = some cL)
    (hEl : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangElementLocal = some elL)
    (hElg : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangEligibleLocal = some elgL)
    (hR : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineSetBangResultLocal = some rL)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hSetBangCall : FirTalos.callIndex? sm (.declaration (ResidentArray.externalName `Array.set!)) = some setBangIdx) :
    FirTalos.instructions sm fn labels trustedSetBangCallSiteRewrite.body =
      .ok (trustedSetBangCallSiteProg eL aL ipL vL iL cL elL elgL rL decIdx setBangIdx) := by
  simp [trustedSetBangCallSiteRewrite, trustedSetBangCallSiteProg, decodeTrustedNaturalIndex,
    elementAddressFor_eq, elementAddressProg, checkedDecrementLocal_eq,
    checkedDecrementProg, ResidentArray.storeObjectWord,
    FirTalos.instructions, FirTalos.instruction, u32,
    hE, hA, hIP, hV, hI, hC, hEl, hElg, hR, hDecCall, hSetBangCall,
    bind, Except.bind, pure, Except.pure]

private theorem locals_set?_step {l : Wasm.Locals} {k : Nat} {v : Wasm.Value}
    (hk : k < l.params.length + l.locals.length) :
    ∃ l', l.set? k v = some l' ∧
      l'.params.length = l.params.length ∧
      l'.locals.length = l.locals.length ∧
      l'.values = l.values ∧
      l'.get k = some v ∧
      (∀ j, j ≠ k → l'.get j = l.get j) := by
  unfold Wasm.Locals.set?
  by_cases hlt : k < l.params.length
  · refine ⟨{ l with params := l.params.set k v }, by simp [hlt], by simp, rfl, rfl, ?_, ?_⟩
    · simp [Wasm.Locals.get, hlt]
    · intro j hne
      by_cases hj : j < l.params.length
      · simp [Wasm.Locals.get, hj, List.getElem_set_ne (Ne.symm hne)]
      · simp [Wasm.Locals.get, hj]
  · have hsub : k - l.params.length < l.locals.length := by omega
    refine ⟨{ l with locals := l.locals.set (k - l.params.length) v },
      by simp only [hlt, hk, ↓reduceIte],
      rfl, by simp, rfl, ?_, ?_⟩
    · simp [Wasm.Locals.get, hlt, hsub, hk]
    · intro j hne
      by_cases hj : j < l.params.length
      · simp [Wasm.Locals.get, hj]
      · have hne' : k - l.params.length ≠ j - l.params.length := by omega
        simp [Wasm.Locals.get, hj, List.getElem?_set_ne hne']

private theorem encodeImmediate_shr1 {i : Nat} (hi : i ≤ maxImmediatePayload) :
    UInt32.ofNat (Word32.encodeImmediate i hi).value >>> (1 % 32) = UInt32.ofNat i := by
  have hMax : maxImmediatePayload = 2147483647 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hV : (Word32.encodeImmediate i hi).value = 2 * i + 1 := by simp [Word32.encodeImmediate]; omega
  apply UInt32.toNat_inj.mp
  rw [hV, UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by omega),
    UInt32.toNat_ofNat_of_lt' (by omega)]
  change (2 * i + 1) >>> 1 = i
  rw [Nat.shiftRight_eq_div_pow]; omega

private theorem encodeImmediate_and1 {i : Nat} (hi : i ≤ maxImmediatePayload) :
    (1 : UInt32) &&& UInt32.ofNat (Word32.encodeImmediate i hi).value = 1 := by
  have hMax : maxImmediatePayload = 2147483647 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hV : (Word32.encodeImmediate i hi).value = 2 * i + 1 := by simp [Word32.encodeImmediate]; omega
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, hV, UInt32.toNat_ofNat_of_lt' (by omega)]
  change 1 &&& (2 * i + 1) = 1
  rw [Nat.and_comm, Nat.and_one_is_mod]; omega

/-- **Inline Exclusive Execution Refinement for `trustedSetCallSiteRewrite`:**
On any exclusive array (`HeaderAt b.mem a hdr`, `hdr.refCount = 1`) and immediate
index `i ≤ maxImmediatePayload`, the fixed inline `Array.set` fast path decodes `i`,
computes `arraySlotAddr a (UInt32.ofNat i)`, loads displaced `elem`, executes
`checkedDecrement` on `elem` **BEFORE** storing `val` at `arraySlotAddr a (UInt32.ofNat i)`,
leaves every non-scratch caller local untouched, and pushes `.i32 a` onto the stack. -/
theorem wp_trustedSetCallSiteProg_exclusive {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b b1 : Wasm.Store Unit}
    {l : Wasm.Locals}
    {eL aL ipL vL iL cL elL rL decIdx setIdx : Nat}
    {a val e0 p0 : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload}
    (hBounds : ∀ k ∈ [eL, aL, ipL, vL, iL, cL, elL, rL], k < l.params.length + l.locals.length)
    (hNodup : [eL, aL, ipL, vL, iL, cL, elL, rL].Nodup)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hSlotIn : (arraySlotAddr a (UInt32.ofNat i)).toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hSlotIn1 : (arraySlotAddr a (UInt32.ofNat i)).toNat + 4 ≤ b1.mem.pages * wasmPageBytes)
    (hDec :
      let elem := b.mem.read32 (arraySlotAddr a (UInt32.ofNat i))
      (((1 : UInt32) &&& elem ≠ 0 ∨ elem = 0) ∧ b1 = b) ∨
      ((1 : UInt32) &&& elem = 0 ∧ elem ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 elem]
          (fun next vs' => next = b1 ∧ vs' = [])))
    (hCont : ∀ l' : Wasm.Locals,
      l'.params.length = l.params.length →
      l'.locals.length = l.locals.length →
      l'.values = [.i32 a] →
      (∀ j, j ∉ [eL, aL, ipL, vL, iL, cL, elL, rL] → l'.get j = l.get j) →
      Wasm.wp n rest Q { b1 with mem := b1.mem.write32 (arraySlotAddr a (UInt32.ofNat i)) val } l' {}) :
    Wasm.wp n (trustedSetCallSiteProg eL aL ipL vL iL cL elL rL decIdx setIdx ++ rest) Q b
      { l with values := [.i32 p0, .i32 val,
          .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] } {} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  rcases hNodup with ⟨⟨hne_e_a, hne_e_ip, hne_e_v, hne_e_i, hne_e_c, hne_e_el, hne_e_r⟩,
    ⟨hne_a_ip, hne_a_v, hne_a_i, hne_a_c, hne_a_el, hne_a_r⟩,
    ⟨hne_ip_v, hne_ip_i, hne_ip_c, hne_ip_el, hne_ip_r⟩,
    ⟨hne_v_i, hne_v_c, hne_v_el, hne_v_r⟩,
    ⟨hne_i_c, hne_i_el, hne_i_r⟩,
    ⟨hne_c_el, hne_c_r⟩,
    hne_el_r, _⟩
  let l0 : Wasm.Locals := { l with values := [] }
  obtain ⟨l1, hS1, hP1, hLoc1, hV1, _, hO1⟩ := locals_set?_step (l := l0) (k := eL) (v := .i32 p0) (hBounds eL (by simp))
  obtain ⟨l2, hS2, hP2, hLoc2, hV2, hG2_v, hO2⟩ := locals_set?_step (l := l1) (k := vL) (v := .i32 val) (by rw [hP1, hLoc1]; exact hBounds vL (by simp))
  obtain ⟨l3, hS3, hP3, hLoc3, hV3, hG3_ip, hO3⟩ := locals_set?_step (l := l2) (k := ipL) (v := .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value)) (by rw [hP2, hLoc2, hP1, hLoc1]; exact hBounds ipL (by simp))
  obtain ⟨l4, hS4, hP4, hLoc4, hV4, hG4_a, hO4⟩ := locals_set?_step (l := l3) (k := aL) (v := .i32 a) (by rw [hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds aL (by simp))
  obtain ⟨l5, hS5, hP5, hLoc5, hV5, _, hO5⟩ := locals_set?_step (l := l4) (k := eL) (v := .i32 e0) (by rw [hP4, hLoc4, hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds eL (by simp))
  have h5_len : l5.params.length + l5.locals.length = l.params.length + l.locals.length := by
    rw [hP5, hLoc5, hP4, hLoc4, hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]
  have hG5_a : l5.get aL = some (.i32 a) := by rw [hO5 _ (Ne.symm hne_e_a)]; exact hG4_a
  have hG5_ip : l5.get ipL = some (.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value)) := by
    rw [hO5 _ (Ne.symm hne_e_ip), hO4 _ (Ne.symm hne_a_ip)]; exact hG3_ip
  have hG5_v : l5.get vL = some (.i32 val) := by
    rw [hO5 _ (Ne.symm hne_e_v), hO4 _ (Ne.symm hne_a_v), hO3 _ (Ne.symm hne_ip_v)]; exact hG2_v
  obtain ⟨l6, hS6, hP6, hLoc6, hV6, hG6_i, hO6⟩ := locals_set?_step (l := l5) (k := iL) (v := .i32 (UInt32.ofNat i)) (by rw [h5_len]; exact hBounds iL (by simp))
  have h6_len : l6.params.length + l6.locals.length = l.params.length + l.locals.length := by rw [hP6, hLoc6, h5_len]
  obtain ⟨l7, hS7, hP7, hLoc7, hV7, hG7_c, hO7⟩ := locals_set?_step (l := l6) (k := cL) (v := .i32 (UInt32.ofNat i)) (by rw [h6_len]; exact hBounds cL (by simp))
  have h7_len : l7.params.length + l7.locals.length = l.params.length + l.locals.length := by rw [hP7, hLoc7, h6_len]
  obtain ⟨l8, hS8, hP8, hLoc8, hV8, hG8_c, hO8⟩ := locals_set?_step (l := l7) (k := cL) (v := .i32 (UInt32.ofNat i + UInt32.ofNat i)) (by rw [h7_len]; exact hBounds cL (by simp))
  have h8_len : l8.params.length + l8.locals.length = l.params.length + l.locals.length := by rw [hP8, hLoc8, h7_len]
  obtain ⟨l9, hS9, hP9, hLoc9, hV9, hG9_c, hO9⟩ := locals_set?_step (l := l8) (k := cL) (v := .i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) (by rw [h8_len]; exact hBounds cL (by simp))
  have h9_len : l9.params.length + l9.locals.length = l.params.length + l.locals.length := by rw [hP9, hLoc9, h8_len]
  obtain ⟨l10, hS10, hP10, hLoc10, hV10, hG10_c, hO10⟩ := locals_set?_step (l := l9) (k := cL) (v := .i32 (arraySlotAddr a (UInt32.ofNat i))) (by rw [h9_len]; exact hBounds cL (by simp))
  have h10_len : l10.params.length + l10.locals.length = l.params.length + l.locals.length := by rw [hP10, hLoc10, h9_len]
  obtain ⟨l11, hS11, hP11, hLoc11, hV11, hG11_el, hO11⟩ := locals_set?_step (l := l10) (k := elL) (v := .i32 (b.mem.read32 (arraySlotAddr a (UInt32.ofNat i)))) (by rw [h10_len]; exact hBounds elL (by simp))
  have h11_len : l11.params.length + l11.locals.length = l.params.length + l.locals.length := by rw [hP11, hLoc11, h10_len]
  obtain ⟨l12, hS12, hP12, hLoc12, hV12, hG12_r, hO12⟩ := locals_set?_step (l := l11) (k := rL) (v := .i32 a) (by rw [h11_len]; exact hBounds rL (by simp))
  have hV6_nil : l6.values = [] := by rw [hV6, hV5, hV4, hV3, hV2, hV1]
  have hV10_nil : l10.values = [] := by rw [hV10, hV9, hV8, hV7, hV6_nil]
  have hV11_nil : l11.values = [] := by rw [hV11, hV10_nil]
  have hG9_a : l9.get aL = some (.i32 a) := by
    rw [hO9 _ hne_a_c, hO8 _ hne_a_c, hO7 _ hne_a_c, hO6 _ hne_a_i]; exact hG5_a
  have hG11_c : l11.get cL = some (.i32 (arraySlotAddr a (UInt32.ofNat i))) := by
    rw [hO11 _ hne_c_el]; exact hG10_c
  have hG11_v : l11.get vL = some (.i32 val) := by
    rw [hO11 _ hne_v_el, hO10 _ hne_v_c, hO9 _ hne_v_c, hO8 _ hne_v_c, hO7 _ hne_v_c, hO6 _ hne_v_i]
    exact hG5_v
  have hG11_a : l11.get aL = some (.i32 a) := by
    rw [hO11 _ hne_a_el, hO10 _ hne_a_c]; exact hG9_a
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hBoundSlot : ¬ ((arraySlotAddr a (UInt32.ofNat i)).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn; simp; omega
  have hBoundSlot1 : ¬ ((arraySlotAddr a (UInt32.ofNat i)).toNat + (0 : UInt32).toNat + 4 > b1.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn1; simp; omega
  have hShr := encodeImmediate_shr1 hi
  change Wasm.wp n _ Q b { l0 with values := _ } {}
  unfold trustedSetCallSiteProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS1, locals_set?_withValues _ hS2,
    locals_set?_withValues _ hS3, locals_set?_withValues _ hS4, locals_set?_withValues _ hS5,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_a]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_ip,
    Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS6,
    locals_withValues_eq_self hV6_nil]
  refine wp_elementAddressProg hV6_nil hG6_i hS7 hG7_c hS8 hG8_c hS9 hG9_a hG9_c hS10 ?_
  rw [← locals_withValues_eq_self hV10_nil]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hG10_c,
    Wasm.wp_load32_cons, UInt32.add_zero, ite_eq_right hBoundSlot,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS11, locals_withValues_eq_self hV11_nil]
  refine wp_checkedDecrementProg hV11_nil hG11_el hDec ?_
  rw [← locals_withValues_eq_self hV11_nil]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hG11_c,
    locals_get_withValues _ hG11_v, Wasm.wp_store32_cons, UInt32.add_zero,
    ite_eq_right hBoundSlot1, locals_get_withValues _ hG11_a,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS12, Wasm.wp_nil,
    locals_get_withValues _ hG12_r]
  refine hCont { l12 with values := [.i32 a] } ?_ ?_ rfl ?_
  · dsimp only; rw [hP12, hP11, hP10, hP9, hP8, hP7, hP6, hP5, hP4, hP3, hP2, hP1]
  · dsimp only; rw [hLoc12, hLoc11, hLoc10, hLoc9, hLoc8, hLoc7, hLoc6, hLoc5, hLoc4, hLoc3, hLoc2, hLoc1]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rcases hj with ⟨hje, hja, hjip, hjv, hji, hjc, hjel, hjr⟩
    change l12.get j = l.get j
    rw [hO12 _ hjr, hO11 _ hjel, hO10 _ hjc, hO9 _ hjc, hO8 _ hjc, hO7 _ hjc,
      hO6 _ hji, hO5 _ hje, hO4 _ hja, hO3 _ hjip, hO2 _ hjv, hO1 _ hje]
    rfl

/-- **Inline Exclusive Execution Refinement for `trustedSetBangCallSiteRewrite`:**
On any exclusive array (`HeaderAt b.mem a hdr`, `hdr.refCount = 1`) and in-bounds
immediate index `i ≤ maxImmediatePayload` with `i < hdr.aux1.toNat`, the fixed inline
`Array.set!` fast path takes the eligible exclusive branch, computes
`arraySlotAddr a (UInt32.ofNat i)`, loads displaced `elem`, executes
`checkedDecrement` on `elem` **BEFORE** storing `val` at `arraySlotAddr a (UInt32.ofNat i)`,
leaves every non-scratch caller local untouched, and pushes `.i32 a` onto the stack. -/
theorem wp_trustedSetBangCallSiteProg_exclusive {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b b1 : Wasm.Store Unit}
    {l : Wasm.Locals}
    {eL aL ipL vL iL cL elL elgL rL decIdx setBangIdx : Nat}
    {a val e0 : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload}
    (hBounds : ∀ k ∈ [eL, aL, ipL, vL, iL, cL, elL, elgL, rL], k < l.params.length + l.locals.length)
    (hNodup : [eL, aL, ipL, vL, iL, cL, elL, elgL, rL].Nodup)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hInBounds : i < hdr.aux1.toNat)
    (hSlotIn : (arraySlotAddr a (UInt32.ofNat i)).toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hSlotIn1 : (arraySlotAddr a (UInt32.ofNat i)).toNat + 4 ≤ b1.mem.pages * wasmPageBytes)
    (hDec :
      let elem := b.mem.read32 (arraySlotAddr a (UInt32.ofNat i))
      (((1 : UInt32) &&& elem ≠ 0 ∨ elem = 0) ∧ b1 = b) ∨
      ((1 : UInt32) &&& elem = 0 ∧ elem ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 elem]
          (fun next vs' => next = b1 ∧ vs' = [])))
    (hCont : ∀ l' : Wasm.Locals,
      l'.params.length = l.params.length →
      l'.locals.length = l.locals.length →
      l'.values = [.i32 a] →
      (∀ j, j ∉ [eL, aL, ipL, vL, iL, cL, elL, elgL, rL] → l'.get j = l.get j) →
      Wasm.wp n rest Q { b1 with mem := b1.mem.write32 (arraySlotAddr a (UInt32.ofNat i)) val } l' {}) :
    Wasm.wp n (trustedSetBangCallSiteProg eL aL ipL vL iL cL elL elgL rL decIdx setBangIdx ++ rest) Q b
      { l with values := [.i32 val,
          .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] } {} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  rcases hNodup with ⟨⟨hne_e_a, hne_e_ip, hne_e_v, hne_e_i, hne_e_c, hne_e_el, hne_e_elg, hne_e_r⟩,
    ⟨hne_a_ip, hne_a_v, hne_a_i, hne_a_c, hne_a_el, hne_a_elg, hne_a_r⟩,
    ⟨hne_ip_v, hne_ip_i, hne_ip_c, hne_ip_el, hne_ip_elg, hne_ip_r⟩,
    ⟨hne_v_i, hne_v_c, hne_v_el, hne_v_elg, hne_v_r⟩,
    ⟨hne_i_c, hne_i_el, hne_i_elg, hne_i_r⟩,
    ⟨hne_c_el, hne_c_elg, hne_c_r⟩,
    ⟨hne_el_elg, hne_el_r⟩,
    hne_elg_r, _⟩
  let l0 : Wasm.Locals := { l with values := [] }
  obtain ⟨l1, hS1, hP1, hLoc1, hV1, hG1_v, hO1⟩ := locals_set?_step (l := l0) (k := vL) (v := .i32 val) (hBounds vL (by simp))
  obtain ⟨l2, hS2, hP2, hLoc2, hV2, hG2_ip, hO2⟩ := locals_set?_step (l := l1) (k := ipL) (v := .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value)) (by rw [hP1, hLoc1]; exact hBounds ipL (by simp))
  obtain ⟨l3, hS3, hP3, hLoc3, hV3, hG3_a, hO3⟩ := locals_set?_step (l := l2) (k := aL) (v := .i32 a) (by rw [hP2, hLoc2, hP1, hLoc1]; exact hBounds aL (by simp))
  obtain ⟨l4, hS4, hP4, hLoc4, hV4, _, hO4⟩ := locals_set?_step (l := l3) (k := eL) (v := .i32 e0) (by rw [hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds eL (by simp))
  obtain ⟨l5, hS5, hP5, hLoc5, hV5, _, hO5⟩ := locals_set?_step (l := l4) (k := elgL) (v := .i32 0) (by rw [hP4, hLoc4, hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds elgL (by simp))
  have h5_len : l5.params.length + l5.locals.length = l.params.length + l.locals.length := by
    rw [hP5, hLoc5, hP4, hLoc4, hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]
  have hG5_a : l5.get aL = some (.i32 a) := by
    rw [hO5 _ hne_a_elg, hO4 _ (Ne.symm hne_e_a)]; exact hG3_a
  have hG5_ip : l5.get ipL = some (.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value)) := by
    rw [hO5 _ hne_ip_elg, hO4 _ (Ne.symm hne_e_ip), hO3 _ (Ne.symm hne_a_ip)]; exact hG2_ip
  have hG5_v : l5.get vL = some (.i32 val) := by
    rw [hO5 _ hne_v_elg, hO4 _ (Ne.symm hne_e_v), hO3 _ (Ne.symm hne_a_v), hO2 _ (Ne.symm hne_ip_v)]; exact hG1_v
  obtain ⟨l6, hS6, hP6, hLoc6, hV6, hG6_i, hO6⟩ := locals_set?_step (l := l5) (k := iL) (v := .i32 (UInt32.ofNat i)) (by rw [h5_len]; exact hBounds iL (by simp))
  have h6_len : l6.params.length + l6.locals.length = l.params.length + l.locals.length := by rw [hP6, hLoc6, h5_len]
  have hG6_a : l6.get aL = some (.i32 a) := by rw [hO6 _ hne_a_i]; exact hG5_a
  obtain ⟨l6b, hS6b, hP6b, hLoc6b, hV6b, hG6b_elg, hO6b⟩ := locals_set?_step (l := l6) (k := elgL) (v := .i32 1) (by rw [h6_len]; exact hBounds elgL (by simp))
  have h6b_len : l6b.params.length + l6b.locals.length = l.params.length + l.locals.length := by rw [hP6b, hLoc6b, h6_len]
  have hG6b_i : l6b.get iL = some (.i32 (UInt32.ofNat i)) := by rw [hO6b _ hne_i_elg]; exact hG6_i
  obtain ⟨l7, hS7, hP7, hLoc7, hV7, hG7_c, hO7⟩ := locals_set?_step (l := l6b) (k := cL) (v := .i32 (UInt32.ofNat i)) (by rw [h6b_len]; exact hBounds cL (by simp))
  have h7_len : l7.params.length + l7.locals.length = l.params.length + l.locals.length := by rw [hP7, hLoc7, h6b_len]
  obtain ⟨l8, hS8, hP8, hLoc8, hV8, hG8_c, hO8⟩ := locals_set?_step (l := l7) (k := cL) (v := .i32 (UInt32.ofNat i + UInt32.ofNat i)) (by rw [h7_len]; exact hBounds cL (by simp))
  have h8_len : l8.params.length + l8.locals.length = l.params.length + l.locals.length := by rw [hP8, hLoc8, h7_len]
  obtain ⟨l9, hS9, hP9, hLoc9, hV9, hG9_c, hO9⟩ := locals_set?_step (l := l8) (k := cL) (v := .i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) (by rw [h8_len]; exact hBounds cL (by simp))
  have h9_len : l9.params.length + l9.locals.length = l.params.length + l.locals.length := by rw [hP9, hLoc9, h8_len]
  obtain ⟨l10, hS10, hP10, hLoc10, hV10, hG10_c, hO10⟩ := locals_set?_step (l := l9) (k := cL) (v := .i32 (arraySlotAddr a (UInt32.ofNat i))) (by rw [h9_len]; exact hBounds cL (by simp))
  have h10_len : l10.params.length + l10.locals.length = l.params.length + l.locals.length := by rw [hP10, hLoc10, h9_len]
  obtain ⟨l11, hS11, hP11, hLoc11, hV11, hG11_el, hO11⟩ := locals_set?_step (l := l10) (k := elL) (v := .i32 (b.mem.read32 (arraySlotAddr a (UInt32.ofNat i)))) (by rw [h10_len]; exact hBounds elL (by simp))
  have h11_len : l11.params.length + l11.locals.length = l.params.length + l.locals.length := by rw [hP11, hLoc11, h10_len]
  obtain ⟨l12, hS12, hP12, hLoc12, hV12, hG12_r, hO12⟩ := locals_set?_step (l := l11) (k := rL) (v := .i32 a) (by rw [h11_len]; exact hBounds rL (by simp))
  have hV6b_nil : l6b.values = [] := by rw [hV6b, hV6, hV5, hV4, hV3, hV2, hV1]
  have hV10_nil : l10.values = [] := by rw [hV10, hV9, hV8, hV7, hV6b_nil]
  have hV11_nil : l11.values = [] := by rw [hV11, hV10_nil]
  have hG9_a : l9.get aL = some (.i32 a) := by
    rw [hO9 _ hne_a_c, hO8 _ hne_a_c, hO7 _ hne_a_c, hO6b _ hne_a_elg]; exact hG6_a
  have hG11_c : l11.get cL = some (.i32 (arraySlotAddr a (UInt32.ofNat i))) := by
    rw [hO11 _ hne_c_el]; exact hG10_c
  have hG11_v : l11.get vL = some (.i32 val) := by
    rw [hO11 _ hne_v_el, hO10 _ hne_v_c, hO9 _ hne_v_c, hO8 _ hne_v_c, hO7 _ hne_v_c,
      hO6b _ hne_v_elg, hO6 _ hne_v_i]
    exact hG5_v
  have hG11_a : l11.get aL = some (.i32 a) := by
    rw [hO11 _ hne_a_el, hO10 _ hne_a_c]; exact hG9_a
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hBoundSlot : ¬ ((arraySlotAddr a (UInt32.ofNat i)).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn; simp; omega
  have hBoundSlot1 : ¬ ((arraySlotAddr a (UInt32.ofNat i)).toNat + (0 : UInt32).toNat + 4 > b1.mem.pages * 65536) := by
    unfold wasmPageBytes at hSlotIn1; simp; omega
  have hShr := encodeImmediate_shr1 hi
  have hAnd := encodeImmediate_and1 hi
  have hLtU : UInt32.ofNat i < hdr.aux1 := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact hInBounds
  change Wasm.wp n _ Q b { l0 with values := _ } {}
  unfold trustedSetBangCallSiteProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS1, locals_set?_withValues _ hS2,
    locals_set?_withValues _ hS3, locals_set?_withValues _ hS4,
    Wasm.wp_const_cons, locals_set?_withValues _ hS5,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_a]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_ip,
    Wasm.wp_const_cons, Wasm.wp_and_cons, hAnd]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_ip,
    Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS6,
    locals_get_withValues _ hG6_i, locals_get_withValues _ hG6_a]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_ltU_cons, ite_eq_left hLtU]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localSet_cons, locals_set?_withValues _ hS6b,
    Wasm.wp_nil, locals_get_withValues _ hG6b_elg]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc,
    locals_withValues_eq_self hV6b_nil]
  refine wp_elementAddressProg hV6b_nil hG6b_i hS7 hG7_c hS8 hG8_c hS9 hG9_a hG9_c hS10 ?_
  rw [← locals_withValues_eq_self hV10_nil]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, locals_get_withValues _ hG10_c,
    Wasm.wp_load32_cons, UInt32.add_zero, ite_eq_right hBoundSlot,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS11, locals_withValues_eq_self hV11_nil]
  refine wp_checkedDecrementProg hV11_nil hG11_el hDec ?_
  rw [← locals_withValues_eq_self hV11_nil]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hG11_c,
    locals_get_withValues _ hG11_v, Wasm.wp_store32_cons, UInt32.add_zero,
    ite_eq_right hBoundSlot1, locals_get_withValues _ hG11_a,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS12, Wasm.wp_nil,
    locals_get_withValues _ hG12_r]
  refine hCont { l12 with values := [.i32 a] } ?_ ?_ rfl ?_
  · dsimp only; rw [hP12, hP11, hP10, hP9, hP8, hP7, hP6b, hP6, hP5, hP4, hP3, hP2, hP1]
  · dsimp only; rw [hLoc12, hLoc11, hLoc10, hLoc9, hLoc8, hLoc7, hLoc6b, hLoc6, hLoc5, hLoc4, hLoc3, hLoc2, hLoc1]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rcases hj with ⟨hje, hja, hjip, hjv, hji, hjc, hjel, hjelg, hjr⟩
    change l12.get j = l.get j
    rw [hO12 _ hjr, hO11 _ hjel, hO10 _ hjc, hO9 _ hjc, hO8 _ hjc, hO7 _ hjc,
      hO6b _ hjelg, hO6 _ hji, hO5 _ hjelg, hO4 _ hje, hO3 _ hja, hO2 _ hjip, hO1 _ hjv]
    rfl

end ExecutionRefinement

end FirTalos.Binary.LinkerArrayWrite
