import FirTalos.Binary.JointNatAddSub
import FirTalos.Binary.JointFixedWidthNat
import FirTalos.Binary.JointIntArith
import FirTalos.Binary.JointArrayGetInternal
import FirTalos.Binary.JointStringSize
import FirTalos.Binary.JointByteArraySize
import FirTalos.Binary.JointByteArraySizeAndReads
import FirTalos.Binary.JointNatBitwise
import FirTalos.Binary.JointNatDiv
import FirTalos.Binary.JointNatPow
import FirTalos.Binary.JointStringPosRawExtract
import FirTalos.Binary.JointUSizeRepr
import FirTalos.Binary.JointPlatform
import FirTalos.Binary.JointFloatEntry
import FirTalos.Binary.JointNatMul
import FirTalos.Binary.JointNatShiftLeft
import FirTalos.Binary.JointIntMul
import FirTalos.Binary.JointIntOfNat
import FirTalos.Binary.JointUInt32DecEq
import FirTalos.Binary.JointSmallToNat
import FirTalos.Binary.JointOfBitVec
import FirTalos.Binary.ArrayEmptyEntry
import FirTalos.Binary.ArrayPushEntry
import FirTalos.Binary.ByteArrayEmptyEntry
import FirTalos.Binary.ByteArrayPushEntry
import FirTalos.Binary.ByteArrayCopySliceEntry

/-!
# Master Unified Joint-Table Entry (`FirTalos.Linking.Joint.All.entry`)

A single `HelperEntry callPrimitives callHost` combines the following operations at their declared signatures.
The borrowing operations are proved for `tablePrimitives` and `tableHostIn`.
`HelperEntry.owning` lifts them. The operations in item 13 own an argument and release it.

1. **`JointFixedWidth.Fixed.released`** — all pure fixed-width ops (via `JointNatAddSub.all`)
2. **`JointFixedWidthNat.FixedWidthNat.entry`** — all **12** borrowing `Nat ↔ FixedWidth` conversions
   (`UInt8/16/32/64/USize.ofNat`, `UInt8/32/64/USize.ofNatLT`,
   `UInt32/64/USize.toNat`, including inline `USize.ofNat` & `USize.toNat`)
3. **`JointNatDecision.Decision.released`** — all **6** `Nat`/`Int` decisions
   (`Nat.{decEq, decLt, decLe}`, `Int.{decEq, decLt, decLe}`, via `JointNatAddSub.all`)
4. **`JointNatAddSub.NatAddSub.entry`** — `Nat.add`, `Nat.sub` (via `JointNatAddSub.all`)
5. **`JointIntArith.IntArith.entry`** — `Int.{natAbs, neg, add, sub}`
6. **`JointArrayRead.ArrayRead.entry`** — `Array.{size, usize, ugetBorrowed, uget}`
   (via `JointNatAddSub.all`)
7. **`JointArrayGetInternal.ArrayGetInternal.entry`** — `Array.{getInternalBorrowed, getInternal}`
8. **`JointStringRead`** — `String.{compare, decEq, decidableLT}` (via `JointNatAddSub.all`)
   + `ByteArray.uget` (`byteArrayUgetReleased`)
9. **`JointStringSize.StringSize.entry`** — `String.{utf8ByteSize, length}`
10. **`JointStringPosRaw.StringPosRaw.entry`** — `String.Pos.Raw.{get, isValid}`
    (via `JointNatAddSub.all`)
11. **`JointByteArraySizeAndReads.ByteArraySizeAndReads.byteArrayGetEntry`** — `ByteArray.get`
12. **`JointByteArraySize.ByteArraySize.entry`** — `ByteArray.size`
13. **`IntArith.negSuccEntry`**, **`ByteArraySizeAndReads.stringGetUTF8ByteEntry`**,
    **`IntOfNat.entry`**, **`OfBitVec.entry`** — `Int.negSucc`, `String.getUTF8Byte`, `Int.ofNat`,
    `UInt8.ofBitVec`, `UInt32.ofBitVec`, `UInt64.ofBitVec`
14. `NatBitwise.entry` covers `Nat.log2`, `Nat.land`, `Nat.lor` and `Nat.shiftRight`.
15. `StringPosRawAlloc.entry` covers `String.Pos.Raw.next` and `String.Pos.Raw.prev`.
16. `StringPosRawExtract.extractEntry` covers `String.Pos.Raw.extract`.
17. `USizeRepr.entry` covers `USize.repr`.
18. `Floats.released` covers all **16** IEEE-754 `Float` primitives (`UInt64.toFloat`,
    `Float.{ofModel, ofBits, add, sub, mul, div, neg, beq, decLt, decLe, abs, sqrt, floor, round, toUInt64}`).
19. `NatMul.entry` covers arbitrary-precision `Nat.mul`.
20. `NatShiftLeft.entry` covers arbitrary-precision `Nat.shiftLeft`.
21. `IntMul.entry` covers arbitrary-precision `Int.mul`.
22. `UInt32DecEq.uint32DecEqEntry` covers `UInt32.decEq` (closing 100% of `word32Table`).
23. `SmallToNat.entry` covers `UInt8.toNat`, `UInt8.toBitVec`, and `UInt16.toNat`
    (closing 100% of `LinkerFixedWidth.allPureFixedWidthDecls`).
24. `ArrayAlloc.allocEntry` covers `Array.mkEmpty` and `Array.emptyWithCapacity`.
25. `ArrayWrite.pushEntry` covers `Array.push` with an owned array and element.
26. `ByteArrayEmpty.entry`, `ByteArrayPush.entry`, `ByteArrayCopySlice.entry` cover
    `ByteArray.emptyWithCapacity`, `ByteArray.push`, and `ByteArray.copySlice`.
25. `Platform.entry` covers `System.Platform.getNumBits`.
27. `NatDiv.entry` and `NatMod.entry` cover arbitrary-precision `Nat.div` and `Nat.mod`.
28. `NatPow.entry` covers arbitrary-precision `Nat.pow`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.All

open Lean Fir.Wasm Fir.Compiler.Primitives
open FirTalos.Binary
open FirTalos.Linking.Joint

/-- `ByteArray.uget` lifted from `tableHost` to `tableHostIn` via `HelperEntry.released`. -/
noncomputable def byteArrayUgetReleased : HelperEntry tablePrimitives tableHostIn :=
  StringRead.byteArrayUgetEntry.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf typed live => by
      cases eq
      obtain ⟨_, hAll⟩ := StringRead.byteArrayUget_answers p t wf typed live
      exact .inr ⟨_, (hAll w).1⟩)

/-! ## Pairwise Disjointness Helpers -/

private theorem list_not_contains_ne {xs : List Name} {a b : Name}
    (hMem : a ∈ xs) (hNot : xs.contains b = false) : a ≠ b := by
  intro hEq; subst hEq
  have hT : xs.contains a = true := List.contains_iff_exists_mem_beq.mpr ⟨a, hMem, beq_self_eq_true a⟩
  rw [hT] at hNot; cases hNot

/-- The pure fixed-width declarations owned by `Fixed.entry` (`SupportedWidth`),
excluding `UInt8.toBitVec`, `UInt8.toNat`, and `UInt16.toNat`. -/
private def supportedWidthDecls : Array Name :=
  LinkerFixedWidth.allPureFixedWidthDecls.filter fun x =>
    x != `UInt8.toBitVec && x != `UInt8.toNat && x != `UInt16.toNat

/-- Any declaration name outside `supportedWidthDecls` and the 17 explicit non-fixed names in
`NatAddSub.all` is disjoint from `NatAddSub.all.owns`. -/
private theorem not_natAddSubAll_owns {n : Name}
    (hNotFix : supportedWidthDecls.contains n = false)
    (hNotOther : ([``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Int.decEq, ``Int.decLt, ``Int.decLe,
      `Array.size, `Array.usize, `Array.ugetBorrowed, `Array.uget,
      ``String.compare, ``String.decEq, ``String.decidableLT,
      ``String.Pos.Raw.get, ``String.Pos.Raw.isValid,
      ``Nat.add, ``Nat.sub] : List Name).contains n = false) :
    ¬ NatAddSub.all.owns (.declaration n) := by
  intro hOwn
  rcases hOwn with ((((⟨_, eq, supp⟩ | ⟨_, eq, dec⟩) |
      (((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | eq)) |
      ⟨_, eq, hStr⟩) | ⟨_, eq, hPos⟩) | (⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩)
  · cases eq
    have hP : supportedWidthDecls.contains n = true :=
      Array.contains_iff_mem.mpr (Array.mem_filter.mpr ⟨Array.contains_iff_mem.mp supp.1, by
        simp [supp.2.1, supp.2.2.1, supp.2.2.2]⟩)
    rw [hP] at hNotFix; cases hNotFix
  · cases eq
    rcases dec with ⟨k, hK⟩ | ⟨k, hK⟩ <;> cases k <;>
      exact list_not_contains_ne (by simp [NatDecision.natDecisionDecl, NatDecision.intDecisionDecl]) hNotOther hK.symm
  · exact list_not_contains_ne (by simp) hNotOther (CallTarget.declaration.inj eq).symm
  · exact list_not_contains_ne (by simp) hNotOther (CallTarget.declaration.inj eq).symm
  · exact list_not_contains_ne (by simp) hNotOther (CallTarget.declaration.inj eq).symm
  · exact list_not_contains_ne (by simp) hNotOther (CallTarget.declaration.inj eq).symm
  · cases eq
    rcases hStr with rfl | rfl | rfl <;>
      exact list_not_contains_ne (by simp) hNotOther rfl
  · cases eq
    rcases hPos with rfl | rfl <;>
      exact list_not_contains_ne (by simp) hNotOther rfl
  · exact list_not_contains_ne (by simp) hNotOther (CallTarget.declaration.inj eq).symm
  · exact list_not_contains_ne (by simp) hNotOther (CallTarget.declaration.inj eq).symm

/-- Every target owned by `FixedWidthNat.entry` is one of the 12 explicit borrowing `Nat ↔ FixedWidth`
declarations. -/
private theorem fixedWidthNat_owns_mem {t : CallTarget} (h : FixedWidthNat.entry.owns t) :
    ∃ n, t = .declaration n ∧
      n ∈ ([``UInt8.ofNat, ``UInt8.ofNatLT, ``UInt16.ofNat,
        ``UInt32.ofNat, ``UInt32.ofNatLT,
        ``UInt64.ofNat, ``UInt64.ofNatLT,
        ``USize.ofNat, ``USize.ofNatLT,
        ``UInt32.toNat, ``UInt64.toNat, ``USize.toNat] : List Name) := by
  rcases h with ⟨n, rfl, k, rfl⟩ | ⟨n, rfl, a, rfl⟩
  · refine ⟨k.declName, rfl, ?_⟩
    cases k <;> simp [FixedWidthNat.NonAllocNatConv.declName]
  · refine ⟨a.declName, rfl, ?_⟩
    cases a <;> simp [FixedWidthNat.AllocNatConv.declName]

/-- Every target owned by `IntArith.entry` is one of the 4 `Int` operations that borrow. -/
private theorem intArith_owns_mem {t : CallTarget} (h : IntArith.entry.owns t) :
    ∃ n, t = .declaration n ∧
      n ∈ ([``Int.natAbs, ``Int.neg, ``Int.add, ``Int.sub] : List Name) := by
  obtain ⟨n, rfl, op, rfl⟩ := h
  refine ⟨op.declName, rfl, ?_⟩
  cases op <;> simp [IntArith.CleanIntOp.declName]

/-- Every target owned by `ArrayGetInternal.entry` is `Array.getInternalBorrowed` or
`Array.getInternal`. -/
private theorem arrayGetInternal_owns_mem {t : CallTarget} (h : ArrayGetInternal.entry.owns t) :
    ∃ n, t = .declaration n ∧ n ∈ ([`Array.getInternalBorrowed, `Array.getInternal] : List Name) := by
  rcases h with rfl | rfl
  · exact ⟨`Array.getInternalBorrowed, rfl, by simp⟩
  · exact ⟨`Array.getInternal, rfl, by simp⟩

/-- Every target owned by `StringSize.entry` is `String.utf8ByteSize` or `String.length`. -/
private theorem stringSize_owns_mem {t : CallTarget} (h : StringSize.entry.owns t) :
    ∃ n, t = .declaration n ∧ n ∈ ([``String.utf8ByteSize, ``String.length] : List Name) := by
  obtain ⟨n, rfl, hS⟩ := h
  rcases hS with rfl | rfl
  · exact ⟨``String.utf8ByteSize, rfl, by simp⟩
  · exact ⟨``String.length, rfl, by simp⟩

/-- `ByteArray.get` and `ByteArray.size`. -/
private noncomputable def byteReads : HelperEntry tablePrimitives tableHostIn :=
  ByteArraySizeAndReads.byteArrayGetEntry.union ByteArraySize.entry (by
    rintro t ⟨n, rfl, hB⟩ ⟨_, eq, hZ⟩
    cases eq
    exact absurd (hB.symm.trans hZ : ``ByteArray.get = ``ByteArray.size) (by decide))

/-- Every target owned by `byteReads` is `ByteArray.get` or `ByteArray.size`. -/
private theorem byteReads_owns_mem {t : CallTarget} (h : byteReads.owns t) :
    ∃ n, t = .declaration n ∧
      n ∈ ([``ByteArray.get, ``ByteArray.size] : List Name) := by
  rcases h with ⟨n, rfl, hB⟩ | ⟨n, rfl, hZ⟩
  · rw [ByteArraySizeAndReads.ByteArrayGetOwn] at hB; subst hB
    exact ⟨``ByteArray.get, rfl, by simp⟩
  · rw [ByteArraySize.ByteArraySizeOwn] at hZ; subst hZ
    exact ⟨``ByteArray.size, rfl, by simp⟩

private theorem mem_list_all_false {xs : List Name} {p : Name → Bool} {x : Name}
    (hAll : xs.all (fun y => !p y) = true) (hMem : x ∈ xs) : p x = false := by
  have h := List.all_eq_true.mp hAll x hMem
  simpa using h

/-! ## Master Unified Entry (`All.entry`) -/

/-- Step 1: `NatAddSub.all ∪ byteArrayUgetReleased` (all 6 families in `NatAddSub.all` +
`ByteArray.uget`). -/
private noncomputable def stage1 : HelperEntry tablePrimitives tableHostIn :=
  NatAddSub.all.union byteArrayUgetReleased (by
    rintro t hL ⟨n, rfl, hBA⟩
    change n = ``ByteArray.uget at hBA; subst hBA
    exact not_natAddSubAll_owns (by decide +kernel) (by decide +kernel) hL)

/-- Step 2: `stage1 ∪ FixedWidthNat.entry` (+ all 15 `Nat ↔ FixedWidth` ops). -/
private noncomputable def stage2 : HelperEntry tablePrimitives tableHostIn :=
  stage1.union FixedWidthNat.entry (by
    intro t hL hR
    obtain ⟨n, rfl, hMem⟩ := fixedWidthNat_owns_mem hR
    rcases hL with hAll | ⟨_, eq, hBA⟩
    · exact not_natAddSubAll_owns
        (mem_list_all_false (by decide +kernel) hMem)
        (mem_list_all_false (by decide +kernel) hMem) hAll
    · change _ = ``ByteArray.uget at hBA
      cases eq; subst hBA
      exact list_not_contains_ne hMem (by decide +kernel) rfl)

/-- Step 3: `stage2 ∪ IntArith.entry` (+ the 4 `Int` operations that borrow). -/
private noncomputable def stage3 : HelperEntry tablePrimitives tableHostIn :=
  stage2.union IntArith.entry (by
    intro t hL hR
    obtain ⟨n, rfl, hMem⟩ := intArith_owns_mem hR
    rcases hL with (hAll | ⟨_, eq, hBA⟩) | hFWN
    · exact not_natAddSubAll_owns
        (mem_list_all_false (by decide +kernel) hMem)
        (mem_list_all_false (by decide +kernel) hMem) hAll
    · change _ = ``ByteArray.uget at hBA
      cases eq; subst hBA
      exact list_not_contains_ne hMem (by decide +kernel) rfl
    · obtain ⟨_, eq, hFMem⟩ := fixedWidthNat_owns_mem hFWN
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hFMem) rfl)

/-- Step 4: `stage3 ∪ ArrayGetInternal.entry` (+ `Array.{getInternalBorrowed, getInternal}`). -/
private noncomputable def stage4 : HelperEntry tablePrimitives tableHostIn :=
  stage3.union ArrayGetInternal.entry (by
    intro t hL hR
    obtain ⟨n, rfl, hMem⟩ := arrayGetInternal_owns_mem hR
    rcases hL with ((hAll | ⟨_, eq, hBA⟩) | hFWN) | hInt
    · exact not_natAddSubAll_owns
        (mem_list_all_false (by decide +kernel) hMem)
        (mem_list_all_false (by decide +kernel) hMem) hAll
    · change _ = ``ByteArray.uget at hBA
      cases eq; subst hBA
      exact list_not_contains_ne hMem (by decide +kernel) rfl
    · obtain ⟨_, eq, hFMem⟩ := fixedWidthNat_owns_mem hFWN
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hFMem) rfl
    · obtain ⟨_, eq, hIMem⟩ := intArith_owns_mem hInt
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hIMem) rfl)

/-- Step 5: `stage4 ∪ StringSize.entry` (+ `String.{utf8ByteSize, length}`). -/
private noncomputable def stage5 : HelperEntry tablePrimitives tableHostIn :=
  stage4.union StringSize.entry (by
    intro t hL hR
    obtain ⟨n, rfl, hMem⟩ := stringSize_owns_mem hR
    rcases hL with (((hAll | ⟨_, eq, hBA⟩) | hFWN) | hInt) | hArr
    · exact not_natAddSubAll_owns
        (mem_list_all_false (by decide +kernel) hMem)
        (mem_list_all_false (by decide +kernel) hMem) hAll
    · change _ = ``ByteArray.uget at hBA
      cases eq; subst hBA
      exact list_not_contains_ne hMem (by decide +kernel) rfl
    · obtain ⟨_, eq, hFMem⟩ := fixedWidthNat_owns_mem hFWN
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hFMem) rfl
    · obtain ⟨_, eq, hIMem⟩ := intArith_owns_mem hInt
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hIMem) rfl
    · obtain ⟨_, eq, hAMem⟩ := arrayGetInternal_owns_mem hArr
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hAMem) rfl)

/-- Borrowing entries through the byte read operations. -/
private noncomputable def stage6 : HelperEntry tablePrimitives tableHostIn :=
  stage5.union byteReads (by
    intro t hL hR
    obtain ⟨n, rfl, hMem⟩ := byteReads_owns_mem hR
    rcases hL with ((((hAll | ⟨_, eq, hBA⟩) | hFWN) | hInt) | hArr) | hStr
    · exact not_natAddSubAll_owns
        (mem_list_all_false (by decide +kernel) hMem)
        (mem_list_all_false (by decide +kernel) hMem) hAll
    · change _ = ``ByteArray.uget at hBA
      cases eq; subst hBA
      exact list_not_contains_ne hMem (by decide +kernel) rfl
    · obtain ⟨_, eq, hFMem⟩ := fixedWidthNat_owns_mem hFWN
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hFMem) rfl
    · obtain ⟨_, eq, hIMem⟩ := intArith_owns_mem hInt
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hIMem) rfl
    · obtain ⟨_, eq, hAMem⟩ := arrayGetInternal_owns_mem hArr
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hAMem) rfl
    · obtain ⟨_, eq, hSMem⟩ := stringSize_owns_mem hStr
      cases eq
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hSMem) rfl)

private theorem stage6_declared {t : CallTarget} (h : stage6.owns t) : ∃ n, t = .declaration n := by
  rcases h with (((((hAll | ⟨n, eq, _⟩) | hFWN) | hInt) | hArr) | hStr) | hBytes
  · rcases hAll with ((((⟨n, eq, _⟩ | ⟨n, eq, _⟩) |
        (((⟨n, eq, _⟩ | ⟨n, eq, _⟩) | ⟨n, eq, _⟩) | eq)) |
        ⟨n, eq, _⟩) | ⟨n, eq, _⟩) | (⟨n, eq, _⟩ | ⟨n, eq, _⟩) <;> exact ⟨_, eq⟩
  · exact ⟨n, eq⟩
  · obtain ⟨n, eq, _⟩ := fixedWidthNat_owns_mem hFWN; exact ⟨n, eq⟩
  · obtain ⟨n, eq, _⟩ := intArith_owns_mem hInt; exact ⟨n, eq⟩
  · obtain ⟨n, eq, _⟩ := arrayGetInternal_owns_mem hArr; exact ⟨n, eq⟩
  · obtain ⟨n, eq, _⟩ := stringSize_owns_mem hStr; exact ⟨n, eq⟩
  · obtain ⟨n, eq, _⟩ := byteReads_owns_mem hBytes; exact ⟨n, eq⟩

/-- These rows are selected directly in the owned table. The two
constructors borrow their capacity and accept either erased borrow bit. -/
private def ownedNames : List Name :=
  [``Int.negSucc, ``String.getUTF8Byte, ``Int.ofNat,
   ``UInt8.ofBitVec, ``UInt32.ofBitVec, ``UInt64.ofBitVec,
   ``Array.mkEmpty, ``Array.emptyWithCapacity, ``Array.push,
   ``ByteArray.emptyWithCapacity, ``ByteArray.push, ``ByteArray.copySlice]

private noncomputable def byteArrayWrites : HelperEntry callPrimitives callHost :=
  (ByteArrayEmpty.entry.union ByteArrayPush.entry (by
    rintro t rfl eq
    exact absurd (CallTarget.declaration.inj eq) (by decide))).union
  ByteArrayCopySlice.entry (by
    rintro t (rfl | rfl) eq <;>
      exact absurd (CallTarget.declaration.inj eq) (by decide))

private noncomputable def owned : HelperEntry callPrimitives callHost :=
  (IntArith.negSuccEntry.union ByteArraySizeAndReads.stringGetUTF8ByteEntry (by
    rintro t ⟨_, rfl, rfl⟩ ⟨_, eq, rfl⟩
    exact absurd (CallTarget.declaration.inj eq) (by decide))).union
  ((IntOfNat.entry.union OfBitVec.entry (by
      rintro t ⟨_, rfl, rfl⟩ ⟨_, eq, op, hOp⟩
      cases eq; cases op <;> exact absurd hOp (by decide))).union
    ((ArrayAlloc.allocEntry.union ArrayWrite.pushEntry (by
        rintro t ⟨_, rfl, rfl | rfl⟩ ⟨_, eq, rfl⟩ <;>
          exact absurd (CallTarget.declaration.inj eq) (by decide))).union byteArrayWrites (by
      rintro t (⟨_, rfl, rfl | rfl⟩ | ⟨_, rfl, rfl⟩) ((eq | eq) | eq) <;>
        exact absurd (CallTarget.declaration.inj eq) (by decide))) (by
    rintro t (⟨_, rfl, rfl⟩ | ⟨_, rfl, op, rfl⟩) ((⟨_, eq, rfl | rfl⟩ | ⟨_, eq, rfl⟩) | ((eq | eq) | eq))
    all_goals first
      | exact absurd (CallTarget.declaration.inj eq) (by decide)
      | (cases op <;> exact absurd (CallTarget.declaration.inj eq) (by decide)))) (by
    rintro t (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) ((⟨_, eq, rfl⟩ | ⟨_, eq, op, rfl⟩) | ((⟨_, eq, rfl | rfl⟩ | ⟨_, eq, rfl⟩) | ((eq | eq) | eq)))
    all_goals first
      | exact absurd (CallTarget.declaration.inj eq) (by decide)
      | (cases op <;> exact absurd (CallTarget.declaration.inj eq) (by decide)))

private theorem owned_owns_mem {t : CallTarget} (h : owned.owns t) :
    ∃ n, t = .declaration n ∧ n ∈ ownedNames := by
  rcases h with (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) | (⟨_, rfl, rfl⟩ | ⟨_, rfl, op, rfl⟩) |
      ((⟨_, rfl, rfl | rfl⟩ | ⟨_, rfl, rfl⟩) | ((rfl | rfl) | rfl))
  all_goals first
    | exact ⟨_, rfl, by decide +kernel⟩
    | (cases op <;> exact ⟨_, rfl, by decide +kernel⟩)

/-- These operations preserve the caller's shares. The existing read table
already owns the get and isValid operations on raw string positions. -/
private noncomputable def bitwiseAndStrings : HelperEntry tablePrimitives tableHostIn :=
  ((NatBitwise.entry.union StringPosRawAlloc.entry (by
      rintro t (((rfl | rfl) | rfl) | rfl) (h | h) <;>
        exact absurd (CallTarget.declaration.inj h) (by decide))).union
    StringPosRawExtract.extractEntry (by
      rintro t ((((rfl | rfl) | rfl) | rfl) | (rfl | rfl)) h <;>
        exact absurd (CallTarget.declaration.inj h) (by decide))).union
    (USizeRepr.entry.union Platform.entry (by
      rintro t ⟨_, rfl, rfl⟩ ⟨_, eq, rfl⟩
      exact absurd (CallTarget.declaration.inj eq) (by decide))) (by
      rintro t (((((rfl | rfl) | rfl) | rfl) | (rfl | rfl)) | rfl)
        (⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) <;>
        exact absurd (CallTarget.declaration.inj eq) (by decide))

private def bitwiseAndStringNames : List Name :=
  [``Nat.log2, ``Nat.land, ``Nat.lor, ``Nat.shiftRight, ``String.Pos.Raw.next,
   ``String.Pos.Raw.prev, ``String.Pos.Raw.extract, ``USize.repr, `System.Platform.getNumBits]

private theorem bitwiseAndStrings_mem {t : CallTarget} (h : bitwiseAndStrings.owns t) :
    ∃ n, t = .declaration n ∧ n ∈ bitwiseAndStringNames := by
  rcases h with (((((rfl | rfl) | rfl) | rfl) | (rfl | rfl)) | rfl) |
    (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
  all_goals exact ⟨_, rfl, by decide +kernel⟩

private noncomputable def natDivMod : HelperEntry tablePrimitives tableHostIn :=
  NatDiv.entry.union NatMod.entry (by
    rintro t rfl eq
    exact absurd (CallTarget.declaration.inj eq) (by decide))

private noncomputable def natDivModPow : HelperEntry tablePrimitives tableHostIn :=
  natDivMod.union NatPow.entry (by
    rintro t (rfl | rfl) eq <;> exact absurd (CallTarget.declaration.inj eq) (by decide))

/-- All 16 IEEE-754 `Float` primitives, arbitrary-precision `Nat.mul`, `Nat.shiftLeft`, `Int.mul`,
`Nat.div`, `Nat.mod`, `Nat.pow`, `UInt32.decEq`, and `UInt8.toNat`, `UInt8.toBitVec`, `UInt16.toNat`. -/
private noncomputable def floatsAndMul : HelperEntry tablePrimitives tableHostIn :=
  (((((Floats.released.union NatMul.entry (by
    rintro t ⟨n, eq, hPure⟩ rfl
    cases eq
    have hF : LinkerFloat.pureFloatDecls.contains ``Nat.mul = false := by decide +kernel
    have hT : LinkerFloat.pureFloatDecls.contains ``Nat.mul = true := hPure
    rw [hT] at hF; cases hF)).union
  UInt32DecEq.uint32DecEqEntry (by
    rintro t (⟨n, eq, hPure⟩ | eq) rfl
    · cases eq
      have hF : LinkerFloat.pureFloatDecls.contains ``UInt32.decEq = false := by decide +kernel
      have hT : LinkerFloat.pureFloatDecls.contains ``UInt32.decEq = true := hPure
      rw [hT] at hF; cases hF
    · exact absurd (CallTarget.declaration.inj eq) (by decide))).union
  SmallToNat.entry (by
    rintro t ((⟨n, eq, hPure⟩ | eq) | eq) ⟨m, eq', op, hOp⟩
    · cases eq; cases eq'; subst hOp
      have hF : LinkerFloat.pureFloatDecls.contains op.name = false := by cases op <;> decide +kernel
      have hT : LinkerFloat.pureFloatDecls.contains op.name = true := hPure
      rw [hT] at hF; cases hF
    · cases eq'; subst hOp; cases op <;> exact absurd (CallTarget.declaration.inj eq) (by decide)
    · cases eq'; subst hOp; cases op <;> exact absurd (CallTarget.declaration.inj eq) (by decide))).union
  NatShiftLeft.entry (by
    rintro t (((⟨n, eq, hPure⟩ | eq) | eq) | ⟨m, eq, op, hOp⟩) rfl
    · cases eq
      have hF : LinkerFloat.pureFloatDecls.contains ``Nat.shiftLeft = false := by decide +kernel
      have hT : LinkerFloat.pureFloatDecls.contains ``Nat.shiftLeft = true := hPure
      rw [hT] at hF; cases hF
    · exact absurd (CallTarget.declaration.inj eq) (by decide)
    · exact absurd (CallTarget.declaration.inj eq) (by decide)
    · cases eq; cases op <;> simp [SmallToNat.Op.name, SmallToNat.Op.row] at hOp)).union
  IntMul.entry (by
    rintro t ((((⟨n, eq, hPure⟩ | eq) | eq) | ⟨m, eq, op, hOp⟩) | eq) rfl
    · cases eq
      have hF : LinkerFloat.pureFloatDecls.contains ``Int.mul = false := by decide +kernel
      have hT : LinkerFloat.pureFloatDecls.contains ``Int.mul = true := hPure
      rw [hT] at hF; cases hF
    · exact absurd (CallTarget.declaration.inj eq) (by decide)
    · exact absurd (CallTarget.declaration.inj eq) (by decide)
    · cases eq; cases op <;> simp [SmallToNat.Op.name, SmallToNat.Op.row] at hOp
    · exact absurd (CallTarget.declaration.inj eq) (by decide))).union
  natDivModPow (by
    rintro t (((((⟨n, eq, hPure⟩ | eq) | eq) | ⟨m, eq, op, hOp⟩) | eq) | eq) ((rfl | rfl) | rfl)
    · cases eq
      have hF : LinkerFloat.pureFloatDecls.contains ``Nat.div = false := by decide +kernel
      have hT : LinkerFloat.pureFloatDecls.contains ``Nat.div = true := hPure
      rw [hT] at hF; cases hF
    · cases eq
      have hF : LinkerFloat.pureFloatDecls.contains ``Nat.mod = false := by decide +kernel
      have hT : LinkerFloat.pureFloatDecls.contains ``Nat.mod = true := hPure
      rw [hT] at hF; cases hF
    · cases eq
      have hF : LinkerFloat.pureFloatDecls.contains ``Nat.pow = false := by decide +kernel
      have hT : LinkerFloat.pureFloatDecls.contains ``Nat.pow = true := hPure
      rw [hT] at hF; cases hF
    all_goals first
      | exact absurd (CallTarget.declaration.inj eq) (by decide)
      | (cases eq; cases op <;> simp [SmallToNat.Op.name, SmallToNat.Op.row] at hOp))

private def floatsAndMulNames : List Name :=
  LinkerFloat.pureFloatDecls.toList ++
    [``Nat.mul, ``UInt32.decEq, ``UInt8.toNat, ``UInt8.toBitVec, ``UInt16.toNat,
     ``Nat.shiftLeft, ``Int.mul, ``Nat.div, ``Nat.mod, ``Nat.pow]

private theorem floatsAndMul_mem {t : CallTarget} (h : floatsAndMul.owns t) :
    ∃ n, t = .declaration n ∧ n ∈ floatsAndMulNames := by
  rcases h with (((((⟨n, rfl, hPure⟩ | rfl) | rfl) | ⟨n, rfl, op, rfl⟩) | rfl) | rfl) | ((rfl | rfl) | rfl)
  · exact ⟨n, rfl, List.mem_append_left _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hPure))⟩
  · exact ⟨``Nat.mul, rfl, List.mem_append_right _ (by simp)⟩
  · exact ⟨``UInt32.decEq, rfl, List.mem_append_right _ (by simp)⟩
  · refine ⟨op.name, rfl, List.mem_append_right _ ?_⟩
    cases op <;> simp [SmallToNat.Op.name, SmallToNat.Op.row]
  · exact ⟨``Nat.shiftLeft, rfl, List.mem_append_right _ (by simp)⟩
  · exact ⟨``Int.mul, rfl, List.mem_append_right _ (by simp)⟩
  · exact ⟨``Nat.div, rfl, List.mem_append_right _ (by simp)⟩
  · exact ⟨``Nat.mod, rfl, List.mem_append_right _ (by simp)⟩
  · exact ⟨``Nat.pow, rfl, List.mem_append_right _ (by simp)⟩

private theorem outside_stage6 {n : Name}
    (hMem : n ∈ ownedNames ++ bitwiseAndStringNames ++ floatsAndMulNames) :
    ¬ stage6.owns (.declaration n) := by
  intro hL
  rcases hL with (((((hAll | ⟨_, eq, hBA⟩) | hFWN) | hInt) | hArr) | hStr) | hBytes
  · exact not_natAddSubAll_owns
      (mem_list_all_false (by decide +kernel) hMem)
      (mem_list_all_false (by decide +kernel) hMem) hAll
  · change _ = ``ByteArray.uget at hBA
    cases eq; subst hBA
    exact list_not_contains_ne hMem (by decide +kernel) rfl
  · obtain ⟨_, eq, hM⟩ := fixedWidthNat_owns_mem hFWN
    cases eq
    exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hM) rfl
  · obtain ⟨_, eq, hM⟩ := intArith_owns_mem hInt
    cases eq
    exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hM) rfl
  · obtain ⟨_, eq, hM⟩ := arrayGetInternal_owns_mem hArr
    cases eq
    exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hM) rfl
  · obtain ⟨_, eq, hM⟩ := stringSize_owns_mem hStr
    cases eq
    exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hM) rfl
  · obtain ⟨_, eq, hM⟩ := byteReads_owns_mem hBytes
    cases eq
    exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hM) rfl

/-- Combine the borrowing operations before lifting to the owned table. -/
private noncomputable def lent : HelperEntry tablePrimitives tableHostIn :=
  (stage6.union bitwiseAndStrings (by
    intro t l r
    obtain ⟨n, rfl, mem⟩ := bitwiseAndStrings_mem r
    exact outside_stage6 (List.mem_append_left _ (List.mem_append_right _ mem)) l)).union
  floatsAndMul (by
    intro t l r
    obtain ⟨n, rfl, mem⟩ := floatsAndMul_mem r
    rcases l with l6 | lBS
    · exact outside_stage6 (List.mem_append_right _ mem) l6
    · obtain ⟨k, eq, also⟩ := bitwiseAndStrings_mem lBS
      cases eq
      exact Bool.false_ne_true ((mem_list_all_false
        (p := bitwiseAndStringNames.contains) (by decide +kernel) mem).symm.trans
          (List.contains_iff_mem.mpr also)))

private theorem lent_declared {t : CallTarget} (h : lent.owns t) : ∃ n, t = .declaration n := by
  rcases h with (l | r) | fm
  · exact stage6_declared l
  · obtain ⟨n, eq, _⟩ := bitwiseAndStrings_mem r
    exact ⟨n, eq⟩
  · obtain ⟨n, eq, _⟩ := floatsAndMul_mem fm
    exact ⟨n, eq⟩

/-- The table covers each operation at the signature that Lean declares. -/
noncomputable def entry : HelperEntry callPrimitives callHost :=
  (lent.owning fun c => lent_declared (lent.owned c)).union owned (by
    intro t l r
    obtain ⟨n, rfl, mem⟩ := owned_owns_mem r
    rcases l with (old | added) | fm
    · exact outside_stage6 (List.mem_append_left _ (List.mem_append_left _ mem)) old
    · obtain ⟨k, eq, also⟩ := bitwiseAndStrings_mem added
      cases eq
      exact Bool.false_ne_true ((mem_list_all_false
        (p := bitwiseAndStringNames.contains) (by decide +kernel) mem).symm.trans
          (List.contains_iff_mem.mpr also))
    · obtain ⟨k, eq, also⟩ := floatsAndMul_mem fm
      cases eq
      exact Bool.false_ne_true ((mem_list_all_false
        (p := floatsAndMulNames.contains) (by decide +kernel) mem).symm.trans
          (List.contains_iff_mem.mpr also)))

/-- The table covers declarations only. -/
theorem entry_declared {m : Fir.LeanIR.Spec.Module} {t : CallTarget} (c : entry.covers m t) : ∃ n, t = .declaration n := by
  rcases entry.owned c with own | own
  · exact lent_declared own
  · obtain ⟨n, eq, _⟩ := owned_owns_mem own
    exact ⟨n, eq⟩

end FirTalos.Linking.Joint.All
