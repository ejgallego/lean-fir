import FirTalos.Binary.JointNatAddSub
import FirTalos.Binary.JointFixedWidthNat
import FirTalos.Binary.JointIntArith
import FirTalos.Binary.JointArrayGetInternal
import FirTalos.Binary.JointStringSize
import FirTalos.Binary.JointByteArraySize
import FirTalos.Binary.JointByteArraySizeAndReads

/-!
# Master Unified Joint-Table Entry (`FirTalos.Linking.Joint.All.entry`)

One **`HelperEntry callPrimitives callHost`** for all proved primitives, without premises on the arguments.
The operations of 1 to 12 do not give up a reference. They are proved for `tablePrimitives` and `tableHostIn`, and
`HelperEntry.owning` lifts their union. The operations of 13 own an argument and release it.

1. **`JointFixedWidth.Fixed.released`** — all pure fixed-width ops (via `JointNatAddSub.all`)
2. **`JointFixedWidthNat.FixedWidthNat.entry`** — all **15** `Nat ↔ FixedWidth` conversions
   (`UInt8/16/32/64/USize.ofNat`, `UInt8/32/64.ofBitVec`, `UInt8/32/64/USize.ofNatLT`,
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
13. **`IntArith.negSuccEntry`**, **`ByteArraySizeAndReads.stringGetUTF8ByteEntry`** — `Int.negSucc`,
    `String.getUTF8Byte`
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

/-- Any declaration name outside `allPureFixedWidthDecls` and the 17 explicit non-fixed names in
`NatAddSub.all` is disjoint from `NatAddSub.all.owns`. -/
private theorem not_natAddSubAll_owns {n : Name}
    (hNotFix : LinkerFixedWidth.allPureFixedWidthDecls.contains n = false)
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
    have hP : LinkerFixedWidth.allPureFixedWidthDecls.contains n = true := supp.1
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

/-- Every target owned by `FixedWidthNat.entry` is one of the 15 explicit `Nat ↔ FixedWidth`
declarations. -/
private theorem fixedWidthNat_owns_mem {t : CallTarget} (h : FixedWidthNat.entry.owns t) :
    ∃ n, t = .declaration n ∧
      n ∈ ([``UInt8.ofBitVec, ``UInt8.ofNat, ``UInt8.ofNatLT, ``UInt16.ofNat,
        ``UInt32.ofBitVec, ``UInt32.ofNat, ``UInt32.ofNatLT,
        ``UInt64.ofBitVec, ``UInt64.ofNat, ``UInt64.ofNatLT,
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

/-- The operations that keep the ownership of the caller. -/
private noncomputable def lent : HelperEntry tablePrimitives tableHostIn :=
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

private theorem lent_declared {t : CallTarget} (h : lent.owns t) : ∃ n, t = .declaration n := by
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

/-- `Int.negSucc` and `String.getUTF8Byte` release their owned argument. -/
private noncomputable def owned : HelperEntry callPrimitives callHost :=
  IntArith.negSuccEntry.union ByteArraySizeAndReads.stringGetUTF8ByteEntry (by
    rintro t ⟨n, rfl, hI⟩ ⟨_, eq, hS⟩
    cases eq
    exact absurd (hI.symm.trans hS : ``Int.negSucc = ``String.getUTF8Byte) (by decide))

private theorem owned_owns_mem {t : CallTarget} (h : owned.owns t) :
    ∃ n, t = .declaration n ∧ n ∈ ([``Int.negSucc, ``String.getUTF8Byte] : List Name) := by
  rcases h with ⟨n, rfl, hI⟩ | ⟨n, rfl, hS⟩
  · exact ⟨n, rfl, by rw [show n = ``Int.negSucc from hI]; simp⟩
  · exact ⟨n, rfl, by rw [show n = ``String.getUTF8Byte from hS]; simp⟩

/-- **The table of helpers.** It covers each operation at the signature that Lean declares. -/
noncomputable def entry : HelperEntry callPrimitives callHost :=
  (lent.owning fun c => lent_declared (lent.owned c)).union owned (by
    intro t hL hR
    obtain ⟨n, rfl, hMem⟩ := owned_owns_mem hR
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
      exact list_not_contains_ne hMem (mem_list_all_false (by decide +kernel) hM) rfl)

end FirTalos.Linking.Joint.All
