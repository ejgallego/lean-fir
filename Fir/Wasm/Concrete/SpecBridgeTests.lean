module

public import Fir.Wasm.Concrete.SpecBridge
meta import Fir.Wasm.Concrete.SpecBridge
import all Lean.Compiler.LCNF.Basic

/-!
# Track B5 Tests: Spec-to-Concrete Pure Wasm32 Bridge (`bits32-vertical-slice`)

Executable `#guard` checks and theorem-level witnesses exercising:
1. Direct 1-to-1 `bits32` immediate tagging (including `2^31 - 1`, zero `PromotedTag`)
2. Heap constructor allocation (`alloc`), `oproj`, `uproj`, `sproj` (`uint8`/`uint16`/`uint32`/`uint64`/`float32`/`float`), and `readTag` / `discriminator`
3. Sticky-RC saturation past `2^31 - 1` into sticky-frozen state, `isShared`, and absorbing `inc`/`dec`
4. Recursive `dec` (`Spec.release`) on nested constructors
5. Exclusive in-place mutations (`setTag`, `oset`, `uset`, `sset`) and shallow `del` (preserving children & erased no-op)
6. Bounded heap-capacity exhaustion (`ExhaustionWitness` for `.heapMemory` & `SpecAllocExhaustedCut` / `Behavior.Refines`)
-/

public section

namespace Fir.Wasm.Concrete.SpecBridgeTests

open Lean.Compiler
open Fir.LeanIR
open Fir.Compiler

private def isOkEq {α : Type} [BEq α] (x : Except ConcreteError α) (expected : α) : Bool :=
  match x with
  | .ok v => v == expected
  | .error _ => false

@[expose] def nullaryInfo (tag : Nat) : LCNF.CtorInfo :=
  { name := `Test.Nullary, cidx := tag, size := 0, usize := 0, ssize := 0 }

@[expose] def pairInfo (tag : Nat) : LCNF.CtorInfo :=
  { name := `Test.Pair, cidx := tag, size := 2, usize := 0, ssize := 0 }

private def mixedInfo (tag : Nat) : LCNF.CtorInfo :=
  { name := `Test.Mixed, cidx := tag, size := 1, usize := 1, ssize := 15 }

private def childInfo (tag : Nat) : LCNF.CtorInfo :=
  { name := `Test.Child, cidx := tag, size := 1, usize := 0, ssize := 0 }

/-! ## 1. Direct 1-to-1 `bits32` Immediate Tagging (Zero `PromotedTag`) -/

#guard
  match allocateConstructor MemoryState.initial (nullaryInfo 0) #[] with
  | .ok (st, w) =>
      st.heapCursor == MemoryState.initial.heapCursor &&
      w.classify == .immediate &&
      isOkEq (readTag st w) 0
  | .error _ => false

#guard
  match allocateConstructor MemoryState.initial (nullaryInfo 2147483647) #[] with
  | .ok (st, w) =>
      st.heapCursor == MemoryState.initial.heapCursor &&
      w.classify == .immediate &&
      w.value == 4294967295 &&
      isOkEq (readTag st w) 2147483647
  | .error _ => false

/- Enum tags above the bits32 tagged-payload range are rejected before a
nullary constructor can acquire a heap representation. -/
#guard
  Spec.layoutFits .bits32 .leanC (nullaryInfo 2147483648) == false

#guard
  match allocateConstructor MemoryState.initial (nullaryInfo 2147483648) #[] with
  | .error (.target (.headerValueOverflow "constructor tag" 2147483648)) => true
  | _ => false

theorem test_immediate_max_bits32_refines :
    ∃ (b : 2147483647 ≤ WordSize.bits32.maxTaggedPayload) (w : Word32),
      allocateConstructor MemoryState.initial (nullaryInfo 2147483647) #[] =
        .ok (MemoryState.initial, w) ∧
      SpecValueRel AddrMap.empty (.word32 w) (.object (.tagged 2147483647 b)) ∧
      readDiscriminator MemoryState.initial false w = .ok 2147483647 := by
  have hFits : Spec.layoutFits .bits32 .leanC (nullaryInfo 2147483647) = true := by decide
  have hBound : 2147483647 ≤ WordSize.bits32.maxTaggedPayload := by decide
  let w := Word32.encodeImmediate 2147483647 hBound
  have hAlloc : allocateConstructor MemoryState.initial (nullaryInfo 2147483647) #[] =
      .ok (MemoryState.initial, w) := by
    have hTagLt : 2147483647 < UInt32.size := by decide
    unfold allocateConstructor nullaryInfo
    simp only [Array.size_empty, ↓reduceIte, uint32Field_eq_ok "constructor tag" 2147483647 hTagLt,
      Bind.bind, Except.bind, encodeTagged, w, Word32.encodeImmediate, maxImmediatePayload]
    rfl
  have hRef := spec_allocCtor_refines SpecHeapRel.initial (nullaryInfo 2147483647) #[] #[]
    hFits rfl rfl (fun _ _ hv => by simp at hv) hAlloc
  simp only [nullaryInfo, LCNF.CtorInfo.isRef, gt_iff_lt, Nat.lt_irrefl, decide_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hRef
  obtain ⟨b, _, hW, hHeapRel, hValRel⟩ := hRef
  have hDiscr : Spec.discriminator (a := .bits32) #[] (.object (.tagged 2147483647 b)) =
      .ok 2147483647 := rfl
  have hReadDiscr := spec_discriminator_refines hHeapRel hValRel hDiscr
  exact ⟨b, w, hAlloc, hValRel, hReadDiscr⟩

/-! ## 2. Heap Constructor Allocation, `oproj`, `uproj`, `sproj`, `readTag` -/

#guard
  let tag5 := Word32.encodeImmediate 5 (by decide)
  match allocateConstructor MemoryState.initial (mixedInfo 3) #[tag5] with
  | .error _ => false
  | .ok (st1, addr) =>
    match writeUSizeSlot st1 addr 1 0xDEADBEEF with
    | .error _ => false
    | .ok st2 =>
      match writeScalarField st2 addr 2 0 (.word32 (Word32.ofUInt8 0x42)) .uint8 with
      | .error _ => false
      | .ok st3 =>
        match writeScalarField st3 addr 2 1 (.word32 (Word32.ofUInt16 0x1234)) .uint16 with
        | .error _ => false
        | .ok st4 =>
          match writeScalarField st4 addr 2 3 (.word32 (Word32.ofUInt32 0xCAFEBABE)) .uint32 with
          | .error _ => false
          | .ok st5 =>
            match writeScalarField st5 addr 2 7 (.word64 0x0123456789ABCDEF) .uint64 with
            | .error _ => false
            | .ok st6 =>
              isOkEq (readTag st6 addr) 3 &&
              isOkEq (readObjectField st6 addr 0) tag5 &&
              isOkEq (readUSizeSlot st6 addr 1) 0xDEADBEEF &&
              isOkEq (readScalarField st6 addr 2 0 .uint8) (.word32 (Word32.ofUInt8 0x42)) &&
              isOkEq (readScalarField st6 addr 2 1 .uint16) (.word32 (Word32.ofUInt16 0x1234)) &&
              isOkEq (readScalarField st6 addr 2 3 .uint32) (.word32 (Word32.ofUInt32 0xCAFEBABE)) &&
              isOkEq (readScalarField st6 addr 2 7 .uint64) (.word64 0x0123456789ABCDEF)

/-! ## 3. Sticky-RC Saturation Past `2^31 - 1`, `isShared`, and Absorbing Freeze -/

#guard
  let tag0 := Word32.encodeImmediate 0 (by decide)
  match allocateConstructor MemoryState.initial (pairInfo 1) #[tag0, tag0] with
  | .error _ => false
  | .ok (st1, addr) =>
    -- Freshly allocated: exclusive (`isShared == 0`)
    let shared1 := isOkEq (readIsShared st1 addr) 0
    -- Increment by 1 -> `rc = 2`, now shared (`isShared == 1`)
    match incrementReference st1 addr 1 true with
    | .error _ => false
    | .ok st2 =>
      let shared2 := isOkEq (readIsShared st2 addr) 1
      -- Bulk increment by `2^31 - 1` -> saturates past `2^31 - 1` into sticky-frozen (NO trap!)
      match incrementReference st2 addr stickyRefCountThreshold true with
      | .error _ => false
      | .ok st3 =>
        let frozenCheck := match st3.readLiveHeader addr with
          | .ok hdr => hdr.isFrozen && hdr.refCount == frozenRefCount
          | .error _ => false
        let shared3 := isOkEq (readIsShared st3 addr) 1
        -- Both further `inc` and `dec` on a frozen cell are exact no-ops
        match incrementReference st3 addr 100 true with
        | .error _ => false
        | .ok st4 =>
          match decrementReferenceOnce st4 addr true with
          | .error _ => false
          | .ok st5 =>
            let stillLiveFrozen := match st5.readLiveHeader addr with
              | .ok hdr => hdr.live && hdr.isFrozen && hdr.refCount == frozenRefCount
              | .error _ => false
            shared1 && shared2 && frozenCheck && shared3 && stillLiveFrozen

/-- Theorem-level end-to-end witness of sticky-RC saturation at `2^31 - 1`:
allocating a constructor, checking `isShared = 0`, bulk-retaining past
`2^31 - 1` into `frozen = true`, checking `isShared = 1`, and releasing as a
no-op all preserve `SpecHeapRel` with zero overflow trap. -/
theorem test_sticky_rc_freeze_refines :
    let tag0 := Word32.encodeImmediate 0 (by decide)
    let specTag0 : Spec.Value .bits32 := .object (.tagged 0 (by decide))
    let info := pairInfo 1
    let (h1, v1) := Spec.alloc (a := .bits32) #[]
      (.ctor ⟨1, #[specTag0, specTag0], #[], #[]⟩)
    ∃ st1 addr addrMap1 h2 st2 h3 st3,
      allocateConstructor MemoryState.initial info #[tag0, tag0] = .ok (st1, addr) ∧
      SpecHeapRel h1 st1 addrMap1 ∧
      SpecValueRel addrMap1 (.word32 addr) v1 ∧
      readIsShared st1 addr = .ok 0 ∧
      Spec.retains h1 v1 stickyRefCountThreshold true = .ok h2 ∧
      incrementReference st1 addr stickyRefCountThreshold true = .ok st2 ∧
      SpecHeapRel h2 st2 addrMap1 ∧
      readIsShared st2 addr = .ok 1 ∧
      Spec.release h2 v1 true none = .ok h3 ∧
      decrementReferenceOnce st2 addr true = .ok st3 ∧
      SpecHeapRel h3 st3 addrMap1 := by
  intro tag0 specTag0 info
  have hFits : Spec.layoutFits .bits32 .leanC info = true := by decide
  have hRef : info.isRef = true := by decide
  have hCur : MemoryState.initial.heapCursor = heapBase := rfl
  have hAllocBytes : (ConstructorLayout.ofInfo info).allocationBytes = 40 := by decide
  have hRoom : MemoryState.initial.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤
      wordModulus := by
    rw [hCur, hAllocBytes]; unfold heapBase wordModulus; omega
  obtain ⟨st1, addr, hAlloc⟩ :=
    spec_allocCtor_eq_ok_of_capacity SpecHeapRel.initial info #[tag0, tag0] hFits hRef rfl hRoom
  have hFieldRel : ∀ (i : Nat) (v : Spec.Value .bits32),
      #[specTag0, specTag0][i]? = some v →
      ∃ w, #[tag0, tag0][i]? = some w ∧ SpecObjectRel AddrMap.empty w v := by
    intro i v hv
    match i with
    | 0 => simp at hv; subst hv; exact ⟨tag0, rfl, SpecObjectRel.tagged 0 (by decide)⟩
    | 1 => simp at hv; subst hv; exact ⟨tag0, rfl, SpecObjectRel.tagged 0 (by decide)⟩
    | i + 2 => simp at hv
  have hStep1 := spec_allocCtor_refines SpecHeapRel.initial info #[tag0, tag0]
    #[specTag0, specTag0] hFits rfl rfl hFieldRel hAlloc
  simp only [hRef, ↓reduceIte] at hStep1
  obtain ⟨_, hRel1, hValRel1⟩ := hStep1
  let cell1 : Spec.HeapCell .bits32 := { object := .ctor ⟨1, #[specTag0, specTag0], #[], #[]⟩ }
  let h1 := (Spec.alloc (a := .bits32) #[] (.ctor ⟨1, #[specTag0, specTag0], #[], #[]⟩)).1
  let v1 := (Spec.alloc (a := .bits32) #[] (.ctor ⟨1, #[specTag0, specTag0], #[], #[]⟩)).2
  let addrMap1 := AddrMap.empty.extend 0 addr
  have hLive1 : Spec.live h1 0 = .ok cell1 := by
    rw [spec_live_iff]; exact ⟨rfl, rfl⟩
  have hShared1 : readIsShared st1 addr = .ok 0 := by
    simpa [Spec.stickyRcPolicy, Spec.HeapCell.exclusive, cell1] using
      spec_isShared_refines hRel1 hValRel1 hLive1
  have hObjRel1 : SpecObjectRel addrMap1 addr v1 :=
    hValRel1.toObjectRel (fun _ heq => by simp [Spec.alloc] at heq)
  let cell2 : Spec.HeapCell .bits32 :=
    { object := .ctor ⟨1, #[specTag0, specTag0], #[], #[]⟩,
      rc := Spec.maxExactRC + 1, frozen := true }
  have hRetCell : cell1.retain stickyRefCountThreshold = cell2 := by
    have hGt : 1 + stickyRefCountThreshold > Spec.maxExactRC := by
      rw [bits32_maxExactRC_eq, stickyRefCountThreshold_eq]; omega
    change (if (!true || false || false) = true then cell1
      else if 1 + stickyRefCountThreshold > Spec.maxExactRC then cell2
      else { cell1 with rc := 1 + stickyRefCountThreshold }) = cell2
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hGt]
  let h2 := h1.setIfInBounds 0 cell2
  have hRetain : Spec.retains h1 v1 stickyRefCountThreshold true = .ok h2 := by
    have hPos : stickyRefCountThreshold > 0 := by rw [stickyRefCountThreshold_eq]; omega
    unfold Spec.retains Spec.ensure
    simp only [hPos, decide_true, ↓reduceIte, Bind.bind, Except.bind, v1, Spec.alloc,
      Array.size_empty, hLive1, hRetCell, pure, Except.pure, h2]
  obtain ⟨st2, hInc2, _, hRel2⟩ := spec_inc_refines hRel1 hObjRel1 hRetain
  have hLive2 : Spec.live h2 0 = .ok cell2 := by
    rw [spec_live_iff]
    exact ⟨array_getElem?_setIfInBounds_same h1 cell2 (by simp [h1, Spec.alloc]), rfl⟩
  have hShared2 : readIsShared st2 addr = .ok 1 := by
    simpa [Spec.stickyRcPolicy, Spec.HeapCell.exclusive, cell2] using
      spec_isShared_refines hRel2 hValRel1 hLive2
  have hRelease : Spec.release h2 v1 true none = .ok h2 := by
    have hSize2 : h2.size = 1 := by simp [h2, h1, Spec.alloc]
    unfold Spec.release
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSize2]
    change Spec.releaseAt 1 h2 (.object (.heap 0)) = .ok h2
    unfold Spec.releaseAt
    rw [hLive2]
    simp [Bind.bind, Except.bind, cell2, pure, Except.pure]
  obtain ⟨st3, hDec3, _, hRel3⟩ := spec_dec_refines hRel2 hObjRel1 hRelease
  exact ⟨st1, addr, addrMap1, h2, st2, h2, st3,
    hAlloc, hRel1, hValRel1, hShared1, hRetain, hInc2, hRel2, hShared2, hRelease, hDec3, hRel3⟩

/-! ## 4. Exclusive `setTag` / `oset`, Shallow `del`, and Recursive `dec` -/

#guard
  let tag1 := Word32.encodeImmediate 1 (by decide)
  let tag9 := Word32.encodeImmediate 9 (by decide)
  match allocateConstructor MemoryState.initial (childInfo 0) #[tag1] with
  | .error _ => false
  | .ok (st1, childAddr) =>
    match allocateConstructor st1 (childInfo 1) #[childAddr] with
    | .error _ => false
    | .ok (st2, parentAddr) =>
      -- `setTag` and `oset` on parent
      match writeTag st2 parentAddr 4 with
      | .error _ => false
      | .ok st3 =>
        match writeObjectField st3 parentAddr 0 tag9 with
        | .error _ => false
        | .ok st4 =>
          let mutatedOk :=
            isOkEq (readTag st4 parentAddr) 4 &&
            isOkEq (readObjectField st4 parentAddr 0) tag9
          -- Shallow `del` on parent frees parent while child stays live!
          match deleteObject st4 parentAddr with
          | .error _ => false
          | .ok st5 =>
            let parentDead := match st5.readLiveHeader parentAddr with
              | .error (.deadObject _) => true
              | _ => false
            let childStillLive := match st5.readLiveHeader childAddr with
              | .ok hdr => hdr.live && hdr.refCount == 1
              | _ => false
            -- `deleteObject` on erased sentinel `0` is a no-op
            let erasedDelOk := match deleteObject st5 Word32.zero with
              | .ok st6 => st6.heapCursor == st5.heapCursor
              | .error _ => false
            mutatedOk && parentDead && childStillLive && erasedDelOk

#guard
  let tag1 := Word32.encodeImmediate 1 (by decide)
  match allocateConstructor MemoryState.initial (childInfo 0) #[tag1] with
  | .error _ => false
  | .ok (st1, childAddr) =>
    match allocateConstructor st1 (childInfo 1) #[childAddr] with
    | .error _ => false
    | .ok (st2, parentAddr) =>
      -- Recursive `dec` on parent (`rc = 1`) frees BOTH parent and child!
      match decrementReferenceOnce st2 parentAddr true with
      | .error _ => false
      | .ok st3 =>
        let parentDead := match st3.readLiveHeader parentAddr with
          | .error (.deadObject _) => true
          | _ => false
        let childDead := match st3.readLiveHeader childAddr with
          | .error (.deadObject _) => true
          | _ => false
        parentDead && childDead

/-! ## 5. Bounded Heap-Capacity Exhaustion Witness (`ValidCut` / `.heapMemory`) -/

/-- Synthetic near-ceiling `MemoryState` for exhaustion testing: empty heap
with `heapCursor = wordModulus - 16` (only 16 bytes of 32-bit address space
remaining, smaller than any 40-byte constructor). -/
private def nearCeilingState : MemoryState :=
  { memory := Array.replicate 0 0, heapCursor := wordModulus - 16 }

#guard
  let tag0 := Word32.encodeImmediate 0 (by decide)
  match allocateConstructor nearCeilingState (pairInfo 0) #[tag0, tag0] with
  | .error (.target (.addressSpaceExhausted requestedEnd)) =>
      requestedEnd == wordModulus - 16 + 40
  | _ => false

/-- Concrete exhaustion theorem witness: when `allocateConstructor` runs out of
32-bit linear-memory capacity at a valid `SpecHeapRel` state, `spec_allocCtor_exhausted_validCut`
produces an explicit `Fir.Compiler.ExhaustionWitness` for `.heapMemory` satisfying
`Fir.Compiler.Behavior.Refines`. -/
theorem test_heap_exhaustion_validCut_witness
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    (hNear : state.heapCursor = wordModulus - 16) :
    let tag0 := Word32.encodeImmediate 0 (by decide)
    let info := pairInfo 0
    ∃ ev : ExhaustionWitness,
      ev.kind = .heapMemory ∧
      ev.requested = 40 ∧
      ev.available = 16 ∧
      Behavior.Refines Eq Eq
        (SpecAllocExhaustedCut state info #[tag0, tag0] #[] 0 7)
        (.exhausted #[] 0 ev)
        (Behavior.terminates #[] 0 Spec.ObservableValue.erased : Spec.Outcome .bits32) := by
  intro tag0 info
  have hFits : Spec.layoutFits .bits32 .leanC info = true := by decide
  have hRef : info.isRef = true := by decide
  have hAllocSize : (ConstructorLayout.ofInfo info).allocationBytes = 40 := by decide
  have hNoRoom : wordModulus < state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes := by
    rw [hNear, hAllocSize]; decide
  have hErr := spec_allocCtor_eq_exhausted_of_no_capacity hRel info #[tag0, tag0]
    hFits hRef rfl hNoRoom
  obtain ⟨ev, hKind, hReq, hAvail, _, hRefines⟩ :=
    spec_allocCtor_exhausted_validCut hRel info #[tag0, tag0] hFits hRef rfl hErr #[] 0 7
  refine ⟨ev, hKind, by rw [hReq, hAllocSize], by rw [hAvail, hNear]; decide, ?_⟩
  exact hRefines _ ⟨(TraceRel.refl #[]).toPrefix, fun _ => rfl⟩

end Fir.Wasm.Concrete.SpecBridgeTests
