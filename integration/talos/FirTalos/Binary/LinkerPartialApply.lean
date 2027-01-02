module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkerAllocBlock
public import Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentClosureAllocation

/-!
# Resident closure allocation (`partialApply`) over `StoreView`

Built directly on top of the shared bare-block allocator layer and `Allocating`
interface (`FirTalos.Binary.LinkerAllocBlock`), this module proves that every
helper emitted by `ResidentClosureAllocation.partialApplicationFunction` (with its
call-site constant prefix `[.const targetId, .const arity, .call i]`) matches
`partialApplyReuse` under `CallGuard.strict.wrap` over `StoreView start g a b` and
`ZeroTail b`:

- **`partialApply_storeView_runs`**: for any capture layout `fields` (empty or
  non-empty, mixing `.i32`, `.i64`, `.f32`, and `.f64` physical lanes) where
  `partialApplyReuse` returns `vs` and `a'`, the emitted helper called with
  `targetId` and `arity` either terminates returning `vs` and restoring
  `StoreView start g a' final`, `ZeroTail final`, `FrontierInvariant`, page
  alignment, `releasedAbove`, and `final.mem.pages ≤ final.memoryCap n 0` (covering
  both exact-size free-list reuse and frontier bump), or traps with
  `setFrontierStore b g oomFrontierMark` on OOM.
- **`partialApply_storeView_oom`**: whenever `partialApplyReuse` traps with
  `addressSpaceExhausted` (the only OOM trap), the emitted helper traps with
  `setFrontierStore b g oomFrontierMark`.
- **`operation_partialApply_reuse`**: `Linking.Operation m n env R view full ends z k
  [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i]` for
  `CallGuard.strict.wrap (.partialApply ..)` over any `Allocating` store relation `R`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.ExecSteps FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentAllocator

open private u32 checkedWord store32 partialApplicationFunctionForKey
  from Fir.Wasm.Emit.ResidentClosureAllocation

/-! ## 1. Local-variable lookup for `partialApplicationFunction` -/

private def pDigitsVal (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

private theorem pDigitsVal_append (xs ys : List Char) :
    pDigitsVal (xs ++ ys) =
      ys.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) (pDigitsVal xs) := by
  simp [pDigitsVal, List.foldl_append]

private theorem pDigitChar_val (d : Nat) (hd : d < 10) :
    (Nat.digitChar d).toNat - '0'.toNat = d :=
  Nat.toNat_digitChar_sub_48_of_lt_ten hd

private theorem pDigitsVal_toDigits (n : Nat) : pDigitsVal (Nat.toDigits 10 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [Nat.toDigits_of_lt_base hlt]
      unfold pDigitsVal
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      exact pDigitChar_val n hlt
    · have hDivPos : 0 < n / 10 := Nat.div_pos (by omega) (by decide)
      have hModLt : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hDivLt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have hApp := Nat.toDigits_append_toDigits (b := 10) (by decide) hDivPos hModLt
      have hEq : 10 * (n / 10) + n % 10 = n := by omega
      rw [hEq] at hApp
      rw [← hApp, pDigitsVal_append, ih (n / 10) hDivLt, Nat.toDigits_of_lt_base hModLt]
      simp only [List.foldl_cons, List.foldl_nil, pDigitChar_val (n % 10) hModLt]
      omega

private theorem pToString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h1 : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    have hL := congrArg String.toList h
    simpa [Nat.toString_eq_ofList_toDigits] using hL
  have h2 := congrArg pDigitsVal h1
  simpa [pDigitsVal_toDigits] using h2

private theorem captureId_name_eq_iff (a b : Nat) :
    (captureId a).name = (captureId b).name ↔ a = b := by
  constructor
  · intro h
    unfold captureId at h
    have hStr : s!"capture_{a}" = s!"capture_{b}" := by
      simpa [Lean.Name.mkSimple] using h
    have hList : ("capture_".toList ++ (toString a).toList) =
        ("capture_".toList ++ (toString b).toList) := by
      have := congrArg String.toList hStr
      simpa [String.toList_append] using this
    have hTail : (toString a).toList = (toString b).toList :=
      List.append_cancel_left hList
    have hEqStr : toString a = toString b := by
      rw [← String.ofList_toList (s := toString a), ← String.ofList_toList (s := toString b), hTail]
    exact pToString_nat_inj hEqStr
  · rintro rfl; rfl

private theorem captureId_name_ne_targetId (a : Nat) :
    (captureId a).name ≠ targetIdLocal.name := by
  intro h
  unfold captureId targetIdLocal at h
  have hStr : s!"capture_{a}" = "targetId" := by simpa [Lean.Name.mkSimple] using h
  have hHead := congrArg (fun s => s.toList.head?) hStr
  simp [String.toList_append, toString] at hHead

private theorem captureId_name_ne_arity (a : Nat) :
    (captureId a).name ≠ arityLocal.name := by
  intro h
  unfold captureId arityLocal at h
  have hStr : s!"capture_{a}" = "arity" := by simpa [Lean.Name.mkSimple] using h
  have hHead := congrArg (fun s => s.toList.head?) hStr
  simp [String.toList_append, toString] at hHead

private theorem captureId_name_ne_address (a : Nat) :
    (captureId a).name ≠ addressLocal.name := by
  intro h
  unfold captureId addressLocal at h
  have hStr : s!"capture_{a}" = "address" := by simpa [Lean.Name.mkSimple] using h
  have hHead := congrArg (fun s => s.toList.head?) hStr
  simp [String.toList_append, toString] at hHead

private def captureParamList (fields : List AbiKind) (start : Nat) : List (Lean.FVarId × AbiKind) :=
  (fields.zipIdx start).map fun (k, idx) => (captureId idx, k)

private theorem mapIdx_captureParams (fields : Array AbiKind) :
    (fields.mapIdx fun index kind => (captureId index, kind)).toList =
      captureParamList fields.toList 0 := by
  apply List.ext_getElem
  · simp [captureParamList]
  · intro i h1 h2
    simp [captureParamList]

private theorem findFVar?_captureParamList_field (fields : List AbiKind) (start j : Nat)
    (hLt : j < fields.length) (tail : List (Lean.FVarId × AbiKind)) :
    FirTalos.findFVar? (captureParamList fields start ++ tail) (captureId (start + j)) = some j := by
  induction fields generalizing start j with
  | nil => cases hLt
  | cons k ks ih =>
      simp only [captureParamList, List.zipIdx_cons, List.map_cons, List.cons_append,
        FirTalos.findFVar?]
      cases j with
      | zero => simp
      | succ j =>
          have hNe : (captureId start).name ≠ (captureId (start + (j + 1))).name := by
            intro h
            have := (captureId_name_eq_iff start (start + (j + 1))).mp h
            omega
          have hBeq : ((captureId start).name == (captureId (start + (j + 1))).name) = false :=
            beq_eq_false_iff_ne.mpr hNe
          simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
          have hStep := ih (start + 1) j (by simpa using hLt)
          rw [show start + 1 + j = start + (j + 1) by omega] at hStep
          simp [captureParamList] at hStep ⊢
          rw [hStep]

private theorem findFVar?_captureParamList_tail (fields : List AbiKind) (start : Nat)
    (tail : List (Lean.FVarId × AbiKind)) (target : Lean.FVarId)
    (hNe : ∀ idx, (captureId idx).name ≠ target.name) (off : Nat)
    (hTail : FirTalos.findFVar? tail target = some off) :
    FirTalos.findFVar? (captureParamList fields start ++ tail) target = some (fields.length + off) := by
  induction fields generalizing start with
  | nil => simpa [captureParamList] using hTail
  | cons k ks ih =>
      simp only [captureParamList, List.zipIdx_cons, List.map_cons, List.cons_append,
        FirTalos.findFVar?, List.length_cons]
      have hBeq : ((captureId start).name == target.name) = false :=
        beq_eq_false_iff_ne.mpr (hNe start)
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have hStep := ih (start + 1)
      simp only [captureParamList] at hStep ⊢
      rw [hStep]
      simp only [Option.map_some, Option.some.injEq]
      omega

/-! ## 2. Emitted shapes and adapted Wasm programs -/

private def zeroUpperProgram (addrLocal : Nat) (start : Nat) (fields : List AbiKind) :
    Wasm.Program :=
  (fields.zipIdx start).flatMap fun (kind, index) =>
    match kind.valueType with
    | .i32 | .f32 =>
        [.localGet addrLocal, .const 0,
          .store32 (UInt32.ofNat (headerBytes + captureSlotBytes * index + 4))]
    | .i64 | .f64 => []

private def closureHeaderProgram (addrLocal targetLocal arityLoc : Nat)
    (fixed descriptorId bytes : UInt32) : Wasm.Program :=
  [.localGet addrLocal, .const ObjectKind.closure.code, .store32 (UInt32.ofNat headerKindOffset),
   .localGet addrLocal, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
   .localGet addrLocal, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
   .localGet addrLocal, .const bytes, .store32 (UInt32.ofNat headerAllocationBytesOffset),
   .localGet addrLocal, .localGet targetLocal, .store32 (UInt32.ofNat headerAux0Offset),
   .localGet addrLocal, .localGet arityLoc, .store32 (UInt32.ofNat headerAux1Offset),
   .localGet addrLocal, .const fixed, .store32 (UInt32.ofNat headerAux2Offset),
   .localGet addrLocal, .const descriptorId, .store32 (UInt32.ofNat headerAux3Offset)]

private def captureStoreProgram (addrLocal : Nat) (kind : AbiKind) (index : Nat) : Wasm.Program :=
  let off := UInt32.ofNat (headerBytes + captureSlotBytes * index)
  match kind.valueType with
  | .i32 => [.localGet addrLocal, .localGet index, .store32 off]
  | .i64 => [.localGet addrLocal, .localGet index, .store64 off]
  | .f32 => [.localGet addrLocal, .localGet index, .i32ReinterpretF32, .store32 off]
  | .f64 => [.localGet addrLocal, .localGet index, .i64ReinterpretF64, .store64 off]

private def captureStoresProgram (addrLocal : Nat) (start : Nat) (fields : List AbiKind) :
    Wasm.Program :=
  (fields.zipIdx start).flatMap fun (kind, index) => captureStoreProgram addrLocal kind index

private def closureAllocProgram (allocFnIdx : Nat) (fields : Array AbiKind)
    (descriptorId : UInt32) : Wasm.Program :=
  let layout := ClosureLayout.ofCaptures fields
  let n := fields.size
  [.const (UInt32.ofNat layout.allocationBytes), .call allocFnIdx, .localSet (n + 2)] ++
    zeroUpperProgram (n + 2) 0 fields.toList ++
    closureHeaderProgram (n + 2) n (n + 1)
      (UInt32.ofNat n) descriptorId (UInt32.ofNat layout.allocationBytes) ++
    captureStoresProgram (n + 2) 0 fields.toList ++
    [.localGet (n + 2), .extendUI32, .wrapI64, .ret]

private theorem pCheckedWord_ok_iff {label : Fir.Wasm.Emit.ResidentClosureAllocation.Field} {val : Nat} {w : UInt32} :
    checkedWord label val = .ok w ↔ val < UInt32.size ∧ w = u32 val := by
  unfold checkedWord
  by_cases h : val < UInt32.size
  · simp [h, pure, Except.pure, eq_comm]
  · simp [h, throw, throwThe, MonadExceptOf.throw]

private theorem captureStores_always_ok (fields : Array AbiKind) :
    captureStores fields =
      .ok ((fields.toList.zipIdx 0).flatMap fun (kind, index) =>
        match kind.valueType with
        | .i32 => [.localGet addressLocal, .localGet (captureId index),
            .i32Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
        | .i64 => [.localGet addressLocal, .localGet (captureId index),
            .i64Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
        | .f32 => [.localGet addressLocal, .localGet (captureId index),
            .i32ReinterpretF32 .uint32,
            .i32Store .uint32 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
        | .f64 => [.localGet addressLocal, .localGet (captureId index),
            .i64ReinterpretF64 .uint64,
            .i64Store .uint64 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]) := by
  rw [captureStores_eq]
  have hMapM : ∀ (xs : List (AbiKind × Nat)),
      xs.mapM (fun (kind, index) => captureStore kind index) =
        .ok (xs.map fun (kind, index) =>
          match kind.valueType with
          | .i32 => [.localGet addressLocal, .localGet (captureId index),
              .i32Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .i64 => [.localGet addressLocal, .localGet (captureId index),
              .i64Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .f32 => [.localGet addressLocal, .localGet (captureId index),
              .i32ReinterpretF32 .uint32,
              .i32Store .uint32 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .f64 => [.localGet addressLocal, .localGet (captureId index),
              .i64ReinterpretF64 .uint64,
              .i64Store .uint64 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rcases x with ⟨kind, index⟩
        rw [List.mapM_cons]
        dsimp only
        rw [captureStore_eq, ih]
        rfl
  rw [hMapM]
  simp [Bind.bind, Except.bind, pure, Except.pure, List.flatMap]

private theorem partialApply_shape
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {ordinal : Nat}
    {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (emitted : partialApplicationFunction descriptorIndices ordinal fields result = .ok f) :
    ∃ descriptorIndex,
      result.isObjectLike = true ∧
      descriptorIndices.get? fields = some descriptorIndex ∧
      descriptorIndex < UInt32.size ∧
      fields.size < UInt32.size ∧
      (ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size ∧
      f.params = (fields.mapIdx fun index kind => (captureId index, kind)) ++
        #[(targetIdLocal, .uint32), (arityLocal, .uint32)] ∧
      f.results = #[result] ∧
      f.locals = #[(addressLocal, .uint32)] ∧
      f.body =
        [.i32Const .uint32 (u32 (ClosureLayout.ofCaptures fields).allocationBytes),
          .call (.declaration allocateName),
          .localSet addressLocal] ++
        zeroUnwrittenBytes fields ++
        headerStores (u32 fields.size) (u32 descriptorIndex)
          (u32 (ClosureLayout.ofCaptures fields).allocationBytes) ++
        ((fields.toList.zipIdx 0).flatMap fun (kind, index) =>
          match kind.valueType with
          | .i32 => [.localGet addressLocal, .localGet (captureId index),
              .i32Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .i64 => [.localGet addressLocal, .localGet (captureId index),
              .i64Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .f32 => [.localGet addressLocal, .localGet (captureId index),
              .i32ReinterpretF32 .uint32,
              .i32Store .uint32 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .f64 => [.localGet addressLocal, .localGet (captureId index),
              .i64ReinterpretF64 .uint64,
              .i64Store .uint64 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]) ++
        typedAddressResult result := by
  unfold partialApplicationFunction partialApplicationFunctionForKey at emitted
  cases hRes : result.isObjectLike with
  | false => simp [hRes, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  | true =>
      simp only [hRes, ↓reduceIte, Bind.bind, Except.bind] at emitted
      cases hDesc : descriptorIndices.get? fields with
      | none => rw [hDesc] at emitted; simp [throw, throwThe, MonadExceptOf.throw] at emitted
      | some descIdx =>
          rw [hDesc] at emitted
          dsimp only at emitted
          cases hD : checkedWord .descriptorIndex descIdx with
          | error _ => rw [hD] at emitted; cases emitted
          | ok wD =>
              rw [hD] at emitted
              obtain ⟨hDLt, rfl⟩ := pCheckedWord_ok_iff.mp hD
              cases hF : checkedWord .captureCount fields.size with
              | error _ => rw [hF] at emitted; cases emitted
              | ok wF =>
                  rw [hF] at emitted
                  obtain ⟨hFLt, rfl⟩ := pCheckedWord_ok_iff.mp hF
                  cases hA : checkedWord .closureBytes
                      (ClosureLayout.ofCaptures fields).allocationBytes with
                  | error _ => rw [hA] at emitted; cases emitted
                  | ok wA =>
                      rw [hA] at emitted
                      obtain ⟨hALt, rfl⟩ := pCheckedWord_ok_iff.mp hA
                      rw [captureStores_always_ok] at emitted
                      simp only [pure, Except.pure, Except.ok.injEq] at emitted
                      subst f
                      exact ⟨descIdx, rfl, rfl, hDLt, hFLt, hALt, rfl, rfl, rfl, rfl⟩

private theorem zeroUpper_adapted {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {addrLocal : Nat}
    (hAddr : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some addrLocal) :
    ∀ (start : Nat) (ks : List AbiKind),
      FirTalos.instructions sm f []
        ((ks.zipIdx start).flatMap fun (kind, index) =>
          match kind.valueType with
          | .i32 | .f32 =>
              store32 .uint32 [.i32Const .uint32 0]
                (u32 (headerBytes + captureSlotBytes * index + 4))
          | .i64 | .f64 => []) =
      .ok (zeroUpperProgram addrLocal start ks) := by
  intro start ks
  induction ks generalizing start with
  | nil => simp [zeroUpperProgram, FirTalos.instructions, pure, Except.pure]
  | cons k ks ih =>
      unfold zeroUpperProgram
      rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons]
      refine instructions_append_ok ?_ (ih (start + 1))
      cases hVT : k.valueType <;>
        simp [hVT, store32, u32, FirTalos.instructions, FirTalos.instruction, hAddr,
          Bind.bind, Except.bind, pure, Except.pure]

private theorem captureStores_adapted {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {addrLocal : Nat}
    (hAddr : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some addrLocal) :
    ∀ (start : Nat) (ks : List AbiKind),
      (∀ j, j < ks.length →
        FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (captureId (start + j)) =
          some (start + j)) →
      FirTalos.instructions sm f []
        ((ks.zipIdx start).flatMap fun (kind, index) =>
          match kind.valueType with
          | .i32 => [.localGet addressLocal, .localGet (captureId index),
              .i32Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .i64 => [.localGet addressLocal, .localGet (captureId index),
              .i64Store kind (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .f32 => [.localGet addressLocal, .localGet (captureId index),
              .i32ReinterpretF32 .uint32,
              .i32Store .uint32 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .f64 => [.localGet addressLocal, .localGet (captureId index),
              .i64ReinterpretF64 .uint64,
              .i64Store .uint64 (UInt32.ofNat (headerBytes + captureSlotBytes * index))]) =
      .ok (captureStoresProgram addrLocal start ks) := by
  intro start ks
  induction ks generalizing start with
  | nil =>
      intro _
      simp [captureStoresProgram, FirTalos.instructions, pure, Except.pure]
  | cons k ks ih =>
      intro hCap
      unfold captureStoresProgram
      rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons]
      have hHead : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (captureId start) =
          some start := by
        simpa using hCap 0 (by simp)
      have hTail : ∀ j, j < ks.length →
          FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (captureId (start + 1 + j)) =
            some (start + 1 + j) := by
        intro j hj
        have := hCap (j + 1) (by simp; omega)
        rwa [show start + (j + 1) = start + 1 + j by omega] at this
      refine instructions_append_ok ?_ (ih (start + 1) hTail)
      unfold captureStoreProgram
      cases hVT : k.valueType <;>
        simp [hVT, FirTalos.instructions, FirTalos.instruction, hAddr, hHead,
          Bind.bind, Except.bind, pure, Except.pure]

private theorem partialApply_body_adapted {sm : Fir.Wasm.Module}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {ordinal allocFnIdx descriptorIndex : Nat}
    {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (emitted : partialApplicationFunction descriptorIndices ordinal fields result = .ok f)
    (hDesc : descriptorIndices.get? fields = some descriptorIndex)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx) :
    FirTalos.instructions sm f [] f.body =
      .ok (closureAllocProgram allocFnIdx fields (UInt32.ofNat descriptorIndex)) := by
  obtain ⟨descIdx', _, hDesc', _, _, _, hP, _, hL, hB⟩ := partialApply_shape emitted
  have hDescEq : descIdx' = descriptorIndex := Option.some.inj (hDesc'.symm.trans hDesc)
  subst descIdx'
  let tailVars : List (Lean.FVarId × AbiKind) :=
    [(targetIdLocal, .uint32), (arityLocal, .uint32), (addressLocal, .uint32)]
  have hVars : f.params.toList ++ f.locals.toList = captureParamList fields.toList 0 ++ tailVars := by
    rw [hP, hL]
    simp only [Array.toList_append, mapIdx_captureParams, List.append_assoc, tailVars]
    rfl
  have hTgt : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) targetIdLocal =
      some fields.size := by
    rw [hVars]
    have h := findFVar?_captureParamList_tail fields.toList 0 tailVars targetIdLocal
      captureId_name_ne_targetId 0 (by simp [tailVars, FirTalos.findFVar?])
    simpa [Array.length_toList] using h
  have hAri : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) arityLocal =
      some (fields.size + 1) := by
    rw [hVars]
    have h := findFVar?_captureParamList_tail fields.toList 0 tailVars arityLocal
      captureId_name_ne_arity 1 (by simp [tailVars, FirTalos.findFVar?, targetIdLocal, arityLocal])
    simpa [Array.length_toList] using h
  have hAddr : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal =
      some (fields.size + 2) := by
    rw [hVars]
    have h := findFVar?_captureParamList_tail fields.toList 0 tailVars addressLocal
      captureId_name_ne_address 2
      (by simp [tailVars, FirTalos.findFVar?, targetIdLocal, arityLocal, addressLocal])
    simpa [Array.length_toList] using h
  have hCaps : ∀ j, j < fields.toList.length →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (captureId (0 + j)) = some (0 + j) := by
    intro j hj
    rw [hVars]
    simpa using findFVar?_captureParamList_field fields.toList 0 j hj tailVars
  rw [hB]
  unfold closureAllocProgram
  refine instructions_append_ok (instructions_append_ok (instructions_append_ok
    (instructions_append_ok ?_ ?_) ?_) ?_) ?_
  · simp [u32, FirTalos.instructions, FirTalos.instruction, callAlloc, hAddr,
      Bind.bind, Except.bind, pure, Except.pure]
  · exact zeroUpper_adapted (sm := sm) hAddr 0 fields.toList
  · simp [headerStores, closureHeaderProgram, store32, u32, FirTalos.instructions,
      FirTalos.instruction, hAddr, hTgt, hAri, List.cons_append, List.nil_append,
      Bind.bind, Except.bind, pure, Except.pure]
  · exact captureStores_adapted (sm := sm) hAddr 0 fields.toList hCaps
  · simp [typedAddressResult, FirTalos.instructions, FirTalos.instruction, hAddr,
      Bind.bind, Except.bind, pure, Except.pure]

/-! ## 3. Exact byte-level closure block initialization -/

/-- Zero the upper 32-bit word of every narrow (`.i32`/`.f32`) capture slot. -/
def writeZeroUpperWords (mem : Wasm.Mem) (addr start : Nat) : List AbiKind → Wasm.Mem
  | [] => mem
  | k :: ks =>
      let mem1 := match k.valueType with
        | .i32 | .f32 =>
            mem.write32 (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start + 4)) 0
        | .i64 | .f64 => mem
      writeZeroUpperWords mem1 addr (start + 1) ks

/-- Write the 8 canonical closure header words at `addr`. -/
def writeClosureHeader (mem : Wasm.Mem) (addr targetId arity fixed descriptorId bytes : Nat) :
    Wasm.Mem :=
  let a := UInt32.ofNat addr
  (((((((mem.write32 (a + UInt32.ofNat headerKindOffset) ObjectKind.closure.code)
    |>.write32 (a + UInt32.ofNat headerFlagsOffset) liveFlag)
    |>.write32 (a + UInt32.ofNat headerRefCountOffset) 1)
    |>.write32 (a + UInt32.ofNat headerAllocationBytesOffset) (UInt32.ofNat bytes))
    |>.write32 (a + UInt32.ofNat headerAux0Offset) (UInt32.ofNat targetId))
    |>.write32 (a + UInt32.ofNat headerAux1Offset) (UInt32.ofNat arity))
    |>.write32 (a + UInt32.ofNat headerAux2Offset) (UInt32.ofNat fixed))
    |>.write32 (a + UInt32.ofNat headerAux3Offset) (UInt32.ofNat descriptorId)

/-- Write one typed capture slot into Wasm linear memory. -/
def writeCaptureSlot (mem : Wasm.Mem) (addr index : Nat) (kind : AbiKind) (val : Wasm.Value) :
    Wasm.Mem :=
  let a := UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)
  match kind.valueType, val with
  | .i32, .i32 b => mem.write32 a b
  | .i64, .i64 w => mem.write64 a w
  | .f32, .f32 b => mem.write32 a b
  | .f64, .f64 b => mem.write64 a b
  | _, _ => mem

/-- Write all typed capture slots sequentially starting at `start`. -/
def writeCaptureSlots (mem : Wasm.Mem) (addr start : Nat) :
    List (AbiKind × Wasm.Value) → Wasm.Mem
  | [] => mem
  | (k, v) :: rest =>
      writeCaptureSlots (writeCaptureSlot mem addr start k v) addr (start + 1) rest

/-- Exact memory update performed by `partialApplicationFunction` after allocation. -/
def writeClosureBlock (mem : Wasm.Mem) (addr targetId arity descriptorId : Nat)
    (fields : Array AbiKind) (args : List Wasm.Value) : Wasm.Mem :=
  let layout := ClosureLayout.ofCaptures fields
  let m1 := writeZeroUpperWords mem addr 0 fields.toList
  let m2 := writeClosureHeader m1 addr targetId arity fields.size descriptorId layout.allocationBytes
  writeCaptureSlots m2 addr 0 (fields.toList.zip args)

@[simp] theorem writeZeroUpperWords_pages (mem : Wasm.Mem) (addr start : Nat)
    (ks : List AbiKind) :
    (writeZeroUpperWords mem addr start ks).pages = mem.pages := by
  induction ks generalizing mem start with
  | nil => rfl
  | cons k ks ih =>
      unfold writeZeroUpperWords
      rw [ih]
      cases k.valueType <;> simp [Wasm.Mem.write32]

@[simp] theorem writeClosureHeader_pages (mem : Wasm.Mem)
    (addr targetId arity fixed descriptorId bytes : Nat) :
    (writeClosureHeader mem addr targetId arity fixed descriptorId bytes).pages = mem.pages := by
  simp [writeClosureHeader, Wasm.Mem.write32]

@[simp] theorem writeCaptureSlot_pages (mem : Wasm.Mem) (addr index : Nat)
    (kind : AbiKind) (val : Wasm.Value) :
    (writeCaptureSlot mem addr index kind val).pages = mem.pages := by
  unfold writeCaptureSlot
  cases kind.valueType <;> cases val <;> simp [Wasm.Mem.write32, Wasm.Mem.write64]

@[simp] theorem writeCaptureSlots_pages (mem : Wasm.Mem) (addr start : Nat)
    (pairs : List (AbiKind × Wasm.Value)) :
    (writeCaptureSlots mem addr start pairs).pages = mem.pages := by
  induction pairs generalizing mem start with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨k, v⟩
      simp [writeCaptureSlots, ih]

@[simp] theorem writeClosureBlock_pages (mem : Wasm.Mem)
    (addr targetId arity descriptorId : Nat)
    (fields : Array AbiKind) (args : List Wasm.Value) :
    (writeClosureBlock mem addr targetId arity descriptorId fields args).pages = mem.pages := by
  simp [writeClosureBlock]

private theorem closureLayout_bytes (fields : Array AbiKind) :
    (ClosureLayout.ofCaptures fields).allocationBytes = headerBytes + 8 * fields.size := by
  unfold ClosureLayout.ofCaptures align8 headerBytes captureSlotBytes
  dsimp only
  omega

private theorem writeZeroUpperWords_outside {mem : Wasm.Mem} {addr start x : Nat}
    {ks : List AbiKind}
    (hFit : addr + headerBytes + 8 * (start + ks.length) ≤ UInt32.size)
    (out : x < addr + headerBytes + 8 * start ∨
      addr + headerBytes + 8 * (start + ks.length) ≤ x) :
    (writeZeroUpperWords mem addr start ks).bytes x = mem.bytes x := by
  induction ks generalizing mem start with
  | nil => rfl
  | cons k ks ih =>
      simp only [writeZeroUpperWords, List.length_cons] at *
      rw [ih (by omega) (by omega)]
      have hSlot : captureSlotBytes = 8 := rfl
      have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start + 4)).toNat =
          addr + headerBytes + 8 * start + 4 := by
        rw [hSlot, u32_add_toNat (by omega)]; omega
      cases k.valueType
      · exact mem_write32_byte_outside (by rw [hSum]; omega)
      · rfl
      · exact mem_write32_byte_outside (by rw [hSum]; omega)
      · rfl

private theorem writeZeroUpperWords_upper {mem : Wasm.Mem} {addr start j r : Nat}
    {ks : List AbiKind}
    (hFit : addr + headerBytes + 8 * (start + ks.length) ≤ UInt32.size)
    (hj : j < ks.length)
    (hNarrow : ks[j].valueType = .i32 ∨ ks[j].valueType = .f32)
    (hr : r < 4) :
    (writeZeroUpperWords mem addr start ks).bytes
      (addr + headerBytes + 8 * (start + j) + 4 + r) = 0 := by
  induction ks generalizing mem start j with
  | nil => cases hj
  | cons k ks ih =>
      simp only [writeZeroUpperWords, List.length_cons] at *
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero] at hNarrow
          rw [writeZeroUpperWords_outside (by omega) (by omega)]
          have hSlot : captureSlotBytes = 8 := rfl
          have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start + 4)).toNat =
              addr + headerBytes + 8 * start + 4 := by
            rw [hSlot, u32_add_toNat (by omega)]; omega
          have hEq : addr + headerBytes + 8 * (start + 0) + 4 + r =
              (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start + 4)).toNat + r := by
            rw [hSum]; omega
          rcases hNarrow with hVT | hVT <;> rw [hVT]
          · rw [hEq, mem_write32_byte_inside hr]; interval_cases r <;> decide
          · rw [hEq, mem_write32_byte_inside hr]; interval_cases r <;> decide
      | succ j =>
          simp only [List.length_cons] at hj
          simp only [List.getElem_cons_succ] at hNarrow
          have hStep := ih (mem := match k.valueType with
            | .i32 | .f32 =>
                mem.write32 (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start + 4)) 0
            | .i64 | .f64 => mem) (start := start + 1) (j := j) (by omega) (by omega) hNarrow
          rw [show start + 1 + j = start + (j + 1) by omega] at hStep
          exact hStep

private theorem writeClosureHeader_outside {mem : Wasm.Mem}
    {addr targetId arity fixed descriptorId bytes x : Nat}
    (hFit : addr + headerBytes ≤ UInt32.size)
    (out : x < addr ∨ addr + headerBytes ≤ x) :
    (writeClosureHeader mem addr targetId arity fixed descriptorId bytes).bytes x = mem.bytes x := by
  unfold writeClosureHeader
  have hW : ∀ off, off + 4 ≤ headerBytes →
      (UInt32.ofNat addr + UInt32.ofNat off).toNat = addr + off := fun off hOff =>
    u32_add_toNat (by omega)
  have h0 : (UInt32.ofNat addr + UInt32.ofNat headerKindOffset).toNat = addr + 0 := hW 0 (by decide)
  have h1 : (UInt32.ofNat addr + UInt32.ofNat headerFlagsOffset).toNat = addr + 4 := hW 4 (by decide)
  have h2 : (UInt32.ofNat addr + UInt32.ofNat headerRefCountOffset).toNat = addr + 8 := hW 8 (by decide)
  have h3 : (UInt32.ofNat addr + UInt32.ofNat headerAllocationBytesOffset).toNat = addr + 12 := hW 12 (by decide)
  have h4 : (UInt32.ofNat addr + UInt32.ofNat headerAux0Offset).toNat = addr + 16 := hW 16 (by decide)
  have h5 : (UInt32.ofNat addr + UInt32.ofNat headerAux1Offset).toNat = addr + 20 := hW 20 (by decide)
  have h6 : (UInt32.ofNat addr + UInt32.ofNat headerAux2Offset).toNat = addr + 24 := hW 24 (by decide)
  have h7 : (UInt32.ofNat addr + UInt32.ofNat headerAux3Offset).toNat = addr + 28 := hW 28 (by decide)
  unfold headerBytes at out
  rw [mem_write32_byte_outside (by rw [h7]; omega),
    mem_write32_byte_outside (by rw [h6]; omega),
    mem_write32_byte_outside (by rw [h5]; omega),
    mem_write32_byte_outside (by rw [h4]; omega),
    mem_write32_byte_outside (by rw [h3]; omega),
    mem_write32_byte_outside (by rw [h2]; omega),
    mem_write32_byte_outside (by rw [h1]; omega),
    mem_write32_byte_outside (by rw [h0]; omega)]

private theorem writeClosureHeader_byte {mem : Wasm.Mem}
    {addr targetId arity fixed descriptorId bytes j r : Nat}
    (hFit : addr + headerBytes ≤ UInt32.size)
    (hj : j < 8) (hr : r < 4) :
    (writeClosureHeader mem addr targetId arity fixed descriptorId bytes).bytes (addr + 4 * j + r) =
      LinearMemory.byte32 ((Header.forAllocation .closure bytes false (UInt32.ofNat targetId)
        (UInt32.ofNat arity) (UInt32.ofNat fixed) (UInt32.ofNat descriptorId)).words[j]'(by
          simp [Header.words, Header.forAllocation]; omega)) (8 * r) := by
  unfold writeClosureHeader
  have hW : ∀ off, off + 4 ≤ headerBytes →
      (UInt32.ofNat addr + UInt32.ofNat off).toNat = addr + off := fun off hOff =>
    u32_add_toNat (by omega)
  have h0 : (UInt32.ofNat addr + UInt32.ofNat headerKindOffset).toNat = addr + 0 := hW 0 (by decide)
  have h1 : (UInt32.ofNat addr + UInt32.ofNat headerFlagsOffset).toNat = addr + 4 := hW 4 (by decide)
  have h2 : (UInt32.ofNat addr + UInt32.ofNat headerRefCountOffset).toNat = addr + 8 := hW 8 (by decide)
  have h3 : (UInt32.ofNat addr + UInt32.ofNat headerAllocationBytesOffset).toNat = addr + 12 := hW 12 (by decide)
  have h4 : (UInt32.ofNat addr + UInt32.ofNat headerAux0Offset).toNat = addr + 16 := hW 16 (by decide)
  have h5 : (UInt32.ofNat addr + UInt32.ofNat headerAux1Offset).toNat = addr + 20 := hW 20 (by decide)
  have h6 : (UInt32.ofNat addr + UInt32.ofNat headerAux2Offset).toNat = addr + 24 := hW 24 (by decide)
  have h7 : (UInt32.ofNat addr + UInt32.ofNat headerAux3Offset).toNat = addr + 28 := hW 28 (by decide)
  have hWords : (Header.forAllocation .closure bytes false (UInt32.ofNat targetId)
      (UInt32.ofNat arity) (UInt32.ofNat fixed) (UInt32.ofNat descriptorId)).words =
      [ObjectKind.closure.code, liveFlag, 1, UInt32.ofNat bytes,
        UInt32.ofNat targetId, UInt32.ofNat arity, UInt32.ofNat fixed,
        UInt32.ofNat descriptorId] := by
    simp [Header.words, Header.forAllocation, Header.flags, liveFlag]
  simp only [hWords]
  interval_cases j
  · simp only [List.getElem_cons_zero]
    rw [mem_write32_byte_outside (by rw [h7]; omega),
      mem_write32_byte_outside (by rw [h6]; omega),
      mem_write32_byte_outside (by rw [h5]; omega),
      mem_write32_byte_outside (by rw [h4]; omega),
      mem_write32_byte_outside (by rw [h3]; omega),
      mem_write32_byte_outside (by rw [h2]; omega),
      mem_write32_byte_outside (by rw [h1]; omega)]
    rw [show addr + 4 * 0 + r = (UInt32.ofNat addr + UInt32.ofNat headerKindOffset).toNat + r by rw [h0]]
    exact mem_write32_byte_inside hr
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [mem_write32_byte_outside (by rw [h7]; omega),
      mem_write32_byte_outside (by rw [h6]; omega),
      mem_write32_byte_outside (by rw [h5]; omega),
      mem_write32_byte_outside (by rw [h4]; omega),
      mem_write32_byte_outside (by rw [h3]; omega),
      mem_write32_byte_outside (by rw [h2]; omega)]
    rw [show addr + 4 * 1 + r = (UInt32.ofNat addr + UInt32.ofNat headerFlagsOffset).toNat + r by rw [h1]]
    exact mem_write32_byte_inside hr
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [mem_write32_byte_outside (by rw [h7]; omega),
      mem_write32_byte_outside (by rw [h6]; omega),
      mem_write32_byte_outside (by rw [h5]; omega),
      mem_write32_byte_outside (by rw [h4]; omega),
      mem_write32_byte_outside (by rw [h3]; omega)]
    rw [show addr + 4 * 2 + r = (UInt32.ofNat addr + UInt32.ofNat headerRefCountOffset).toNat + r by rw [h2]]
    exact mem_write32_byte_inside hr
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [mem_write32_byte_outside (by rw [h7]; omega),
      mem_write32_byte_outside (by rw [h6]; omega),
      mem_write32_byte_outside (by rw [h5]; omega),
      mem_write32_byte_outside (by rw [h4]; omega)]
    rw [show addr + 4 * 3 + r = (UInt32.ofNat addr + UInt32.ofNat headerAllocationBytesOffset).toNat + r by rw [h3]]
    exact mem_write32_byte_inside hr
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [mem_write32_byte_outside (by rw [h7]; omega),
      mem_write32_byte_outside (by rw [h6]; omega),
      mem_write32_byte_outside (by rw [h5]; omega)]
    rw [show addr + 4 * 4 + r = (UInt32.ofNat addr + UInt32.ofNat headerAux0Offset).toNat + r by rw [h4]]
    exact mem_write32_byte_inside hr
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [mem_write32_byte_outside (by rw [h7]; omega),
      mem_write32_byte_outside (by rw [h6]; omega)]
    rw [show addr + 4 * 5 + r = (UInt32.ofNat addr + UInt32.ofNat headerAux1Offset).toNat + r by rw [h5]]
    exact mem_write32_byte_inside hr
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [mem_write32_byte_outside (by rw [h7]; omega)]
    rw [show addr + 4 * 6 + r = (UInt32.ofNat addr + UInt32.ofNat headerAux2Offset).toNat + r by rw [h6]]
    exact mem_write32_byte_inside hr
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [show addr + 4 * 7 + r = (UInt32.ofNat addr + UInt32.ofNat headerAux3Offset).toNat + r by rw [h7]]
    exact mem_write32_byte_inside hr

private theorem writeCaptureSlot_outside {mem : Wasm.Mem} {addr index x : Nat}
    {kind : AbiKind} {val : Wasm.Value}
    (hFit : addr + headerBytes + 8 * (index + 1) ≤ UInt32.size)
    (out : x < addr + headerBytes + 8 * index ∨ addr + headerBytes + 8 * (index + 1) ≤ x) :
    (writeCaptureSlot mem addr index kind val).bytes x = mem.bytes x := by
  have hSlot : captureSlotBytes = 8 := rfl
  have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat =
      addr + headerBytes + 8 * index := by
    rw [hSlot, u32_add_toNat (by omega)]; omega
  unfold writeCaptureSlot
  cases hVT : kind.valueType
  · cases val with
    | i32 b => exact mem_write32_byte_outside (by rw [hSum]; omega)
    | _ => rfl
  · cases val with
    | i64 w => exact mem_write64_byte_outside (by rw [hSum]; omega)
    | _ => rfl
  · cases val with
    | f32 b => exact mem_write32_byte_outside (by rw [hSum]; omega)
    | _ => rfl
  · cases val with
    | f64 b => exact mem_write64_byte_outside (by rw [hSum]; omega)
    | _ => rfl

private theorem writeCaptureSlots_outside {mem : Wasm.Mem} {addr start x : Nat}
    {pairs : List (AbiKind × Wasm.Value)}
    (hFit : addr + headerBytes + 8 * (start + pairs.length) ≤ UInt32.size)
    (out : x < addr + headerBytes + 8 * start ∨
      addr + headerBytes + 8 * (start + pairs.length) ≤ x) :
    (writeCaptureSlots mem addr start pairs).bytes x = mem.bytes x := by
  induction pairs generalizing mem start with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨k, v⟩
      simp only [writeCaptureSlots, List.length_cons] at *
      rw [ih (by omega) (by omega)]
      exact writeCaptureSlot_outside (by omega) (by omega)

/-- `writeClosureBlock` modifies ONLY bytes inside `[addr, addr + layout.allocationBytes)`. -/
theorem writeClosureBlock_outside {mem : Wasm.Mem} {addr targetId arity descriptorId x : Nat}
    {fields : Array AbiKind} {args : List Wasm.Value}
    (hLen : args.length = fields.size)
    (hFit : addr + (ClosureLayout.ofCaptures fields).allocationBytes ≤ UInt32.size)
    (out : x < addr ∨ addr + (ClosureLayout.ofCaptures fields).allocationBytes ≤ x) :
    (writeClosureBlock mem addr targetId arity descriptorId fields args).bytes x = mem.bytes x := by
  have hAllocEq := closureLayout_bytes fields
  have hZipLen : (fields.toList.zip args).length = fields.size := by
    simp [List.length_zip, hLen]
  unfold writeClosureBlock
  rw [writeCaptureSlots_outside (by rw [hZipLen]; omega) (by rw [hZipLen]; omega)]
  rw [writeClosureHeader_outside (by omega) (by omega)]
  exact writeZeroUpperWords_outside (by simp; omega) (by simp; omega)

/-! ## 4. WP execution of the closure initialization suffix -/

private theorem wp_pStore32_const_step {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {L : Wasm.Locals} {rest : Wasm.Program}
    {addrLocal addr off : Nat} {val : UInt32}
    (hGet : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size)
    (hOffFit : off < UInt32.size)
    (hMemBnd : addr + off + 4 ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q
      { st with mem := st.mem.write32 (UInt32.ofNat addr + UInt32.ofNat off) val } L {}) :
    Wasm.wp n (.localGet addrLocal :: .const val :: .store32 (UInt32.ofNat off) :: rest) Q st L {} := by
  simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_store32_cons, hVal]
  have hAddrNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' hAddrFit
  have hOffNat : (UInt32.ofNat off).toNat = off := UInt32.toNat_ofNat_of_lt' hOffFit
  rw [ite_eq_right (by rw [hAddrNat, hOffNat]; unfold wasmPageBytes at hMemBnd; omega)]
  have hL : ({ params := L.params, locals := L.locals, values := [] } : Wasm.Locals) = L := by
    cases L; simp only at hVal; subst hVal; rfl
  rw [hL]
  exact hNext

private theorem wp_pStore32_local_step {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {L : Wasm.Locals} {rest : Wasm.Program}
    {addrLocal valLocal addr off : Nat} {val : UInt32}
    (hGetAddr : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hGetVal : L.get valLocal = some (.i32 val))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size)
    (hOffFit : off < UInt32.size)
    (hMemBnd : addr + off + 4 ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q
      { st with mem := st.mem.write32 (UInt32.ofNat addr + UInt32.ofNat off) val } L {}) :
    Wasm.wp n (.localGet addrLocal :: .localGet valLocal :: .store32 (UInt32.ofNat off) :: rest)
      Q st L {} := by
  simp only [Wasm.wp_localGet_cons, hGetAddr, hVal]
  have hGetVal' : ({ L with values := [.i32 (UInt32.ofNat addr)] } : Wasm.Locals).get valLocal =
      some (.i32 val) := hGetVal
  rw [hGetVal']
  simp only [Wasm.wp_store32_cons]
  have hAddrNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' hAddrFit
  have hOffNat : (UInt32.ofNat off).toNat = off := UInt32.toNat_ofNat_of_lt' hOffFit
  rw [ite_eq_right (by rw [hAddrNat, hOffNat]; unfold wasmPageBytes at hMemBnd; omega)]
  have hL : ({ params := L.params, locals := L.locals, values := [] } : Wasm.Locals) = L := by
    cases L; simp only at hVal; subst hVal; rfl
  rw [hL]
  exact hNext

private theorem wp_zeroUpperProgram {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {L : Wasm.Locals} {rest : Wasm.Program} {addrLocal addr : Nat}
    (hGet : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size) :
    ∀ (start : Nat) (ks : List AbiKind) (st : Store Unit),
      headerBytes + 8 * (start + ks.length) < UInt32.size →
      addr + headerBytes + 8 * (start + ks.length) ≤ st.mem.pages * wasmPageBytes →
      Wasm.wp n rest Q { st with mem := writeZeroUpperWords st.mem addr start ks } L {} →
      Wasm.wp n (zeroUpperProgram addrLocal start ks ++ rest) Q st L {} := by
  intro start ks
  induction ks generalizing start with
  | nil =>
      intro st _ _ hNext
      simpa [zeroUpperProgram, writeZeroUpperWords] using hNext
  | cons k ks ih =>
      intro st hOffFit hMemBnd hNext
      unfold zeroUpperProgram
      rw [List.zipIdx_cons, List.flatMap_cons, List.append_assoc]
      simp only [writeZeroUpperWords, List.length_cons] at hOffFit hMemBnd hNext ⊢
      have hSlot : captureSlotBytes = 8 := rfl
      cases hVT : k.valueType
      · simp only [hVT, List.cons_append, List.nil_append] at hNext ⊢
        refine wp_pStore32_const_step hGet hVal hAddrFit (by rw [hSlot]; omega)
          (by rw [hSlot]; omega) ?_
        exact ih (start + 1) _ (by omega)
          (by simp [Wasm.Mem.write32]; omega) hNext
      · simp only [hVT, List.nil_append] at hNext ⊢
        exact ih (start + 1) st (by omega) (by omega) hNext
      · simp only [hVT, List.cons_append, List.nil_append] at hNext ⊢
        refine wp_pStore32_const_step hGet hVal hAddrFit (by rw [hSlot]; omega)
          (by rw [hSlot]; omega) ?_
        exact ih (start + 1) _ (by omega)
          (by simp [Wasm.Mem.write32]; omega) hNext
      · simp only [hVT, List.nil_append] at hNext ⊢
        exact ih (start + 1) st (by omega) (by omega) hNext

private theorem wp_closureHeaderProgram {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {L : Wasm.Locals} {rest : Wasm.Program}
    {addrLocal targetLoc arityLoc addr targetId arity fixed descriptorId bytes : Nat}
    (hGetAddr : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hGetTgt : L.get targetLoc = some (.i32 (UInt32.ofNat targetId)))
    (hGetAri : L.get arityLoc = some (.i32 (UInt32.ofNat arity)))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size)
    (hMemBnd : addr + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q
      { st with mem := writeClosureHeader st.mem addr targetId arity fixed descriptorId bytes } L {}) :
    Wasm.wp n
      (closureHeaderProgram addrLocal targetLoc arityLoc
        (UInt32.ofNat fixed) (UInt32.ofNat descriptorId) (UInt32.ofNat bytes) ++ rest)
      Q st L {} := by
  unfold closureHeaderProgram
  simp only [List.cons_append, List.nil_append]
  have hB : addr + 32 ≤ st.mem.pages * wasmPageBytes := hMemBnd
  refine wp_pStore32_const_step hGetAddr hVal hAddrFit (by decide) (by unfold headerKindOffset; omega) ?_
  refine wp_pStore32_const_step hGetAddr hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerFlagsOffset]; omega) ?_
  refine wp_pStore32_const_step hGetAddr hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerRefCountOffset]; omega) ?_
  refine wp_pStore32_const_step hGetAddr hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAllocationBytesOffset]; omega) ?_
  refine wp_pStore32_local_step hGetAddr hGetTgt hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux0Offset]; omega) ?_
  refine wp_pStore32_local_step hGetAddr hGetAri hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux1Offset]; omega) ?_
  refine wp_pStore32_const_step hGetAddr hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux2Offset]; omega) ?_
  exact wp_pStore32_const_step hGetAddr hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux3Offset]; omega) hNext

private theorem wp_captureStoresProgram {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {L : Wasm.Locals} {rest : Wasm.Program} {addrLocal addr : Nat}
    (hGetAddr : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size) :
    ∀ (start : Nat) (ks : List AbiKind) (args : List Wasm.Value) (lanes : List LaneValue)
      (st : Store Unit),
      decodePhysicalLanes start ks args = .ok lanes →
      (∀ j (hj : j < args.length), L.get (start + j) = some args[j]) →
      headerBytes + 8 * (start + ks.length) < UInt32.size →
      addr + headerBytes + 8 * (start + ks.length) ≤ st.mem.pages * wasmPageBytes →
      Wasm.wp n rest Q { st with mem := writeCaptureSlots st.mem addr start (ks.zip args) } L {} →
      Wasm.wp n (captureStoresProgram addrLocal start ks ++ rest) Q st L {} := by
  intro start ks
  induction ks generalizing start with
  | nil =>
      intro args lanes st hDec _ _ _ hNext
      cases args with
      | nil => simpa [captureStoresProgram, writeCaptureSlots] using hNext
      | cons _ _ => simp [decodePhysicalLanes] at hDec
  | cons k ks ih =>
      intro args lanes st hDec hGetArgs hOffFit hMemBnd hNext
      cases args with
      | nil => simp [decodePhysicalLanes] at hDec
      | cons v vs =>
          unfold decodePhysicalLanes at hDec
          cases hOne : decodePhysicalLane k v with
          | error e =>
              rw [hOne] at hDec
              cases e <;> simp [Bind.bind, Except.bind] at hDec
          | ok lane =>
              rw [hOne] at hDec
              dsimp only at hDec
              cases hTail : decodePhysicalLanes (start + 1) ks vs with
              | error _ => rw [hTail] at hDec; simp [Bind.bind, Except.bind] at hDec
              | ok tailLanes =>
                  have hHead : L.get start = some v := by
                    have h0 := hGetArgs 0 (by simp)
                    simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
                  have hHead' : ({ L with values := [.i32 (UInt32.ofNat addr)] } : Wasm.Locals).get
                      start = some v := hHead
                  have hL : ({ params := L.params, locals := L.locals, values := [] } : Wasm.Locals) = L := by
                    cases L; simp only at hVal; subst hVal; rfl
                  have hSlot : captureSlotBytes = 8 := rfl
                  have hAddrNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' hAddrFit
                  have hOffNat : (UInt32.ofNat (headerBytes + captureSlotBytes * start)).toNat =
                      headerBytes + 8 * start := by
                    rw [hSlot]
                    exact UInt32.toNat_ofNat_of_lt' (by simp only [List.length_cons] at hOffFit; omega)
                  have hNextArgs : ∀ j (hj : j < vs.length), L.get (start + 1 + j) = some vs[j] := by
                    intro j hj
                    have := hGetArgs (j + 1) (by simp; omega)
                    rwa [show start + (j + 1) = start + 1 + j by omega] at this
                  unfold captureStoresProgram
                  rw [List.zipIdx_cons, List.flatMap_cons, List.append_assoc]
                  simp only [List.zip_cons_cons, writeCaptureSlots] at hNext
                  unfold decodePhysicalLane at hOne
                  unfold captureStoreProgram
                  simp only [List.length_cons] at hOffFit hMemBnd
                  cases hVT : k.valueType <;> rw [hVT] at hOne <;> simp only [hVT]
                  · -- i32
                    cases v with
                    | i32 bits =>
                        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
                          hGetAddr, hVal, hHead', Wasm.wp_store32_cons]
                        rw [ite_eq_right (by rw [hAddrNat, hOffNat]; unfold wasmPageBytes at hMemBnd; omega)]
                        rw [hL]
                        let mem1 := writeCaptureSlot st.mem addr start k (.i32 bits)
                        have hMem1Eq : st.mem.write32
                            (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start)) bits =
                            mem1 := by simp [mem1, writeCaptureSlot, hVT]
                        rw [hMem1Eq]
                        exact ih (start + 1) vs tailLanes { st with mem := mem1 } hTail hNextArgs
                          (by omega) (by simp [mem1]; omega) hNext
                    | _ => cases hOne
                  · -- i64
                    cases v with
                    | i64 bits =>
                        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
                          hGetAddr, hVal, hHead', Wasm.wp_store64_cons]
                        rw [ite_eq_right (by rw [hAddrNat, hOffNat]; unfold wasmPageBytes at hMemBnd; omega)]
                        rw [hL]
                        let mem1 := writeCaptureSlot st.mem addr start k (.i64 bits)
                        have hMem1Eq : st.mem.write64
                            (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start)) bits =
                            mem1 := by simp [mem1, writeCaptureSlot, hVT]
                        rw [hMem1Eq]
                        exact ih (start + 1) vs tailLanes { st with mem := mem1 } hTail hNextArgs
                          (by omega) (by simp [mem1]; omega) hNext
                    | _ => cases hOne
                  · -- f32
                    cases v with
                    | f32 bits =>
                        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
                          hGetAddr, hVal, hHead', Wasm.wp_i32ReinterpretF32_cons, Wasm.wp_store32_cons]
                        rw [ite_eq_right (by rw [hAddrNat, hOffNat]; unfold wasmPageBytes at hMemBnd; omega)]
                        rw [hL]
                        let mem1 := writeCaptureSlot st.mem addr start k (.f32 bits)
                        have hMem1Eq : st.mem.write32
                            (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start)) bits =
                            mem1 := by simp [mem1, writeCaptureSlot, hVT]
                        rw [hMem1Eq]
                        exact ih (start + 1) vs tailLanes { st with mem := mem1 } hTail hNextArgs
                          (by omega) (by simp [mem1]; omega) hNext
                    | _ => cases hOne
                  · -- f64
                    cases v with
                    | f64 bits =>
                        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
                          hGetAddr, hVal, hHead', Wasm.wp_i64ReinterpretF64_cons, Wasm.wp_store64_cons]
                        rw [ite_eq_right (by rw [hAddrNat, hOffNat]; unfold wasmPageBytes at hMemBnd; omega)]
                        rw [hL]
                        let mem1 := writeCaptureSlot st.mem addr start k (.f64 bits)
                        have hMem1Eq : st.mem.write64
                            (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * start)) bits =
                            mem1 := by simp [mem1, writeCaptureSlot, hVT]
                        rw [hMem1Eq]
                        exact ih (start + 1) vs tailLanes { st with mem := mem1 } hTail hNextArgs
                          (by omega) (by simp [mem1]; omega) hNext
                    | _ => cases hOne

private theorem wp_partialApply_after_alloc {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {fields : Array AbiKind} {args : List Wasm.Value} {lanes : List LaneValue}
    {st : Store Unit} {addr targetId arity descriptorId : Nat} {rest : Wasm.Program}
    (hDec : decodePhysicalLanes 0 fields.toList args = .ok lanes)
    (hLen : args.length = fields.size)
    (hAllocFit : (ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size)
    (hAddrFit : addr < UInt32.size)
    (hMemBnd : addr + (ClosureLayout.ofCaptures fields).allocationBytes ≤ st.mem.pages * wasmPageBytes)
    (hRet : Q (.Return
      { st with mem := writeClosureBlock st.mem addr targetId arity descriptorId fields args }
      [.i32 (UInt32.ofNat addr)])) :
    Wasm.wp n
      (.localSet (fields.size + 2) ::
        (zeroUpperProgram (fields.size + 2) 0 fields.toList ++
        (closureHeaderProgram (fields.size + 2) fields.size (fields.size + 1)
          (UInt32.ofNat fields.size) (UInt32.ofNat descriptorId)
          (UInt32.ofNat (ClosureLayout.ofCaptures fields).allocationBytes) ++
        (captureStoresProgram (fields.size + 2) 0 fields.toList ++
        (.localGet (fields.size + 2) :: .extendUI32 :: .wrapI64 :: .ret :: rest)))))
      Q st
      ⟨args ++ [.i32 (UInt32.ofNat targetId), .i32 (UInt32.ofNat arity)],
        [.i32 0], [.i32 (UInt32.ofNat addr)]⟩ {} := by
  have hBytesEq := closureLayout_bytes fields
  let ps : List Wasm.Value := args ++ [.i32 (UInt32.ofNat targetId), .i32 (UInt32.ofNat arity)]
  have hPsLen : ps.length = fields.size + 2 := by simp [ps, hLen]
  let L : Wasm.Locals := ⟨ps, [.i32 (UInt32.ofNat addr)], []⟩
  have hSetAddr : (⟨ps, [.i32 0], [.i32 (UInt32.ofNat addr)]⟩ : Wasm.Locals).set?
      (fields.size + 2) (.i32 (UInt32.ofNat addr)) =
      some ⟨ps, [.i32 (UInt32.ofNat addr)], [.i32 (UInt32.ofNat addr)]⟩ := by
    simp [Wasm.Locals.set?, hPsLen]
  have hGetAddr : L.get (fields.size + 2) = some (.i32 (UInt32.ofNat addr)) := by
    simp [Wasm.Locals.get, L, hPsLen]
  have hGetTgt : L.get fields.size = some (.i32 (UInt32.ofNat targetId)) := by
    simp [Wasm.Locals.get, L, ps, hLen]
  have hGetAri : L.get (fields.size + 1) = some (.i32 (UInt32.ofNat arity)) := by
    simp [Wasm.Locals.get, L, ps, hLen]
  have hGetArgs : ∀ j (hj : j < args.length), L.get (0 + j) = some args[j] := by
    intro j hj
    have hLtPs : j < ps.length := by simp [ps]; omega
    simp only [Nat.zero_add, Wasm.Locals.get, L, hLtPs, ↓reduceIte, ps,
      List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  dsimp only [ps] at hSetAddr
  simp only [Wasm.wp_localSet_cons, hSetAddr]
  refine wp_zeroUpperProgram hGetAddr rfl hAddrFit 0 fields.toList st
    (by simp; omega) (by simp; omega) ?_
  refine wp_closureHeaderProgram hGetAddr hGetTgt hGetAri rfl hAddrFit
    (by rw [writeZeroUpperWords_pages]; omega) ?_
  let memHdr := writeClosureHeader (writeZeroUpperWords st.mem addr 0 fields.toList)
    addr targetId arity fields.size descriptorId (ClosureLayout.ofCaptures fields).allocationBytes
  exact wp_captureStoresProgram (n := n) (Q := Q)
    (rest := .localGet (fields.size + 2) :: .extendUI32 :: .wrapI64 :: .ret :: rest)
    hGetAddr rfl hAddrFit 0 fields.toList args lanes { st with mem := memHdr }
    hDec hGetArgs (by simp; omega) (by simp [memHdr]; omega)
    (by
      simp only [Wasm.wp_localGet_cons, hGetAddr, Wasm.wp_extendUI32_cons,
        Wasm.wp_wrapI64_cons, Wasm.wp_ret_cons]
      have hWrap : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat addr).toNat).toNat % 2 ^ 32) =
          UInt32.ofNat addr := by
        apply UInt32.toNat_inj.mp
        have hLt : (UInt32.ofNat addr).toNat < 2 ^ 32 := (UInt32.ofNat addr).toBitVec.isLt
        have hLt64 : (UInt32.ofNat addr).toNat < UInt64.size := Nat.lt_trans hLt (by decide)
        rw [UInt64.toNat_ofNat_of_lt' hLt64, Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]
      rw [hWrap]
      exact hRet)

/-! ## 5. Byte agreement between `writeClosureBlock` and `allocateClosure` -/

private theorem writeClosureCapture_facts {m m' : LinearMemory} {base : Nat}
    {kind : AbiKind} {val : Wasm.Value} {lane : LaneValue}
    (hDec : decodePhysicalLane kind val = .ok lane)
    (hWr : m.writeClosureCapture base kind lane = .ok m') :
    m'.size = m.size ∧
    (∀ x, x < base ∨ base + 8 ≤ x → m'[x]? = m[x]?) ∧
    (∀ (mem : Wasm.Mem) (addr index : Nat) (r : Nat),
      addr + headerBytes + 8 * (index + 1) ≤ UInt32.size →
      r < 8 →
      ((kind.valueType = .i32 ∨ kind.valueType = .f32) → 4 ≤ r →
        mem.bytes (addr + headerBytes + 8 * index + r) = 0) →
      m'[base + r]? =
        some ((writeCaptureSlot mem addr index kind val).bytes
          (addr + headerBytes + 8 * index + r))) := by
  have hSlot : captureSlotBytes = 8 := rfl
  unfold decodePhysicalLane at hDec
  unfold LinearMemory.writeClosureCapture at hWr
  cases hVT : kind.valueType <;> rw [hVT] at hDec hWr
  · -- i32
    cases val with
    | i32 bits =>
        cases hDec
        dsimp only at hWr
        cases hW1 : m.writeWord32 base (Word32.ofUInt32 bits) with
        | error _ => rw [hW1] at hWr; simp [Bind.bind, Except.bind] at hWr
        | ok m1 =>
            rw [hW1] at hWr; simp only [Bind.bind, Except.bind] at hWr
            unfold LinearMemory.writeWord32 at hW1
            have hValEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
              simp [Word32.ofUInt32, UInt32.ofNat_toNat]
            rw [hValEq] at hW1
            have hW1s : m.writeUInt32s base [bits] = .ok m1 := by
              simp [LinearMemory.writeUInt32s, hW1, Bind.bind, Except.bind]
            have hW2s : m1.writeUInt32s (base + 4) [0] = .ok m' := by
              simp [LinearMemory.writeUInt32s, hWr, Bind.bind, Except.bind]
            obtain ⟨hSz1, hOut1, hIn1⟩ := writeUInt32s_facts hW1s
            obtain ⟨hSz2, hOut2, hIn2⟩ := writeUInt32s_facts hW2s
            refine ⟨hSz2.trans hSz1, fun x hx => ?_, fun mem addr index r hFit hr hZero => ?_⟩
            · rw [hOut2 x (by simp; omega), hOut1 x (by simp; omega)]
            · have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat =
                  addr + headerBytes + 8 * index := by
                rw [hSlot, u32_add_toNat (by omega)]; omega
              unfold writeCaptureSlot
              rw [hVT]
              by_cases hLo : r < 4
              · rw [hOut2 (base + r) (by simp; omega)]
                have hByte := hIn1 0 (by simp) r hLo
                rw [Nat.mul_zero, Nat.add_zero] at hByte
                rw [hByte]
                have hEq : addr + headerBytes + 8 * index + r =
                    (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + r := by
                  rw [hSum]
                rw [hEq, mem_write32_byte_inside hLo]
                rfl
              · have hByte := hIn2 0 (by simp) (r - 4) (by omega)
                rw [Nat.mul_zero, Nat.add_zero, show base + 4 + (r - 4) = base + r by omega] at hByte
                rw [hByte]
                rw [mem_write32_byte_outside (by rw [hSum]; omega), hZero (.inl rfl) (by omega)]
                have hr4 : r - 4 < 4 := by omega
                interval_cases (r - 4) <;> decide
    | _ => cases hDec
  · -- i64
    cases val with
    | i64 bits =>
        cases hDec
        dsimp only at hWr
        unfold LinearMemory.writeUInt64 at hWr
        cases hW1 : m.writeUInt32 base bits.toUInt32 with
        | error _ => rw [hW1] at hWr; simp [Bind.bind, Except.bind] at hWr
        | ok m1 =>
            rw [hW1] at hWr; simp only [Bind.bind, Except.bind] at hWr
            have hW1s : m.writeUInt32s base [bits.toUInt32] = .ok m1 := by
              simp [LinearMemory.writeUInt32s, hW1, Bind.bind, Except.bind]
            have hW2s : m1.writeUInt32s (base + 4) [(bits >>> (32 : UInt64)).toUInt32] = .ok m' := by
              simp [LinearMemory.writeUInt32s, hWr, Bind.bind, Except.bind]
            obtain ⟨hSz1, hOut1, hIn1⟩ := writeUInt32s_facts hW1s
            obtain ⟨hSz2, hOut2, hIn2⟩ := writeUInt32s_facts hW2s
            refine ⟨hSz2.trans hSz1, fun x hx => ?_, fun mem addr index r hFit hr _ => ?_⟩
            · rw [hOut2 x (by simp; omega), hOut1 x (by simp; omega)]
            · have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat =
                  addr + headerBytes + 8 * index := by
                rw [hSlot, u32_add_toNat (by omega)]; omega
              unfold writeCaptureSlot
              rw [hVT]
              have hEq : addr + headerBytes + 8 * index + r =
                  (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + r := by
                rw [hSum]
              rw [hEq, mem_write64_byte_inside hr]
              by_cases hLo : r < 4
              · rw [ite_eq_left hLo, hOut2 (base + r) (by simp; omega)]
                have hByte := hIn1 0 (by simp) r hLo
                rw [Nat.mul_zero, Nat.add_zero] at hByte
                exact hByte
              · rw [ite_eq_right hLo]
                have hByte := hIn2 0 (by simp) (r - 4) (by omega)
                rw [Nat.mul_zero, Nat.add_zero, show base + 4 + (r - 4) = base + r by omega] at hByte
                exact hByte
    | _ => cases hDec
  · -- f32
    cases val with
    | f32 bits =>
        cases hDec
        dsimp only at hWr
        cases hW1 : m.writeUInt32 base bits with
        | error _ => rw [hW1] at hWr; simp [Bind.bind, Except.bind] at hWr
        | ok m1 =>
            rw [hW1] at hWr; simp only [Bind.bind, Except.bind] at hWr
            have hW1s : m.writeUInt32s base [bits] = .ok m1 := by
              simp [LinearMemory.writeUInt32s, hW1, Bind.bind, Except.bind]
            have hW2s : m1.writeUInt32s (base + 4) [0] = .ok m' := by
              simp [LinearMemory.writeUInt32s, hWr, Bind.bind, Except.bind]
            obtain ⟨hSz1, hOut1, hIn1⟩ := writeUInt32s_facts hW1s
            obtain ⟨hSz2, hOut2, hIn2⟩ := writeUInt32s_facts hW2s
            refine ⟨hSz2.trans hSz1, fun x hx => ?_, fun mem addr index r hFit hr hZero => ?_⟩
            · rw [hOut2 x (by simp; omega), hOut1 x (by simp; omega)]
            · have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat =
                  addr + headerBytes + 8 * index := by
                rw [hSlot, u32_add_toNat (by omega)]; omega
              unfold writeCaptureSlot
              rw [hVT]
              by_cases hLo : r < 4
              · rw [hOut2 (base + r) (by simp; omega)]
                have hByte := hIn1 0 (by simp) r hLo
                rw [Nat.mul_zero, Nat.add_zero] at hByte
                rw [hByte]
                have hEq : addr + headerBytes + 8 * index + r =
                    (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + r := by
                  rw [hSum]
                rw [hEq, mem_write32_byte_inside hLo]
                rfl
              · have hByte := hIn2 0 (by simp) (r - 4) (by omega)
                rw [Nat.mul_zero, Nat.add_zero, show base + 4 + (r - 4) = base + r by omega] at hByte
                rw [hByte]
                rw [mem_write32_byte_outside (by rw [hSum]; omega), hZero (.inr rfl) (by omega)]
                have hr4 : r - 4 < 4 := by omega
                interval_cases (r - 4) <;> decide
    | _ => cases hDec
  · -- f64
    cases val with
    | f64 bits =>
        cases hDec
        dsimp only at hWr
        unfold LinearMemory.writeUInt64 at hWr
        cases hW1 : m.writeUInt32 base bits.toUInt32 with
        | error _ => rw [hW1] at hWr; simp [Bind.bind, Except.bind] at hWr
        | ok m1 =>
            rw [hW1] at hWr; simp only [Bind.bind, Except.bind] at hWr
            have hW1s : m.writeUInt32s base [bits.toUInt32] = .ok m1 := by
              simp [LinearMemory.writeUInt32s, hW1, Bind.bind, Except.bind]
            have hW2s : m1.writeUInt32s (base + 4) [(bits >>> (32 : UInt64)).toUInt32] = .ok m' := by
              simp [LinearMemory.writeUInt32s, hWr, Bind.bind, Except.bind]
            obtain ⟨hSz1, hOut1, hIn1⟩ := writeUInt32s_facts hW1s
            obtain ⟨hSz2, hOut2, hIn2⟩ := writeUInt32s_facts hW2s
            refine ⟨hSz2.trans hSz1, fun x hx => ?_, fun mem addr index r hFit hr _ => ?_⟩
            · rw [hOut2 x (by simp; omega), hOut1 x (by simp; omega)]
            · have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat =
                  addr + headerBytes + 8 * index := by
                rw [hSlot, u32_add_toNat (by omega)]; omega
              unfold writeCaptureSlot
              rw [hVT]
              have hEq : addr + headerBytes + 8 * index + r =
                  (UInt32.ofNat addr + UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + r := by
                rw [hSum]
              rw [hEq, mem_write64_byte_inside hr]
              by_cases hLo : r < 4
              · rw [ite_eq_left hLo, hOut2 (base + r) (by simp; omega)]
                have hByte := hIn1 0 (by simp) r hLo
                rw [Nat.mul_zero, Nat.add_zero] at hByte
                exact hByte
              · rw [ite_eq_right hLo]
                have hByte := hIn2 0 (by simp) (r - 4) (by omega)
                rw [Nat.mul_zero, Nat.add_zero, show base + 4 + (r - 4) = base + r by omega] at hByte
                exact hByte
    | _ => cases hDec

private theorem writeClosureCaptures_facts :
    ∀ (start : Nat) (ks : List AbiKind) (args : List Wasm.Value) (lanes : List LaneValue)
      (m m' : LinearMemory) (base : Nat),
      decodePhysicalLanes start ks args = .ok lanes →
      m.writeClosureCaptures base start (ks.zip lanes) = .ok m' →
      m'.size = m.size ∧
      (∀ x, x < base + headerBytes + 8 * start ∨
        base + headerBytes + 8 * (start + ks.length) ≤ x → m'[x]? = m[x]?) ∧
      (∀ (mem : Wasm.Mem) (addr j r : Nat),
        addr + headerBytes + 8 * (start + ks.length) ≤ UInt32.size →
        j < ks.length → r < 8 →
        (∀ i (hi : i < ks.length), (ks[i].valueType = .i32 ∨ ks[i].valueType = .f32) →
          ∀ u < 4, mem.bytes (addr + headerBytes + 8 * (start + i) + 4 + u) = 0) →
        m'[base + headerBytes + 8 * (start + j) + r]? =
          some ((writeCaptureSlots mem addr start (ks.zip args)).bytes
            (addr + headerBytes + 8 * (start + j) + r))) := by
  intro start ks
  induction ks generalizing start with
  | nil =>
      intro args lanes m m' base hDec hWr
      cases args with
      | nil =>
          cases hDec
          cases hWr
          exact ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ hj => by cases hj⟩
      | cons _ _ => simp [decodePhysicalLanes] at hDec
  | cons k ks ih =>
      intro args lanes m m' base hDec hWr
      cases args with
      | nil => simp [decodePhysicalLanes] at hDec
      | cons v vs =>
          unfold decodePhysicalLanes at hDec
          cases hOne : decodePhysicalLane k v with
          | error e => rw [hOne] at hDec; cases e <;> simp [Bind.bind, Except.bind] at hDec
          | ok lane =>
              rw [hOne] at hDec; dsimp only at hDec
              cases hTail : decodePhysicalLanes (start + 1) ks vs with
              | error _ => rw [hTail] at hDec; simp [Bind.bind, Except.bind] at hDec
              | ok tailLanes =>
                  rw [hTail] at hDec
                  simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
                  subst lanes
                  simp only [List.zip_cons_cons, LinearMemory.writeClosureCaptures] at hWr
                  cases hStep1 : m.writeClosureCapture (closureCaptureAddress base start) k lane with
                  | error _ => rw [hStep1] at hWr; simp [Bind.bind, Except.bind] at hWr
                  | ok m1 =>
                      rw [hStep1] at hWr; simp only [Bind.bind, Except.bind] at hWr
                      have hCapAddr : closureCaptureAddress base start =
                          base + headerBytes + 8 * start := by
                        simp [closureCaptureAddress, captureSlotBytes]
                      rw [hCapAddr] at hStep1
                      obtain ⟨hSz1, hOut1, hIn1⟩ := writeClosureCapture_facts hOne hStep1
                      obtain ⟨hSz2, hOut2, hIn2⟩ := ih (start + 1) vs tailLanes m1 m' base hTail hWr
                      have hZipLen : (ks.zip vs).length = ks.length := by
                        have hEqLen : ∀ (idx : Nat) (as : List AbiKind) (bs : List Wasm.Value)
                            (ls : List LaneValue), decodePhysicalLanes idx as bs = .ok ls →
                            bs.length = as.length := by
                          intro idx as
                          induction as generalizing idx with
                          | nil => intro bs ls h; cases bs with | nil => rfl | cons _ _ => simp [decodePhysicalLanes] at h
                          | cons a as ihL =>
                              intro bs ls h; cases bs with
                              | nil => simp [decodePhysicalLanes] at h
                              | cons b bs =>
                                  unfold decodePhysicalLanes at h
                                  cases hO : decodePhysicalLane a b with
                                  | error e => rw [hO] at h; cases e <;> simp [Bind.bind, Except.bind] at h
                                  | ok _ =>
                                      rw [hO] at h; dsimp only at h
                                      cases hT : decodePhysicalLanes (idx + 1) as bs with
                                      | error _ => rw [hT] at h; simp [Bind.bind, Except.bind] at h
                                      | ok tl => simp [ihL _ _ _ hT]
                        simp [List.length_zip, hEqLen _ _ _ _ hTail]
                      refine ⟨hSz2.trans hSz1, fun x hx => ?_, fun mem addr j r hFit hj hr hZeros => ?_⟩
                      · simp only [List.length_cons] at hx
                        rw [hOut2 x (by omega), hOut1 x (by omega)]
                      · simp only [List.zip_cons_cons, writeCaptureSlots, List.length_cons] at hj hFit ⊢
                        cases j with
                        | zero =>
                            rw [Nat.add_zero]
                            rw [hOut2 (base + headerBytes + 8 * start + r) (by omega)]
                            rw [writeCaptureSlots_outside (by rw [hZipLen]; omega) (by rw [hZipLen]; omega)]
                            refine hIn1 mem addr start r (by omega) hr (fun hNarrow hGe4 => ?_)
                            have hZ0 := hZeros 0 (by simp) (by simpa using hNarrow) (r - 4) (by omega)
                            rw [show start + 0 = start by omega,
                              show addr + headerBytes + 8 * start + 4 + (r - 4) =
                              addr + headerBytes + 8 * start + r by omega] at hZ0
                            exact hZ0
                        | succ j =>
                            have hStep := hIn2 (writeCaptureSlot mem addr start k v) addr j r
                              (by omega) (by omega) hr (fun i hi hN u hu => by
                                rw [writeCaptureSlot_outside (by omega) (by omega)]
                                have hZi := hZeros (i + 1) (by simp; omega) (by simpa using hN) u hu
                                rwa [show start + (i + 1) = start + 1 + i by omega] at hZi)
                            rwa [show start + 1 + j = start + (j + 1) by omega] at hStep

private theorem decodePhysicalLanes_lengths :
    ∀ (idx : Nat) (ks : List AbiKind) (args : List Wasm.Value) (lanes : List LaneValue),
      decodePhysicalLanes idx ks args = .ok lanes →
      args.length = ks.length ∧ lanes.length = ks.length := by
  intro idx ks
  induction ks generalizing idx with
  | nil =>
      intro args lanes h
      cases args with
      | nil => cases h; exact ⟨rfl, rfl⟩
      | cons _ _ => simp [decodePhysicalLanes] at h
  | cons k ks ih =>
      intro args lanes h
      cases args with
      | nil => simp [decodePhysicalLanes] at h
      | cons v vs =>
          unfold decodePhysicalLanes at h
          cases hO : decodePhysicalLane k v with
          | error e => rw [hO] at h; cases e <;> simp [Bind.bind, Except.bind] at h
          | ok lane =>
              rw [hO] at h; dsimp only at h
              cases hT : decodePhysicalLanes (idx + 1) ks vs with
              | error _ => rw [hT] at h; simp [Bind.bind, Except.bind] at h
              | ok tl =>
                  rw [hT] at h
                  simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
                  subst lanes
                  obtain ⟨h1, h2⟩ := ih (idx + 1) vs tl hT
                  simp [h1, h2]

private theorem allocateClosure_facts
    {s0 s1 : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Lean.Name}
    {arity targetId descriptorId : Nat} {fields : Array AbiKind}
    {args : List Wasm.Value} {lanes : List LaneValue} {w : Word32}
    (hDec : decodePhysicalLanes 0 fields.toList args = .ok lanes)
    (hTarget : dispatch.resolve? function = some targetId)
    (hDesc : descriptors.resolve? fields = some descriptorId)
    (hInv : s0.FrontierInvariant)
    (hAlloc : allocateClosure s0 dispatch descriptors function arity fields lanes.toArray =
      .ok (s1, w)) :
    let layout := ClosureLayout.ofCaptures fields
    w.value = s0.heapCursor ∧
    s1.heapCursor = s0.heapCursor + layout.allocationBytes ∧
    s1.memory.size = (s0.memory.growToFit (s0.heapCursor + layout.allocationBytes)).size ∧
    s0.heapCursor + layout.allocationBytes ≤ s1.memory.size ∧
    s0.heapCursor + layout.allocationBytes ≤ wordModulus ∧
    s1.FrontierInvariant ∧
    (∀ x, x < s0.heapCursor → s1.memory[x]? = s0.memory[x]?) ∧
    (∀ x, s0.heapCursor + layout.allocationBytes ≤ x → x < s1.memory.size →
      s1.memory[x]? = some 0) ∧
    (∀ off, off < layout.allocationBytes →
      ∀ (mem : Wasm.Mem) (addr : Nat),
        addr + layout.allocationBytes ≤ UInt32.size →
        s1.memory[s0.heapCursor + off]? =
          some ((writeClosureBlock mem addr targetId arity descriptorId fields args).bytes
            (addr + off))) := by
  intro layout
  dsimp only [layout]
  have hBytesEq := closureLayout_bytes fields
  have hMod : (ClosureLayout.ofCaptures fields).allocationBytes % 8 = 0 := by
    rw [hBytesEq]; unfold headerBytes; omega
  have hAlignCursor : align8 s0.heapCursor = s0.heapCursor :=
    align8_eq_of_mod_eq_zero s0.heapCursor hInv.cursorAligned
  have hAlignBytes : align8 (headerBytes + ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes)) =
      (ClosureLayout.ofCaptures fields).allocationBytes := by
    rw [Nat.add_sub_of_le (by omega)]
    exact align8_eq_of_mod_eq_zero _ hMod
  have hAlignAlloc : align8 (ClosureLayout.ofCaptures fields).allocationBytes =
      (ClosureLayout.ofCaptures fields).allocationBytes :=
    align8_eq_of_mod_eq_zero _ hMod
  obtain ⟨hArgsLen, hLanesLen⟩ := decodePhysicalLanes_lengths 0 fields.toList args lanes hDec
  simp only [Array.length_toList] at hArgsLen hLanesLen
  unfold allocateClosure at hAlloc
  have hSzEq : fields.size = lanes.toArray.size := by simp [hLanesLen]
  simp only [hSzEq, ↓reduceIte, Bind.bind, Except.bind] at hAlloc
  by_cases hLtArity : lanes.length < arity
  · have hLtArr : lanes.toArray.size < arity := by simpa using hLtArity
    simp only [hLtArr, ↓reduceIte] at hAlloc
    unfold closureTargetId closureDescriptorId at hAlloc
    rw [hTarget, hDesc] at hAlloc
    dsimp only at hAlloc
    cases hT : uint32Field "closure target id" targetId with
    | error _ => rw [hT] at hAlloc; cases hAlloc
    | ok wT =>
        rw [hT] at hAlloc; dsimp only at hAlloc
        cases hD : uint32Field "closure capture descriptor id" descriptorId with
        | error _ => rw [hD] at hAlloc; cases hAlloc
        | ok wD =>
            rw [hD] at hAlloc; dsimp only at hAlloc
            cases hA : uint32Field "closure arity" arity with
            | error _ => rw [hA] at hAlloc; cases hAlloc
            | ok wA =>
                rw [hA] at hAlloc; dsimp only at hAlloc
                cases hF : uint32Field "closure fixed count" lanes.toArray.size with
                | error _ => rw [hF] at hAlloc; cases hAlloc
                | ok wF =>
                    rw [hF] at hAlloc; dsimp only at hAlloc
                    have hTEq : wT = UInt32.ofNat targetId := by
                      unfold uint32Field at hT; split at hT <;> cases hT; rfl
                    have hDEq : wD = UInt32.ofNat descriptorId := by
                      unfold uint32Field at hD; split at hD <;> cases hD; rfl
                    have hAEq : wA = UInt32.ofNat arity := by
                      unfold uint32Field at hA; split at hA <;> cases hA; rfl
                    have hFEq : wF = UInt32.ofNat fields.size := by
                      unfold uint32Field at hF; split at hF <;> cases hF; simp [hLanesLen]
                    subst hTEq hDEq hAEq hFEq
                    cases hObjAlloc : s0.allocateObject .closure
                        ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false
                        (UInt32.ofNat targetId) (UInt32.ofNat arity)
                        (UInt32.ofNat fields.size) (UInt32.ofNat descriptorId) with
                    | error _ => rw [hObjAlloc] at hAlloc; simp [liftMemory] at hAlloc
                    | ok pair =>
                        rcases pair with ⟨sMid, addrW0⟩
                        rw [hObjAlloc] at hAlloc; simp only [liftMemory] at hAlloc
                        cases hCapWr : sMid.memory.writeClosureCaptures addrW0.value 0
                            (fields.toList.zip lanes.toArray.toList) with
                        | error _ => rw [hCapWr] at hAlloc; simp at hAlloc
                        | ok finalMem =>
                            rw [hCapWr] at hAlloc
                            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
                            rcases hAlloc with ⟨rfl, rfl⟩
                            unfold MemoryState.allocateObject at hObjAlloc
                            rw [hAlignBytes] at hObjAlloc
                            dsimp only at hObjAlloc
                            cases hRaw : s0.allocate (ClosureLayout.ofCaptures fields).allocationBytes with
                            | error _ => rw [hRaw] at hObjAlloc; cases hObjAlloc
                            | ok rawPair =>
                                rcases rawPair with ⟨sRaw, addrW⟩
                                rw [hRaw] at hObjAlloc
                                simp only [Bind.bind, Except.bind] at hObjAlloc
                                cases hHdr : (Header.forAllocation .closure
                                    (ClosureLayout.ofCaptures fields).allocationBytes false
                                    (UInt32.ofNat targetId) (UInt32.ofNat arity)
                                    (UInt32.ofNat fields.size) (UInt32.ofNat descriptorId)).write
                                    sRaw.memory addrW with
                                | error _ => rw [hHdr] at hObjAlloc; cases hObjAlloc
                                | ok hdrMem =>
                                    rw [hHdr] at hObjAlloc
                                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObjAlloc
                                    rcases hObjAlloc with ⟨rfl, rfl⟩
                                    have hPost := MemoryState.allocate_spec s0 sRaw
                                      (ClosureLayout.ofCaptures fields).allocationBytes addrW hRaw
                                    have hAddrEq : addrW.value = s0.heapCursor := by
                                      rw [hPost.addressValue, hAlignCursor]
                                    have hCurEq : sRaw.heapCursor =
                                        s0.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes := by
                                      rw [hPost.cursor, hAlignCursor, hAlignAlloc]
                                    have hRawMemEq : sRaw.memory =
                                        s0.memory.growToFit
                                          (s0.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes) := by
                                      rw [hPost.memory, hAlignCursor, hAlignAlloc]
                                    have hEndInRaw : s0.heapCursor +
                                        (ClosureLayout.ofCaptures fields).allocationBytes ≤ sRaw.memory.size := by
                                      rw [← hAddrEq, ← hAlignAlloc]; exact hPost.endInBounds
                                    have hEndSpace : s0.heapCursor +
                                        (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus := by
                                      rw [← hAddrEq, ← hAlignAlloc]; exact hPost.endWithinAddressSpace
                                    unfold Header.write at hHdr
                                    obtain ⟨hHdrSz, hHdrOut, hHdrIn⟩ := writeUInt32s_facts hHdr
                                    have hLanesList : lanes.toArray.toList = lanes := rfl
                                    rw [hLanesList] at hCapWr
                                    obtain ⟨hCapSz, hCapOut, hCapIn⟩ :=
                                      writeClosureCaptures_facts 0 fields.toList args lanes hdrMem finalMem
                                        addrW.value hDec hCapWr
                                    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add,
                                      Array.length_toList] at hCapOut hCapIn
                                    have hFinalSz : finalMem.size =
                                        (s0.memory.growToFit
                                          (s0.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes)).size := by
                                      rw [hCapSz, hHdrSz, hRawMemEq]
                                    have hRawZero : ∀ x, s0.heapCursor ≤ x → x < sRaw.memory.size →
                                        sRaw.memory[x]? = some 0 := by
                                      intro x hGe hLt
                                      rw [hRawMemEq] at hLt ⊢
                                      rw [growToFit_byte hLt]
                                      split
                                      · next hx => exact hInv.unusedZero x hGe hx
                                      · rfl
                                    have hFinalBelow : ∀ x, x < s0.heapCursor →
                                        finalMem[x]? = s0.memory[x]? := by
                                      intro x hLt
                                      rw [hCapOut x (by rw [hAddrEq]; omega),
                                        hHdrOut x (by rw [hAddrEq]; omega), hRawMemEq]
                                      have hInS0 : x < s0.memory.size := Nat.lt_of_lt_of_le hLt hInv.cursorInBounds
                                      have hInGrow : x < (s0.memory.growToFit
                                          (s0.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes)).size :=
                                        Nat.lt_of_lt_of_le hLt (by rw [← hRawMemEq]; omega)
                                      rw [growToFit_byte hInGrow, ite_eq_left hInS0]
                                    have hFinalAbove : ∀ x,
                                        s0.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes ≤ x →
                                        x < finalMem.size → finalMem[x]? = some 0 := by
                                      intro x hGe hLt
                                      rw [hCapOut x (by rw [hAddrEq]; omega),
                                        hHdrOut x (by rw [hAddrEq]; simp [Header.words, Header.forAllocation]; unfold headerBytes at *; omega)]
                                      exact hRawZero x (by omega) (by rw [← hHdrSz, ← hCapSz]; exact hLt)
                                    have hFinalInv : ({ sRaw with memory := finalMem } : MemoryState).FrontierInvariant := {
                                      cursorAligned := by
                                        rw [hCurEq]
                                        have hCA := hInv.cursorAligned
                                        change (s0.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes) % 8 = 0
                                        change s0.heapCursor % 8 = 0 at hCA
                                        omega
                                      cursorInBounds := by rw [hCurEq, hCapSz, hHdrSz]; exact hEndInRaw
                                      unusedZero := fun x hGe hLt => hFinalAbove x (by rwa [← hCurEq]) hLt }
                                    refine ⟨hAddrEq, hCurEq, hFinalSz, by rw [hCapSz, hHdrSz]; exact hEndInRaw,
                                      hEndSpace, hFinalInv, hFinalBelow, hFinalAbove, ?_⟩
                                    intro off hOff mem addr hAddrFit
                                    have hZipLen : (fields.toList.zip args).length = fields.size := by
                                      simp [List.length_zip, hArgsLen]
                                    by_cases hInHdr : off < headerBytes
                                    · have hJ : off / 4 < 8 := by unfold headerBytes at hInHdr; omega
                                      have hR : off % 4 < 4 := Nat.mod_lt off (by decide)
                                      have hSplit : off = 4 * (off / 4) + off % 4 := (Nat.div_add_mod off 4).symm
                                      rw [hCapOut (s0.heapCursor + off) (by rw [hAddrEq]; omega)]
                                      have hHdrByte := hHdrIn (off / 4)
                                        (by simp [Header.words, Header.forAllocation]; exact hJ) (off % 4) hR
                                      rw [hAddrEq, Nat.add_assoc, ← hSplit] at hHdrByte
                                      rw [hHdrByte]
                                      unfold writeClosureBlock
                                      rw [writeCaptureSlots_outside (addr := addr) (start := 0) (x := addr + off)
                                        (by rw [hZipLen]; omega) (by omega)]
                                      have hWCH := writeClosureHeader_byte
                                        (mem := writeZeroUpperWords mem addr 0 fields.toList)
                                        (addr := addr) (targetId := targetId) (arity := arity)
                                        (fixed := fields.size) (descriptorId := descriptorId)
                                        (bytes := (ClosureLayout.ofCaptures fields).allocationBytes)
                                        (by omega) hJ hR
                                      rw [Nat.add_assoc, ← hSplit] at hWCH
                                      rw [hWCH]
                                    · have hJ : (off - headerBytes) / 8 < fields.size := by omega
                                      have hR : (off - headerBytes) % 8 < 8 := Nat.mod_lt _ (by decide)
                                      let m2 := writeClosureHeader (writeZeroUpperWords mem addr 0 fields.toList)
                                        addr targetId arity fields.size descriptorId
                                        (ClosureLayout.ofCaptures fields).allocationBytes
                                      have hM2Zero : ∀ i (hi : i < fields.size),
                                          (fields.toList[i].valueType = .i32 ∨ fields.toList[i].valueType = .f32) →
                                          ∀ u < 4, m2.bytes (addr + headerBytes + 8 * i + 4 + u) = 0 := by
                                        intro i hi hNarrow u hu
                                        dsimp only [m2]
                                        rw [writeClosureHeader_outside (by omega) (by omega)]
                                        have hWZ := writeZeroUpperWords_upper (mem := mem) (addr := addr)
                                          (start := 0) (ks := fields.toList) (j := i) (r := u)
                                          (by simp; omega) (by simpa using hi) hNarrow hu
                                        simpa using hWZ
                                      have hCByte := hCapIn m2 addr ((off - headerBytes) / 8)
                                        ((off - headerBytes) % 8) (by omega) hJ hR hM2Zero
                                      rw [hAddrEq, show s0.heapCursor + headerBytes +
                                          8 * ((off - headerBytes) / 8) + (off - headerBytes) % 8 =
                                          s0.heapCursor + off by omega,
                                        show addr + headerBytes +
                                          8 * ((off - headerBytes) / 8) + (off - headerBytes) % 8 =
                                          addr + off by omega] at hCByte
                                      exact hCByte
  · simp [hLtArity] at hAlloc

private theorem writeClosureCapture_succeeds {m : LinearMemory} {base : Nat}
    {kind : AbiKind} {val : Wasm.Value} {lane : LaneValue}
    (hDec : decodePhysicalLane kind val = .ok lane)
    (hBnd : base + 8 ≤ m.size) :
    ∃ m', m.writeClosureCapture base kind lane = .ok m' ∧ m'.size = m.size := by
  unfold decodePhysicalLane at hDec
  unfold LinearMemory.writeClosureCapture
  cases hVT : kind.valueType <;> rw [hVT] at hDec
  · cases val with
    | i32 bits =>
        cases hDec
        obtain ⟨m1, h1, hSz1, _⟩ := LinearMemory.writeUInt32_spec m base bits (by omega)
        obtain ⟨m2, h2, hSz2, _⟩ := LinearMemory.writeUInt32_spec m1 (base + 4) 0 (by rw [hSz1]; omega)
        refine ⟨m2, ?_, hSz2.trans hSz1⟩
        dsimp only
        simp [LinearMemory.writeWord32, Word32.ofUInt32, UInt32.ofNat_toNat, h1, h2,
          Bind.bind, Except.bind]
    | _ => cases hDec
  · cases val with
    | i64 bits =>
        cases hDec
        obtain ⟨m1, h1, hSz1, _⟩ := LinearMemory.writeUInt32_spec m base bits.toUInt32 (by omega)
        obtain ⟨m2, h2, hSz2, _⟩ := LinearMemory.writeUInt32_spec m1 (base + 4)
          (bits >>> (32 : UInt64)).toUInt32 (by rw [hSz1]; omega)
        exact ⟨m2, by simp [LinearMemory.writeUInt64, h1, h2, Bind.bind, Except.bind], hSz2.trans hSz1⟩
    | _ => cases hDec
  · cases val with
    | f32 bits =>
        cases hDec
        obtain ⟨m1, h1, hSz1, _⟩ := LinearMemory.writeUInt32_spec m base bits (by omega)
        obtain ⟨m2, h2, hSz2, _⟩ := LinearMemory.writeUInt32_spec m1 (base + 4) 0 (by rw [hSz1]; omega)
        exact ⟨m2, by simp [h1, h2, Bind.bind, Except.bind], hSz2.trans hSz1⟩
    | _ => cases hDec
  · cases val with
    | f64 bits =>
        cases hDec
        obtain ⟨m1, h1, hSz1, _⟩ := LinearMemory.writeUInt32_spec m base bits.toUInt32 (by omega)
        obtain ⟨m2, h2, hSz2, _⟩ := LinearMemory.writeUInt32_spec m1 (base + 4)
          (bits >>> (32 : UInt64)).toUInt32 (by rw [hSz1]; omega)
        exact ⟨m2, by simp [LinearMemory.writeUInt64, h1, h2, Bind.bind, Except.bind], hSz2.trans hSz1⟩
    | _ => cases hDec

private theorem writeClosureCaptures_succeeds :
    ∀ (start : Nat) (ks : List AbiKind) (args : List Wasm.Value) (lanes : List LaneValue)
      (m : LinearMemory) (base : Nat),
      decodePhysicalLanes start ks args = .ok lanes →
      base + headerBytes + 8 * (start + ks.length) ≤ m.size →
      ∃ m', m.writeClosureCaptures base start (ks.zip lanes) = .ok m' ∧ m'.size = m.size := by
  intro start ks
  induction ks generalizing start with
  | nil =>
      intro args lanes m base hDec _
      cases args with
      | nil => cases hDec; exact ⟨m, rfl, rfl⟩
      | cons _ _ => simp [decodePhysicalLanes] at hDec
  | cons k ks ih =>
      intro args lanes m base hDec hBnd
      cases args with
      | nil => simp [decodePhysicalLanes] at hDec
      | cons v vs =>
          unfold decodePhysicalLanes at hDec
          cases hO : decodePhysicalLane k v with
          | error e => rw [hO] at hDec; cases e <;> simp [Bind.bind, Except.bind] at hDec
          | ok lane =>
              rw [hO] at hDec; dsimp only at hDec
              cases hT : decodePhysicalLanes (start + 1) ks vs with
              | error _ => rw [hT] at hDec; simp [Bind.bind, Except.bind] at hDec
              | ok tl =>
                  rw [hT] at hDec
                  simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
                  subst lanes
                  have hCapAddr : closureCaptureAddress base start =
                      base + headerBytes + 8 * start := by
                    simp [closureCaptureAddress, captureSlotBytes]
                  simp only [List.length_cons] at hBnd
                  obtain ⟨m1, h1, hSz1⟩ := writeClosureCapture_succeeds (m := m)
                    (base := closureCaptureAddress base start) hO (by rw [hCapAddr]; omega)
                  obtain ⟨m2, h2, hSz2⟩ := ih (start + 1) vs tl m1 base hT (by rw [hSz1]; omega)
                  exact ⟨m2, by simp [LinearMemory.writeClosureCaptures, h1, h2, Bind.bind, Except.bind],
                    hSz2.trans hSz1⟩

private theorem allocateClosure_succeeds_of_fit
    {s : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Lean.Name}
    {arity targetId descriptorId : Nat} {fields : Array AbiKind}
    {args : List Wasm.Value} {lanes : List LaneValue}
    (hDec : decodePhysicalLanes 0 fields.toList args = .ok lanes)
    (hTarget : dispatch.resolve? function = some targetId)
    (hDesc : descriptors.resolve? fields = some descriptorId)
    (hLtArity : fields.size < arity)
    (hTargetFit : targetId < UInt32.size)
    (hDescFit : descriptorId < UInt32.size)
    (hArityFit : arity < UInt32.size)
    (hFixedFit : fields.size < UInt32.size)
    (hBase : heapBase ≤ s.heapCursor)
    (hAligned : s.heapCursor % target.heapAlignment = 0)
    (hEndFit : s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus) :
    ∃ s' w, allocateClosure s dispatch descriptors function arity fields lanes.toArray = .ok (s', w) := by
  have hBytesEq := closureLayout_bytes fields
  have hMod : (ClosureLayout.ofCaptures fields).allocationBytes % 8 = 0 := by
    rw [hBytesEq]; unfold headerBytes; omega
  have hAlignCur : align8 s.heapCursor = s.heapCursor := align8_eq_of_mod_eq_zero _ hAligned
  have hAlignBytes : align8 (ClosureLayout.ofCaptures fields).allocationBytes =
      (ClosureLayout.ofCaptures fields).allocationBytes :=
    align8_eq_of_mod_eq_zero _ hMod
  have hCurLt : s.heapCursor < wordModulus := by unfold headerBytes at hBytesEq; omega
  let addrW : Word32 := ⟨s.heapCursor, hCurLt⟩
  have hClass : addrW.classify = .heap := by
    unfold Word32.classify addrW
    have hNe0 : s.heapCursor ≠ 0 := by unfold heapBase at hBase; omega
    have hEven : s.heapCursor % 2 ≠ 1 := by change s.heapCursor % 8 = 0 at hAligned; omega
    simp [hNe0, hEven, hAligned]
  let sRaw : MemoryState :=
    { s with
      memory := s.memory.growToFit (s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes)
      heapCursor := s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes }
  have hRaw : s.allocate (ClosureLayout.ofCaptures fields).allocationBytes = .ok (sRaw, addrW) := by
    unfold MemoryState.allocate
    dsimp only [sRaw]
    have hNotLt : ¬ (ClosureLayout.ofCaptures fields).allocationBytes < headerBytes := by omega
    have hNotOver : ¬ wordModulus < s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes := by omega
    simp [hNotLt, hAlignCur, hAlignBytes, hNotOver, Word32.ofNat?, hCurLt, addrW, hClass,
      pure, Except.pure]
  have hGrowGe : s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes ≤
      (s.memory.growToFit (s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes)).size :=
    LinearMemory.growToFit_size_ge s.memory _
  have hWriteU32s : ∀ (m : LinearMemory) (base : Nat) (ws : List UInt32),
      base + 4 * ws.length ≤ m.size →
      ∃ m', m.writeUInt32s base ws = .ok m' ∧ m'.size = m.size := by
    intro m base ws
    induction ws generalizing m base with
    | nil => intro _; exact ⟨m, rfl, rfl⟩
    | cons w ws ih =>
        intro hBnd
        obtain ⟨m1, h1, hSz1, _⟩ := LinearMemory.writeUInt32_spec m base w
          (by simp only [List.length_cons] at hBnd; omega)
        obtain ⟨m2, h2, hSz2⟩ := ih m1 (base + 4)
          (by simp only [List.length_cons] at hBnd; rw [hSz1]; omega)
        exact ⟨m2, by simp [LinearMemory.writeUInt32s, h1, h2, Bind.bind, Except.bind], hSz2.trans hSz1⟩
  obtain ⟨hdrMem, hHdrWr, hHdrSz⟩ := hWriteU32s
    (s.memory.growToFit (s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes)) addrW.value
    (Header.forAllocation .closure (ClosureLayout.ofCaptures fields).allocationBytes false
      (UInt32.ofNat targetId) (UInt32.ofNat arity)
      (UInt32.ofNat fields.size) (UInt32.ofNat descriptorId)).words
    (by simp [Header.words, Header.forAllocation, addrW]; unfold headerBytes at *; omega)
  obtain ⟨finalMem, hCapWr, _⟩ := writeClosureCaptures_succeeds 0 fields.toList args lanes hdrMem addrW.value
    hDec (by rw [hHdrSz]; simp [addrW]; omega)
  obtain ⟨_, hLanesLen⟩ := decodePhysicalLanes_lengths 0 fields.toList args lanes hDec
  simp only [Array.length_toList] at hLanesLen
  let sHdr : MemoryState :=
    { s with
      memory := hdrMem
      heapCursor := s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes }
  have hObjAlloc : s.allocateObject .closure
      ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false
      (UInt32.ofNat targetId) (UInt32.ofNat arity)
      (UInt32.ofNat fields.size) (UInt32.ofNat descriptorId) = .ok (sHdr, addrW) := by
    unfold MemoryState.allocateObject Header.write
    rw [Nat.add_sub_of_le (by omega), hAlignBytes]
    dsimp only
    rw [hRaw]
    simp only [Bind.bind, Except.bind, pure, Except.pure, sRaw, sHdr]
    rw [hHdrWr]
  have hCapWr' : hdrMem.writeClosureCaptures addrW.value 0
      (fields.toList.zip lanes.toArray.toList) = .ok finalMem := hCapWr
  let sFinal : MemoryState :=
    { s with
      memory := finalMem
      heapCursor := s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes }
  refine ⟨sFinal, addrW, ?_⟩
  unfold allocateClosure closureTargetId closureDescriptorId
  have hSzEq : fields.size = lanes.toArray.size := by simp [hLanesLen]
  have hLtA : lanes.toArray.size < arity := by simpa [hLanesLen] using hLtArity
  have hFF : lanes.toArray.size < UInt32.size := by simpa [hLanesLen] using hFixedFit
  have hU32F : UInt32.ofNat lanes.toArray.size = UInt32.ofNat fields.size := by simp [hLanesLen]
  simp only [hSzEq, ↓reduceIte, hLtA, hTarget, hDesc, uint32Field, hTargetFit, hDescFit, hArityFit,
    hFF, hU32F, hObjAlloc, liftMemory, sHdr, hCapWr', Bind.bind, Except.bind, pure, Except.pure, sFinal]

private theorem allocateClosure_extract_metadata
    {s s' : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Lean.Name}
    {arity targetId descriptorId : Nat} {fields : Array AbiKind}
    {lanes : List LaneValue} {w : Word32}
    (hTarget : dispatch.resolve? function = some targetId)
    (hDesc : descriptors.resolve? fields = some descriptorId)
    (hLanesLen : lanes.length = fields.size)
    (hAlloc : allocateClosure s dispatch descriptors function arity fields lanes.toArray = .ok (s', w)) :
    fields.size < arity ∧ targetId < UInt32.size ∧ descriptorId < UInt32.size ∧
    arity < UInt32.size ∧ fields.size < UInt32.size := by
  unfold allocateClosure closureTargetId closureDescriptorId at hAlloc
  have hSzEq : fields.size = lanes.toArray.size := by simp [hLanesLen]
  simp only [hSzEq, ↓reduceIte, Bind.bind, Except.bind] at hAlloc
  by_cases hLt : lanes.length < arity
  · have hLtArr : lanes.toArray.size < arity := by simpa using hLt
    simp only [hLtArr, ↓reduceIte, hTarget, hDesc] at hAlloc
    cases hT : uint32Field "closure target id" targetId with
    | error _ => rw [hT] at hAlloc; cases hAlloc
    | ok _ =>
        rw [hT] at hAlloc; dsimp only at hAlloc
        cases hD : uint32Field "closure capture descriptor id" descriptorId with
        | error _ => rw [hD] at hAlloc; cases hAlloc
        | ok _ =>
            rw [hD] at hAlloc; dsimp only at hAlloc
            cases hA : uint32Field "closure arity" arity with
            | error _ => rw [hA] at hAlloc; cases hAlloc
            | ok _ =>
                rw [hA] at hAlloc; dsimp only at hAlloc
                cases hF : uint32Field "closure fixed count" lanes.toArray.size with
                | error _ => rw [hF] at hAlloc; cases hAlloc
                | ok _ =>
                    have hT' : targetId < UInt32.size := by unfold uint32Field at hT; split at hT <;> cases hT; assumption
                    have hD' : descriptorId < UInt32.size := by unfold uint32Field at hD; split at hD <;> cases hD; assumption
                    have hA' : arity < UInt32.size := by unfold uint32Field at hA; split at hA <;> cases hA; assumption
                    have hF' : fields.size < UInt32.size := by
                      unfold uint32Field at hF; split at hF
                      · next h => simpa [hLanesLen] using h
                      · cases hF
                    exact ⟨by simpa [hLanesLen] using hLt, hT', hD', hA', hF'⟩
  · simp [hLt] at hAlloc

private theorem allocateClosure_addr
    {s s' : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Lean.Name}
    {arity : Nat} {fields : Array AbiKind} {lanes : List LaneValue} {w : Word32}
    (hAligned : s.heapCursor % target.heapAlignment = 0)
    (hAlloc : allocateClosure s dispatch descriptors function arity fields lanes.toArray = .ok (s', w)) :
    w.value = s.heapCursor ∧
    s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus := by
  have hBytesEq := closureLayout_bytes fields
  have hMod : (ClosureLayout.ofCaptures fields).allocationBytes % 8 = 0 := by
    rw [hBytesEq]; unfold headerBytes; omega
  have hAlignCur : align8 s.heapCursor = s.heapCursor := align8_eq_of_mod_eq_zero _ hAligned
  have hAlignBytes : align8 (headerBytes + ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes)) =
      (ClosureLayout.ofCaptures fields).allocationBytes := by
    rw [Nat.add_sub_of_le (by omega)]; exact align8_eq_of_mod_eq_zero _ hMod
  have hAlignAlloc : align8 (ClosureLayout.ofCaptures fields).allocationBytes =
      (ClosureLayout.ofCaptures fields).allocationBytes :=
    align8_eq_of_mod_eq_zero _ hMod
  unfold allocateClosure at hAlloc
  by_cases hSz : fields.size = lanes.length
  · have hSzArr : fields.size = lanes.toArray.size := by simpa using hSz
    simp only [hSzArr, ↓reduceIte, Bind.bind, Except.bind] at hAlloc
    by_cases hLt : lanes.length < arity
    · have hLtArr : lanes.toArray.size < arity := by simpa using hLt
      simp only [hLtArr, ↓reduceIte] at hAlloc
      cases hT : closureTargetId dispatch function with
      | error _ => rw [hT] at hAlloc; cases hAlloc
      | ok wT =>
          rw [hT] at hAlloc
          cases hD : closureDescriptorId descriptors fields with
          | error _ => rw [hD] at hAlloc; cases hAlloc
          | ok wD =>
              rw [hD] at hAlloc
              cases hA : uint32Field "closure arity" arity with
              | error _ => rw [hA] at hAlloc; cases hAlloc
              | ok wA =>
                  rw [hA] at hAlloc
                  cases hF : uint32Field "closure fixed count" lanes.toArray.size with
                  | error _ => rw [hF] at hAlloc; cases hAlloc
                  | ok wF =>
                      rw [hF] at hAlloc
                      dsimp only at hAlloc
                      cases hObjAlloc : s.allocateObject .closure
                          ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false
                          wT wA wF wD with
                      | error _ => rw [hObjAlloc] at hAlloc; simp [liftMemory] at hAlloc
                      | ok pair =>
                          rcases pair with ⟨sMid, addrW0⟩
                          rw [hObjAlloc] at hAlloc; simp only [liftMemory] at hAlloc
                          cases hCapWr : sMid.memory.writeClosureCaptures addrW0.value 0
                              (fields.toList.zip lanes.toArray.toList) with
                          | error _ => rw [hCapWr] at hAlloc; simp at hAlloc
                          | ok finalMem =>
                              rw [hCapWr] at hAlloc
                              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
                              rcases hAlloc with ⟨rfl, rfl⟩
                              unfold MemoryState.allocateObject at hObjAlloc
                              rw [hAlignBytes] at hObjAlloc
                              dsimp only at hObjAlloc
                              cases hRaw : s.allocate (ClosureLayout.ofCaptures fields).allocationBytes with
                              | error _ => rw [hRaw] at hObjAlloc; cases hObjAlloc
                              | ok rawPair =>
                                  rcases rawPair with ⟨sRaw, addrW⟩
                                  rw [hRaw] at hObjAlloc
                                  simp only [Bind.bind, Except.bind] at hObjAlloc
                                  cases hHdr : (Header.forAllocation .closure
                                      (ClosureLayout.ofCaptures fields).allocationBytes false
                                      wT wA wF wD).write sRaw.memory addrW with
                                  | error _ => rw [hHdr] at hObjAlloc; cases hObjAlloc
                                  | ok hdrMem =>
                                      rw [hHdr] at hObjAlloc
                                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObjAlloc
                                      rcases hObjAlloc with ⟨rfl, rfl⟩
                                      have hPost := MemoryState.allocate_spec s sRaw
                                        (ClosureLayout.ofCaptures fields).allocationBytes addrW hRaw
                                      have hAddrEq : addrW.value = s.heapCursor := by
                                        rw [hPost.addressValue, hAlignCur]
                                      exact ⟨hAddrEq, by
                                        rw [← hAddrEq, ← hAlignAlloc]; exact hPost.endWithinAddressSpace⟩
    · simp [hLt] at hAlloc
  · simp [hSz, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hAlloc

private theorem allocateClosure_oom_extract
    {s : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Lean.Name}
    {arity targetId descriptorId reqEnd : Nat} {fields : Array AbiKind}
    {args : List Wasm.Value} {lanes : List LaneValue}
    (hDec : decodePhysicalLanes 0 fields.toList args = .ok lanes)
    (hTarget : dispatch.resolve? function = some targetId)
    (hDesc : descriptors.resolve? fields = some descriptorId)
    (hBase : heapBase ≤ s.heapCursor)
    (hAligned : s.heapCursor % target.heapAlignment = 0)
    (hErr : allocateClosure s dispatch descriptors function arity fields lanes.toArray =
      .error (.target (.addressSpaceExhausted reqEnd))) :
    fields.size < arity ∧ targetId < UInt32.size ∧ descriptorId < UInt32.size ∧
    arity < UInt32.size ∧ fields.size < UInt32.size ∧
    UInt32.size ≤ s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes := by
  obtain ⟨_, hLanesLen⟩ := decodePhysicalLanes_lengths 0 fields.toList args lanes hDec
  simp only [Array.length_toList] at hLanesLen
  unfold allocateClosure closureTargetId closureDescriptorId at hErr
  have hSzEq : fields.size = lanes.toArray.size := by simp [hLanesLen]
  simp only [hSzEq, ↓reduceIte, Bind.bind, Except.bind] at hErr
  by_cases hLt : lanes.length < arity
  · have hLtArr : lanes.toArray.size < arity := by simpa using hLt
    simp only [hLtArr, ↓reduceIte, hTarget, hDesc] at hErr
    by_cases hT : targetId < UInt32.size
    · simp only [uint32Field, hT, ↓reduceIte] at hErr
      by_cases hD : descriptorId < UInt32.size
      · simp only [hD, ↓reduceIte] at hErr
        by_cases hA : arity < UInt32.size
        · simp only [hA, ↓reduceIte] at hErr
          by_cases hF : fields.size < UInt32.size
          · have hLt' : fields.size < arity := by simpa [hLanesLen] using hLt
            refine ⟨hLt', hT, hD, hA, hF, ?_⟩
            by_contra hFit
            have hEndFit : s.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus := by
              unfold UInt32.size wordModulus at *; omega
            obtain ⟨_, _, hOk⟩ := allocateClosure_succeeds_of_fit hDec hTarget hDesc
              hLt' hT hD hA hF hBase hAligned hEndFit
            have hFArr : lanes.toArray.size < UInt32.size := by simpa [hLanesLen] using hF
            unfold allocateClosure closureTargetId closureDescriptorId at hOk
            simp only [hSzEq, ↓reduceIte, hLtArr, hTarget, hDesc, uint32Field, hT, hD, hA, hFArr,
              Bind.bind, Except.bind] at hOk
            simp only [hFArr, ↓reduceIte] at hErr
            rw [hOk] at hErr; cases hErr
          · have hNotF : ¬ lanes.length < UInt32.size := by omega
            simp [hNotF] at hErr
        · simp [hA] at hErr
      · simp [hD] at hErr
    · simp [uint32Field, hT] at hErr
  · simp [hLt, throw, throwThe, MonadExceptOf.throw] at hErr

private theorem allocateClosure_error_not_hostExhausted
    {s : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Lean.Name}
    {arity : Nat} {fields : Array AbiKind} {lanes : Array LaneValue}
    {w : Fir.Compiler.ExhaustionWitness}
    (hErr : allocateClosure s dispatch descriptors function arity fields lanes =
      .error (.hostExhausted w)) : False := by
  unfold allocateClosure closureTargetId closureDescriptorId at hErr
  by_cases h1 : fields.size = lanes.size
  · simp only [h1, ↓reduceIte, Bind.bind, Except.bind] at hErr
    by_cases h2 : lanes.size < arity
    · simp only [h2, ↓reduceIte] at hErr
      cases hT : dispatch.resolve? function with
      | none => rw [hT] at hErr; simp [throw, throwThe, MonadExceptOf.throw] at hErr
      | some tid =>
          rw [hT] at hErr; dsimp only at hErr
          by_cases hWT : tid < UInt32.size
          · simp only [uint32Field, hWT, ↓reduceIte] at hErr
            cases hD : descriptors.resolve? fields with
            | none => rw [hD] at hErr; simp [throw, throwThe, MonadExceptOf.throw] at hErr
            | some did =>
                rw [hD] at hErr; dsimp only at hErr
                by_cases hWD : did < UInt32.size
                · simp only [hWD, ↓reduceIte] at hErr
                  by_cases hWA : arity < UInt32.size
                  · simp only [hWA, ↓reduceIte] at hErr
                    by_cases hWF : lanes.size < UInt32.size
                    · simp only [hWF, ↓reduceIte] at hErr
                      cases hObj : s.allocateObject .closure
                          ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false
                          (UInt32.ofNat tid) (UInt32.ofNat arity)
                          (UInt32.ofNat lanes.size) (UInt32.ofNat did) with
                      | error me =>
                          rw [hObj] at hErr
                          cases me <;> simp [liftMemory, ConcreteError.ofMemory] at hErr
                      | ok pair =>
                          rw [hObj] at hErr; simp only [liftMemory] at hErr
                          cases hW : pair.1.memory.writeClosureCaptures pair.2.value 0
                              (fields.toList.zip lanes.toList) with
                          | error me =>
                              rw [hW] at hErr
                              cases me <;> simp [ConcreteError.ofMemory] at hErr
                          | ok _ => rw [hW] at hErr; simp [pure, Except.pure] at hErr
                    · simp [hWF] at hErr
                  · simp [hWA] at hErr
                · simp [hWD] at hErr
          · simp [uint32Field, hWT] at hErr
    · simp [h2, throw, throwThe, MonadExceptOf.throw] at hErr
  · simp [h1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hErr

/-! ## 6. `StoreView` execution theorems (`partialApply_storeView_runs`, `partialApply_storeView_oom`) -/

/-- Main guarded `StoreView` theorem for `ResidentClosureAllocation.partialApplicationFunction`:
when `partialApplyReuse` returns `vs` and `a'` from a `StoreView`-related pair `(a, b)`,
the emitted helper called with pushed `(targetId, arity)` either returns `vs` restoring
`StoreView start g a' final`, `ZeroTail final`, `FrontierInvariant`, page alignment,
`releasedAbove`, and `final.mem.pages ≤ final.memoryCap n 0`, or traps in
`setFrontierStore b g oomFrontierMark` on OOM. In the latter case either the
host cursor reached the 32-bit bound or the target memory cap differs from 65536 pages. -/
theorem partialApply_storeView_runs_of_invocations {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat}
    {start g ordinal i allocFnIdx arity fixed targetId descriptorId : Nat}
    {function : Lean.Name} {fields : Array AbiKind} {result : AbiKind}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hReleasedStart : ∀ blk ∈ a.host.runtime.heap.released, start ≤ blk.address.value)
    (hInvS : a.host.runtime.heap.FrontierInvariant)
    (hPageAligned : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZeroAbove : ZeroTail b)
    (hCap : b.mem.pages ≤ b.memoryCap n 0)
    (memory32 : n.memIs64 = false)
    (hTarget : a.host.closureDispatch.resolve? function = some targetId)
    (hDescHost : a.host.closureDescriptors.resolve? fields = some descriptorId)
    (hDescEmit : descriptorIndices.get? fields = some descriptorId)
    (emitted : partialApplicationFunction descriptorIndices ordinal fields result = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some gFn)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (ran : partialApplyReuse function arity fixed fields a args = .Return vs a') :
    TerminatesWith {} n i b
      (.i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse ++ tail)
      (fun final values => values = vs ++ tail ∧
        StoreView start g a' final ∧
        start ≤ a'.host.runtime.heap.heapCursor ∧
        (∀ blk ∈ a'.host.runtime.heap.released, start ≤ blk.address.value) ∧
        a'.host.runtime.heap.FrontierInvariant ∧
        a'.host.runtime.heap.memory.size % wasmPageBytes = 0 ∧
        ZeroTail final ∧
        final.mem.pages ≤ final.memoryCap n 0 ∧
        final = { b with mem := final.mem, globals := final.globals } ∧
        final.globals.globals.length = b.globals.globals.length ∧
        (∀ j, j ≠ g → final.globals.globals[j]? = b.globals.globals[j]?) ∧
        (∀ x, heapBase ≤ x → x < start → final.mem.bytes x = b.mem.bytes x)) ∨
      (∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n i b
          (.i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
        ¬ (a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) := by
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hStartBase hStartLe
  unfold partialApplyReuse at ran
  dsimp only at ran
  by_cases hArity : args.length = fixed
  · simp only [hArity, ↓reduceIte] at ran
    cases hDec : decodePhysicalLanes 0 fields.toList args with
    | error _ => rw [hDec] at ran; simp [trap] at ran
    | ok lanes =>
        rw [hDec] at ran
        dsimp only at ran
        obtain ⟨hArgsLen, hLanesLen⟩ := decodePhysicalLanes_lengths 0 fields.toList args lanes hDec
        simp only [Array.length_toList] at hArgsLen hLanesLen
        obtain ⟨descIdx', _, hDesc', hDescFit, hFixedFit, hAllocFit, hP, hR, hL, _⟩ :=
          partialApply_shape emitted
        have hDescEq : descIdx' = descriptorId := Option.some.inj (hDesc'.symm.trans hDescEmit)
        subst descIdx'
        have hBytesEq := closureLayout_bytes fields
        have hMod : (ClosureLayout.ofCaptures fields).allocationBytes % 8 = 0 := by
          rw [hBytesEq]; unfold headerBytes; omega
        obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
          FirTalos.Correctness.function_preserves_signature adapted
        have hBody : gFn.body = closureAllocProgram allocFnIdx fields (UInt32.ofNat descriptorId) ++
            FirTalos.functionTerminal sm f :=
          adapted_body_eq adapted (partialApply_body_adapted emitted hDescEmit callAlloc)
        have hParams : gFn.params.length = fields.size + 2 := by rw [paramsEq, hP]; simp
        have hLocals : gFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
        have hResults : gFn.results.length = 1 := by rw [resultsEq, hR]; rfl
        let fullRev : List Value :=
          .i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse
        have hFullRevLen : fullRev.length = fields.size + 2 := by simp [fullRev, hArgsLen]
        have hFullRev : fullRev.reverse =
            args ++ [.i32 (UInt32.ofNat targetId), .i32 (UInt32.ofNat arity)] := by
          simp [fullRev, List.reverse_cons]
        have hTakeArgs : ((fullRev ++ tail).take gFn.numParams).reverse =
            args ++ [.i32 (UInt32.ofNat targetId), .i32 (UInt32.ofNat arity)] := by
          rw [Wasm.Function.numParams, hParams, ← hFullRevLen, List.take_left, hFullRev]
        have hDropArgs : (fullRev ++ tail).drop gFn.numParams = tail := by
          rw [Wasm.Function.numParams, hParams, ← hFullRevLen, List.drop_left]
        have hStackEq : .i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse ++ tail =
            fullRev ++ tail := rfl
        rw [hStackEq]
        have hHere := atFrontier_of_storeView sv hBase
        unfold allocStep allocateIn at ran
        simp only [clearFailure] at ran
        cases hInit : allocateClosure .initial a.host.closureDispatch a.host.closureDescriptors
            function arity fields lanes.toArray with
        | error _ =>
            rw [hInit] at ran; dsimp only at ran
            cases hBump : allocateClosure a.host.runtime.heap a.host.closureDispatch
                a.host.closureDescriptors function arity fields lanes.toArray with
            | error _ => rw [hBump] at ran; simp [Except.map, trap] at ran
            | ok pair =>
                obtain ⟨hLtA, hTgtF, hDF, hAF, hFF⟩ :=
                  allocateClosure_extract_metadata hTarget hDescHost hLanesLen hBump
                obtain ⟨_, hEndSpace⟩ := allocateClosure_addr hHere.aligned hBump
                have hInitLe : MemoryState.initial.heapCursor +
                    (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus := by
                  change 1024 + (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus
                  unfold heapBase at hBase; omega
                obtain ⟨_, _, hInitOk⟩ := allocateClosure_succeeds_of_fit hDec hTarget hDescHost
                  hLtA hTgtF hDF hAF hFF (by decide) (by decide) hInitLe
                rw [hInitOk] at hInit; cases hInit
        | ok initPair =>
            rcases initPair with ⟨tInit, aInit⟩
            rw [hInit] at ran; dsimp only at ran
            obtain ⟨hInitAddr, hInitCur, _, hInitEndIn, _, _, _, _, hInitByte⟩ :=
              allocateClosure_facts hDec hTarget hDescHost
                memoryState_initial_frontierInvariant hInit
            have hDiff : tInit.heapCursor - MemoryState.initial.heapCursor =
                (ClosureLayout.ofCaptures fields).allocationBytes := by
              rw [hInitCur]; omega
            rw [hDiff] at ran
            cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
                (ClosureLayout.ofCaptures fields).allocationBytes with
            | some pair =>
                -- Reuse path!
                rcases pair with ⟨blk, rest⟩
                rw [hTake] at ran
                cases ran
                left
                obtain ⟨place, value, hPlace, hBlkBytes, hBlkBase, hBlkLim, _, _, hLists1, hAllocRuns⟩ :=
                  allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound hTake
                obtain ⟨before, after, hBlocksEq, hRestEq, _, _⟩ := takeExact_split hTake
                have hBlkMem : blk ∈ a.host.runtime.heap.released := by simp [hBlocksEq]
                have hBlkStart : start ≤ blk.address.value := hReleasedStart blk hBlkMem
                have hFits := sv.lists.fits
                let mem1 := b.mem.write32 place value
                let mem2 := writeClosureBlock mem1 blk.address.value targetId arity descriptorId
                  fields args
                have hSV2 : StoreView start g
                    (setHeap a (a.host.runtime.heap.moveTo tInit aInit blk) rest)
                    { b with mem := mem2 } :=
                  storeView_after_block_reuse sv hStartBase hBlkStart hTake hPlace hLists1
                    (by simp [mem2, mem1, Wasm.Mem.write32])
                    (fun x hOut => writeClosureBlock_outside hArgsLen (by omega) hOut)
                    (by rw [hInitAddr]; exact hInitEndIn)
                    (fun off hOff => by
                      rw [hInitAddr]
                      exact hInitByte off hOff mem1 blk.address.value (by omega))
                have hRelStart2 : ∀ y ∈ rest, start ≤ y.address.value := by
                  intro y hy
                  apply hReleasedStart y
                  rw [hBlocksEq]; rw [hRestEq, List.mem_append] at hy
                  rcases hy with hy | hy <;> simp [hy]
                have hCurPages : a.host.runtime.heap.heapCursor ≤ b.mem.pages * 65536 := hHere.inside
                have hInv2 : ({ a.host.runtime.heap.moveTo tInit aInit blk with released := rest } :
                    MemoryState).FrontierInvariant := {
                  cursorAligned := hInvS.cursorAligned
                  cursorInBounds := by simpa [MemoryState.moveTo] using hInvS.cursorInBounds
                  unusedZero := fun x hGe hLt => by
                    simp only [MemoryState.moveTo, LinearMemory.paste_size] at hGe hLt ⊢
                    rw [LinearMemory.paste_other _ _ (by
                      simp only [Array.size_extract, hBlkBytes, hInitAddr,
                        Nat.min_eq_left hInitEndIn]
                      omega)]
                    exact hInvS.unusedZero x hGe hLt }
                have hZeroAbove2 : ZeroTail { b with mem := mem2 } := by
                  intro x hGe
                  have hPagesEq : mem2.pages = b.mem.pages := by simp [mem2, mem1, Wasm.Mem.write32]
                  have hGeB : b.mem.pages * wasmPageBytes ≤ x := by rwa [← hPagesEq]
                  have hOutBlk : mem2.bytes x = mem1.bytes x :=
                    writeClosureBlock_outside hArgsLen (by omega)
                      (by unfold wasmPageBytes at hGeB; omega)
                  have hPlaceLt : place.toNat + 4 ≤ a.host.runtime.heap.heapCursor := by
                    rcases hPlace with rfl | ⟨y, hy, rfl⟩
                    · have hSL := slot_lt (ClosureLayout.ofCaptures fields).allocationBytes
                      have hEnt := entry_toNat hSL
                      unfold heapBase at hBase; omega
                    · have hYMem : y ∈ a.host.runtime.heap.released := by
                        rw [hBlocksEq]; rw [hRestEq, List.mem_append] at hy
                        rcases hy with hy | hy <;> simp [hy]
                      have hYDead := sv.lists.dead y hYMem
                      have hYLeast := sv.lists.least y hYMem
                      have hYLim := hYDead.limit
                      have hAux3 : headerAux3Offset = 28 := rfl
                      have hHeader : headerBytes = 32 := rfl
                      have hLink : (linkAt y).toNat = y.address.value + headerAux3Offset := by
                        unfold linkAt; exact UInt32.toNat_ofNat_of_lt' (by unfold leastReusable at hYLeast; omega)
                      rw [hLink]; unfold leastReusable at hYLeast; omega
                  have hOutPlace : mem1.bytes x = b.mem.bytes x :=
                    mem_write32_byte_outside (by unfold wasmPageBytes at hGeB; omega)
                  rw [hOutBlk, hOutPlace]
                  exact hZeroAbove x hGeB
                have hReport2 : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x :=
                  reportBytes_after_block_reuse hStartBase hBlkStart hPlace hRelStart2
                    (fun y hy => (hLists1.dead y hy).limit) (fun y hy => hLists1.least y hy)
                    hFits (fun x hOut => writeClosureBlock_outside hArgsLen (by omega) hOut)
                apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
                rw [hBody]
                simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, closureAllocProgram,
                  List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_const_cons]
                refine Wasm.wp_call_tw hAllocRuns ?_
                rintro st' vs' ⟨rfl, rfl⟩
                refine wp_partialApply_after_alloc hDec hArgsLen hAllocFit (by omega)
                  (by simp [Wasm.Mem.write32]; unfold wasmPageBytes; omega) ?_
                simp only [FirTalos.Correctness.FunctionBodyPost, hResults, hDropArgs,
                  List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
                refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, hZeroAbove2, ?_, trivial, trivial, fun _ _ => trivial, hReport2⟩
                · simpa [setHeap, replaceHeap, clearFailure] using hSV2
                · simpa [setHeap, replaceHeap, clearFailure, MemoryState.moveTo] using hStartLe
                · simpa [setHeap, replaceHeap, clearFailure] using hRelStart2
                · simpa [setHeap, replaceHeap, clearFailure] using hInv2
                · simpa [setHeap, replaceHeap, clearFailure, MemoryState.moveTo,
                    LinearMemory.paste_size] using hPageAligned
                · simpa [mem2, mem1, Wasm.Mem.write32, Wasm.Store.memoryCap] using hCap
            | none =>
                -- Bump or OOM path!
                rw [hTake] at ran
                cases hBump : allocateClosure a.host.runtime.heap a.host.closureDispatch
                    a.host.closureDescriptors function arity fields lanes.toArray with
                | error _ => rw [hBump] at ran; simp [Except.map, trap] at ran
                | ok pair =>
                    rcases pair with ⟨s', w⟩
                    rw [hBump] at ran; simp only [Except.map] at ran
                    cases ran
                    obtain ⟨hWAddr, hCur', hSz', _, hEndWord, hInv', hBelow', hAbove', hByte'⟩ :=
                      allocateClosure_facts hDec hTarget hDescHost hInvS hBump
                    by_cases hFits : a.host.runtime.heap.heapCursor +
                        (ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size
                    · by_cases hRoom : pagesFor (a.host.runtime.heap.heapCursor +
                          (ClosureLayout.ofCaptures fields).allocationBytes) ≤ b.memoryCap n 0
                      · -- Bump path!
                        left
                        obtain ⟨hHere1, hLists1, hCap1, hAllocRuns⟩ :=
                          allocBlock_storeView_bump sv hBase hCap allocAdapted allocNotImport allocFound
                            memory32 hTake (by omega) hMod hFits hRoom
                        let b1 := bumped b g (a.host.runtime.heap.heapCursor +
                          (ClosureLayout.ofCaptures fields).allocationBytes)
                        let mem2 := writeClosureBlock b1.mem a.host.runtime.heap.heapCursor
                          targetId arity descriptorId fields args
                        obtain ⟨hPA', hZA', hSV2⟩ :=
                          storeView_after_block_bump sv hBase hStartLe hInvS hPageAligned hZeroAbove
                            hMod hFits hHere1 hLists1 (writeClosureBlock_pages ..)
                            (fun x hOut => writeClosureBlock_outside hArgsLen (by omega) hOut)
                            hCur' hSz' hBelow' hAbove'
                            (fun off hOff => hByte' off hOff b1.mem a.host.runtime.heap.heapCursor (by omega))
                        obtain ⟨hBFrame, hGLen, hGOther⟩ :=
                          bumped_globals_frame b g (a.host.runtime.heap.heapCursor +
                            (ClosureLayout.ofCaptures fields).allocationBytes) mem2
                        have hReport2 : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x :=
                          fun x _ hHi =>
                            writeClosureBlock_outside hArgsLen (by omega) (.inl (Nat.lt_of_lt_of_le hHi hStartLe))
                        apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
                        rw [hBody]
                        simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, closureAllocProgram,
                          List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_const_cons]
                        refine Wasm.wp_call_tw hAllocRuns ?_
                        rintro st' vs' ⟨rfl, rfl⟩
                        refine wp_partialApply_after_alloc hDec hArgsLen hAllocFit (by omega)
                          (by have := hHere1.inside; unfold wasmPageBytes; exact this) ?_
                        simp only [FirTalos.Correctness.FunctionBodyPost, hResults, hDropArgs,
                          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
                        refine ⟨by rw [hWAddr], ?_, ?_, ?_, ?_, ?_, hZA', ?_, hBFrame, hGLen, hGOther, hReport2⟩
                        · simpa [setHeap, replaceHeap, clearFailure] using hSV2
                        · simp only [setHeap, replaceHeap, clearFailure]; omega
                        · simpa [setHeap, replaceHeap, clearFailure] using hReleasedStart
                        · simpa [setHeap, replaceHeap, clearFailure] using
                            hInv'.congr (t := { s' with released := a.host.runtime.heap.released }) rfl rfl
                        · simpa [setHeap, replaceHeap, clearFailure] using hPA'
                        · simpa [mem2, Wasm.Store.memoryCap] using hCap1
                      · -- Linked hits `memoryCap` OOM!
                        right
                        have hOom := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport
                          allocFound memory32 hTake (by omega) hMod hAllocFit
                          (.inr ⟨Nat.lt_of_le_of_lt hCap (Nat.lt_of_not_ge hRoom),
                            Nat.lt_of_not_ge hRoom⟩)
                        refine ⟨?_, ?_⟩
                        · refine traps_of_wp notImport found ?_
                          rw [hBody]
                          simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, closureAllocProgram,
                            List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_const_cons]
                          exact wp_call_trap hOom rfl
                        · intro guard
                          have hPages : pagesFor (a.host.runtime.heap.heapCursor +
                              (ClosureLayout.ofCaptures fields).allocationBytes) ≤ 65536 := by
                            unfold pagesFor wasmPageBytes
                            norm_num [UInt32.size] at hFits ⊢
                            omega
                          exact hRoom (guard.2 ▸ hPages)
                    · -- Frontier + bytes = UInt32.size wraparound OOM!
                      right
                      have hOom := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport
                        allocFound memory32 hTake (by omega) hMod hAllocFit
                        (.inl (Nat.le_of_not_lt hFits))
                      refine ⟨?_, ?_⟩
                      · refine traps_of_wp notImport found ?_
                        rw [hBody]
                        simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, closureAllocProgram,
                          List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_const_cons]
                        exact wp_call_trap hOom rfl
                      · intro guard
                        exact hFits (by
                          simpa [setHeap, replaceHeap, clearFailure, hCur'] using guard.1)
  · simp [hArity, trap] at ran

/-- Compatibility form of `partialApply_storeView_runs_of_invocations` for
callers that do not need to distinguish a successful host allocation from a
linked-side exhaustion. -/
theorem partialApply_storeView_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat}
    {start g ordinal i allocFnIdx arity fixed targetId descriptorId : Nat}
    {function : Lean.Name} {fields : Array AbiKind} {result : AbiKind}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hReleasedStart : ∀ blk ∈ a.host.runtime.heap.released, start ≤ blk.address.value)
    (hInvS : a.host.runtime.heap.FrontierInvariant)
    (hPageAligned : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZeroAbove : ZeroTail b)
    (hCap : b.mem.pages ≤ b.memoryCap n 0)
    (memory32 : n.memIs64 = false)
    (hTarget : a.host.closureDispatch.resolve? function = some targetId)
    (hDescHost : a.host.closureDescriptors.resolve? fields = some descriptorId)
    (hDescEmit : descriptorIndices.get? fields = some descriptorId)
    (emitted : partialApplicationFunction descriptorIndices ordinal fields result = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some gFn)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (ran : partialApplyReuse function arity fixed fields a args = .Return vs a') :
    TerminatesWith {} n i b
      (.i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse ++ tail)
      (fun final values => values = vs ++ tail ∧
        StoreView start g a' final ∧
        start ≤ a'.host.runtime.heap.heapCursor ∧
        (∀ blk ∈ a'.host.runtime.heap.released, start ≤ blk.address.value) ∧
        a'.host.runtime.heap.FrontierInvariant ∧
        a'.host.runtime.heap.memory.size % wasmPageBytes = 0 ∧
        ZeroTail final ∧
        final.mem.pages ≤ final.memoryCap n 0 ∧
        final = { b with mem := final.mem, globals := final.globals } ∧
        final.globals.globals.length = b.globals.globals.length ∧
        (∀ j, j ≠ g → final.globals.globals[j]? = b.globals.globals[j]?) ∧
        (∀ x, heapBase ≤ x → x < start → final.mem.bytes x = b.mem.bytes x)) ∨
      ∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n i b
          (.i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  rcases partialApply_storeView_runs_of_invocations sv hStartBase hStartLe hReleasedStart
      hInvS hPageAligned hZeroAbove hCap memory32 hTarget hDescHost hDescEmit emitted adapted
      callAlloc allocAdapted notImport found allocNotImport allocFound ran with hTerm | ⟨hOom, _⟩
  · exact Or.inl hTerm
  · exact Or.inr hOom

private theorem decodePhysicalLanes_error_not_oom :
    ∀ (idx : Nat) (ks : List AbiKind) (args : List Value) (e : HostFailure),
      decodePhysicalLanes idx ks args = .error e →
      (∀ n, e ≠ .runtime (.target (.memory (.addressSpaceExhausted n)))) ∧
      (∀ w, e ≠ .runtime (.target (.hostExhausted w))) := by
  intro idx ks
  induction ks generalizing idx with
  | nil =>
      intro args e h
      cases args with
      | nil => cases h
      | cons _ _ =>
          unfold decodePhysicalLanes at h; cases h
          exact ⟨fun _ hEq => (by cases hEq), fun _ hEq => (by cases hEq)⟩
  | cons k ks ih =>
      intro args e h
      cases args with
      | nil =>
          unfold decodePhysicalLanes at h; cases h
          exact ⟨fun _ hEq => (by cases hEq), fun _ hEq => (by cases hEq)⟩
      | cons v vs =>
          unfold decodePhysicalLanes at h
          cases hO : decodePhysicalLane k v with
          | error e1 =>
              rw [hO] at h
              have hLane : ∃ ty, e1 = .laneMismatch 0 ty := by
                unfold decodePhysicalLane at hO
                cases hVT : k.valueType <;> rw [hVT] at hO <;> cases v <;> simp at hO <;>
                  exact ⟨_, hO.symm⟩
              obtain ⟨ty, rfl⟩ := hLane
              simp only [Bind.bind, Except.bind, Except.error.injEq] at h
              subst e
              exact ⟨fun _ hEq => (by cases hEq), fun _ hEq => (by cases hEq)⟩
          | ok _ =>
              rw [hO] at h; dsimp only at h
              cases hT : decodePhysicalLanes (idx + 1) ks vs with
              | error e2 =>
                  rw [hT] at h
                  simp only [Bind.bind, Except.bind, Except.error.injEq] at h
                  subst e
                  exact ih (idx + 1) vs e2 hT
              | ok _ => rw [hT] at h; simp [Bind.bind, Except.bind, pure, Except.pure] at h

/-- OOM trap theorem over `StoreView`: whenever `partialApplyReuse` traps with
`addressSpaceExhausted` (or `hostExhausted`), the emitted helper traps in
`setFrontierStore b g oomFrontierMark`. -/
theorem partialApply_storeView_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat}
    {start g ordinal i allocFnIdx arity fixed targetId descriptorId : Nat}
    {function : Lean.Name} {fields : Array AbiKind} {result : AbiKind}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args tail : List Value} {msg : String}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (memory32 : n.memIs64 = false)
    (hTarget : a.host.closureDispatch.resolve? function = some targetId)
    (hDescHost : a.host.closureDescriptors.resolve? fields = some descriptorId)
    (hDescEmit : descriptorIndices.get? fields = some descriptorId)
    (emitted : partialApplicationFunction descriptorIndices ordinal fields result = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some gFn)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (ran : partialApplyReuse function arity fixed fields a args = .Trap a' msg)
    (hOomFail :
      (∃ reqEnd, a'.host.failure? =
        some (.runtime (.target (.memory (.addressSpaceExhausted reqEnd))))) ∨
      (∃ witness, a'.host.failure? =
        some (.runtime (.target (.hostExhausted witness))))) :
    ∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n i b
        (.i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  unfold partialApplyReuse at ran
  dsimp only at ran
  by_cases hArity : args.length = fixed
  · simp only [hArity, ↓reduceIte] at ran
    cases hDec : decodePhysicalLanes 0 fields.toList args with
    | error e =>
        rw [hDec] at ran; simp only [trap] at ran; cases ran
        obtain ⟨hNo1, hNo2⟩ := decodePhysicalLanes_error_not_oom 0 fields.toList args e hDec
        rcases hOomFail with ⟨req, hEq⟩ | ⟨w, hEq⟩
        · simp only [Option.some.injEq] at hEq; exact absurd hEq (hNo1 req)
        · simp only [Option.some.injEq] at hEq; exact absurd hEq (hNo2 w)
    | ok lanes =>
        rw [hDec] at ran; dsimp only at ran
        obtain ⟨hArgsLen, hLanesLen⟩ := decodePhysicalLanes_lengths 0 fields.toList args lanes hDec
        simp only [Array.length_toList] at hArgsLen hLanesLen
        obtain ⟨descIdx', _, hDesc', _, _, hAllocFit, hP, _, hL, _⟩ := partialApply_shape emitted
        have hDescEq : descIdx' = descriptorId := Option.some.inj (hDesc'.symm.trans hDescEmit)
        subst descIdx'
        have hBytesEq := closureLayout_bytes fields
        have hMod : (ClosureLayout.ofCaptures fields).allocationBytes % 8 = 0 := by
          rw [hBytesEq]; unfold headerBytes; omega
        obtain ⟨paramsEq, localsEq, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
        have hBody : gFn.body = closureAllocProgram allocFnIdx fields (UInt32.ofNat descriptorId) ++
            FirTalos.functionTerminal sm f :=
          adapted_body_eq adapted (partialApply_body_adapted emitted hDescEmit callAlloc)
        have hParams : gFn.params.length = fields.size + 2 := by rw [paramsEq, hP]; simp
        have hLocals : gFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
        let fullRev : List Value :=
          .i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse
        have hFullRevLen : fullRev.length = fields.size + 2 := by simp [fullRev, hArgsLen]
        have hFullRev : fullRev.reverse =
            args ++ [.i32 (UInt32.ofNat targetId), .i32 (UInt32.ofNat arity)] := by
          simp [fullRev, List.reverse_cons]
        have hTakeArgs : ((fullRev ++ tail).take gFn.numParams).reverse =
            args ++ [.i32 (UInt32.ofNat targetId), .i32 (UInt32.ofNat arity)] := by
          rw [Wasm.Function.numParams, hParams, ← hFullRevLen, List.take_left, hFullRev]
        have hStackEq : .i32 (UInt32.ofNat arity) :: .i32 (UInt32.ofNat targetId) :: args.reverse ++ tail =
            fullRev ++ tail := rfl
        rw [hStackEq]
        have hHere := atFrontier_of_storeView sv hBase
        unfold allocStep allocateIn at ran
        simp only [clearFailure] at ran
        have hTakeNoneAndBumpErr :
            ReleasedBlockIndex.takeExact a.host.runtime.heap.released
              (ClosureLayout.ofCaptures fields).allocationBytes = none ∧
            ∃ reqEnd, allocateClosure a.host.runtime.heap a.host.closureDispatch
              a.host.closureDescriptors function arity fields lanes.toArray =
              .error (.target (.addressSpaceExhausted reqEnd)) := by
          have hBumpOom : ∃ reqEnd, allocateClosure a.host.runtime.heap a.host.closureDispatch
              a.host.closureDescriptors function arity fields lanes.toArray =
              .error (.target (.addressSpaceExhausted reqEnd)) := by
            cases hBump : allocateClosure a.host.runtime.heap a.host.closureDispatch
                a.host.closureDescriptors function arity fields lanes.toArray with
            | ok _ =>
                cases hInit : allocateClosure .initial a.host.closureDispatch a.host.closureDescriptors
                    function arity fields lanes.toArray with
                | error _ => rw [hInit, hBump] at ran; simp [Except.map] at ran
                | ok p =>
                    rw [hInit, hBump] at ran; dsimp only at ran
                    cases hT : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
                        (p.1.heapCursor - MemoryState.initial.heapCursor) with
                    | none => rw [hT] at ran; simp [Except.map] at ran
                    | some _ => rw [hT] at ran; cases ran
            | error err =>
                cases hInit : allocateClosure .initial a.host.closureDispatch a.host.closureDescriptors
                    function arity fields lanes.toArray with
                | error _ =>
                    rw [hInit, hBump] at ran; simp only [Except.map, trap] at ran; cases ran
                    rcases hOomFail with ⟨req, hEq⟩ | ⟨w, hEq⟩
                    · simp only [Option.some.injEq, HostFailure.runtime.injEq] at hEq
                      cases err with
                      | target me =>
                          cases me with
                          | addressSpaceExhausted r => exact ⟨r, rfl⟩
                          | _ => simp [ConcreteError.toTrap] at hEq
                      | _ => simp [ConcreteError.toTrap] at hEq
                    · simp only [Option.some.injEq, HostFailure.runtime.injEq] at hEq
                      cases err with
                      | hostExhausted w' => exact absurd hBump (allocateClosure_error_not_hostExhausted)
                      | _ => simp [ConcreteError.toTrap] at hEq
                | ok p =>
                    rw [hInit, hBump] at ran; dsimp only at ran
                    cases hT : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
                        (p.1.heapCursor - MemoryState.initial.heapCursor) with
                    | some _ => rw [hT] at ran; cases ran
                    | none =>
                        rw [hT] at ran; simp only [Except.map, trap] at ran; cases ran
                        rcases hOomFail with ⟨req, hEq⟩ | ⟨w, hEq⟩
                        · simp only [Option.some.injEq, HostFailure.runtime.injEq] at hEq
                          cases err with
                          | target me =>
                              cases me with
                              | addressSpaceExhausted r => exact ⟨r, rfl⟩
                              | _ => simp [ConcreteError.toTrap] at hEq
                          | _ => simp [ConcreteError.toTrap] at hEq
                        · simp only [Option.some.injEq, HostFailure.runtime.injEq] at hEq
                          cases err with
                          | hostExhausted w' => exact absurd hBump (allocateClosure_error_not_hostExhausted)
                          | _ => simp [ConcreteError.toTrap] at hEq
          obtain ⟨reqEnd, hBumpErr⟩ := hBumpOom
          refine ⟨?_, reqEnd, hBumpErr⟩
          cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
              (ClosureLayout.ofCaptures fields).allocationBytes with
          | none => rfl
          | some pair =>
              obtain ⟨hLtA, hTgtF, hDF, hAF, hFF, _⟩ :=
                allocateClosure_oom_extract hDec hTarget hDescHost hBase hHere.aligned hBumpErr
              obtain ⟨before, after, hEq, _, _, hBytes⟩ := takeExact_split hTake
              have hDead := sv.lists.dead pair.1 (by simp [hEq])
              have hInitFit : MemoryState.initial.heapCursor +
                  (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus := by
                have hDeadBase := hDead.base
                have hLim := hDead.limit
                have hFits := sv.lists.fits
                change 1024 + (ClosureLayout.ofCaptures fields).allocationBytes ≤ 4294967296
                unfold heapBase UInt32.size at *; omega
              obtain ⟨tInit, aInit, hInit⟩ := allocateClosure_succeeds_of_fit hDec hTarget hDescHost
                hLtA hTgtF hDF hAF hFF (by decide) (by decide) hInitFit
              obtain ⟨_, hInitCur, _, _, _, _, _, _, _⟩ :=
                allocateClosure_facts hDec hTarget hDescHost
                  memoryState_initial_frontierInvariant hInit
              have hDiff : tInit.heapCursor - MemoryState.initial.heapCursor =
                  (ClosureLayout.ofCaptures fields).allocationBytes := by
                rw [hInitCur]; omega
              rw [hInit] at ran; dsimp only at ran
              rw [hDiff, hTake] at ran
              cases ran
        obtain ⟨hTakeNone, reqEnd, hBumpErr⟩ := hTakeNoneAndBumpErr
        obtain ⟨_, _, _, _, _, hOverflow⟩ :=
          allocateClosure_oom_extract hDec hTarget hDescHost hBase hHere.aligned hBumpErr
        have hOom := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
          memory32 hTakeNone (by omega) hMod hAllocFit (.inl hOverflow)
        refine traps_of_wp notImport found ?_
        rw [hBody]
        simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, closureAllocProgram,
          List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_const_cons]
        exact wp_call_trap hOom rfl
  · simp only [hArity, ↓reduceIte, trap] at ran
    cases ran
    rcases hOomFail with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq

/-! ## 7. `Linking.Operation` wrapper under `CallGuard.strict.wrap` over `Allocating` -/

private theorem partialApplyReuse_return_shape {function : Lean.Name} {arity fixed : Nat}
    {fields : Array AbiKind} {a a' : Store Host} {args vs : List Value}
    (ran : partialApplyReuse function arity fixed fields a args = .Return vs a') :
    ∃ (heap : MemoryState) (blocks : ReleasedBlockIndex) (w : Word32),
      vs = [.i32 (UInt32.ofNat w.value)] ∧ a' = setHeap (clearFailure a) heap blocks := by
  unfold partialApplyReuse at ran
  dsimp only at ran
  split at ran
  · cases hDec : decodePhysicalLanes 0 fields.toList args with
    | error _ => rw [hDec] at ran; simp [trap] at ran
    | ok lanes =>
        rw [hDec] at ran; dsimp only at ran
        unfold allocStep at ran
        cases hAlloc : allocateIn (allocateClosure · (clearFailure a).host.closureDispatch
            (clearFailure a).host.closureDescriptors function arity fields lanes.toArray)
            (clearFailure a).host.runtime.heap.released (clearFailure a).host.runtime.heap with
        | error _ => rw [hAlloc] at ran; simp [trap] at ran
        | ok triple =>
            rcases triple with ⟨heap, blocks, w⟩
            rw [hAlloc] at ran
            cases ran
            exact ⟨heap, blocks, w, rfl, rfl⟩
  · simp [trap] at ran

/-- `Linking.Operation` wrapper for `.partialApply function arity fixed fields result`
under `CallGuard.strict.wrap`, over any `Allocating` store relation `R`, for the exact
call-site rewrite `[.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i]`
emitted by `ResidentClosureAllocation`. Invocation premises relate an implementation
to the strict wrapper and classify OOM when the wrapper succeeds or traps. -/
theorem operation_partialApply_reuse_of_invocations {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {cut : Store Unit → Prop}
    {z : Shape} {start g k i ordinal allocFnIdx arity fixed targetId descriptorId : Nat}
    {function : Lean.Name} {fields : Array AbiKind} {result : AbiKind}
    {imp : ImportDecl} {sm : Fir.Wasm.Module}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (hTarget : ∀ {a b}, R a b → a.host.closureDispatch.resolve? function = some targetId)
    (hDescHost : ∀ {a b}, R a b → a.host.closureDescriptors.resolve? fields = some descriptorId)
    (hDescEmit : descriptorIndices.get? fields = some descriptorId)
    (closed : n.imports = []) (emitted : Emitted n)
    (memory32 : n.memIs64 = false)
    (emittedFn : partialApplicationFunction descriptorIndices ordinal fields result = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (found : n.funcs[i]? = some gFn)
    (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    {impl : HostFn Host}
    (host : env.funcs[k]? = some impl)
    (returns : ∀ {a a' : Store Host} {b : Store Unit} {args vs : List Value},
      R a b → impl.invoke a args = .Return vs a' →
      (CallGuard.strict.wrap
        (.partialApply function arity fixed fields result)
        { partialApplyFn function arity fixed fields result with
          invoke := partialApplyReuse function arity fixed fields }).invoke a args = .Return vs a' ∧
      ((a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨
        cut (setFrontierStore b g oomFrontierMark)))
    (traps : ∀ {a a' : Store Host} {b : Store Unit} {args : List Value} {msg : String},
      R a b → impl.invoke a args = .Trap a' msg → ends a' →
      (CallGuard.strict.wrap
        (.partialApply function arity fixed fields result)
        { partialApplyFn function arity fixed fields result with
          invoke := partialApplyReuse function arity fixed fields }).invoke a args = .Trap a' msg ∧
      cut (setFrontierStore b g oomFrontierMark)) :
    Operation m n env R view cut ends z k
      [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i] := by
  refine operation_push2_call closed emitted imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    obtain ⟨wrapped, headroomOrCut⟩ := returns rel ran
    obtain ⟨_, raw⟩ := strict_return wrapped
    change partialApplyReuse function arity fixed fields a args = .Return vs a' at raw
    obtain ⟨heap, blocks, w, rfl, rfl⟩ := partialApplyReuse_return_shape raw
    rcases partialApply_storeView_runs_of_invocations (tail := tail) (alloc.store rel)
        alloc.startBase (alloc.startLe rel) (alloc.releasedAbove rel) (alloc.frontier rel)
        (alloc.pageAlign rel) (alloc.zeroTail rel) (alloc.cap rel)
        memory32 (hTarget rel) (hDescHost rel) hDescEmit emittedFn adapted callAlloc allocAdapted
        (by rw [closed]; rfl) (by rw [closed]; exact found)
        (by rw [closed]; rfl) (by rw [closed]; exact allocFound) raw with hTerm | ⟨hOom, noHeadroom⟩
    · left
      obtain ⟨N, hTerm⟩ := hTerm
      refine ⟨N, fun fuel hle => ?_⟩
      obtain ⟨out, st', hRun, rfl, hSV', hStartLe', hRelStart', hInv', hPA', hZA', hCap',
        hFrame', hGLen', hGOther', hRep'⟩ := hTerm fuel hle
      refine ⟨_, st', hRun, by simp [one],
        alloc.keep rel hSV' hStartLe' hRelStart' hInv' hPA' hZA' hCap' hFrame' hGLen' hGOther' hRep'⟩
    · right
      obtain ⟨N, hOom⟩ := hOom
      obtain ⟨_, viewEq⟩ := alloc.oom rel
      rcases headroomOrCut with room | cutProof
      · exact False.elim (noHeadroom room)
      · exact ⟨N, _, _, hOom N (Nat.le_refl _), cutProof, viewEq⟩
  · intro a a' b args tail msg rel ran ended
    obtain ⟨wrapped, cutProof⟩ := traps rel ran ended
    rcases strict_trap wrapped with rfl | ⟨_, raw⟩
    · exact absurd ended (alloc.not_ends_refused a)
    · change partialApplyReuse function arity fixed fields a args = .Trap a' msg at raw
      have hOom := partialApply_storeView_oom (tail := tail) (alloc.store rel)
        (Nat.le_trans alloc.startBase (alloc.startLe rel)) memory32
        (hTarget rel) (hDescHost rel) hDescEmit emittedFn adapted callAlloc allocAdapted
        (by rw [closed]; rfl) (by rw [closed]; exact found)
        (by rw [closed]; rfl) (by rw [closed]; exact allocFound)
        raw (alloc.endsIsOom ended)
      obtain ⟨N, hOom⟩ := hOom
      obtain ⟨_, viewEq⟩ := alloc.oom rel
      exact ⟨N, _, _, hOom N (Nat.le_refl _), cutProof, viewEq⟩

/-- Compatibility wrapper for the original strict `partialApplyReuse` host.
Any linked OOM is reported through the allocator's observer cut. -/
theorem operation_partialApply_reuse {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {start g k i ordinal allocFnIdx arity fixed targetId descriptorId : Nat}
    {function : Lean.Name} {fields : Array AbiKind} {result : AbiKind}
    {imp : ImportDecl} {sm : Fir.Wasm.Module}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (hTarget : ∀ {a b}, R a b → a.host.closureDispatch.resolve? function = some targetId)
    (hDescHost : ∀ {a b}, R a b → a.host.closureDescriptors.resolve? fields = some descriptorId)
    (hDescEmit : descriptorIndices.get? fields = some descriptorId)
    (closed : n.imports = []) (emitted : Emitted n)
    (memory32 : n.memIs64 = false)
    (emittedFn : partialApplicationFunction descriptorIndices ordinal fields result = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (found : n.funcs[i]? = some gFn)
    (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap
      (.partialApply function arity fixed fields result)
      { partialApplyFn function arity fixed fields result with
        invoke := partialApplyReuse function arity fixed fields })) :
    Operation m n env R view full ends z k
      [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i] := by
  let impl := CallGuard.strict.wrap
    (.partialApply function arity fixed fields result)
    { partialApplyFn function arity fixed fields result with
      invoke := partialApplyReuse function arity fixed fields }
  exact operation_partialApply_reuse_of_invocations alloc hTarget hDescHost hDescEmit closed
    emitted memory32 emittedFn adapted callAlloc allocAdapted found allocFound imported one
    (impl := impl) (host := by simpa [impl] using host)
    (returns := by
      intro a a' b args vs rel hRun
      exact ⟨by simpa [impl] using hRun, Or.inr (alloc.oom rel).1⟩)
    (traps := by
      intro a a' b args msg rel hRun _
      exact ⟨by simpa [impl] using hRun, (alloc.oom rel).1⟩)

end FirTalos.Linking
