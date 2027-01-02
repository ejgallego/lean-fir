module

public import Fir.LeanIR.CoreBodies
public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkerCall
public import FirTalos.Binary.LinkerAllocBlock
import all Fir.Wasm.Emit.ResidentConstructor
import all Fir.Compiler.PrimitiveHost

/-!
# Resident constructor allocation (`allocCtor`) over `StoreView`

Built directly on top of the shared bare-block allocator layer
(`FirTalos.Binary.LinkerAllocBlock`), this module proves that every helper emitted
by `ResidentConstructor.constructorFunction ordinal (.allocCtor info fields result)`
matches `allocCtorReuse` over `StoreView start g a b`:

- **`allocCtor_empty_runs`**: zero-field constructors return the immediate tagged
  word `info.cidx * 2 + 1` without touching memory or globals.
- **`allocCtor_storeView_runs`**: for any constructor (`empty` or heap-allocated,
  with arbitrary object, `usize`, and scalar fields) where `allocCtorReuse` returns
  `[resWord]` and `a'`, the emitted helper either terminates returning `[resWord]`
  and preserving `StoreView start g a' final` (including exact-size reuse and
  frontier bump), or traps with `setFrontierStore b g oomFrontierMark` on OOM.
- **`allocCtor_storeView_oom`**: whenever `allocCtorReuse` traps on valid-arity,
  valid-lane arguments (address-space exhaustion), the emitted helper traps with
  `setFrontierStore b g oomFrontierMark`.
- **`operation_allocCtor_reuse`**: `Linking.Operation m n env R view full ends z k [.call i]`
  for `allocCtorReuse`, over any store relation `R` maintaining `StoreView start g`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.ExecSteps FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentAllocator

open private addressLocal fieldId u32 checkedWord store32 zeroUnwrittenBytes
  headerStores fieldStores typedAddressResult from Fir.Wasm.Emit.ResidentConstructor

/-! ## 1. Local-variable lookup for `constructorFunction` -/

private def digitsVal (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

private theorem digitsVal_append (xs ys : List Char) :
    digitsVal (xs ++ ys) =
      ys.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) (digitsVal xs) := by
  simp [digitsVal, List.foldl_append]

private theorem digitChar_val (d : Nat) (hd : d < 10) :
    (Nat.digitChar d).toNat - '0'.toNat = d :=
  Nat.toNat_digitChar_sub_48_of_lt_ten hd

private theorem digitsVal_toDigits (n : Nat) : digitsVal (Nat.toDigits 10 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [Nat.toDigits_of_lt_base hlt]
      unfold digitsVal
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      exact digitChar_val n hlt
    · have hDivPos : 0 < n / 10 := Nat.div_pos (by omega) (by decide)
      have hModLt : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hDivLt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have hApp := Nat.toDigits_append_toDigits (b := 10) (by decide) hDivPos hModLt
      have hEq : 10 * (n / 10) + n % 10 = n := by omega
      rw [hEq] at hApp
      rw [← hApp, digitsVal_append, ih (n / 10) hDivLt, Nat.toDigits_of_lt_base hModLt]
      simp only [List.foldl_cons, List.foldl_nil, digitChar_val (n % 10) hModLt]
      omega

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h1 : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    have hL := congrArg String.toList h
    simpa [Nat.toString_eq_ofList_toDigits] using hL
  have h2 := congrArg digitsVal h1
  simpa [digitsVal_toDigits] using h2

private theorem fieldId_name_eq_iff (a b : Nat) :
    (fieldId a).name = (fieldId b).name ↔ a = b := by
  constructor
  · intro h
    unfold fieldId at h
    have hStr : s!"field_{a}" = s!"field_{b}" := by
      simpa [Lean.Name.mkSimple] using h
    have hList : ("field_".toList ++ (toString a).toList) =
        ("field_".toList ++ (toString b).toList) := by
      have := congrArg String.toList hStr
      simpa [String.toList_append] using this
    have hTail : (toString a).toList = (toString b).toList :=
      List.append_cancel_left hList
    have hEqStr : toString a = toString b := by
      rw [← String.ofList_toList (s := toString a), ← String.ofList_toList (s := toString b), hTail]
    exact toString_nat_inj hEqStr
  · rintro rfl; rfl

private theorem fieldId_name_ne_address (a : Nat) :
    (fieldId a).name ≠ addressLocal.name := by
  intro h
  unfold fieldId addressLocal at h
  have hStr : s!"field_{a}" = "address" := by
    simpa [Lean.Name.mkSimple] using h
  have hHead := congrArg (fun s => s.toList.head?) hStr
  simp [String.toList_append, toString] at hHead

private def ctorParamList (fields : List AbiKind) (start : Nat) : List (Lean.FVarId × AbiKind) :=
  (fields.zipIdx start).map fun (k, idx) => (fieldId idx, k)

private theorem mapIdx_ctorParams (fields : Array AbiKind) :
    (fields.mapIdx fun index kind => (fieldId index, kind)).toList =
      ctorParamList fields.toList 0 := by
  apply List.ext_getElem
  · simp [ctorParamList]
  · intro i h1 h2
    simp [ctorParamList]

private theorem findFVar?_ctorParamList_field (fields : List AbiKind) (start j : Nat)
    (hLt : j < fields.length) (tail : List (Lean.FVarId × AbiKind)) :
    FirTalos.findFVar? (ctorParamList fields start ++ tail) (fieldId (start + j)) = some j := by
  induction fields generalizing start j with
  | nil => cases hLt
  | cons k ks ih =>
      simp only [ctorParamList, List.zipIdx_cons, List.map_cons, List.cons_append,
        FirTalos.findFVar?]
      cases j with
      | zero => simp
      | succ j =>
          have hNe : (fieldId start).name ≠ (fieldId (start + (j + 1))).name := by
            intro h
            have := (fieldId_name_eq_iff start (start + (j + 1))).mp h
            omega
          have hBeq : ((fieldId start).name == (fieldId (start + (j + 1))).name) = false :=
            beq_eq_false_iff_ne.mpr hNe
          simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
          have hStep := ih (start + 1) j (by simpa using hLt)
          rw [show start + 1 + j = start + (j + 1) by omega] at hStep
          simp [ctorParamList] at hStep ⊢
          rw [hStep]

private theorem findFVar?_ctorParamList_address (fields : List AbiKind) (start : Nat) :
    FirTalos.findFVar? (ctorParamList fields start ++ [(addressLocal, .uint32)]) addressLocal =
      some fields.length := by
  induction fields generalizing start with
  | nil => simp [ctorParamList, FirTalos.findFVar?]
  | cons k ks ih =>
      simp only [ctorParamList, List.zipIdx_cons, List.map_cons, List.cons_append,
        FirTalos.findFVar?]
      have hBeq : ((fieldId start).name == addressLocal.name) = false :=
        beq_eq_false_iff_ne.mpr (fieldId_name_ne_address start)
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have hStep := ih (start + 1)
      simp [ctorParamList] at hStep ⊢
      rw [hStep]

/-! ## 2. Emitted shapes and adapted Wasm programs -/

private def zeroSuffixProgram (addrLocal offset count : Nat) : Wasm.Program :=
  (List.range count).flatMap fun index =>
    [.localGet addrLocal, .const 0, .store32 (UInt32.ofNat (offset + 4 * index))]

private def headerStoresProgram (addrLocal : Nat) (info : Lean.Compiler.LCNF.CtorInfo)
    (bytes : UInt32) : Wasm.Program :=
  [.localGet addrLocal, .const ObjectKind.constructor.code, .store32 (UInt32.ofNat headerKindOffset),
   .localGet addrLocal, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
   .localGet addrLocal, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
   .localGet addrLocal, .const bytes, .store32 (UInt32.ofNat headerAllocationBytesOffset),
   .localGet addrLocal, .const (UInt32.ofNat info.cidx), .store32 (UInt32.ofNat headerAux0Offset),
   .localGet addrLocal, .const (UInt32.ofNat info.size), .store32 (UInt32.ofNat headerAux1Offset),
   .localGet addrLocal, .const (UInt32.ofNat info.usize), .store32 (UInt32.ofNat headerAux2Offset),
   .localGet addrLocal, .const (UInt32.ofNat info.ssize), .store32 (UInt32.ofNat headerAux3Offset)]

private def fieldStoresProgram (addrLocal start count : Nat) : Wasm.Program :=
  (List.range count).flatMap fun j =>
    [.localGet addrLocal, .localGet (start + j),
      .store32 (UInt32.ofNat (headerBytes + objectSlotBytes * (start + j)))]

private def heapCtorProgram (allocFnIdx : Nat) (info : Lean.Compiler.LCNF.CtorInfo) :
    Wasm.Program :=
  let layout := ConstructorLayout.ofInfo info
  [.const (UInt32.ofNat layout.allocationBytes), .call allocFnIdx, .localSet info.size] ++
    zeroSuffixProgram info.size layout.usizeFieldsOffset
      ((layout.allocationBytes - layout.usizeFieldsOffset) / 4) ++
    headerStoresProgram info.size info (UInt32.ofNat layout.allocationBytes) ++
    fieldStoresProgram info.size 0 info.size ++
    [.localGet info.size, .extendUI32, .wrapI64, .ret]

private theorem checkedWord_ok_iff {label : String} {val : Nat} {w : UInt32} :
    checkedWord label val = .ok w ↔ val < UInt32.size ∧ w = u32 val := by
  unfold checkedWord
  by_cases h : val < UInt32.size
  · simp [h, pure, Except.pure, eq_comm]
  · simp [h, throw, throwThe, MonadExceptOf.throw]

private theorem ctor_empty_shape {ordinal : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (empty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0)
    (emitted : constructorFunction ordinal (.allocCtor info fields result) = .ok f) :
    fields.size = 0 ∧
    info.cidx ≤ maxImmediatePayload ∧
    info.cidx * 2 + 1 < UInt32.size ∧
    f.params = #[] ∧
    f.results = #[result] ∧
    f.locals = #[] ∧
    f.body = [.i32Const result (UInt32.ofNat (info.cidx * 2 + 1)), .ret] := by
  unfold constructorFunction at emitted
  cases hWf : (RuntimeOp.allocCtor info fields result).abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  | true =>
      have hFieldsSz : fields.size = 0 := by
        simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true, beq_iff_eq] at hWf
        omega
      have hFieldsEmpty : fields = #[] := Array.eq_empty_of_size_eq_zero hFieldsSz
      have hCond : (decide (info.size = 0) && decide (info.usize = 0) && decide (info.ssize = 0)) = true := by
        simp [empty.1, empty.2.1, empty.2.2]
      simp only [hWf, ↓reduceIte, hCond, Bind.bind, Except.bind] at emitted
      by_cases hTag : info.cidx ≤ maxImmediatePayload
      · simp only [hTag, ↓reduceIte] at emitted
        cases hEnc : checkedWord "immediate constructor tag" (info.cidx * 2 + 1) with
        | error _ => rw [hEnc] at emitted; cases emitted
        | ok enc =>
            rw [hEnc] at emitted
            obtain ⟨hEncLt, rfl⟩ := checkedWord_ok_iff.mp hEnc
            simp only [pure, Except.pure, Except.ok.injEq] at emitted
            subst f
            refine ⟨hFieldsSz, hTag, hEncLt, ?_, rfl, rfl, rfl⟩
            simp [hFieldsEmpty]
      · simp [hTag, throw, throwThe, MonadExceptOf.throw] at emitted

private theorem ctor_heap_shape {ordinal : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0))
    (emitted : constructorFunction ordinal (.allocCtor info fields result) = .ok f) :
    let layout := ConstructorLayout.ofInfo info
    info.size = fields.size ∧
    (∀ k ∈ fields, k.isObjectField = true) ∧
    layout.allocationBytes < UInt32.size ∧
    info.cidx < UInt32.size ∧
    info.size < UInt32.size ∧
    info.usize < UInt32.size ∧
    info.ssize < UInt32.size ∧
    f.params = fields.mapIdx (fun index kind => (fieldId index, kind)) ∧
    f.results = #[result] ∧
    f.locals = #[(addressLocal, .uint32)] ∧
    f.body =
      [.i32Const .uint32 (u32 layout.allocationBytes),
        .call (.declaration allocateName),
        .localSet addressLocal] ++
      zeroUnwrittenBytes layout ++
      headerStores info (u32 layout.allocationBytes) ++
      fieldStores fields ++
      typedAddressResult result := by
  unfold constructorFunction at emitted
  cases hWf : (RuntimeOp.allocCtor info fields result).abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  | true =>
      have hWfParts : info.size = fields.size ∧ (∀ k ∈ fields, k.isObjectField = true) := by
        simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true, beq_iff_eq,
          Array.all_eq_true_iff_forall_mem] at hWf
        exact ⟨hWf.1.1, fun k hk => hWf.1.2 k hk⟩
      have hNotEmptyBool :
          (decide (info.size = 0) && decide (info.usize = 0) && decide (info.ssize = 0)) = false := by
        by_cases h1 : info.size = 0
        · by_cases h2 : info.usize = 0
          · have h3 : info.ssize ≠ 0 := fun h3 => nonEmpty ⟨h1, h2, h3⟩
            simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      simp only [hWf, ↓reduceIte, hNotEmptyBool, Bool.false_eq_true, Bind.bind, Except.bind] at emitted
      cases h0 : checkedWord "constructor allocation bytes"
          (ConstructorLayout.ofInfo info).allocationBytes with
      | error _ => rw [h0] at emitted; cases emitted
      | ok wAlloc =>
          rw [h0] at emitted
          obtain ⟨hAlloc, rfl⟩ := checkedWord_ok_iff.mp h0
          cases h1 : checkedWord "constructor tag" info.cidx with
          | error _ => rw [h1] at emitted; cases emitted
          | ok _ =>
              rw [h1] at emitted
              obtain ⟨hCidx, _⟩ := checkedWord_ok_iff.mp h1
              cases h2 : checkedWord "constructor object-field count" info.size with
              | error _ => rw [h2] at emitted; cases emitted
              | ok _ =>
                  rw [h2] at emitted
                  obtain ⟨hSize, _⟩ := checkedWord_ok_iff.mp h2
                  cases h3 : checkedWord "constructor usize-field count" info.usize with
                  | error _ => rw [h3] at emitted; cases emitted
                  | ok _ =>
                      rw [h3] at emitted
                      obtain ⟨hUsize, _⟩ := checkedWord_ok_iff.mp h3
                      cases h4 : checkedWord "constructor scalar byte count" info.ssize with
                      | error _ => rw [h4] at emitted; cases emitted
                      | ok _ =>
                          rw [h4] at emitted
                          obtain ⟨hSsize, _⟩ := checkedWord_ok_iff.mp h4
                          simp only [pure, Except.pure, Except.ok.injEq] at emitted
                          subst f
                          exact ⟨hWfParts.1, hWfParts.2, hAlloc, hCidx, hSize, hUsize, hSsize,
                            rfl, rfl, rfl, rfl⟩

private theorem zeroSuffix_adapted {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {addrLocal offset : Nat}
    (hAddr : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some addrLocal) :
    ∀ count,
      FirTalos.instructions sm f []
        ((List.range count).flatMap fun index =>
          store32 .uint32 [.i32Const .uint32 0] (u32 (offset + 4 * index))) =
      .ok (zeroSuffixProgram addrLocal offset count) := by
  intro count
  induction count with
  | zero => simp [zeroSuffixProgram, FirTalos.instructions, pure, Except.pure]
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      unfold zeroSuffixProgram at ih ⊢
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine instructions_append_ok ih ?_
      simp [store32, u32, FirTalos.instructions, FirTalos.instruction, hAddr,
        Bind.bind, Except.bind, pure, Except.pure]

private theorem fieldStores_adapted {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {addrLocal : Nat}
    (hAddr : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some addrLocal) :
    ∀ (start : Nat) (ks : List AbiKind),
      (∀ j, j < ks.length →
        FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (fieldId (start + j)) =
          some (start + j)) →
      FirTalos.instructions sm f []
        ((ks.zipIdx start).flatMap fun (kind, index) =>
          store32 kind [.localGet (fieldId index)] (u32 (headerBytes + objectSlotBytes * index))) =
      .ok (fieldStoresProgram addrLocal start ks.length) := by
  intro start ks
  induction ks generalizing start with
  | nil =>
      intro _
      simp [fieldStoresProgram, FirTalos.instructions, pure, Except.pure]
  | cons k ks ih =>
      intro hField
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons]
      have hHead : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (fieldId start) =
          some start := by
        simpa using hField 0 (by simp)
      have hTail : ∀ j, j < ks.length →
          FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (fieldId (start + 1 + j)) =
            some (start + 1 + j) := by
        intro j hj
        have := hField (j + 1) (by simp; omega)
        rwa [show start + (j + 1) = start + 1 + j by omega] at this
      have hStep := ih (start + 1) hTail
      have hRange : fieldStoresProgram addrLocal start (ks.length + 1) =
          [.localGet addrLocal, .localGet start,
            .store32 (UInt32.ofNat (headerBytes + objectSlotBytes * start))] ++
          fieldStoresProgram addrLocal (start + 1) ks.length := by
        unfold fieldStoresProgram
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        congr 1
        apply List.flatMap_congr
        intro x _
        rw [show start + (x + 1) = start + 1 + x by omega]
      rw [hRange]
      refine instructions_append_ok ?_ hStep
      simp [store32, u32, FirTalos.instructions, FirTalos.instruction, hAddr, hHead,
        Bind.bind, Except.bind, pure, Except.pure]

private theorem heapCtor_body_adapted {sm : Fir.Wasm.Module}
    {ordinal allocFnIdx : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0))
    (emitted : constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx) :
    FirTalos.instructions sm f [] f.body = .ok (heapCtorProgram allocFnIdx info) := by
  obtain ⟨hSz, _, _, _, _, _, _, hP, _, hL, hB⟩ := ctor_heap_shape nonEmpty emitted
  have hVars : f.params.toList ++ f.locals.toList =
      ctorParamList fields.toList 0 ++ [(addressLocal, .uint32)] := by
    rw [hP, hL, mapIdx_ctorParams]
  have hAddr : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal =
      some info.size := by
    rw [hVars, findFVar?_ctorParamList_address, Array.length_toList, hSz]
  have hFields : ∀ j, j < fields.toList.length →
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) (fieldId (0 + j)) = some (0 + j) := by
    intro j hj
    rw [hVars]
    simpa using findFVar?_ctorParamList_field fields.toList 0 j hj [(addressLocal, .uint32)]
  rw [hB]
  unfold heapCtorProgram
  refine instructions_append_ok (instructions_append_ok (instructions_append_ok
    (instructions_append_ok ?_ ?_) ?_) ?_) ?_
  · simp [u32, FirTalos.instructions, FirTalos.instruction, callAlloc, hAddr,
      Bind.bind, Except.bind, pure, Except.pure]
  · exact zeroSuffix_adapted hAddr _
  · simp [headerStores, headerStoresProgram, store32, u32, FirTalos.instructions, FirTalos.instruction,
      hAddr, List.cons_append, List.nil_append, Bind.bind, Except.bind, pure, Except.pure]
  · have hFS := fieldStores_adapted (sm := sm) hAddr 0 fields.toList hFields
    simpa [fieldStores, Array.length_toList, hSz] using hFS
  · simp [typedAddressResult, FirTalos.instructions, FirTalos.instruction, hAddr,
      Bind.bind, Except.bind, pure, Except.pure]

/-! ## 3. Exact byte-level constructor block initialization -/

/-- Write `count` consecutive zero 32-bit words starting at `addr + offset`. -/
def writeZeroWords (mem : Wasm.Mem) (addr offset : Nat) : Nat → Wasm.Mem
  | 0 => mem
  | count + 1 =>
      (writeZeroWords mem addr offset count).write32
        (UInt32.ofNat addr + UInt32.ofNat (offset + 4 * count)) 0

/-- Write the 8 canonical constructor header words at `addr`. -/
def writeCtorHeader (mem : Wasm.Mem) (addr : Nat) (info : Lean.Compiler.LCNF.CtorInfo)
    (bytes : Nat) : Wasm.Mem :=
  let a := UInt32.ofNat addr
  (((((((mem.write32 (a + UInt32.ofNat headerKindOffset) ObjectKind.constructor.code)
    |>.write32 (a + UInt32.ofNat headerFlagsOffset) liveFlag)
    |>.write32 (a + UInt32.ofNat headerRefCountOffset) 1)
    |>.write32 (a + UInt32.ofNat headerAllocationBytesOffset) (UInt32.ofNat bytes))
    |>.write32 (a + UInt32.ofNat headerAux0Offset) (UInt32.ofNat info.cidx))
    |>.write32 (a + UInt32.ofNat headerAux1Offset) (UInt32.ofNat info.size))
    |>.write32 (a + UInt32.ofNat headerAux2Offset) (UInt32.ofNat info.usize))
    |>.write32 (a + UInt32.ofNat headerAux3Offset) (UInt32.ofNat info.ssize)

/-- Write the `fieldBits` object-field words starting at `addr + headerBytes + 4 * start`. -/
def writeFieldWords (mem : Wasm.Mem) (addr start : Nat) : List UInt32 → Wasm.Mem
  | [] => mem
  | w :: ws =>
      writeFieldWords
        (mem.write32 (UInt32.ofNat addr + UInt32.ofNat (headerBytes + objectSlotBytes * start)) w)
        addr (start + 1) ws

/-- Exact memory update performed by the body of `constructorFunction` after allocation. -/
def writeCtorBlock (mem : Wasm.Mem) (addr : Nat) (info : Lean.Compiler.LCNF.CtorInfo)
    (fieldBits : List UInt32) : Wasm.Mem :=
  let layout := ConstructorLayout.ofInfo info
  let m1 := writeZeroWords mem addr layout.usizeFieldsOffset
    ((layout.allocationBytes - layout.usizeFieldsOffset) / 4)
  let m2 := writeCtorHeader m1 addr info layout.allocationBytes
  writeFieldWords m2 addr 0 fieldBits

@[simp] theorem writeZeroWords_pages (mem : Wasm.Mem) (addr offset count : Nat) :
    (writeZeroWords mem addr offset count).pages = mem.pages := by
  induction count with
  | zero => rfl
  | succ n ih => simp [writeZeroWords, Wasm.Mem.write32, ih]

@[simp] theorem writeCtorHeader_pages (mem : Wasm.Mem) (addr : Nat)
    (info : Lean.Compiler.LCNF.CtorInfo) (bytes : Nat) :
    (writeCtorHeader mem addr info bytes).pages = mem.pages := by
  simp [writeCtorHeader, Wasm.Mem.write32]

@[simp] theorem writeFieldWords_pages (mem : Wasm.Mem) (addr start : Nat) (ws : List UInt32) :
    (writeFieldWords mem addr start ws).pages = mem.pages := by
  induction ws generalizing mem start with
  | nil => rfl
  | cons w ws ih => simp [writeFieldWords, ih, Wasm.Mem.write32]

@[simp] theorem writeCtorBlock_pages (mem : Wasm.Mem) (addr : Nat)
    (info : Lean.Compiler.LCNF.CtorInfo) (fieldBits : List UInt32) :
    (writeCtorBlock mem addr info fieldBits).pages = mem.pages := by
  simp [writeCtorBlock]

private theorem ctorLayout_facts (info : Lean.Compiler.LCNF.CtorInfo)
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0)) :
    let layout := ConstructorLayout.ofInfo info
    headerBytes ≤ layout.usizeFieldsOffset ∧
    layout.usizeFieldsOffset ≤ layout.allocationBytes ∧
    headerBytes + 8 ≤ layout.allocationBytes ∧
    layout.allocationBytes % 8 = 0 ∧
    (layout.allocationBytes - layout.usizeFieldsOffset) % 4 = 0 ∧
    layout.usizeFieldsOffset + 4 * ((layout.allocationBytes - layout.usizeFieldsOffset) / 4) =
      layout.allocationBytes := by
  intro layout
  have hUsize : layout.usizeFieldsOffset = 32 + 4 * info.size := by
    simp [layout, ConstructorLayout.ofInfo, headerBytes, target]
  have hScalar : layout.scalarFieldsOffset = 32 + 4 * (info.size + info.usize) := by
    simp [layout, ConstructorLayout.ofInfo, headerBytes, target]
  have hAlloc : layout.allocationBytes = align8 (layout.scalarFieldsOffset + info.ssize) := rfl
  have hAlign8_ge : ∀ k, k ≤ align8 k := by
    intro k; simp only [align8]; omega
  have hAlign8_mod : ∀ k, align8 k % 8 = 0 := by
    intro k; simp only [align8]; omega
  have hGe : layout.scalarFieldsOffset + info.ssize ≤ layout.allocationBytes := by
    rw [hAlloc]; exact hAlign8_ge _
  have hMod : layout.allocationBytes % 8 = 0 := by
    rw [hAlloc]; exact hAlign8_mod _
  have hPos : 32 < layout.scalarFieldsOffset + info.ssize := by
    rw [hScalar]
    by_cases h1 : info.size = 0
    · by_cases h2 : info.usize = 0
      · have h3 : info.ssize ≠ 0 := fun h3 => nonEmpty ⟨h1, h2, h3⟩
        omega
      · omega
    · omega
  refine ⟨by unfold headerBytes; omega, by omega, by unfold headerBytes; omega, hMod, by omega, by omega⟩

private theorem writeZeroWords_outside {mem : Wasm.Mem} {addr offset count x : Nat}
    (hFit : addr + offset + 4 * count ≤ UInt32.size)
    (out : x < addr + offset ∨ addr + offset + 4 * count ≤ x) :
    (writeZeroWords mem addr offset count).bytes x = mem.bytes x := by
  induction count with
  | zero => rfl
  | succ n ih =>
      unfold writeZeroWords
      have hSum : (UInt32.ofNat addr + UInt32.ofNat (offset + 4 * n)).toNat =
          addr + offset + 4 * n := by
        rw [u32_add_toNat (by omega)]; omega
      rw [mem_write32_byte_outside (by rw [hSum]; omega)]
      exact ih (by omega) (by omega)

private theorem writeZeroWords_inside {mem : Wasm.Mem} {addr offset count k : Nat}
    (hFit : addr + offset + 4 * count ≤ UInt32.size)
    (hk : k < 4 * count) :
    (writeZeroWords mem addr offset count).bytes (addr + offset + k) = 0 := by
  induction count with
  | zero => omega
  | succ n ih =>
      unfold writeZeroWords
      have hSum : (UInt32.ofNat addr + UInt32.ofNat (offset + 4 * n)).toNat =
          addr + offset + 4 * n := by
        rw [u32_add_toNat (by omega)]; omega
      by_cases hLast : 4 * n ≤ k
      · have hEq : addr + offset + k =
            (UInt32.ofNat addr + UInt32.ofNat (offset + 4 * n)).toNat + (k - 4 * n) := by
          rw [hSum]; omega
        rw [hEq, mem_write32_byte_inside (by omega)]
        have : k - 4 * n < 4 := by omega
        interval_cases (k - 4 * n) <;> decide
      · rw [mem_write32_byte_outside (by rw [hSum]; omega)]
        exact ih (by omega) (by omega)

private theorem writeCtorHeader_outside {mem : Wasm.Mem} {addr : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {bytes x : Nat}
    (hFit : addr + headerBytes ≤ UInt32.size)
    (out : x < addr ∨ addr + headerBytes ≤ x) :
    (writeCtorHeader mem addr info bytes).bytes x = mem.bytes x := by
  unfold writeCtorHeader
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
  rw [mem_write32_byte_outside (by rw [h7]; omega)]
  rw [mem_write32_byte_outside (by rw [h6]; omega)]
  rw [mem_write32_byte_outside (by rw [h5]; omega)]
  rw [mem_write32_byte_outside (by rw [h4]; omega)]
  rw [mem_write32_byte_outside (by rw [h3]; omega)]
  rw [mem_write32_byte_outside (by rw [h2]; omega)]
  rw [mem_write32_byte_outside (by rw [h1]; omega)]
  rw [mem_write32_byte_outside (by rw [h0]; omega)]

private theorem writeFieldWords_outside {mem : Wasm.Mem} {addr start x : Nat} {ws : List UInt32}
    (hFit : addr + headerBytes + 4 * (start + ws.length) ≤ UInt32.size)
    (out : x < addr + headerBytes + 4 * start ∨ addr + headerBytes + 4 * (start + ws.length) ≤ x) :
    (writeFieldWords mem addr start ws).bytes x = mem.bytes x := by
  induction ws generalizing mem start with
  | nil => rfl
  | cons w ws ih =>
      simp only [writeFieldWords, List.length_cons] at *
      rw [ih (by omega) (by omega)]
      have hSlot : objectSlotBytes = 4 := rfl
      have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + objectSlotBytes * start)).toNat =
          addr + headerBytes + 4 * start := by
        rw [hSlot, u32_add_toNat (by omega)]; omega
      exact mem_write32_byte_outside (by rw [hSum]; omega)

private theorem writeFieldWords_inside {mem : Wasm.Mem} {addr start j r : Nat} {ws : List UInt32}
    (hFit : addr + headerBytes + 4 * (start + ws.length) ≤ UInt32.size)
    (hj : j < ws.length) (hr : r < 4) :
    (writeFieldWords mem addr start ws).bytes (addr + headerBytes + 4 * (start + j) + r) =
      LinearMemory.byte32 ws[j] (8 * r) := by
  induction ws generalizing mem start j with
  | nil => cases hj
  | cons w ws ih =>
      simp only [writeFieldWords, List.length_cons] at *
      cases j with
      | zero =>
          rw [writeFieldWords_outside (by omega) (by omega)]
          have hSlot : objectSlotBytes = 4 := rfl
          have hSum : (UInt32.ofNat addr + UInt32.ofNat (headerBytes + objectSlotBytes * start)).toNat =
              addr + headerBytes + 4 * start := by
            rw [hSlot, u32_add_toNat (by omega)]; omega
          have hEq : addr + headerBytes + 4 * (start + 0) + r =
              (UInt32.ofNat addr + UInt32.ofNat (headerBytes + objectSlotBytes * start)).toNat + r := by
            rw [hSum]; omega
          rw [hEq, mem_write32_byte_inside hr]
          rfl
      | succ j =>
          simp only [List.length_cons] at hj
          have hStep := ih (mem := mem.write32
            (UInt32.ofNat addr + UInt32.ofNat (headerBytes + objectSlotBytes * start)) w)
            (start := start + 1) (j := j) (by omega) (by omega)
          rw [show start + 1 + j = start + (j + 1) by omega] at hStep
          exact hStep

/-- `writeCtorBlock` modifies ONLY bytes inside `[addr, addr + layout.allocationBytes)`. -/
theorem writeCtorBlock_outside {mem : Wasm.Mem} {addr : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {fieldBits : List UInt32} {x : Nat}
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0))
    (hLen : fieldBits.length = info.size)
    (hFit : addr + (ConstructorLayout.ofInfo info).allocationBytes ≤ UInt32.size)
    (out : x < addr ∨ addr + (ConstructorLayout.ofInfo info).allocationBytes ≤ x) :
    (writeCtorBlock mem addr info fieldBits).bytes x = mem.bytes x := by
  obtain ⟨hH, hU, _, _, _, hZEnd⟩ := ctorLayout_facts info nonEmpty
  have hUDef : (ConstructorLayout.ofInfo info).usizeFieldsOffset = headerBytes + 4 * info.size := by
    simp [ConstructorLayout.ofInfo, target]
  unfold writeCtorBlock
  rw [writeFieldWords_outside (by rw [hLen]; omega) (by rw [hLen]; omega)]
  rw [writeCtorHeader_outside (by omega) (by omega)]
  exact writeZeroWords_outside (by omega) (by omega)

/-! ## 4. WP execution of the constructor initialization suffix -/

private theorem wp_zeroSuffixProgram {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {L : Wasm.Locals} {rest : Wasm.Program}
    {addrLocal addr offset : Nat}
    (hGet : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size) :
    ∀ count,
      offset + 4 * count < UInt32.size →
      addr + offset + 4 * count ≤ st.mem.pages * wasmPageBytes →
      Wasm.wp n rest Q { st with mem := writeZeroWords st.mem addr offset count } L {} →
      Wasm.wp n (zeroSuffixProgram addrLocal offset count ++ rest) Q st L {} := by
  intro count
  induction count generalizing rest with
  | zero =>
      intro _ _ hNext
      simpa [zeroSuffixProgram, writeZeroWords] using hNext
  | succ k ih =>
      intro hOffFit hMemBnd hNext
      unfold zeroSuffixProgram
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      refine ih (by omega) (by omega) ?_
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGet,
        Wasm.wp_const_cons, Wasm.wp_store32_cons, hVal, writeZeroWords_pages]
      have hAddrNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' hAddrFit
      have hOffNat : (UInt32.ofNat (offset + 4 * k)).toNat = offset + 4 * k :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      rw [ite_eq_right (by rw [hAddrNat, hOffNat]; unfold wasmPageBytes at hMemBnd; omega)]
      have hL : ({ params := L.params, locals := L.locals, values := [] } : Wasm.Locals) = L := by
        cases L; simp only at hVal; subst hVal; rfl
      rw [hL]
      exact hNext

private theorem wp_store32_const_step {n : Wasm.Module} {Q : Wasm.Assertion Unit}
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

private theorem wp_headerStoresProgram {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {L : Wasm.Locals} {rest : Wasm.Program}
    {addrLocal addr bytes : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    (hGet : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size)
    (hMemBnd : addr + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q { st with mem := writeCtorHeader st.mem addr info bytes } L {}) :
    Wasm.wp n (headerStoresProgram addrLocal info (UInt32.ofNat bytes) ++ rest) Q st L {} := by
  unfold headerStoresProgram
  simp only [List.cons_append, List.nil_append]
  have hB : addr + 32 ≤ st.mem.pages * wasmPageBytes := hMemBnd
  refine wp_store32_const_step hGet hVal hAddrFit (by decide) (by unfold headerKindOffset; omega) ?_
  refine wp_store32_const_step hGet hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerFlagsOffset]; omega) ?_
  refine wp_store32_const_step hGet hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerRefCountOffset]; omega) ?_
  refine wp_store32_const_step hGet hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAllocationBytesOffset]; omega) ?_
  refine wp_store32_const_step hGet hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux0Offset]; omega) ?_
  refine wp_store32_const_step hGet hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux1Offset]; omega) ?_
  refine wp_store32_const_step hGet hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux2Offset]; omega) ?_
  exact wp_store32_const_step hGet hVal hAddrFit (by decide)
    (by simp [Wasm.Mem.write32, headerAux3Offset]; omega) hNext

private theorem wp_fieldStoresProgram {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {L : Wasm.Locals} {rest : Wasm.Program} {addrLocal addr : Nat}
    (hGetAddr : L.get addrLocal = some (.i32 (UInt32.ofNat addr)))
    (hVal : L.values = [])
    (hAddrFit : addr < UInt32.size) :
    ∀ (start : Nat) (ws : List UInt32) (st : Store Unit),
      (∀ j (hj : j < ws.length), L.get (start + j) = some (.i32 ws[j])) →
      headerBytes + 4 * (start + ws.length) < UInt32.size →
      addr + headerBytes + 4 * (start + ws.length) ≤ st.mem.pages * wasmPageBytes →
      Wasm.wp n rest Q { st with mem := writeFieldWords st.mem addr start ws } L {} →
      Wasm.wp n (fieldStoresProgram addrLocal start ws.length ++ rest) Q st L {} := by
  intro start ws
  induction ws generalizing start with
  | nil =>
      intro st _ _ _ hNext
      simpa [fieldStoresProgram, writeFieldWords] using hNext
  | cons w ws ih =>
      intro st hGetF hOffFit hMemBnd hNext
      have hHead : L.get start = some (.i32 w) := by
        have h0 := hGetF 0 (by simp)
        simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
      have hRange : fieldStoresProgram addrLocal start (ws.length + 1) =
          [.localGet addrLocal, .localGet start,
            .store32 (UInt32.ofNat (headerBytes + objectSlotBytes * start))] ++
          fieldStoresProgram addrLocal (start + 1) ws.length := by
        unfold fieldStoresProgram
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        congr 1
        apply List.flatMap_congr
        intro x _
        rw [show start + (x + 1) = start + 1 + x by omega]
      rw [List.length_cons, hRange, List.append_assoc]
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetAddr, hVal]
      have hHead' : ({ L with values := [.i32 (UInt32.ofNat addr)] } : Wasm.Locals).get start =
          some (.i32 w) := hHead
      rw [hHead']
      simp only [Wasm.wp_store32_cons]
      have hAddrNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' hAddrFit
      have hSlot : objectSlotBytes = 4 := rfl
      have hOffNat : (UInt32.ofNat (headerBytes + objectSlotBytes * start)).toNat =
          headerBytes + 4 * start := by
        rw [hSlot]
        exact UInt32.toNat_ofNat_of_lt' (by simp only [List.length_cons] at hOffFit; omega)
      rw [ite_eq_right (by
        rw [hAddrNat, hOffNat]; simp only [List.length_cons] at hMemBnd
        unfold wasmPageBytes at hMemBnd; omega)]
      have hL : ({ params := L.params, locals := L.locals, values := [] } : Wasm.Locals) = L := by
        cases L; simp only at hVal; subst hVal; rfl
      rw [hL]
      let memNext := st.mem.write32
        (UInt32.ofNat addr + UInt32.ofNat (headerBytes + objectSlotBytes * start)) w
      exact ih (start + 1) { st with mem := memNext }
        (fun j hj => by
          have := hGetF (j + 1) (by simp; omega)
          rwa [show start + (j + 1) = start + 1 + j by omega] at this)
        (by simp only [List.length_cons] at hOffFit; omega)
        (by simp only [memNext, Wasm.Mem.write32, List.length_cons] at hMemBnd ⊢; omega)
        hNext

private theorem wp_heapCtor_after_alloc {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {info : Lean.Compiler.LCNF.CtorInfo} {fieldBits : List UInt32}
    {st : Store Unit} {addr : Nat} {rest : Wasm.Program}
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0))
    (hLen : fieldBits.length = info.size)
    (hAllocFit : (ConstructorLayout.ofInfo info).allocationBytes < UInt32.size)
    (hAddrFit : addr < UInt32.size)
    (hMemBnd : addr + (ConstructorLayout.ofInfo info).allocationBytes ≤ st.mem.pages * wasmPageBytes)
    (hRet : Q (.Return { st with mem := writeCtorBlock st.mem addr info fieldBits }
      [.i32 (UInt32.ofNat addr)])) :
    Wasm.wp n
      (.localSet info.size ::
        (zeroSuffixProgram info.size (ConstructorLayout.ofInfo info).usizeFieldsOffset
          (((ConstructorLayout.ofInfo info).allocationBytes -
            (ConstructorLayout.ofInfo info).usizeFieldsOffset) / 4) ++
        (headerStoresProgram info.size info
          (UInt32.ofNat (ConstructorLayout.ofInfo info).allocationBytes) ++
        (fieldStoresProgram info.size 0 info.size ++
        (.localGet info.size :: .extendUI32 :: .wrapI64 :: .ret :: rest)))))
      Q st ⟨fieldBits.map Value.i32, [.i32 0], [.i32 (UInt32.ofNat addr)]⟩ {} := by
  obtain ⟨hH, hU, _, _, _, hZEnd⟩ := ctorLayout_facts info nonEmpty
  have hUDef : (ConstructorLayout.ofInfo info).usizeFieldsOffset = headerBytes + 4 * info.size := by
    simp [ConstructorLayout.ofInfo, target]
  let L : Wasm.Locals := ⟨fieldBits.map Value.i32, [.i32 (UInt32.ofNat addr)], []⟩
  have hSetAddr : (⟨fieldBits.map Value.i32, [.i32 0], [.i32 (UInt32.ofNat addr)]⟩ : Wasm.Locals).set?
      info.size (.i32 (UInt32.ofNat addr)) =
      some ⟨fieldBits.map Value.i32, [.i32 (UInt32.ofNat addr)], [.i32 (UInt32.ofNat addr)]⟩ := by
    simp [Wasm.Locals.set?, hLen]
  have hGetAddr : L.get info.size = some (.i32 (UInt32.ofNat addr)) := by
    simp [Wasm.Locals.get, hLen, L]
  have hGetField : ∀ j (hj : j < fieldBits.length), L.get (0 + j) = some (.i32 fieldBits[j]) := by
    intro j hj
    simp [Wasm.Locals.get, L, hj]
  simp only [Wasm.wp_localSet_cons, hSetAddr]
  refine wp_zeroSuffixProgram hGetAddr rfl hAddrFit _ (by rw [hZEnd]; exact hAllocFit)
    (by rw [Nat.add_assoc, hZEnd]; exact hMemBnd) ?_
  refine wp_headerStoresProgram hGetAddr rfl hAddrFit
    (by rw [writeZeroWords_pages]; omega) ?_
  let memHdr := writeCtorHeader
    (writeZeroWords st.mem addr (ConstructorLayout.ofInfo info).usizeFieldsOffset
      (((ConstructorLayout.ofInfo info).allocationBytes -
        (ConstructorLayout.ofInfo info).usizeFieldsOffset) / 4))
    addr info (ConstructorLayout.ofInfo info).allocationBytes
  have hFS := wp_fieldStoresProgram (n := n) (Q := Q)
    (rest := .localGet info.size :: .extendUI32 :: .wrapI64 :: .ret :: rest)
    hGetAddr rfl hAddrFit 0 fieldBits
    { st with mem := memHdr }
    hGetField (by rw [hLen]; omega)
    (by simp [memHdr]; omega)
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
  rw [hLen] at hFS
  exact hFS

/-! ## 5. Byte agreement between `writeCtorBlock` and `allocateConstructor` -/

private theorem writeObjectFields_eq_writeUInt32s (m : LinearMemory) (base start : Nat)
    (words : List Word32) :
    writeObjectFields m base start words =
      m.writeUInt32s (base + headerBytes + 4 * start) (words.map fun w => UInt32.ofNat w.value) := by
  induction words generalizing m start with
  | nil => rfl
  | cons w ws ih =>
      simp only [writeObjectFields, LinearMemory.writeUInt32s, List.map_cons,
        LinearMemory.writeWord32, objectFieldAddress, target]
      cases hOne : m.writeUInt32 (base + headerBytes + 4 * start) (UInt32.ofNat w.value) with
      | error e => rfl
      | ok m1 =>
          simp only [Bind.bind, Except.bind]
          have hStep := ih m1 (start + 1)
          rw [show base + headerBytes + 4 * (start + 1) = base + headerBytes + 4 * start + 4 by omega] at hStep
          exact hStep

private theorem writeCtorHeader_byte {mem : Wasm.Mem} {addr : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {bytes j r : Nat}
    (hFit : addr + headerBytes ≤ UInt32.size)
    (hj : j < 8) (hr : r < 4) :
    (writeCtorHeader mem addr info bytes).bytes (addr + 4 * j + r) =
      LinearMemory.byte32 ((Header.forAllocation .constructor bytes false (UInt32.ofNat info.cidx)
        (UInt32.ofNat info.size) (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize)).words[j]'(by
          simp [Header.words, Header.forAllocation]; omega)) (8 * r) := by
  unfold writeCtorHeader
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
  have hWords : (Header.forAllocation .constructor bytes false (UInt32.ofNat info.cidx)
      (UInt32.ofNat info.size) (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize)).words =
      [ObjectKind.constructor.code, liveFlag, 1, UInt32.ofNat bytes,
        UInt32.ofNat info.cidx, UInt32.ofNat info.size, UInt32.ofNat info.usize,
        UInt32.ofNat info.ssize] := by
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

private theorem allocateConstructor_nonEmpty_facts
    {s0 s1 : MemoryState} {info : Lean.Compiler.LCNF.CtorInfo}
    {fieldBits : List UInt32} {w : Word32}
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0))
    (hLen : fieldBits.length = info.size)
    (hInv : s0.FrontierInvariant)
    (hAlloc : allocateConstructor s0 info (fieldBits.map Word32.ofUInt32).toArray = .ok (s1, w)) :
    let layout := ConstructorLayout.ofInfo info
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
          some ((writeCtorBlock mem addr info fieldBits).bytes (addr + off))) := by
  intro layout
  obtain ⟨hH, hU, hMin, hMod, hRem4, hZEnd⟩ := ctorLayout_facts info nonEmpty
  dsimp only [layout] at *
  have hUDef : (ConstructorLayout.ofInfo info).usizeFieldsOffset = headerBytes + 4 * info.size := by
    simp [ConstructorLayout.ofInfo, target]
  have hAlignCursor : align8 s0.heapCursor = s0.heapCursor :=
    align8_eq_of_mod_eq_zero s0.heapCursor hInv.cursorAligned
  have hAlignBytes : align8 (headerBytes + ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes)) =
      (ConstructorLayout.ofInfo info).allocationBytes := by
    rw [Nat.add_sub_of_le (by omega)]
    exact align8_eq_of_mod_eq_zero _ hMod
  unfold allocateConstructor at hAlloc
  have hSzArr : (fieldBits.map Word32.ofUInt32).toArray.size = info.size := by simpa using hLen
  simp only [hSzArr, ↓reduceIte, Bind.bind, Except.bind] at hAlloc
  cases hCidx : uint32Field "constructor tag" info.cidx with
  | error _ => rw [hCidx] at hAlloc; cases hAlloc
  | ok tag =>
      rw [hCidx] at hAlloc
      have hNotEmptyBool : (info.size = 0 && info.usize = 0 && info.ssize = 0) = false := by
        by_cases h1 : info.size = 0 <;> by_cases h2 : info.usize = 0 <;> by_cases h3 : info.ssize = 0 <;>
          simp_all
      simp only [hNotEmptyBool, Bool.false_eq_true, ↓reduceIte] at hAlloc
      cases hObjF : uint32Field "object-field count" info.size with
      | error _ => rw [hObjF] at hAlloc; cases hAlloc
      | ok objectFields =>
          rw [hObjF] at hAlloc
          cases hUszF : uint32Field "usize-field count" info.usize with
          | error _ => rw [hUszF] at hAlloc; cases hAlloc
          | ok usizeFields =>
              rw [hUszF] at hAlloc
              cases hSclF : uint32Field "scalar byte count" info.ssize with
              | error _ => rw [hSclF] at hAlloc; cases hAlloc
              | ok scalarBytes =>
                  rw [hSclF] at hAlloc
                  dsimp only at hAlloc
                  have hTagEq : tag = UInt32.ofNat info.cidx := by
                    unfold uint32Field at hCidx; split at hCidx <;> cases hCidx; rfl
                  have hObjEq : objectFields = UInt32.ofNat info.size := by
                    unfold uint32Field at hObjF; split at hObjF <;> cases hObjF; rfl
                  have hUszEq : usizeFields = UInt32.ofNat info.usize := by
                    unfold uint32Field at hUszF; split at hUszF <;> cases hUszF; rfl
                  have hSclEq : scalarBytes = UInt32.ofNat info.ssize := by
                    unfold uint32Field at hSclF; split at hSclF <;> cases hSclF; rfl
                  subst hTagEq hObjEq hUszEq hSclEq
                  cases hObjAlloc : s0.allocateObject .constructor
                      ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes) false
                      (UInt32.ofNat info.cidx) (UInt32.ofNat info.size)
                      (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize) with
                  | error _ =>
                      rw [hObjAlloc] at hAlloc; simp [liftMemory] at hAlloc
                  | ok pair =>
                      rcases pair with ⟨sMid, addrW0⟩
                      rw [hObjAlloc] at hAlloc
                      simp only [liftMemory] at hAlloc
                      cases hFWr : writeObjectFields sMid.memory addrW0.value 0
                          (fieldBits.map Word32.ofUInt32).toArray.toList with
                      | error _ =>
                          rw [hFWr] at hAlloc; simp at hAlloc
                      | ok finalMem =>
                          rw [hFWr] at hAlloc
                          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
                          rcases hAlloc with ⟨rfl, rfl⟩
                          unfold MemoryState.allocateObject at hObjAlloc
                          rw [hAlignBytes] at hObjAlloc
                          dsimp only at hObjAlloc
                          cases hRawAlloc : s0.allocate (ConstructorLayout.ofInfo info).allocationBytes with
                          | error _ => rw [hRawAlloc] at hObjAlloc; cases hObjAlloc
                          | ok rawPair =>
                              rcases rawPair with ⟨sRaw, addrW⟩
                              rw [hRawAlloc] at hObjAlloc
                              simp only [Bind.bind, Except.bind] at hObjAlloc
                              cases hHdrWr : (Header.forAllocation .constructor layout.allocationBytes
                                  false (UInt32.ofNat info.cidx) (UInt32.ofNat info.size)
                                  (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize)).write
                                  sRaw.memory addrW with
                              | error _ => rw [hHdrWr] at hObjAlloc; cases hObjAlloc
                              | ok hdrMem =>
                                  rw [hHdrWr] at hObjAlloc
                                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObjAlloc
                                  rcases hObjAlloc with ⟨rfl, rfl⟩
                                  have hPost := MemoryState.allocate_spec s0 sRaw
                                    layout.allocationBytes addrW hRawAlloc
                                  have hAlignAlloc : align8 layout.allocationBytes = layout.allocationBytes :=
                                    align8_eq_of_mod_eq_zero _ hMod
                                  have hAddrEq : addrW.value = s0.heapCursor := by
                                    rw [hPost.addressValue, hAlignCursor]
                                  have hCurEq : sRaw.heapCursor = s0.heapCursor + layout.allocationBytes := by
                                    rw [hPost.cursor, hAlignCursor, hAlignAlloc]
                                  have hRawMemEq : sRaw.memory =
                                      s0.memory.growToFit (s0.heapCursor + layout.allocationBytes) := by
                                    rw [hPost.memory, hAlignCursor, hAlignAlloc]
                                  have hEndInRaw : s0.heapCursor + layout.allocationBytes ≤ sRaw.memory.size := by
                                    rw [← hAddrEq, ← hAlignAlloc]; exact hPost.endInBounds
                                  have hEndSpace : s0.heapCursor + layout.allocationBytes ≤ wordModulus := by
                                    rw [← hAddrEq, ← hAlignAlloc]; exact hPost.endWithinAddressSpace
                                  unfold Header.write at hHdrWr
                                  obtain ⟨hHdrSz, hHdrOut, hHdrIn⟩ := writeUInt32s_facts hHdrWr
                                  have hToList : (fieldBits.map Word32.ofUInt32).toArray.toList =
                                      fieldBits.map Word32.ofUInt32 := rfl
                                  rw [hToList, writeObjectFields_eq_writeUInt32s] at hFWr
                                  have hMapEq : ((fieldBits.map Word32.ofUInt32).map
                                      fun w => UInt32.ofNat w.value) = fieldBits := by
                                    rw [List.map_map]
                                    simp [Function.comp_def, Word32.ofUInt32, UInt32.ofNat_toNat]
                                  rw [hMapEq, hAddrEq, Nat.mul_zero, Nat.add_zero] at hFWr
                                  obtain ⟨hFldSz, hFldOut, hFldIn⟩ := writeUInt32s_facts hFWr
                                  dsimp only [layout] at *
                                  have hFinalSz : finalMem.size =
                                      (s0.memory.growToFit (s0.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes)).size := by
                                    rw [hFldSz, hHdrSz, hRawMemEq]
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
                                    rw [hFldOut x (by omega), hHdrOut x (by rw [hAddrEq]; omega), hRawMemEq]
                                    have hInS0 : x < s0.memory.size := Nat.lt_of_lt_of_le hLt hInv.cursorInBounds
                                    have hInGrow : x < (s0.memory.growToFit
                                        (s0.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes)).size :=
                                      Nat.lt_of_lt_of_le hLt (by rw [← hRawMemEq]; omega)
                                    rw [growToFit_byte hInGrow, ite_eq_left hInS0]
                                  have hFinalAbove : ∀ x, s0.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤ x →
                                      x < finalMem.size → finalMem[x]? = some 0 := by
                                    intro x hGe hLt
                                    rw [hFldOut x (by rw [hLen]; omega),
                                      hHdrOut x (by rw [hAddrEq]; simp [Header.words, Header.forAllocation]; unfold headerBytes at *; omega)]
                                    exact hRawZero x (by omega) (by rw [← hHdrSz, ← hFldSz]; exact hLt)
                                  have hFinalInv : ({ sRaw with memory := finalMem } : MemoryState).FrontierInvariant := {
                                    cursorAligned := by
                                      rw [hCurEq]
                                      have hCA := hInv.cursorAligned
                                      change (s0.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes) % 8 = 0
                                      change s0.heapCursor % 8 = 0 at hCA
                                      omega
                                    cursorInBounds := by rw [hCurEq, hFldSz, hHdrSz]; exact hEndInRaw
                                    unusedZero := fun x hGe hLt => hFinalAbove x (by rwa [← hCurEq]) hLt }
                                  refine ⟨hAddrEq, hCurEq, hFinalSz, by rw [hFldSz, hHdrSz]; exact hEndInRaw,
                                    hEndSpace, hFinalInv, hFinalBelow, hFinalAbove, ?_⟩
                                  intro off hOff mem addr hAddrFit
                                  by_cases hInHdr : off < headerBytes
                                  · have hJ : off / 4 < 8 := by unfold headerBytes at hInHdr; omega
                                    have hR : off % 4 < 4 := Nat.mod_lt off (by decide)
                                    have hSplit : off = 4 * (off / 4) + off % 4 := (Nat.div_add_mod off 4).symm
                                    rw [hFldOut (s0.heapCursor + off) (by omega)]
                                    have hHdrByte := hHdrIn (off / 4)
                                      (by simp [Header.words, Header.forAllocation]; exact hJ) (off % 4) hR
                                    rw [hAddrEq, Nat.add_assoc, ← hSplit] at hHdrByte
                                    rw [hHdrByte]
                                    unfold writeCtorBlock
                                    rw [writeFieldWords_outside (addr := addr) (start := 0) (x := addr + off)
                                      (by rw [hLen]; omega) (by omega)]
                                    have hWCH := writeCtorHeader_byte (mem := writeZeroWords mem addr
                                      (ConstructorLayout.ofInfo info).usizeFieldsOffset
                                      (((ConstructorLayout.ofInfo info).allocationBytes - (ConstructorLayout.ofInfo info).usizeFieldsOffset) / 4))
                                      (addr := addr) (info := info) (bytes := (ConstructorLayout.ofInfo info).allocationBytes)
                                      (by omega) hJ hR
                                    rw [Nat.add_assoc, ← hSplit] at hWCH
                                    rw [hWCH]
                                  · by_cases hInFld : off < (ConstructorLayout.ofInfo info).usizeFieldsOffset
                                    · have hJ : (off - headerBytes) / 4 < fieldBits.length := by
                                        rw [hLen]; omega
                                      have hR : (off - headerBytes) % 4 < 4 := Nat.mod_lt _ (by decide)
                                      have hFByte := hFldIn ((off - headerBytes) / 4) hJ ((off - headerBytes) % 4) hR
                                      rw [show s0.heapCursor + off =
                                          s0.heapCursor + headerBytes + 4 * ((off - headerBytes) / 4) +
                                            (off - headerBytes) % 4 by omega]
                                      rw [hFByte]
                                      unfold writeCtorBlock
                                      have hWF := writeFieldWords_inside
                                        (mem := writeCtorHeader (writeZeroWords mem addr (ConstructorLayout.ofInfo info).usizeFieldsOffset
                                          (((ConstructorLayout.ofInfo info).allocationBytes - (ConstructorLayout.ofInfo info).usizeFieldsOffset) / 4))
                                          addr info (ConstructorLayout.ofInfo info).allocationBytes)
                                        (addr := addr) (start := 0) (j := (off - headerBytes) / 4)
                                        (r := (off - headerBytes) % 4) (ws := fieldBits)
                                        (by rw [hLen]; omega) hJ hR
                                      rw [Nat.zero_add] at hWF
                                      rw [show addr + off =
                                          addr + headerBytes + 4 * ((off - headerBytes) / 4) +
                                            (off - headerBytes) % 4 by omega]
                                      rw [hWF]
                                    · rw [hFldOut (s0.heapCursor + off) (by rw [hLen]; omega)]
                                      rw [hHdrOut (s0.heapCursor + off) (by
                                        rw [hAddrEq]; simp [Header.words, Header.forAllocation]
                                        unfold headerBytes at hInHdr; omega)]
                                      rw [hRawZero (s0.heapCursor + off) (by omega) (by omega)]
                                      unfold writeCtorBlock
                                      rw [writeFieldWords_outside (by rw [hLen]; omega) (by rw [hLen]; omega)]
                                      rw [writeCtorHeader_outside (by omega) (by omega)]
                                      have hWZ := writeZeroWords_inside (mem := mem) (addr := addr)
                                        (offset := (ConstructorLayout.ofInfo info).usizeFieldsOffset)
                                        (count := ((ConstructorLayout.ofInfo info).allocationBytes - (ConstructorLayout.ofInfo info).usizeFieldsOffset) / 4)
                                        (k := off - (ConstructorLayout.ofInfo info).usizeFieldsOffset)
                                        (by omega) (by omega)
                                      rw [show addr + off = addr + (ConstructorLayout.ofInfo info).usizeFieldsOffset +
                                          (off - (ConstructorLayout.ofInfo info).usizeFieldsOffset) by omega]
                                      rw [hWZ]

private theorem allocateConstructor_nonEmpty_succeeds_of_fit
    {s : MemoryState} {info : Lean.Compiler.LCNF.CtorInfo} {fieldBits : List UInt32}
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0))
    (hLen : fieldBits.length = info.size)
    (hBase : heapBase ≤ s.heapCursor)
    (hAligned : s.heapCursor % target.heapAlignment = 0)
    (hCidx : info.cidx < UInt32.size)
    (hSize : info.size < UInt32.size)
    (hUsize : info.usize < UInt32.size)
    (hSsize : info.ssize < UInt32.size)
    (hEndFit : s.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus) :
    ∃ s' w, allocateConstructor s info (fieldBits.map Word32.ofUInt32).toArray = .ok (s', w) := by
  let layout := ConstructorLayout.ofInfo info
  obtain ⟨hH, hU, hMin, hMod, _, _⟩ := ctorLayout_facts info nonEmpty
  have hAlignCur : align8 s.heapCursor = s.heapCursor := align8_eq_of_mod_eq_zero _ hAligned
  have hAlignBytes : align8 layout.allocationBytes = layout.allocationBytes :=
    align8_eq_of_mod_eq_zero _ hMod
  have hCurLt : s.heapCursor < wordModulus := by omega
  let addrW : Word32 := ⟨s.heapCursor, hCurLt⟩
  have hClass : addrW.classify = .heap := by
    unfold Word32.classify addrW
    have hNe0 : s.heapCursor ≠ 0 := by unfold heapBase at hBase; omega
    have hEven : s.heapCursor % 2 ≠ 1 := by change s.heapCursor % 8 = 0 at hAligned; omega
    simp [hNe0, hEven, hAligned]
  let sRaw : MemoryState :=
    { s with
      memory := s.memory.growToFit (s.heapCursor + layout.allocationBytes)
      heapCursor := s.heapCursor + layout.allocationBytes }
  have hRaw : s.allocate layout.allocationBytes = .ok (sRaw, addrW) := by
    unfold MemoryState.allocate
    dsimp only [layout, sRaw] at *
    have hNotLt : ¬ (ConstructorLayout.ofInfo info).allocationBytes < headerBytes := by omega
    have hNotOver : ¬ wordModulus < s.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes := by omega
    simp [hNotLt, hAlignCur, hAlignBytes, hNotOver, Word32.ofNat?, hCurLt, addrW, hClass,
      pure, Except.pure]
  have hGrowGe : s.heapCursor + layout.allocationBytes ≤
      (s.memory.growToFit (s.heapCursor + layout.allocationBytes)).size :=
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
  have hHdrOk := hWriteU32s (s.memory.growToFit (s.heapCursor + layout.allocationBytes)) addrW.value
    (Header.forAllocation .constructor layout.allocationBytes false (UInt32.ofNat info.cidx)
      (UInt32.ofNat info.size) (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize)).words
    (by simp [Header.words, Header.forAllocation, addrW]; unfold headerBytes at *; dsimp only [layout] at *; omega)
  obtain ⟨hdrMem, hHdrWr, hHdrSz⟩ := hHdrOk
  have hFldOk := hWriteU32s hdrMem (addrW.value + headerBytes + 4 * 0)
    ((fieldBits.map Word32.ofUInt32).map fun w => UInt32.ofNat w.value)
    (by
      rw [hHdrSz]; simp only [List.length_map, hLen, addrW]
      have hUDef : layout.usizeFieldsOffset = headerBytes + 4 * info.size := by
        simp [layout, ConstructorLayout.ofInfo, target]
      dsimp only [layout] at *; omega)
  obtain ⟨finalMem, hFldWr, _⟩ := hFldOk
  refine ⟨({ s with memory := finalMem, heapCursor := s.heapCursor + layout.allocationBytes } : MemoryState), addrW, ?_⟩
  unfold allocateConstructor
  have hNotEmptyBool : (info.size = 0 && info.usize = 0 && info.ssize = 0) = false := by
    by_cases h1 : info.size = 0 <;> by_cases h2 : info.usize = 0 <;> by_cases h3 : info.ssize = 0 <;>
      simp_all
  have hSzArr : (fieldBits.map Word32.ofUInt32).toArray.size = info.size := by simpa using hLen
  have hObjAlloc : s.allocateObject .constructor (layout.allocationBytes - headerBytes) false
      (UInt32.ofNat info.cidx) (UInt32.ofNat info.size) (UInt32.ofNat info.usize)
      (UInt32.ofNat info.ssize) =
      .ok ({ s with memory := hdrMem, heapCursor := s.heapCursor + layout.allocationBytes }, addrW) := by
    unfold MemoryState.allocateObject Header.write
    dsimp only [layout] at hRaw hAlignBytes hHdrWr ⊢
    rw [Nat.add_sub_of_le (by omega), hAlignBytes, hRaw]
    simp only [Bind.bind, Except.bind, pure, Except.pure, sRaw]
    dsimp only [layout] at hHdrWr ⊢
    rw [hHdrWr]
  have hFWr' : writeObjectFields hdrMem addrW.value 0
      (fieldBits.map Word32.ofUInt32).toArray.toList = .ok finalMem := by
    change writeObjectFields hdrMem addrW.value 0 (fieldBits.map Word32.ofUInt32) = .ok finalMem
    rw [writeObjectFields_eq_writeUInt32s]; exact hFldWr
  dsimp only [layout] at hObjAlloc ⊢
  simp [hSzArr, uint32Field, hCidx, hSize, hUsize, hSsize, hNotEmptyBool,
    liftMemory, Bind.bind, Except.bind, pure, Except.pure, hObjAlloc, hFWr']

private theorem allocateConstructor_nonEmpty_addr
    {s s' : MemoryState} {info : Lean.Compiler.LCNF.CtorInfo}
    {fieldBits : List UInt32} {w : Word32}
    (nonEmpty : ¬ (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0))
    (hLen : fieldBits.length = info.size)
    (hAligned : s.heapCursor % target.heapAlignment = 0)
    (hAlloc : allocateConstructor s info (fieldBits.map Word32.ofUInt32).toArray = .ok (s', w)) :
    w.value = s.heapCursor ∧
    s.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus := by
  obtain ⟨_, _, hMin, hMod, _, _⟩ := ctorLayout_facts info nonEmpty
  have hAlignCur : align8 s.heapCursor = s.heapCursor := align8_eq_of_mod_eq_zero _ hAligned
  have hAlignBytes : align8 (headerBytes + ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes)) =
      (ConstructorLayout.ofInfo info).allocationBytes := by
    rw [Nat.add_sub_of_le (by omega)]; exact align8_eq_of_mod_eq_zero _ hMod
  have hAlignAlloc : align8 (ConstructorLayout.ofInfo info).allocationBytes =
      (ConstructorLayout.ofInfo info).allocationBytes :=
    align8_eq_of_mod_eq_zero _ hMod
  have hNotEmptyBool : (info.size = 0 && info.usize = 0 && info.ssize = 0) = false := by
    by_cases h1 : info.size = 0 <;> by_cases h2 : info.usize = 0 <;> by_cases h3 : info.ssize = 0 <;>
      simp_all
  unfold allocateConstructor at hAlloc
  have hSzArr : (fieldBits.map Word32.ofUInt32).toArray.size = info.size := by simpa using hLen
  simp only [hSzArr, ↓reduceIte, Bind.bind, Except.bind] at hAlloc
  cases hCidx : uint32Field "constructor tag" info.cidx with
  | error _ => rw [hCidx] at hAlloc; cases hAlloc
  | ok tag =>
      rw [hCidx] at hAlloc; simp only [hNotEmptyBool, Bool.false_eq_true, ↓reduceIte] at hAlloc
      cases hObjF : uint32Field "object-field count" info.size with
      | error _ => rw [hObjF] at hAlloc; cases hAlloc
      | ok objectFields =>
          rw [hObjF] at hAlloc
          cases hUszF : uint32Field "usize-field count" info.usize with
          | error _ => rw [hUszF] at hAlloc; cases hAlloc
          | ok usizeFields =>
              rw [hUszF] at hAlloc
              cases hSclF : uint32Field "scalar byte count" info.ssize with
              | error _ => rw [hSclF] at hAlloc; cases hAlloc
              | ok scalarBytes =>
                  rw [hSclF] at hAlloc
                  dsimp only at hAlloc
                  cases hObjAlloc : s.allocateObject .constructor
                      ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes) false tag objectFields usizeFields scalarBytes with
                  | error _ => rw [hObjAlloc] at hAlloc; simp [liftMemory] at hAlloc
                  | ok pair =>
                      rcases pair with ⟨sMid, addrW0⟩
                      rw [hObjAlloc] at hAlloc; simp only [liftMemory] at hAlloc
                      cases hFWr : writeObjectFields sMid.memory addrW0.value 0
                          (fieldBits.map Word32.ofUInt32).toArray.toList with
                      | error _ => rw [hFWr] at hAlloc; simp at hAlloc
                      | ok finalMem =>
                          rw [hFWr] at hAlloc
                          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
                          rcases hAlloc with ⟨rfl, rfl⟩
                          unfold MemoryState.allocateObject at hObjAlloc
                          rw [hAlignBytes] at hObjAlloc
                          dsimp only at hObjAlloc
                          cases hRaw : s.allocate (ConstructorLayout.ofInfo info).allocationBytes with
                          | error _ => rw [hRaw] at hObjAlloc; cases hObjAlloc
                          | ok rawPair =>
                              rcases rawPair with ⟨sRaw, addrW⟩
                              rw [hRaw] at hObjAlloc
                              simp only [Bind.bind, Except.bind] at hObjAlloc
                              cases hHdr : (Header.forAllocation .constructor (ConstructorLayout.ofInfo info).allocationBytes
                                  false tag objectFields usizeFields scalarBytes).write sRaw.memory addrW with
                              | error _ => rw [hHdr] at hObjAlloc; cases hObjAlloc
                              | ok hdrMem =>
                                  rw [hHdr] at hObjAlloc
                                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObjAlloc
                                  rcases hObjAlloc with ⟨rfl, rfl⟩
                                  have hPost := MemoryState.allocate_spec s sRaw
                                    (ConstructorLayout.ofInfo info).allocationBytes addrW hRaw
                                  have hAddrEq : addrW.value = s.heapCursor := by
                                    rw [hPost.addressValue, hAlignCur]
                                  exact ⟨hAddrEq, by
                                    rw [← hAddrEq, ← hAlignAlloc]; exact hPost.endWithinAddressSpace⟩

private theorem decodeConstructorWords_i32 :
    ∀ (idx : Nat) (args : List Value) (ws : List Word32),
      decodeConstructorWords idx args = .ok ws →
      ∃ bits : List UInt32,
        args = bits.map Value.i32 ∧ ws = bits.map Word32.ofUInt32 := by
  intro idx args
  induction args generalizing idx with
  | nil =>
      intro ws h
      cases h
      exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
      intro ws h
      cases v with
      | i32 b =>
          unfold decodeConstructorWords at h
          cases hTail : decodeConstructorWords (idx + 1) vs with
          | error _ => rw [hTail] at h; simp [Bind.bind, Except.bind] at h
          | ok tw =>
              rw [hTail] at h
              simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
              subst ws
              obtain ⟨bits, rfl, rfl⟩ := ih (idx + 1) tw hTail
              exact ⟨b :: bits, rfl, rfl⟩
      | _ => simp [decodeConstructorWords] at h

/-! ## 6. `StoreView` execution theorems (`allocCtor_empty_runs`, `allocCtor_storeView_runs`, `allocCtor_storeView_oom`) -/

/-- Empty constructor (`info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0`):
`constructorFunction` returns the immediate tagged word without modifying the store. -/
theorem allocCtor_empty_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal i : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : Array AbiKind} {result : AbiKind}
    {f : Fir.Wasm.Function} {g : Wasm.Function}
    {b : Store Unit} {tail : List Value}
    (empty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0)
    (emitted : constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g) :
    TerminatesWith {} n i b tail
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat (info.cidx * 2 + 1)) :: tail) := by
  obtain ⟨_, _, _, hP, hR, hL, hB⟩ := ctor_empty_shape empty emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBodyAdap : FirTalos.instructions sm f [] f.body =
      .ok [.const (UInt32.ofNat (info.cidx * 2 + 1)), .ret] := by
    rw [hB]
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  have hBody : g.body = [.const (UInt32.ofNat (info.cidx * 2 + 1)), .ret] ++
      FirTalos.functionTerminal sm f := adapted_body_eq adapted hBodyAdap
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 0 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_zero, List.reverse_nil, List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    hResults, List.take_succ_cons, List.drop_zero]
  exact ⟨trivial, trivial⟩

/-- Main `StoreView` theorem for `ResidentConstructor.constructorFunction`:
when `allocCtorReuse` returns `vs` and `a'` from a `StoreView`-related pair `(a, b)`,
the emitted constructor helper either returns the exact same `vs` restoring
`StoreView start g a' final` (plus `FrontierInvariant`, page alignment, and
zero-above-pages hygiene), or traps with `setFrontierStore b g oomFrontierMark` on OOM. -/
theorem allocCtor_storeView_runs_with_oom_guard {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g ordinal i allocFnIdx : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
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
    (emitted : constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some gFn)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (ran : allocCtorReuse info fields a args = .Return vs a') :
    TerminatesWith {} n i b (args.reverse ++ tail)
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
      ∃ fuel, (∀ more ≥ fuel,
        Wasm.run more n i b (args.reverse ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
        ¬ (a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) := by
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans hStartBase hStartLe
  unfold allocCtorReuse at ran
  dsimp only at ran
  by_cases hArity : args.length = fields.size
  · simp only [hArity, ↓reduceIte] at ran
    cases hDec : decodeConstructorWords 0 args with
    | error _ => rw [hDec] at ran; cases ran
    | ok ws =>
        rw [hDec] at ran
        obtain ⟨fieldBits, rfl, rfl⟩ := decodeConstructorWords_i32 0 args ws hDec
        unfold allocStep allocateIn at ran
        by_cases hEmpty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0
        · -- Empty constructor
          obtain ⟨hFSz, hTag, _, _, _, _, _⟩ := ctor_empty_shape hEmpty emitted
          have hBitsNil : fieldBits = [] :=
            List.eq_nil_of_length_eq_zero (by simpa [hFSz] using hArity)
          subst fieldBits
          have hPlain : ∀ s, allocateConstructor s info #[] =
              .ok (s, Word32.encodeImmediate info.cidx hTag) := by
            intro s
            unfold allocateConstructor
            have hCidxLt : info.cidx < UInt32.size := by
              unfold maxImmediatePayload UInt32.size at *; omega
            have hFits : Fir.LeanIR.Spec.layoutFits .bits32 .leanC info = true := by
              unfold Fir.LeanIR.Spec.layoutFits
              simp only [Fir.LeanIR.CoreBodies.ctorInfo_isRef]
              simp only [hEmpty.1, hEmpty.2.1, hEmpty.2.2, Nat.lt_irrefl, decide_false,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
              unfold Fir.LeanIR.WordSize.maxTaggedPayload
              unfold maxImmediatePayload at hTag
              omega
            have hMod1 : info.cidx % 4294967296 = info.cidx := Nat.mod_eq_of_lt hCidxLt
            have hMod2 : info.cidx % 18446744073709551616 = info.cidx :=
              Nat.mod_eq_of_lt (Nat.lt_trans hCidxLt (by decide))
            simp [hEmpty.1, hEmpty.2.1, hEmpty.2.2, uint32Field, hCidxLt, hFits,
              encodeTagged, hMod1, hMod2, hTag, Bind.bind, Except.bind]
          have hTake0 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 = none := by
            cases hT : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 with
            | none => rfl
            | some pair =>
                obtain ⟨before, after, hEq, _, _, hBytes⟩ := takeExact_split hT
                have hLeast := sv.lists.least pair.1 (by simp [hEq])
                unfold leastReusable headerBytes at hLeast; omega
          have hEmptyArr : (List.map Word32.ofUInt32 ([] : List UInt32)).toArray = #[] := rfl
          dsimp only at ran
          rw [hEmptyArr] at ran
          simp only [clearFailure, hPlain, Nat.sub_self, hTake0, Except.map] at ran
          cases ran
          left
          have hRuns := allocCtor_empty_runs (n := n) (f := f) (g := gFn) (i := i)
            (b := b) (tail := tail) hEmpty emitted adapted notImport found
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, rfl, rfl⟩ := hRuns fuel hle
          refine ⟨_, _, hRun, by simp [Word32.encodeImmediate], ?_, ?_, ?_, ?_, ?_, hZeroAbove, hCap,
            rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
          · exact ⟨by simpa [setHeap, replaceHeap, clearFailure] using sv.memory,
              by simpa [setHeap, replaceHeap, clearFailure] using sv.lists,
              by simpa [setHeap, replaceHeap, clearFailure] using sv.frontier⟩
          · simpa [setHeap, replaceHeap, clearFailure] using hStartLe
          · simpa [setHeap, replaceHeap, clearFailure] using hReleasedStart
          · simpa [setHeap, replaceHeap, clearFailure] using hInvS
          · simpa [setHeap, replaceHeap, clearFailure] using hPageAligned
        · -- Heap-allocated constructor
          obtain ⟨hSz, _, hAllocFit, hCidx, hSize, hUsize, hSsize, hP, hR, hL, _⟩ :=
            ctor_heap_shape hEmpty emitted
          obtain ⟨_, _, hMin, hMod, _, _⟩ := ctorLayout_facts info hEmpty
          obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
            FirTalos.Correctness.function_preserves_signature adapted
          have hBody : gFn.body = heapCtorProgram allocFnIdx info ++ FirTalos.functionTerminal sm f :=
            adapted_body_eq adapted (heapCtor_body_adapted hEmpty emitted callAlloc)
          have hLen : fieldBits.length = info.size := by simpa [hSz] using hArity
          have hParams : gFn.params.length = info.size := by rw [paramsEq, hP]; simp [hSz]
          have hLocals : gFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
          have hResults : gFn.results.length = 1 := by rw [resultsEq, hR]; rfl
          have hTakeArgs : (((fieldBits.map Value.i32).reverse ++ tail).take gFn.numParams).reverse =
              fieldBits.map Value.i32 := by
            rw [Wasm.Function.numParams, hParams, ← hLen]
            have hRevLen : (fieldBits.map Value.i32).reverse.length = fieldBits.length := by simp
            rw [← hRevLen, List.take_left, List.reverse_reverse]
          have hDropArgs : ((fieldBits.map Value.i32).reverse ++ tail).drop gFn.numParams = tail := by
            rw [Wasm.Function.numParams, hParams, ← hLen]
            have hRevLen : (fieldBits.map Value.i32).reverse.length = fieldBits.length := by simp
            rw [← hRevLen, List.drop_left]
          have hHere := atFrontier_of_storeView sv hBase
          simp only [clearFailure] at ran
          cases hInit : allocateConstructor .initial info (fieldBits.map Word32.ofUInt32).toArray with
          | error _ =>
              rw [hInit] at ran; dsimp only at ran
              cases hBump : allocateConstructor a.host.runtime.heap info
                  (fieldBits.map Word32.ofUInt32).toArray with
              | error _ => rw [hBump] at ran; simp [Except.map, trap] at ran
              | ok pair =>
                  obtain ⟨_, hEndSpace⟩ := allocateConstructor_nonEmpty_addr hEmpty hLen
                    hHere.aligned hBump
                  have hInitLe : MemoryState.initial.heapCursor +
                      (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus := by
                    change 1024 + (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus
                    unfold heapBase at hBase; omega
                  obtain ⟨_, _, hInitOk⟩ := allocateConstructor_nonEmpty_succeeds_of_fit
                    hEmpty hLen (by decide) (by decide) hCidx hSize hUsize hSsize hInitLe
                  rw [hInitOk] at hInit; cases hInit
          | ok initPair =>
              rcases initPair with ⟨tInit, aInit⟩
              rw [hInit] at ran; dsimp only at ran
              obtain ⟨hInitAddr, hInitCur, _, hInitEndIn, _, _, _, _, hInitByte⟩ :=
                allocateConstructor_nonEmpty_facts hEmpty hLen
                  memoryState_initial_frontierInvariant hInit
              have hDiff : tInit.heapCursor - MemoryState.initial.heapCursor =
                  (ConstructorLayout.ofInfo info).allocationBytes := by
                rw [hInitCur]; omega
              rw [hDiff] at ran
              cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
                  (ConstructorLayout.ofInfo info).allocationBytes with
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
                  let mem2 := writeCtorBlock mem1 blk.address.value info fieldBits
                  have hSV2 : StoreView start g
                      (setHeap a (a.host.runtime.heap.moveTo tInit aInit blk) rest)
                      { b with mem := mem2 } :=
                    storeView_after_block_reuse sv hStartBase hBlkStart hTake hPlace hLists1
                      (by simp [mem2, mem1, Wasm.Mem.write32])
                      (fun x hOut => writeCtorBlock_outside hEmpty hLen (by omega) hOut)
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
                      writeCtorBlock_outside hEmpty hLen (by omega)
                        (by unfold wasmPageBytes at hGeB; omega)
                    have hPlaceLt : place.toNat + 4 ≤ a.host.runtime.heap.heapCursor := by
                      rcases hPlace with rfl | ⟨y, hy, rfl⟩
                      · have hSL := slot_lt (ConstructorLayout.ofInfo info).allocationBytes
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
                      hFits (fun x hOut => writeCtorBlock_outside hEmpty hLen (by omega) hOut)
                  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
                  rw [hBody]
                  simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, heapCtorProgram, List.append_assoc,
                    List.cons_append, List.nil_append, Wasm.wp_const_cons]
                  refine Wasm.wp_call_tw hAllocRuns ?_
                  rintro st' vs' ⟨rfl, rfl⟩
                  refine wp_heapCtor_after_alloc hEmpty hLen hAllocFit (by omega)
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
                  cases hBump : allocateConstructor a.host.runtime.heap info
                      (fieldBits.map Word32.ofUInt32).toArray with
                  | error _ => rw [hBump] at ran; simp [Except.map, trap] at ran
                  | ok pair =>
                      rcases pair with ⟨s', w⟩
                      rw [hBump] at ran; simp only [Except.map] at ran
                      have hCur' : s'.heapCursor =
                          a.host.runtime.heap.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes := by
                        obtain ⟨_, hCur', _, _, _, _, _, _, _⟩ :=
                          allocateConstructor_nonEmpty_facts hEmpty hLen hInvS hBump
                        exact hCur'
                      have hPost' :
                          (setHeap (clearFailure a) s' a.host.runtime.heap.released).host.runtime.heap.heapCursor =
                            a.host.runtime.heap.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes := by
                        simpa [setHeap, replaceHeap, clearFailure] using hCur'
                      cases ran
                      by_cases hFits : a.host.runtime.heap.heapCursor +
                          (ConstructorLayout.ofInfo info).allocationBytes < UInt32.size
                      · by_cases hRoom : pagesFor (a.host.runtime.heap.heapCursor +
                            (ConstructorLayout.ofInfo info).allocationBytes) ≤ b.memoryCap n 0
                        · -- Bump path!
                          left
                          obtain ⟨hHere1, hLists1, hCap1, hAllocRuns⟩ :=
                            allocBlock_storeView_bump sv hBase hCap allocAdapted allocNotImport allocFound
                              memory32 hTake (by omega) hMod hFits hRoom
                          obtain ⟨hWAddr, hCur', hSz', _, _, hInv', hBelow', hAbove', hByte'⟩ :=
                            allocateConstructor_nonEmpty_facts hEmpty hLen hInvS hBump
                          let b1 := bumped b g (a.host.runtime.heap.heapCursor +
                            (ConstructorLayout.ofInfo info).allocationBytes)
                          let mem2 := writeCtorBlock b1.mem a.host.runtime.heap.heapCursor info fieldBits
                          obtain ⟨hPA', hZA', hSV2⟩ :=
                            storeView_after_block_bump sv hBase hStartLe hInvS hPageAligned hZeroAbove
                              hMod hFits hHere1 hLists1 (writeCtorBlock_pages ..)
                              (fun x hOut => writeCtorBlock_outside hEmpty hLen (by omega) hOut)
                              hCur' hSz' hBelow' hAbove'
                              (fun off hOff => hByte' off hOff b1.mem a.host.runtime.heap.heapCursor (by omega))
                          obtain ⟨hBFrame, hGLen, hGOther⟩ :=
                            bumped_globals_frame b g (a.host.runtime.heap.heapCursor +
                              (ConstructorLayout.ofInfo info).allocationBytes) mem2
                          have hReport2 : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x :=
                            fun x _ hHi =>
                              writeCtorBlock_outside hEmpty hLen (by omega) (.inl (Nat.lt_of_lt_of_le hHi hStartLe))
                          apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
                          rw [hBody]
                          simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, heapCtorProgram, List.append_assoc,
                            List.cons_append, List.nil_append, Wasm.wp_const_cons]
                          refine Wasm.wp_call_tw hAllocRuns ?_
                          rintro st' vs' ⟨rfl, rfl⟩
                          refine wp_heapCtor_after_alloc hEmpty hLen hAllocFit (by omega)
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
                          have hNoStrong :
                              ¬ ((setHeap (clearFailure a) s' a.host.runtime.heap.released).host.runtime.heap.heapCursor < UInt32.size ∧
                                b.memoryCap n 0 = 65536) := by
                            rintro ⟨hPostLt, hCapEq⟩
                            rw [hPost'] at hPostLt
                            have hPageQ :
                                (a.host.runtime.heap.heapCursor +
                                  (ConstructorLayout.ofInfo info).allocationBytes - 1) / 65536 < 65536 := by
                              rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)]
                              have hU32 : UInt32.size = 4294967296 := rfl
                              rw [hU32] at hPostLt
                              omega
                            have hPages : pagesFor
                                (a.host.runtime.heap.heapCursor +
                                  (ConstructorLayout.ofInfo info).allocationBytes) ≤ 65536 := by
                              simpa [pagesFor, wasmPageBytes] using
                                (show (a.host.runtime.heap.heapCursor +
                                  (ConstructorLayout.ofInfo info).allocationBytes - 1) / 65536 + 1 ≤ 65536 by omega)
                            rw [hCapEq] at hRoom
                            exact hRoom hPages
                          have hOom := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport
                            allocFound memory32 hTake (by omega) hMod hAllocFit
                            (.inr ⟨Nat.lt_of_le_of_lt hCap (Nat.lt_of_not_ge hRoom),
                              Nat.lt_of_not_ge hRoom⟩)
                          have runOom : ∃ fuel, ∀ more ≥ fuel,
                              Wasm.run more n i b ((fieldBits.map Value.i32).reverse ++ tail) {} =
                                .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
                            refine traps_of_wp notImport found ?_
                            rw [hBody]
                            simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, heapCtorProgram,
                              List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_const_cons]
                            exact wp_call_trap hOom rfl
                          obtain ⟨fuel, run⟩ := runOom
                          exact ⟨fuel, run, hNoStrong⟩
                      · -- Frontier + bytes = UInt32.size wraparound OOM!
                        right
                        have hNoStrong :
                            ¬ ((setHeap (clearFailure a) s' a.host.runtime.heap.released).host.runtime.heap.heapCursor < UInt32.size ∧
                              b.memoryCap n 0 = 65536) := by
                          rintro ⟨hPostLt, _⟩
                          rw [hPost'] at hPostLt
                          omega
                        have hOom := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport
                          allocFound memory32 hTake (by omega) hMod hAllocFit
                          (.inl (Nat.le_of_not_lt hFits))
                        have runOom : ∃ fuel, ∀ more ≥ fuel,
                            Wasm.run more n i b ((fieldBits.map Value.i32).reverse ++ tail) {} =
                              .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
                          refine traps_of_wp notImport found ?_
                          rw [hBody]
                          simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, heapCtorProgram,
                            List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_const_cons]
                          exact wp_call_trap hOom rfl
                        obtain ⟨fuel, run⟩ := runOom
                        exact ⟨fuel, run, hNoStrong⟩
  · simp [hArity, trap] at ran

/-- The original StoreView result, projected from the stronger OOM guard. -/
theorem allocCtor_storeView_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g ordinal i allocFnIdx : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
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
    (emitted : constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some gFn)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (ran : allocCtorReuse info fields a args = .Return vs a') :
    TerminatesWith {} n i b (args.reverse ++ tail)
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
        Wasm.run more n i b (args.reverse ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  rcases allocCtor_storeView_runs_with_oom_guard sv hStartBase hStartLe hReleasedStart hInvS
      hPageAligned hZeroAbove hCap memory32 emitted adapted callAlloc allocAdapted notImport
      found allocNotImport allocFound ran with hReturn | ⟨fuel, hTrap, _⟩
  · exact Or.inl hReturn
  · exact Or.inr ⟨fuel, hTrap⟩

/-- OOM trap theorem over `StoreView`: whenever `allocCtorReuse` traps on valid-arity,
valid-`i32`-lane arguments, the emitted helper traps in `setFrontierStore b g oomFrontierMark`. -/
theorem allocCtor_storeView_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g ordinal i allocFnIdx : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args tail : List Value} {msg : String}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (memory32 : n.memIs64 = false)
    (emitted : constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some gFn)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (hArity : args.length = fields.size)
    (hLanes : (decodeConstructorWords 0 args).isOk = true)
    (ran : allocCtorReuse info fields a args = .Trap a' msg) :
    ∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n i b (args.reverse ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  cases hDec : decodeConstructorWords 0 args with
  | error _ => rw [hDec] at hLanes; cases hLanes
  | ok ws =>
      obtain ⟨fieldBits, rfl, rfl⟩ := decodeConstructorWords_i32 0 args ws hDec
      unfold allocCtorReuse at ran
      simp only [hArity, ↓reduceIte, hDec] at ran
      unfold allocStep allocateIn at ran
      by_cases hEmpty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0
      · obtain ⟨hFSz, hTag, _, _, _, _, _⟩ := ctor_empty_shape hEmpty emitted
        have hBitsNil : fieldBits = [] :=
          List.eq_nil_of_length_eq_zero (by simpa [hFSz] using hArity)
        subst fieldBits
        have hPlain : ∀ s, allocateConstructor s info #[] =
            .ok (s, Word32.encodeImmediate info.cidx hTag) := by
          intro s
          unfold allocateConstructor
          have hCidxLt : info.cidx < UInt32.size := by
            unfold maxImmediatePayload UInt32.size at *; omega
          have hFits : Fir.LeanIR.Spec.layoutFits .bits32 .leanC info = true := by
            unfold Fir.LeanIR.Spec.layoutFits
            simp only [Fir.LeanIR.CoreBodies.ctorInfo_isRef]
            simp only [hEmpty.1, hEmpty.2.1, hEmpty.2.2, Nat.lt_irrefl, decide_false,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            unfold Fir.LeanIR.WordSize.maxTaggedPayload
            unfold maxImmediatePayload at hTag
            omega
          have hMod1 : info.cidx % 4294967296 = info.cidx := Nat.mod_eq_of_lt hCidxLt
          have hMod2 : info.cidx % 18446744073709551616 = info.cidx :=
            Nat.mod_eq_of_lt (Nat.lt_trans hCidxLt (by decide))
          simp [hEmpty.1, hEmpty.2.1, hEmpty.2.2, uint32Field, hCidxLt, hFits,
            encodeTagged, hMod1, hMod2, hTag, Bind.bind, Except.bind]
        have hTake0 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 = none := by
          cases hT : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 with
          | none => rfl
          | some pair =>
              obtain ⟨before, after, hEq, _, _, hBytes⟩ := takeExact_split hT
              have hLeast := sv.lists.least pair.1 (by simp [hEq])
              unfold leastReusable headerBytes at hLeast; omega
        have hEmptyArr : (List.map Word32.ofUInt32 ([] : List UInt32)).toArray = #[] := rfl
        dsimp only at ran
        rw [hEmptyArr] at ran
        simp only [clearFailure, hPlain, Nat.sub_self, hTake0, Except.map] at ran
        cases ran
      · obtain ⟨hSz, _, hAllocFit, hCidx, hSize, hUsize, hSsize, hP, _, hL, _⟩ :=
          ctor_heap_shape hEmpty emitted
        obtain ⟨_, _, hMin, hMod, _, _⟩ := ctorLayout_facts info hEmpty
        obtain ⟨paramsEq, localsEq, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
        have hBody : gFn.body = heapCtorProgram allocFnIdx info ++ FirTalos.functionTerminal sm f :=
          adapted_body_eq adapted (heapCtor_body_adapted hEmpty emitted callAlloc)
        have hLen : fieldBits.length = info.size := by simpa [hSz] using hArity
        have hParams : gFn.params.length = info.size := by rw [paramsEq, hP]; simp [hSz]
        have hLocals : gFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
        have hTakeArgs : (((fieldBits.map Value.i32).reverse ++ tail).take gFn.numParams).reverse =
            fieldBits.map Value.i32 := by
          rw [Wasm.Function.numParams, hParams, ← hLen]
          have hRevLen : (fieldBits.map Value.i32).reverse.length = fieldBits.length := by simp
          rw [← hRevLen, List.take_left, List.reverse_reverse]
        have hHere := atFrontier_of_storeView sv hBase
        have hTakeNone : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (ConstructorLayout.ofInfo info).allocationBytes = none := by
          cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
              (ConstructorLayout.ofInfo info).allocationBytes with
          | none => rfl
          | some pair =>
              obtain ⟨before, after, hEq, _, _, hBytes⟩ := takeExact_split hTake
              have hDead := sv.lists.dead pair.1 (by simp [hEq])
              have hInitFit : MemoryState.initial.heapCursor +
                  (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus := by
                have hDeadBase := hDead.base
                have hLim := hDead.limit
                have hFits := sv.lists.fits
                change 1024 + (ConstructorLayout.ofInfo info).allocationBytes ≤ 4294967296
                unfold heapBase UInt32.size at *; omega
              obtain ⟨tInit, aInit, hInit⟩ := allocateConstructor_nonEmpty_succeeds_of_fit
                hEmpty hLen (by decide) (by decide) hCidx hSize hUsize hSsize hInitFit
              obtain ⟨_, hInitCur, _, _, _, _, _, _, _⟩ :=
                allocateConstructor_nonEmpty_facts hEmpty hLen
                  memoryState_initial_frontierInvariant hInit
              have hDiff : tInit.heapCursor - MemoryState.initial.heapCursor =
                  (ConstructorLayout.ofInfo info).allocationBytes := by
                rw [hInitCur]; omega
              simp only [clearFailure, hInit, hDiff, hTake] at ran
              cases ran
        have hOverflow : UInt32.size ≤ a.host.runtime.heap.heapCursor +
            (ConstructorLayout.ofInfo info).allocationBytes := by
          by_contra hLt
          have hLe : a.host.runtime.heap.heapCursor +
              (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus := by
            unfold UInt32.size wordModulus at *; omega
          obtain ⟨s', w, hBump⟩ := allocateConstructor_nonEmpty_succeeds_of_fit
            hEmpty hLen hBase hHere.aligned hCidx hSize hUsize hSsize hLe
          have hInitLe : MemoryState.initial.heapCursor +
              (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus := by
            change 1024 + (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus
            unfold heapBase at hBase; omega
          obtain ⟨tInit, aInit, hInit⟩ := allocateConstructor_nonEmpty_succeeds_of_fit
            hEmpty hLen (by decide) (by decide) hCidx hSize hUsize hSsize hInitLe
          obtain ⟨_, hInitCur, _, _, _, _, _, _, _⟩ :=
            allocateConstructor_nonEmpty_facts hEmpty hLen
              memoryState_initial_frontierInvariant hInit
          have hDiff : tInit.heapCursor - MemoryState.initial.heapCursor =
              (ConstructorLayout.ofInfo info).allocationBytes := by
            rw [hInitCur]; omega
          simp only [clearFailure, hInit, hDiff, hTakeNone, hBump, Except.map] at ran
          cases ran
        have hOom := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
          memory32 hTakeNone (by omega) hMod hAllocFit (.inl hOverflow)
        refine traps_of_wp notImport found ?_
        rw [hBody]
        simp only [Wasm.Function.toLocals, hTakeArgs, hLocals, heapCtorProgram, List.append_assoc,
          List.cons_append, List.nil_append, Wasm.wp_const_cons]
        exact wp_call_trap hOom rfl

/-! ## 7. `Linking.Operation` wrapper over `StoreView` -/

private theorem allocCtorReuse_return_shape {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : Array AbiKind} {a a' : Store Host} {args vs : List Value}
    (ran : allocCtorReuse info fields a args = .Return vs a') :
    ∃ (heap : MemoryState) (blocks : ReleasedBlockIndex) (w : Word32),
      vs = [.i32 (UInt32.ofNat w.value)] ∧ a' = setHeap (clearFailure a) heap blocks := by
  unfold allocCtorReuse at ran
  dsimp only at ran
  split at ran
  · cases hDec : decodeConstructorWords 0 args with
    | error _ => rw [hDec] at ran; simp [trap] at ran
    | ok ws =>
        rw [hDec] at ran
        dsimp only at ran
        unfold allocStep at ran
        cases hAlloc : allocateIn (allocateConstructor · info ws.toArray)
            (clearFailure a).host.runtime.heap.released (clearFailure a).host.runtime.heap with
        | error _ => rw [hAlloc] at ran; simp [trap] at ran
        | ok triple =>
            rcases triple with ⟨heap, blocks, w⟩
            rw [hAlloc] at ran
            cases ran
            exact ⟨heap, blocks, w, rfl, rfl⟩
  · simp [trap] at ran

private theorem decodeConstructorWords_error_not_oom :
    ∀ (idx : Nat) (args : List Value) (e : HostFailure),
      decodeConstructorWords idx args = .error e →
      (∀ n, e ≠ .runtime (.target (.memory (.addressSpaceExhausted n)))) ∧
      (∀ w, e ≠ .runtime (.target (.hostExhausted w))) := by
  intro idx args
  induction args generalizing idx with
  | nil => intro e h; cases h
  | cons v vs ih =>
      intro e h
      cases v with
      | i32 b =>
          unfold decodeConstructorWords at h
          cases hTail : decodeConstructorWords (idx + 1) vs with
          | error e' =>
              rw [hTail] at h
              simp only [Bind.bind, Except.bind, Except.error.injEq] at h
              subst e
              exact ih (idx + 1) e' hTail
          | ok _ => rw [hTail] at h; simp [Bind.bind, Except.bind, pure, Except.pure] at h
      | _ =>
          unfold decodeConstructorWords at h
          cases h
          exact ⟨fun _ hEq => (by cases hEq), fun _ hEq => (by cases hEq)⟩

/-- `Linking.Operation` wrapper for `.allocCtor info fields result` under
`CallGuard.strict.wrap` over any store relation `R` satisfying `Allocating`.
Handles empty constructors, exact-size free-list reuse, frontier bump, and OOM
exhaustion without any `noNonOomTrap` premise. -/
theorem operation_allocCtor_reuse_of_invocations {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {start g k i ordinal allocFnIdx : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
    {imp : ImportDecl} {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {gFn gAlloc : Wasm.Function}
    {cut : Store Unit → Prop} {impl : HostFn Host}
    (alloc : Allocating n R view full ends start g)
    (closed : n.imports = []) (emitted : Emitted n) (memory32 : n.memIs64 = false)
    (function : constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (found : n.funcs[i]? = some gFn)
    (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    (host : env.funcs[k]? = some impl)
    (returns : ∀ {a a' : Store Host} {b : Store Unit} {args vs : List Value}, R a b →
      impl.invoke a args = .Return vs a' →
      (CallGuard.strict.wrap (.allocCtor info fields result)
        { allocCtorFn info fields result with invoke := allocCtorReuse info fields }).invoke a args =
          .Return vs a' ∧
        ((a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨
          cut (setFrontierStore b g oomFrontierMark)))
    (traps : ∀ {a a' : Store Host} {b : Store Unit} {args : List Value} {msg : String}, R a b →
      impl.invoke a args = .Trap a' msg → ends a' →
      (CallGuard.strict.wrap (.allocCtor info fields result)
        { allocCtorFn info fields result with invoke := allocCtorReuse info fields }).invoke a args =
          .Trap a' msg ∧ cut (setFrontierStore b g oomFrontierMark)) :
    Operation m n env R view cut ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    obtain ⟨wrapped, post⟩ := returns rel ran
    obtain ⟨_, raw⟩ := strict_return wrapped
    change allocCtorReuse info fields a args = .Return vs a' at raw
    obtain ⟨heap, blocks, w, rfl, rfl⟩ := allocCtorReuse_return_shape raw
    rcases allocCtor_storeView_runs_with_oom_guard (tail := tail) (alloc.store rel) alloc.startBase
        (alloc.startLe rel) (alloc.releasedAbove rel) (alloc.frontier rel)
        (alloc.pageAlign rel) (alloc.zeroTail rel) (alloc.cap rel)
        memory32 function adapted callAlloc allocAdapted
        (by rw [closed]; rfl) (by rw [closed]; exact found)
        (by rw [closed]; rfl) (by rw [closed]; exact allocFound) raw with hTerm | hOom
    · left
      obtain ⟨N, hTerm⟩ := hTerm
      refine ⟨N, fun fuel hle => ?_⟩
      obtain ⟨out, st', hRun, rfl, hSV', hStartLe', hRelStart', hInv', hPA', hZA', hCap',
        hFrame', hGLen', hGOther', hRep'⟩ := hTerm fuel hle
      refine ⟨_, st', hRun, by simp [one],
        alloc.keep rel hSV' hStartLe' hRelStart' hInv' hPA' hZA' hCap' hFrame' hGLen' hGOther' hRep'⟩
    · right
      obtain ⟨N, hOom, hNoStrong⟩ := hOom
      rcases post with strong | hCut
      · exact False.elim (hNoStrong strong)
      · exact ⟨N, _, _, hOom N (Nat.le_refl _), hCut, (alloc.oom rel).2⟩
  · intro a a' b args tail msg rel ran ended
    obtain ⟨wrapped, hCut⟩ := traps rel ran ended
    rcases strict_trap wrapped with rfl | ⟨_, raw⟩
    · exact absurd ended (alloc.not_ends_refused a)
    · change allocCtorReuse info fields a args = .Trap a' msg at raw
      by_cases hArity : args.length = fields.size
      · cases hDec : decodeConstructorWords 0 args with
        | error e =>
            unfold allocCtorReuse at raw
            simp only [hArity, ↓reduceIte, hDec, trap] at raw
            cases raw
            obtain ⟨hNo1, hNo2⟩ := decodeConstructorWords_error_not_oom 0 args e hDec
            rcases alloc.endsIsOom ended with ⟨req, hEq⟩ | ⟨w, hEq⟩
            · simp only [Option.some.injEq] at hEq
              exact absurd hEq (hNo1 req)
            · simp only [Option.some.injEq] at hEq
              exact absurd hEq (hNo2 w)
        | ok ws =>
            have hLanes : (decodeConstructorWords 0 args).isOk = true := by rw [hDec]; rfl
            have hOom := allocCtor_storeView_oom (tail := tail) (alloc.store rel)
              (Nat.le_trans alloc.startBase (alloc.startLe rel)) memory32 function adapted
              callAlloc allocAdapted
              (by rw [closed]; rfl) (by rw [closed]; exact found)
              (by rw [closed]; rfl) (by rw [closed]; exact allocFound)
              hArity hLanes raw
            obtain ⟨N, hOom⟩ := hOom
            exact ⟨N, _, _, hOom N (Nat.le_refl _), hCut, (alloc.oom rel).2⟩
      · unfold allocCtorReuse at raw
        simp only [hArity, ↓reduceIte, trap] at raw
        cases raw
        rcases alloc.endsIsOom ended with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq

/-- The original strict host wrapper instance. -/
theorem operation_allocCtor_reuse {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {start g k i ordinal allocFnIdx : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
    {imp : ImportDecl} {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {gFn gAlloc : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (closed : n.imports = []) (emitted : Emitted n) (memory32 : n.memIs64 = false)
    (function : constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (found : n.funcs[i]? = some gFn)
    (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.allocCtor info fields result)
      { allocCtorFn info fields result with invoke := allocCtorReuse info fields })) :
    Operation m n env R view full ends z k [.call i] := by
  apply operation_allocCtor_reuse_of_invocations alloc closed emitted memory32 function adapted
    callAlloc allocAdapted found allocFound imported one host
  · intro a a' b args vs rel ran
    exact ⟨ran, .inr (alloc.oom rel).1⟩
  · intro a a' b args msg rel ran ended
    exact ⟨ran, (alloc.oom rel).1⟩

end FirTalos.Linking
