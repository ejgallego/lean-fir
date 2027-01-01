import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for natural literals. -/

namespace Fir.Compiler.LinkCoverageGeneral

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
open Fir.Compiler.LinkCoverage
open Internal

/-! ### Part 5.3a: Core Linkable Operation Surface & Family Partition -/

theorem noCacheGlobal_and_noRt_rlit (c ord : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : ResidentLiteral.literalFunction ord op = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  have hZero : ∀ (n : Nat), NoCacheGlobalAccessInInstrs c (rlitZeroAlloc n) ∧ ∀ i ∈ rlitZeroAlloc n, NoRuntimeOpInstr i := fun n =>
    ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [rlitStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
      noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
        unfold rlitStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
  have hRetag : ∀ (res : AbiKind), NoCacheGlobalAccessInInstrs c (rlitRetagAddr res) ∧ ∀ i ∈ rlitRetagAddr res, NoRuntimeOpInstr i := fun res =>
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases res <;> decide +kernel),
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases res <;> decide +kernel) i hi)⟩
  unfold ResidentLiteral.literalFunction at hFn
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
  split at hFn
  · cases op with
    | literal lit res =>
        cases lit with
        | nat val =>
            unfold rlitNaturalFn at hFn
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
            split at hFn
            · split at hFn
              · cases hW : rlitCheckedWord _ _ with
                | error _ => rw [hW] at hFn; cases hFn
                | ok enc =>
                    rw [hW] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                    exact ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                      fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
              · cases hW1 : rlitCheckedWord _ _ with
                | error _ => rw [hW1] at hFn; cases hFn
                | ok lc =>
                    rw [hW1] at hFn; dsimp only at hFn
                    cases hW2 : rlitCheckedWord _ _ with
                    | error _ => rw [hW2] at hFn; cases hFn
                    | ok ab =>
                        rw [hW2] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                        have hLimbs : NoCacheGlobalAccessInInstrs c
                            ((Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) =>
                              [.localGet rlitAddressLocal, .i64Const .uint64 limb, .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.naturalLimbBytes * index))]) ∧
                            ∀ i ∈ ((Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) =>
                              [.localGet rlitAddressLocal, .i64Const .uint64 limb, .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.naturalLimbBytes * index))]),
                              NoRuntimeOpInstr i :=
                          ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                            noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                        have hPre : NoCacheGlobalAccessInInstrs c
                            ([.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] ++
                              rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length)) ++
                              rlitStore32 [.i32Const .uint32 Concrete.ObjectKind.natural.code] (UInt32.ofNat Concrete.headerKindOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.liveFlag] (UInt32.ofNat Concrete.headerFlagsOffset) ++
                              rlitStore32 [.i32Const .uint32 1] (UInt32.ofNat Concrete.headerRefCountOffset) ++
                              rlitStore32 [.i32Const .uint32 ab] (UInt32.ofNat Concrete.headerAllocationBytesOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.bigNaturalMarker] (UInt32.ofNat Concrete.headerAux0Offset) ++
                              rlitStore32 [.i32Const .uint32 lc] (UInt32.ofNat Concrete.headerAux1Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux2Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux3Offset)) := by
                          have hS3 : ∀ v o, NoCacheGlobalAccessInInstrs c (rlitStore32 [.i32Const .uint32 v] o) := fun _ _ => by
                            simp only [rlitStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]
                          repeat first | apply noCacheGlobal_append | exact (hZero _).1 | exact hS3 _ _ | (simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self])
                        have hPreRt : ∀ i ∈ ([.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] ++
                              rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length)) ++
                              rlitStore32 [.i32Const .uint32 Concrete.ObjectKind.natural.code] (UInt32.ofNat Concrete.headerKindOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.liveFlag] (UInt32.ofNat Concrete.headerFlagsOffset) ++
                              rlitStore32 [.i32Const .uint32 1] (UInt32.ofNat Concrete.headerRefCountOffset) ++
                              rlitStore32 [.i32Const .uint32 ab] (UInt32.ofNat Concrete.headerAllocationBytesOffset) ++
                              rlitStore32 [.i32Const .uint32 Concrete.bigNaturalMarker] (UInt32.ofNat Concrete.headerAux0Offset) ++
                              rlitStore32 [.i32Const .uint32 lc] (UInt32.ofNat Concrete.headerAux1Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux2Offset) ++
                              rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux3Offset)), NoRuntimeOpInstr i := by
                          have hS3 : ∀ v o, ∀ i ∈ rlitStore32 [.i32Const .uint32 v] o, NoRuntimeOpInstr i := fun _ _ i hi => by
                            unfold rlitStore32 at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                            rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
                          repeat first | apply noRuntimeOp_append | exact (hZero _).2 | exact hS3 _ _ |
                            (intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))
                        exact ⟨noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hPre hLimbs.1) (hRetag res).1,
                          noRuntimeOp_append _ _ (noRuntimeOp_append _ _ hPreRt hLimbs.2) (hRetag res).2⟩
            · cases hFn
        | str val =>
            unfold rlitStringFn at hFn
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
            split at hFn
            · cases hW1 : rlitCheckedByteCount _ with
              | error _ => rw [hW1] at hFn; cases hFn
              | ok bc =>
                  rw [hW1] at hFn; dsimp only at hFn
                  cases hW2 : rlitCheckedWord _ _ with
                  | error _ => rw [hW2] at hFn; cases hFn
                  | ok ab =>
                      rw [hW2] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                      have hHdr : NoCacheGlobalAccessInInstrs c (rlitStringHeaderStores ab bc) ∧
                          ∀ i ∈ rlitStringHeaderStores ab bc, NoRuntimeOpInstr i :=
                        ⟨by simp only [rlitStringHeaderStores, rlitStore32, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                          fun i hi => by
                            unfold rlitStringHeaderStores rlitStore32 at hi
                            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                              (unfold NoRuntimeOpInstr; trivial)⟩
                      have hBytes : NoCacheGlobalAccessInInstrs c (rlitStringByteStores val.toUTF8.data.toList) ∧
                          ∀ i ∈ rlitStringByteStores val.toUTF8.data.toList, NoRuntimeOpInstr i :=
                        ⟨noCacheGlobal_flatMap c _ _ (fun _ _ => by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]),
                          noRuntimeOp_flatMap _ _ (fun _ _ i hi => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
                      have hPre : NoCacheGlobalAccessInInstrs c
                          [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] ∧
                          ∀ i ∈ [.i32Const .uint32 ab, .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal], NoRuntimeOpInstr i :=
                        ⟨by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
                          fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
                      exact ⟨noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hPre.1 (hZero _).1) hHdr.1) hBytes.1) (hRetag res).1,
                        noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ (noRuntimeOp_append _ _ hPre.2 (hZero _).2) hHdr.2) hBytes.2) (hRetag res).2⟩
            · cases hFn
        | _ => cases hFn
    | _ => cases hFn
  · cases hFn

/-- Stage 7 → 8: `.immediateNaturals`. -/
theorem plan1_step_immediateNaturals_checked
    (m pm7 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (checked : CheckedAt m pm7 .immediateNaturals)
    (hSt7 : Plan1State m pm7 7) :
    ∃ pm8,
      rlApplyStep false .immediateNaturals pm7 = .ok pm8 ∧
      Plan1State m pm8 8 := by
  unfold rlApplyStep rlTransform ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  obtain ⟨_, _, ⟨allocFn, hAllocIn, hAllocNm, hAllocSig⟩, _, _, _, _⟩ := hSt7.allocatorPresent (by omega)
  have hHasAlloc : pm7.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hAllocIn
    have hkLt : m.functions.size + 1 + k < pm7.functions.size := by simp at hk; omega
    exact ⟨pm7.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by have hEq := hAllocNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  have hMem7 : pm7.memory = some ResidentRuntime.residentMemory := hSt7.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm7.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem7]; decide
  let ops := pm7.runtimeOperations.filter ResidentLiteral.isNaturalLiteral
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm7.runtimeOperations _ (plan1State_rtOpsNodup hSt7)
  let buildFn : RuntimeOp × Nat → Except ResidentLiteral.LinkError rlitBinding := fun (operation, ordinal) => do
    let name := rlitOpName ordinal operation
    if pm7.imports.any (·.declaration? == some name) ||
        pm7.functions.any (·.name == name) || pm7.exports.contains name then
      throw (.reservedDeclaration name)
    let function ← ResidentLiteral.literalFunction ordinal operation
    return rlitBindingMk operation name function
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rlitBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentLiteral.naturalName p.2 ∧
          ResidentLiteral.literalFunction p.2 p.1 = .ok fn ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_ne_inc hSt7 op hOpIn.1
        (by intro hEq; subst hEq; simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn)
      have hNmEq : rlitOpName ord op = ResidentLiteral.naturalName ord := by
        cases op with | literal lit _ => cases lit <;> simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn; rfl | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hOpIn
      have h0Ok : (ResidentLiteral.literalFunction 0 op).isOk = true := by
        rcases checked with hCore | no
        · have hC := hCore.1 op (Array.mem_toList_iff.mp hInM)
          cases op with
          | literal lit => cases lit <;> first | exact hC.2 | exact absurd hOpIn.2 (by intro eq; cases eq)
          | _ => exact absurd hOpIn.2 (by intro eq; cases eq)
        exact FirstFailure.naturalBound ⟨hHasAlloc,hMem7,fun i =>
          plan1State_name_fresh hSt7 hVal hSrcZero _ (by rw [coreFamilyOfName_natLit i]; omega)⟩
          no (Array.mem_toList_iff.mp hOpIn.1) hOpIn.2
      obtain ⟨fn, hFn, hFNm, hFSig⟩ := literalFunction_ordinal_inv ord op h0Ok
      have hFr := plan1State_name_fresh hSt7 hVal hSrcZero (ResidentLiteral.naturalName ord)
        (by rw [coreFamilyOfName_natLit ord]; omega)
      refine ⟨rlitBindingMk op (ResidentLiteral.naturalName ord) fn, ?_, rfl, rfl, hFn, by rw [hFNm, hNmEq], hFSig⟩
      dsimp only [buildFn]; rw [hNmEq, hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])
  let bindings : Array rlitBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rlitBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentLiteral.naturalName i ∧
          ResidentLiteral.literalFunction i ops[i] = .ok fn ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rlitBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_nat_literal_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rlitBindingMk op _ _ => op) (match b with | rlitBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rlitBindingMk op _ _ => op)
    (fun b => match b with | rlitBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rlitRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm7.functions.map (rlitRewriteFn names)
  let added := bindings.map fun b => match b with | rlitBindingMk _ _ fn => fn
  have hFoldInst : bindings.foldlM rlitInstallBinding baseFns = .ok (baseFns ++ added) := by
    rw [← Array.foldlM_toList]
    have hR := foldlM_push_distinct_ok bindings.toList
      (fun b => match b with | rlitBindingMk _ nm _ => nm)
      (fun b => match b with | rlitBindingMk _ _ fn => fn)
      rlitInstallBinding
      (fun fns b hF => by unfold rlitInstallBinding; rcases b with ⟨o, n, f⟩; simp [hF, pure, Except.pure])
      baseFns
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1)
      hNmNd
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hFr := plan1State_name_fresh hSt7 hVal hSrcZero n (by rw [hP.2.1, coreFamilyOfName_natLit i]; omega)
        rw [← Array.any_toList]
        cases hA : baseFns.toList.any (·.name == n) with
        | false => rfl
        | true =>
            obtain ⟨fn, hfn, hEq⟩ := List.any_eq_true.mp hA
            rw [show baseFns.toList = pm7.functions.toList.map (rlitRewriteFn names) from Array.toList_map] at hfn
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
            have hT : pm7.functions.any (·.name == n) = true := by
              rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, by simpa [rlitRewriteFn] using hEq⟩
            rw [hT] at hFr; cases hFr.2.1)
    have hEqA : (bindings.toList.map fun b => match b with | rlitBindingMk _ _ fn => fn).toArray = added :=
      Array.toList_inj.mp (by simp [added])
    rw [← hEqA]; exact hR
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    exact noCacheGlobal_and_noRt_rlit m.cacheGlobalCount i ops[i] f hP.2.2.1
  have hRtEq : Fir.Wasm.updateRuntimeOps pm7.runtimeOperations ops added =
      pm7.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
    rw [updateRuntimeOps_of_noRuntimeOp pm7.runtimeOperations ops added (fun af haf => (hAddNoRt af haf).2)]
    congr 1; funext op
    cases hC : ops.contains op with
    | true =>
        have hIn := (array_contains_iff_mem ops op).mp hC
        obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hIn
        have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEq] at hG; rw [hG]; rfl
    | false =>
        have hNot : op ∉ ops.toList := fun h => by rw [(array_contains_iff_mem ops op).mpr h] at hC; cases hC
        rw [hNamesSpec.2 op hNot]; rfl
  have hExtEmp : pm7.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt7.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rlitBindingMk _ nm _ => nm)
    pm7.exports hSt7.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rlitBindingMk _ nm _ => nm)) pm7.exports =
      (bindings.toList.map fun b => match b with | rlitBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm7.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt8 := pm7.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm8 : Fir.Wasm.Module := {
    pm7 with
    imports := rt8.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rlitBindingMk _ nm _ => nm)) pm7.exports
    runtimeOperations := rt8 }
  refine ⟨pm8, ?_, ?_⟩
  · rw [hHasAlloc, hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, hFn, _⟩ := hP
      have hIsNat : ResidentLiteral.isNaturalLiteral ops[i] = true := by
        have hM := Array.getElem_mem_toList h1'; simp only [ops, Array.toList_filter, List.mem_filter] at hM; exact hM.2
      have hOpNmEq : rlitOpName i ops[i] = ResidentLiteral.naturalName i := by
        cases hO : ops[i] with
        | literal v r =>
            cases v <;> simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural, hO] at hIsNat
            rfl
        | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural, hO] at hIsNat
      have hFr := plan1State_name_fresh hSt7 hVal hSrcZero (ResidentLiteral.naturalName i)
        (by rw [coreFamilyOfName_natLit i]; omega)
      rw [hOpNmEq, hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hFoldInst]
    have hAddedEq2 : ∀ (g : rlitBinding → Function),
        (∀ o n f, g (rlitBindingMk o n f) = f) → bindings.map g = added := by
      intro g hg
      apply Array.ext (by simp [added])
      intro i h1 h2
      have h1' : i < bindings.size := by simpa using h1
      simp only [added, Array.getElem_map]
      rcases bindings[i]'h1' with ⟨o, n, f⟩
      exact hg o n f
    rw [hAddedEq2 _ (fun _ _ _ => rfl), hRtEq, hExtEmp, Array.append_empty]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rlitBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt7 (by omega) (by omega) (fun h => by omega) names.get?
      (rlitRewriteInstr names) hMapRW added
      (by simp only [pm8, baseFns]; rfl) hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_natLit i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩
          rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun h => by omega)
      (fun _ _ => hNamesSpec.2 (.inc 1 true) (by simp [ops, Array.toList_filter, ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural]))
      rfl
      (fun op hOpM => by
        by_cases hK7 : plan1Keep 7 op = true
        · have hIn7 : op ∈ pm7.runtimeOperations.toList := by
            rw [hSt7.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK7⟩
          cases hNL : ResidentLiteral.isNaturalLiteral op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn7, hNL⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK7, hG]; simp [plan1Keep, hNL]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hNL]
              rw [hK7, hNamesSpec.2 op hNot]; simp only [plan1Keep, hNL] at hK7 ⊢; simpa [plan1Keep] using hK7
        · have hK7F : plan1Keep 7 op = false := Bool.eq_false_iff.mpr hK7
          rw [hK7F, Bool.false_and]
          simp only [plan1Keep] at hK7F ⊢
          cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;>
            cases h3 : (!ResidentRuntime.supportsReadProjection op) <;>
            cases h4 : (!ResidentRuntime.supportsClosureProjection op) <;>
            cases h5 : (!ResidentRuntime.isClosureMatch op) <;>
            cases h6 : (!ResidentConstructor.isConstructor op) <;>
            simp [h1, h2, h3, h4, h5, h6] at hK7F ⊢)
      rfl (by simp only [pm8, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm8, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm8], fun _ h => by simp at h⟩
      ⟨Or.inr hMem7, fun _ => hMem7⟩
      (fun res hNewS _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hAllocInNew8 : { allocFn with body := allocFn.body.map (rlitRewriteInstr names) } ∈
            (pm8.functions.extract (m.functions.size + 1) pm8.functions.size).toList := by
          obtain ⟨k, hk, hAEq⟩ := List.mem_iff_getElem.mp hAllocIn
          have hkLt : m.functions.size + 1 + k < pm7.functions.size := by simp at hk; omega
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨k, by simp [pm8, baseFns]; omega, ?_⟩
          dsimp only [pm8]; rw [Array.getElem_extract, Array.getElem_append_left (by simp [baseFns]; exact hkLt)]
          dsimp only [baseFns]; rw [Array.getElem_map]
          have hGet := hAEq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; rw [← hGet]; rfl
        exact validateFunction_literal res i ops[i] f (hMemR (by simp [pm8, hMem7]))
          (by
            have hCS := hNewS _ hAllocInNew8
            have hAllocSigEq : (ResidentAllocator.allocateFunction 0).signature = { params := #[.uint32], results := #[.uint32] } := by
              simp [Function.signature, ResidentAllocator.allocateFunction]
            rw [hAllocSigEq, ← hAllocNm]
            exact hCS.trans (congrArg some hAllocSig))
          hP.2.2.1)
      (fun h => by omega) (fun h => by omega)

theorem plan1_step_immediateNaturals
    (m pm7 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt7 : Plan1State m pm7 7) :
    ∃ pm8,
      rlApplyStep false .immediateNaturals pm7 = .ok pm8 ∧
      Plan1State m pm8 8 :=
  plan1_step_immediateNaturals_checked m pm7 hVal hNoExt hSrcZero (.inl hCore) hSt7

end Fir.Compiler.LinkCoverageGeneral
