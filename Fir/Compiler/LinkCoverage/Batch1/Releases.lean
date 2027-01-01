import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.AfterMap

/-! The linking step for reference count decrements. -/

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

/-- Helper: `decrementOnceFunction` succeeds and has zero globals and zero runtime ops. -/
theorem decrementOnce_ok_and_meta
    (descriptors : Array (Array AbiKind)) (c : Nat) (recycle : Bool)
    (hDescSz : descriptors.size < UInt32.size)
    (hDSz : ∀ d ∈ descriptors, d.size < UInt32.size) :
    ∃ fn : Function,
      ResidentRelease.decrementOnceFunction descriptors recycle = .ok fn ∧
      fn.name = ResidentRelease.decrementOnceName ∧
      fn.signature = { params := #[.tobject, .uint32], results := #[] } ∧
      NoCacheGlobalAccessInInstrs c fn.body ∧
      ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  have hDescBody : ∀ (ds : List (Array AbiKind)) (idx : Nat),
      idx + ds.length ≤ descriptors.size →
      (∀ d ∈ ds, d.size < UInt32.size) →
      ∃ b, ResidentRelease.descriptorReleaseBody recycle ds idx = .ok b ∧
        NoCacheGlobalAccessInInstrs c b ∧ ∀ i ∈ b, NoRuntimeOpInstr i := by
    intro ds; induction ds with
    | nil =>
        intro idx _ _
        refine ⟨[.unreachable], rfl, by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
          fun i hi => by simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr; trivial⟩
    | cons d tl ih =>
        intro idx hLe hDS
        unfold ResidentRelease.descriptorReleaseBody
        simp only [Bind.bind, Except.bind, pure, Except.pure]
        have hW1 : ResidentRelease.checkedWord idx = .ok (ResidentRelease.u32 idx) := by
          have hLt : idx < UInt32.size := by simp at hLe; omega
          unfold ResidentRelease.checkedWord; simp only [hLt, ↓reduceIte]; rfl
        have hW2 : ResidentRelease.checkedWord d.size = .ok (ResidentRelease.u32 d.size) := by
          have hLt : d.size < UInt32.size := hDS d List.mem_cons_self
          unfold ResidentRelease.checkedWord; simp only [hLt, ↓reduceIte]; rfl
        obtain ⟨rb, hRB, hRNoC, hRNoRt⟩ := ih (idx + 1) (by simp at hLe; omega) (fun y hy => hDS y (List.mem_cons_of_mem _ hy))
        rw [hW1, hW2, hRB]
        have hOwn : NoCacheGlobalAccessInInstrs c (ResidentRelease.descriptorOwnedFields d) ∧
            ∀ i ∈ ResidentRelease.descriptorOwnedFields d, NoRuntimeOpInstr i :=
          ⟨noCacheGlobal_flatMap c _ _ (fun p _ => by
            rcases p with ⟨k, j⟩
            cases hO : k.isObjectField
            · simp [hO, NoCacheGlobalAccessInInstrs]
            · simp only [hO, ↓reduceIte, ResidentRelease.releaseCaptureChild, NoCacheGlobalAccessInInstrs, and_self]),
           noRuntimeOp_flatMap _ _ (fun p _ i hi => by
            rcases p with ⟨k, j⟩
            cases hO : k.isObjectField
            · simp [hO] at hi
            · simp only [hO, ↓reduceIte, ResidentRelease.releaseCaptureChild, List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
        have hFin : NoCacheGlobalAccessInInstrs c (ResidentRelease.finishReleaseBody recycle) ∧
            ∀ i ∈ ResidentRelease.finishReleaseBody recycle, NoRuntimeOpInstr i :=
          ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
           fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
        refine ⟨_, rfl, ?_, ?_⟩
        · refine noCacheGlobal_append c _ _ (by simp only [ResidentRelease.equalsConst, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨⟨?_, hRNoC⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
          refine noCacheGlobal_append c _ _ (by simp only [ResidentRelease.equalsConst, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          exact ⟨⟨noCacheGlobal_append c _ _ hOwn.1 hFin.1, by simp only [NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self]⟩,
            by unfold NoCacheGlobalAccessInInstrs; trivial⟩
        · refine noRuntimeOp_append _ _ (fun i hi => by
            unfold ResidentRelease.equalsConst at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)) (fun i hi => by
            simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr
            refine ⟨noRuntimeOp_append _ _ (fun j hj => by
              unfold ResidentRelease.equalsConst at hj; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)) (fun j hj => by
              simp only [List.mem_singleton] at hj; subst hj; unfold NoRuntimeOpInstr
              exact ⟨noRuntimeOp_append _ _ hOwn.2 hFin.2, fun k hk => by simp only [List.mem_singleton] at hk; subst hk; unfold NoRuntimeOpInstr; trivial⟩), hRNoRt⟩)
  obtain ⟨db, hDB, hDNoC, hDNoRt⟩ := hDescBody descriptors.toList 0 (by simp) (fun d hd => hDSz d (Array.mem_toList_iff.mp hd))
  have hNotGe : ¬ UInt32.size ≤ descriptors.size := by omega
  unfold ResidentRelease.decrementOnceFunction ResidentRelease.decrementOnceBody ResidentRelease.alignedReleaseBody
    ResidentRelease.liveReleaseBody ResidentRelease.ordinaryReleaseBody ResidentRelease.lastReferenceReleaseBody
    ResidentRelease.ownedReleaseBody
  simp only [hNotGe, ↓reduceIte, hDB, Bind.bind, Except.bind, pure, Except.pure]
  have hCtorNo : NoCacheGlobalAccessInInstrs c (ResidentRelease.constructorReleaseBody recycle) ∧
      ∀ i ∈ ResidentRelease.constructorReleaseBody recycle, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  have hOpqNo : NoCacheGlobalAccessInInstrs c (ResidentRelease.opaqueReleaseBody recycle) ∧
      ∀ i ∈ ResidentRelease.opaqueReleaseBody recycle, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  have hFinNo : NoCacheGlobalAccessInInstrs c (ResidentRelease.finishReleaseBody recycle) ∧
      ∀ i ∈ ResidentRelease.finishReleaseBody recycle, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  have hOwnedNo : NoCacheGlobalAccessInInstrs c
      ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.constructor.code ++
        [.ifElse (ResidentRelease.constructorReleaseBody recycle)
          ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.closure.code ++
            [.ifElse db ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.opaque.code ++
              [.ifElse (ResidentRelease.opaqueReleaseBody recycle) (ResidentRelease.finishReleaseBody recycle)])])]) ∧
      ∀ i ∈ ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.constructor.code ++
        [.ifElse (ResidentRelease.constructorReleaseBody recycle)
          ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.closure.code ++
            [.ifElse db ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.opaque.code ++
              [.ifElse (ResidentRelease.opaqueReleaseBody recycle) (ResidentRelease.finishReleaseBody recycle)])])]), NoRuntimeOpInstr i := by
    have hKPre : ∀ v, NoCacheGlobalAccessInInstrs c ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 v) ∧
        ∀ i ∈ ([.localGet rrelKindLocal] ++ ResidentRelease.equalsConst .uint32 v), NoRuntimeOpInstr i := fun _ =>
      ⟨by simp only [ResidentRelease.equalsConst, NoCacheGlobalAccessInInstrs, List.cons_append, List.nil_append, and_self],
       fun i hi => by unfold ResidentRelease.equalsConst at hi; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)⟩
    constructor
    · refine noCacheGlobal_append c _ _ (hKPre _).1 ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hCtorNo.1, noCacheGlobal_append c _ _ (hKPre _).1 ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDNoC, noCacheGlobal_append c _ _ (hKPre _).1 ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      unfold NoCacheGlobalAccessInInstrs; exact ⟨⟨hOpqNo.1, hFinNo.1⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    · refine noRuntimeOp_append _ _ (hKPre _).2 (fun i hi => by
        simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr
        refine ⟨hCtorNo.2, noRuntimeOp_append _ _ (hKPre _).2 (fun j hj => by
          simp only [List.mem_singleton] at hj; subst hj; unfold NoRuntimeOpInstr
          exact ⟨hDNoRt, noRuntimeOp_append _ _ (hKPre _).2 (fun k hk => by
            simp only [List.mem_singleton] at hk; subst hk; unfold NoRuntimeOpInstr; exact ⟨hOpqNo.2, hFinNo.2⟩)⟩)⟩)
  refine ⟨_, rfl, rfl, by simp [Function.signature], ?_, ?_⟩
  · have hWrap : ∀ (inner : List Instruction), NoCacheGlobalAccessInInstrs c inner →
        NoCacheGlobalAccessInInstrs c ([.localGet rrelObjectParam, .i32Const .uint32 1, .i32And,
          .ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam] ++ ResidentRelease.equalsConst .tobject 0 ++
            [.ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam, .i32Const .uint32 (ResidentRelease.u32 (Concrete.target.heapAlignment - 1)), .i32And] ++
              ResidentRelease.equalsConst .uint32 0 ++ [.ifElse ([.localGet rrelObjectParam, .i32Const .uint32 0, .i32Add, .localSet rrelAddressLocal,
                .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerFlagsOffset), .localSet rrelFlagsLocal,
                .localGet rrelFlagsLocal, .i32Const .uint32 Concrete.liveFlag, .i32And] ++ ResidentRelease.equalsConst .uint32 Concrete.liveFlag ++
                [.ifElse (ResidentRelease.probeCompleteHeader ++ [.localGet rrelFlagsLocal, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++
                  ResidentRelease.equalsConst .uint32 Concrete.persistentFlag ++
                  [.ifElse ResidentRelease.persistentReleaseBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerRefCountOffset),
                    .localSet rrelRefCountLocal, .localGet rrelRefCountLocal] ++ ResidentRelease.equalsConst .uint32 0 ++
                    [.ifElse [.unreachable] ([.i32Const .uint32 1, .localGet rrelRefCountLocal, .i32LtU,
                      .ifElse ResidentRelease.decrementAboveOneBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerKindOffset),
                        .localSet rrelKindLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux0Offset),
                        .localSet rrelMarkerLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux1Offset),
                        .localSet rrelCountLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux2Offset),
                        .localSet rrelCaptureCountLocal, .localGet rrelAddressLocal, .call (.declaration ResidentRelease.releaseHeaderName)] ++ inner)])])]) [.unreachable]]) [.unreachable]])])]) := by
      intro inner hIn
      have hDec : ∀ (xs : List Instruction), xs.all noGlobalAccessBool = true → NoCacheGlobalAccessInInstrs c xs := noCacheGlobal_of_noGlobalAccess c
      simp only [NoCacheGlobalAccessInInstrs, true_and, and_true]
      refine ⟨hDec _ (by decide +kernel), ?_⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDec _ (by decide +kernel), ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨?_, hDec _ (by decide +kernel)⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨?_, hDec _ (by decide +kernel)⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDec _ (by decide +kernel), ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) ?_; unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hDec _ (by decide +kernel), ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      simp only [NoCacheGlobalAccessInInstrs, true_and, and_true]
      exact ⟨hDec _ (by decide +kernel), noCacheGlobal_append c _ _ (hDec _ (by decide +kernel)) hIn⟩
    exact hWrap _ hOwnedNo.1
  · have hWrapRt : ∀ (inner : List Instruction), (∀ i ∈ inner, NoRuntimeOpInstr i) →
        ∀ i ∈ ([.localGet rrelObjectParam, .i32Const .uint32 1, .i32And,
          .ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam] ++ ResidentRelease.equalsConst .tobject 0 ++
            [.ifElse ResidentRelease.checkedNoop ([.localGet rrelObjectParam, .i32Const .uint32 (ResidentRelease.u32 (Concrete.target.heapAlignment - 1)), .i32And] ++
              ResidentRelease.equalsConst .uint32 0 ++ [.ifElse ([.localGet rrelObjectParam, .i32Const .uint32 0, .i32Add, .localSet rrelAddressLocal,
                .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerFlagsOffset), .localSet rrelFlagsLocal,
                .localGet rrelFlagsLocal, .i32Const .uint32 Concrete.liveFlag, .i32And] ++ ResidentRelease.equalsConst .uint32 Concrete.liveFlag ++
                [.ifElse (ResidentRelease.probeCompleteHeader ++ [.localGet rrelFlagsLocal, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++
                  ResidentRelease.equalsConst .uint32 Concrete.persistentFlag ++
                  [.ifElse ResidentRelease.persistentReleaseBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerRefCountOffset),
                    .localSet rrelRefCountLocal, .localGet rrelRefCountLocal] ++ ResidentRelease.equalsConst .uint32 0 ++
                    [.ifElse [.unreachable] ([.i32Const .uint32 1, .localGet rrelRefCountLocal, .i32LtU,
                      .ifElse ResidentRelease.decrementAboveOneBody ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerKindOffset),
                        .localSet rrelKindLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux0Offset),
                        .localSet rrelMarkerLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux1Offset),
                        .localSet rrelCountLocal, .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux2Offset),
                        .localSet rrelCaptureCountLocal, .localGet rrelAddressLocal, .call (.declaration ResidentRelease.releaseHeaderName)] ++ inner)])])]) [.unreachable]]) [.unreachable]])])]), NoRuntimeOpInstr i := by
      intro inner hIn
      have hDec : ∀ (xs : List Instruction), xs.all noRuntimeOpBool = true → ∀ i ∈ xs, NoRuntimeOpInstr i :=
        fun xs hA i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp hA i hi)
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · unfold NoRuntimeOpInstr; trivial
      · unfold NoRuntimeOpInstr; trivial
      · unfold NoRuntimeOpInstr; trivial
      · unfold NoRuntimeOpInstr; constructor
        · exact hDec _ (by decide +kernel)
        · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun j hj => ?_)
          simp only [List.mem_singleton] at hj; subst hj; unfold NoRuntimeOpInstr; constructor
          · exact hDec _ (by decide +kernel)
          · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun k hk => ?_)
            simp only [List.mem_singleton] at hk; subst hk; unfold NoRuntimeOpInstr; constructor
            · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun a ha => ?_)
              simp only [List.mem_singleton] at ha; subst ha; unfold NoRuntimeOpInstr; constructor
              · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun b hb => ?_)
                simp only [List.mem_singleton] at hb; subst hb; unfold NoRuntimeOpInstr; constructor
                · exact hDec _ (by decide +kernel)
                · refine noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) (fun d hd => ?_)
                  simp only [List.mem_singleton] at hd; subst hd; unfold NoRuntimeOpInstr; constructor
                  · exact hDec _ (by decide +kernel)
                  · intro e he
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl | rfl | rfl
                    · unfold NoRuntimeOpInstr; trivial
                    · unfold NoRuntimeOpInstr; trivial
                    · unfold NoRuntimeOpInstr; trivial
                    · unfold NoRuntimeOpInstr
                      exact ⟨hDec _ (by decide +kernel), noRuntimeOp_append _ _ (hDec _ (by decide +kernel)) hIn⟩
              · exact hDec _ (by decide +kernel)
            · exact hDec _ (by decide +kernel)
    exact hWrapRt _ hOwnedNo.2

/-- Helper: `rrelOpFn` succeeds on supported release ops and has zero globals/runtime ops. -/
theorem releaseOp_ok_and_meta (c ord : Nat) (op : RuntimeOp) (recycle : Bool)
    (hRel : ResidentRelease.isRelease op = true)
    (hAmt : match op with | .dec a _ _ => a < UInt32.size | _ => True) :
    ∃ fn : Function,
      rrelOpFn ord op recycle = .ok fn ∧
      fn.name = ResidentRelease.releaseName ord ∧
      fn.signature = op.signature ∧
      NoCacheGlobalAccessInInstrs c fn.body ∧
      ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  cases op with
  | dec amt chk flds =>
      unfold rrelOpFn rrelDecWrapper
      have hW : ResidentRelease.checkedWord amt = .ok (ResidentRelease.u32 amt) := by
        unfold ResidentRelease.checkedWord; simp only [hAmt, ↓reduceIte]; rfl
      simp only [hW, Bind.bind, Except.bind, pure, Except.pure]
      have hCalls : NoCacheGlobalAccessInInstrs c ((List.replicate amt (rrelDecOnceCall chk)).flatten) ∧
          ∀ i ∈ (List.replicate amt (rrelDecOnceCall chk)).flatten, NoRuntimeOpInstr i := by
        rw [List.flatten_eq_flatMap]
        exact ⟨noCacheGlobal_flatMap c id _ (fun x hx => by
            rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
            cases chk <;> simp only [id_eq, rrelDecOnceCall, NoCacheGlobalAccessInInstrs, and_self]),
          noRuntimeOp_flatMap id _ (fun x hx i hi => by
            rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
            dsimp only [id_eq, rrelDecOnceCall] at hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))⟩
      refine ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature], ?_, ?_⟩
      · refine noCacheGlobal_append c _ _ ?_ (by simp only [NoCacheGlobalAccessInInstrs, and_self])
        by_cases hZero : (amt == 0) = true
        · simp only [hZero, ↓reduceIte, NoCacheGlobalAccessInInstrs]
        · have hZeroF : (amt == 0) = false := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte]
          cases chk
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hCalls.1
          · simp only [↓reduceIte]; unfold rrelCheckedDecCalls
            have hPreC : NoCacheGlobalAccessInInstrs c
                [.localGet rrelObjectParam, .i32Eqz, .localGet rrelObjectParam,
                 .i32Const .uint32 1, .i32And, .i32Or] := by
              simp only [NoCacheGlobalAccessInInstrs, and_self]
            exact noCacheGlobal_append c _ _ hPreC
              (by unfold NoCacheGlobalAccessInInstrs; exact ⟨⟨by unfold NoCacheGlobalAccessInInstrs; trivial, hCalls.1⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩)
      · refine noRuntimeOp_append _ _ ?_ (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr; trivial)
        by_cases hZero : (amt == 0) = true
        · simp only [hZero, ↓reduceIte]; intro _ h; cases h
        · have hZeroF : (amt == 0) = false := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte]
          cases chk
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hCalls.2
          · simp only [↓reduceIte]; unfold rrelCheckedDecCalls
            have hPreR : ∀ i ∈ ([.localGet rrelObjectParam, .i32Eqz, .localGet rrelObjectParam,
                .i32Const .uint32 1, .i32And, .i32Or] : List Instruction), NoRuntimeOpInstr i := by
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
            refine noRuntimeOp_append _ _ hPreR (fun i hi => by
              simp only [List.mem_singleton] at hi; subst hi; unfold NoRuntimeOpInstr; exact ⟨(fun _ h => by cases h), hCalls.2⟩)
  | delete =>
      unfold rrelOpFn; simp only [pure, Except.pure]
      have hDelBody : (rrelDelWrapper ord recycle).body = (rrelDelWrapper 0 recycle).body := rfl
      refine ⟨rrelDelWrapper ord recycle, rfl, rfl, by simp [rrelDelWrapper, Function.signature, RuntimeOp.signature],
        by rw [hDelBody]; exact noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel),
        by rw [hDelBody]; exact fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by cases recycle <;> decide +kernel) i hi)⟩
  | _ => simp [ResidentRelease.isRelease] at hRel

/-- Stage 11 → 12: `.releases`. -/
theorem plan1_step_releases_checked
    (m pm11 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (eligible : Eligible m)
    (checked : CheckedAt m pm11 .releases)
    (hSt11 : Plan1State m pm11 11) :
    ∃ pm12,
      rlApplyStep false .releases pm11 = .ok pm12 ∧
      Plan1State m pm12 12 := by
  unfold rlApplyStep rlTransform ResidentRelease.internalizeReleases
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem11 : pm11.memory = some ResidentRuntime.residentMemory := hSt11.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm11.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem11]; decide
  -- 1. Show `specializeCheckedDecrements pm11 = pm11`
  have hSpecEq : ResidentRelease.specializeCheckedDecrements pm11 = pm11 := by
    have hFnsId : pm11.functions.map ResidentRelease.specializeCheckedDecrementFunction = pm11.functions :=
      Array.ext (by simp) fun i _ _ => by simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
    have hRt11Col : Fir.Wasm.collectRuntimeOps pm11.functions = pm11.runtimeOperations := by
      have hId := collectRuntimeOps_plan1_after_map hSt11 (fun _ => none) id
        (fun i => by cases i with | call t => cases t <;> rfl | block _ _ => simp | loop _ _ => simp | ifElse _ _ => simp | _ => rfl)
        #[] (fun _ h => by simp at h)
      have hFnsId2 : (pm11.functions.map fun fn => { fn with body := fn.body.map id }) ++ #[] = pm11.functions := by
        apply Array.ext (by simp)
        intro i h1 h2; simp only [Array.append_empty, Array.getElem_map, List.map_id]
      rw [hFnsId2] at hId; rw [hId]
      apply Array.toList_inj.mp; rw [Array.toList_filter]; exact list_filter_true pm11.runtimeOperations.toList
    have hExtEmp : pm11.imports.filter (·.operation?.isNone) = #[] := by
      rw [hSt11.importsEq]; exact runtimeImports_filter_none _
    unfold ResidentRelease.specializeCheckedDecrements
    dsimp only
    rw [hFnsId, hRt11Col, hExtEmp, Array.append_empty, ← hSt11.importsEq]
  -- 2. Operations = `pm11.runtimeOperations.filter ResidentRelease.isRelease`
  let ops := pm11.runtimeOperations.filter ResidentRelease.isRelease
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm11.runtimeOperations _ (plan1State_rtOpsNodup hSt11)
  have hOpsEq : ops.foldl (init := pm11.runtimeOperations.filter fun op => ResidentRelease.isRelease op && ops.contains op) Fir.Wasm.addUnique = ops := by
    have hInitEq : (pm11.runtimeOperations.filter fun op => ResidentRelease.isRelease op && ops.contains op) = ops := by
      apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
      have hGo : ∀ (l : List RuntimeOp), (∀ x ∈ l, x ∈ pm11.runtimeOperations.toList) →
          l.filter (fun op => ResidentRelease.isRelease op && ops.contains op) = l.filter ResidentRelease.isRelease := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x tl ih =>
            intro hIn
            have hEq : (ResidentRelease.isRelease x && ops.contains x) = ResidentRelease.isRelease x := by
              cases hR : ResidentRelease.isRelease x with
              | false => rfl
              | true =>
                  have hC : ops.contains x = true := (array_contains_iff_mem ops x).mpr (by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn x List.mem_cons_self, hR⟩)
                  simp only [hC, Bool.and_true]
            simp only [List.filter_cons, hEq]
            rw [ih (fun y hy => hIn y (List.mem_cons_of_mem _ hy))]
      exact hGo pm11.runtimeOperations.toList (fun _ h => h)
    rw [hInitEq, ← Array.foldl_toList]
    have hFoldId : ∀ (l : List RuntimeOp) (acc : Array RuntimeOp),
        (∀ x ∈ l, acc.contains x = true) → l.foldl Fir.Wasm.addUnique acc = acc := by
      intro l; induction l with
      | nil => intro acc _; rfl
      | cons x tl ih =>
          intro acc hA; rw [List.foldl_cons]
          have h1 : Fir.Wasm.addUnique acc x = acc := by
            unfold Fir.Wasm.addUnique; rw [hA x List.mem_cons_self]; simp
          rw [h1]; exact ih acc (fun y hy => hA y (List.mem_cons_of_mem _ hy))
    exact hFoldId ops.toList ops (fun x hx => (array_contains_iff_mem ops x).mpr hx)
  let rewrites := ops.toList.zipIdx.map fun (op, ord) => (op, ResidentRelease.releaseName ord)
  have hResNone : (ResidentRelease.releaseHeaderName :: ResidentRelease.decrementOnceName :: rewrites.map (·.2)).find? (rrelReserved pm11) = none := by
    rw [List.find?_eq_none]
    intro nm hnm
    have hFam12 : coreFamilyOfName nm = 12 := by
      rcases List.mem_cons.mp hnm with rfl | h1
      · exact coreFamilyOfName_relHdr
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact coreFamilyOfName_decOnce
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact coreFamilyOfName_release q.2
    have hFr := plan1State_name_fresh hSt11 hVal hSrcZero nm (by rw [hFam12]; omega)
    unfold rrelReserved; rw [hFr.1, hFr.2.1, hFr.2.2]; decide
  obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, hRecSig⟩, _, _, _⟩ := hSt11.allocatorPresent (by omega)
  have hRecycle : pm11.functions.any (·.name == ResidentAllocator.recycleName) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hRecIn
    have hkLt : m.functions.size + 1 + k < pm11.functions.size := by simp at hk; omega
    exact ⟨pm11.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by have hEq := hRecNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  have bounds : pm11.closureDescriptors.size < UInt32.size ∧
      ∀ d ∈ pm11.closureDescriptors, d.size < UInt32.size := by
    rcases checked with hCore | no
    · rw [hSt11.closureDescriptorsSame]; exact hCore.2.2
    apply FirstFailure.releaseBounds (r := true)
    rintro e fail ⟨k,n,hk⟩
    apply no k n
    refine ⟨e,?_,hk⟩
    unfold ResidentRelease.internalizeReleases
    simp only [Bool.false_eq_true, ↓reduceIte,hMemEq,hSpecEq]
    have hOpsEq' : (pm11.runtimeOperations.filter ResidentRelease.isRelease).foldl
        (init := pm11.runtimeOperations.filter fun op => ResidentRelease.isRelease op && (pm11.runtimeOperations.filter ResidentRelease.isRelease).contains op)
        Fir.Wasm.addUnique = ops := hOpsEq
    rw [hOpsEq',hResNone,hRecycle,fail]
    rfl
  obtain ⟨decOnceFn, hDecOnceOk, hDecOnceNm, hDecOnceSig, hDecOnceNoC, hDecOnceNoRt⟩ :=
    decrementOnce_ok_and_meta pm11.closureDescriptors m.cacheGlobalCount true
      bounds.1 bounds.2
  obtain ⟨wrapList, hWrapMapM, hWrapLen, hWrapIdx⟩ := list_mapM_ok_of_forall
    (fun p : RuntimeOp × Nat => rrelOpFn p.2 p.1 true)
    (fun p fn => rrelOpFn p.2 p.1 true = .ok fn ∧ fn.name = ResidentRelease.releaseName p.2 ∧
      fn.signature = p.1.signature ∧ NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_noExtra hSt11 (plan1ExtraInc_false_of_ge11 m (by omega)) op hOpIn.1
      have hC := eligible op (Array.mem_toList_iff.mp hInM)
      obtain ⟨fn, hFn, hFNm, hFSig, hNoC, hNoRt⟩ := releaseOp_ok_and_meta m.cacheGlobalCount ord op true hOpIn.2
        (by cases op <;> simp [ResidentRelease.isRelease] at hOpIn <;> first | exact hC | trivial)
      exact ⟨fn, hFn, hFn, hFNm, hFSig, hNoC, hNoRt⟩)
  let lookup : RuntimeOp → Option Name := fun op => (rewrites.find? (·.1 == op)).map (·.2)
  have hLookupSpec : (∀ (i : Nat) (h1 : i < ops.size), lookup ops[i] = some (ResidentRelease.releaseName i)) ∧
      (∀ op, op ∉ ops.toList → lookup op = none) := by
    constructor
    · intro i h1
      dsimp only [lookup]
      have hFind : rewrites.find? (·.1 == ops[i]) = some (ops[i], ResidentRelease.releaseName i) := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp, i, by simp [rewrites]; exact h1, by simp [rewrites, List.getElem_zipIdx], fun j hj => ?_⟩
        simp only [rewrites, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        have hjLt : j < ops.toList.length := by simp; omega
        cases hEq : (ops.toList[j]'hjLt == ops[i]) with
        | false => rfl
        | true =>
            have hE := beq_iff_eq.mp hEq
            have := (list_nodup_iff_getElem_inj ops.toList).mp hOpsNd j i hjLt (by simp; exact h1) hE
            omega
      rw [hFind]; rfl
    · intro op hNot
      dsimp only [lookup]
      have hFind : rewrites.find? (·.1 == op) = none := by
        rw [List.find?_eq_none]
        intro p hp hEq
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hIn := mem_fst_of_mem_zipIdx hq
        exact hNot (beq_iff_eq.mp hEq ▸ hIn)
      rw [hFind]; rfl
  have hMapRW : IsRuntimeCallMap lookup (rrelRewriteInstr rewrites) :=
    instruction_mapCalls_isRuntimeCallMap lookup
  let added : Array Function := #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray
  let baseFns := pm11.functions.map (rrelRewriteFn rewrites)
  have hRelHdrNoRt : NoCacheGlobalAccessInInstrs m.cacheGlobalCount ResidentRelease.releaseHeaderFunction.body ∧
      ∀ i ∈ ResidentRelease.releaseHeaderFunction.body, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
     fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)⟩
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; simp only [added, Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haf
    rcases haf with (rfl | rfl) | hInW
    · exact hRelHdrNoRt
    · exact ⟨hDecOnceNoC, hDecOnceNoRt⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hInW
      have hP := hWrapIdx i (by omega) hi
      exact ⟨hP.2.2.2.1, hP.2.2.2.2⟩
  have hFns12Eq : (baseFns ++ #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray) =
      (pm11.functions.map fun fn => { fn with body := fn.body.map (rrelRewriteInstr rewrites) }) ++ added := by
    apply Array.toList_inj.mp; simp [baseFns, added, rrelRewriteFn]
  have hRt12Eq : Fir.Wasm.collectRuntimeOps (baseFns ++ #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray) =
      pm11.runtimeOperations.filter (fun op => (lookup op).isNone) := by
    rw [hFns12Eq]
    exact collectRuntimeOps_plan1_after_map hSt11 lookup (rrelRewriteInstr rewrites) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm11.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt11.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (rewrites.map (·.2)) pm11.exports hSt11.exportsOk.1
  have hExpEq : rewrites.foldl (init := pm11.exports) (fun exports (_, name) => Fir.Wasm.addUnique exports name) =
      (rewrites.map (·.2)).foldl Fir.Wasm.addUnique pm11.exports :=
    (List.foldl_map (f := Prod.snd) (g := Fir.Wasm.addUnique) (init := pm11.exports) (l := rewrites)).symm
  let rt12 := pm11.runtimeOperations.filter (fun op => (lookup op).isNone)
  let pm12 : Fir.Wasm.Module := {
    pm11 with
    imports := rt12.mapIdx runtimeImport
    functions := baseFns ++ #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray
    exports := rewrites.foldl (init := pm11.exports) fun exports (_, name) => Fir.Wasm.addUnique exports name
    runtimeOperations := rt12 }
  refine ⟨pm12, ?_, ?_⟩
  · rw [hMemEq]; simp only [↓reduceIte, hSpecEq]
    have hOpsEq' : (pm11.runtimeOperations.filter ResidentRelease.isRelease).foldl
        (init := pm11.runtimeOperations.filter fun op => ResidentRelease.isRelease op && (pm11.runtimeOperations.filter ResidentRelease.isRelease).contains op)
        Fir.Wasm.addUnique = ops := hOpsEq
    rw [hOpsEq']
    rw [hResNone]
    rw [hRecycle]
    rw [hDecOnceOk]; dsimp only
    have hWrapMapM' : (ops.toList.zipIdx.mapM fun (op, ord) => rrelOpFn ord op true) = .ok wrapList := hWrapMapM
    rw [hWrapMapM']
    have hArrEq : (ResidentRelease.releaseHeaderFunction :: decOnceFn :: wrapList).toArray =
        #[ResidentRelease.releaseHeaderFunction, decOnceFn] ++ wrapList.toArray :=
      Array.toList_inj.mp (by simp)
    simp [pm12, rt12, baseFns, rewrites, hArrEq, ← Array.append_assoc, hRt12Eq, hExtEmp,
      Bind.bind, Except.bind, pure, Except.pure]
  · have hNeHdrWrap : ∀ (ord : Nat), ResidentRelease.releaseHeaderName ≠ ResidentRelease.releaseName ord := by
      intro ord hEq; unfold ResidentRelease.releaseHeaderName ResidentRelease.releaseName Name.mkSimple at hEq
      injection hEq with _ hS; have hC := congrArg (fun s => (s.toList)[12]?) hS
      have hDig := nat_toDigitsCore_digits (ord + 1) ord [] (fun _ h => by cases h)
      have hHead : (Nat.repr ord).toList[0]? ≠ some 'h' := by
        cases hL : (Nat.repr ord).toList with
        | nil => simp
        | cons ch tl =>
            have hIn : ch ∈ Nat.toDigits 10 ord := by
              have : (Nat.repr ord).toList = Nat.toDigits 10 ord := by unfold Nat.repr; exact String.toList_ofList
              rw [← this, hL]; exact List.mem_cons_self
            have hR := hDig ch hIn; intro hH; simp only [List.getElem?_cons_zero, Option.some.injEq] at hH; subst hH
            exact absurd hR (by decide)
      simp only [toString, id_eq, String.toList_append] at hC
      change some 'h' = (Nat.repr ord).toList[0]? at hC
      exact hHead hC.symm
    have hNeDecWrap : ∀ (ord : Nat), ResidentRelease.decrementOnceName ≠ ResidentRelease.releaseName ord := by
      intro ord hEq; unfold ResidentRelease.decrementOnceName ResidentRelease.releaseName Name.mkSimple at hEq
      injection hEq with _ hS; have hC := congrArg (fun s => (s.toList)[4]?) hS
      simp [toString, String.toList_append] at hC
    have hWrapNd : (wrapList.map (·.name)).Nodup := by
      rw [list_nodup_iff_getElem_inj]
      intro i j hi hj hEq
      have h1 : i < ops.toList.zipIdx.length := by simp at hi; omega
      have h2 : j < ops.toList.zipIdx.length := by simp at hj; omega
      have hPi := hWrapIdx i h1 (by simpa using hi); have hPj := hWrapIdx j h2 (by simpa using hj)
      simp only [List.getElem_map] at hEq
      rw [hPi.2.1, hPj.2.1] at hEq
      have hAtI : ops.toList.zipIdx[i].2 = i := by simp [List.getElem_zipIdx]
      have hAtJ : ops.toList.zipIdx[j].2 = j := by simp [List.getElem_zipIdx]
      rw [hAtI, hAtJ] at hEq
      exact mkSimple_prefix_ord_inj "fir_release_" i j hEq
    have hAddNd : (added.map (·.name)).toList.Nodup := by
      simp only [added, Array.map_append, Array.toList_append, List.nodup_append, Array.toList_map,
        List.toList_toArray, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, hDecOnceNm, show ResidentRelease.releaseHeaderFunction.name = ResidentRelease.releaseHeaderName from rfl]
      refine ⟨⟨by decide, trivial⟩, hWrapNd, fun a ha b hb hEq => ?_⟩
      subst hEq; obtain ⟨wf, hwf, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwf
      have hPi := hWrapIdx i (by omega) hi
      have hAtI : ops.toList.zipIdx[i].2 = i := by simp [List.getElem_zipIdx]
      rw [hPi.2.1, hAtI] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with hH | hD
      · exact hNeHdrWrap i hH.symm
      · exact hNeDecWrap i hD.symm
    exact plan1State_step_runtimeMap hVal hNoExt hSt11 (by omega) (by omega) (fun h => by omega) lookup
      (rrelRewriteInstr rewrites) hMapRW added hFns12Eq hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        simp only [added, Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haf
        rcases haf with (rfl | rfl) | hInW
        · exact ⟨by rw [show ResidentRelease.releaseHeaderFunction.name = ResidentRelease.releaseHeaderName from rfl, coreFamilyOfName_relHdr],
            hNoC, fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩
        · exact ⟨by rw [hDecOnceNm, coreFamilyOfName_decOnce],
            hNoC, fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hInW
          have hP := hWrapIdx i (by omega) hi
          exact ⟨by rw [hP.2.1, coreFamilyOfName_release _], hNoC,
            fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have hG := hLookupSpec.1 i hi; rw [show ops[i] = op from hEqO] at hG
          have hNmEq : ResidentRelease.releaseName i = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          have hiZ : i < ops.toList.zipIdx.length := by rw [List.length_zipIdx]; exact hi
          have hiW : i < wrapList.length := by rw [hWrapLen]; exact hiZ
          have hP := hWrapIdx i hiZ hiW
          have hAtI : ops.toList.zipIdx[i]'hiZ = (ops[i], i) := by simp [List.getElem_zipIdx]
          rw [hAtI] at hP
          refine ⟨wrapList[i]'hiW, ?_, hP.2.1, by rw [← hEqO]; exact hP.2.2.1⟩
          simp only [added, Array.toList_append, List.mem_append]; exact Or.inr (List.getElem_mem hiW)
        · rw [hLookupSpec.2 op hInO] at hL; cases hL)
      (fun _ h => by omega) (fun _ h => by omega) rfl
      (fun op hOpM => by
        by_cases hK11 : plan1Keep 11 op = true
        · have hIn11 : op ∈ pm11.runtimeOperations.toList := by
            rw [hSt11.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK11⟩
          cases hRel : ResidentRelease.isRelease op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn11, hRel⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hLookupSpec.1 i hi; rw [show ops[i] = op from hEqO] at hG
              rw [hK11, hG]; simp [plan1Keep, hRel]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hRel]
              rw [hK11, hLookupSpec.2 op hNot]; simp only [plan1Keep, hRel] at hK11 ⊢; simpa [plan1Keep] using hK11
        · have hK11F : plan1Keep 11 op = false := Bool.eq_false_iff.mpr hK11
          rw [hK11F, Bool.false_and]
          have hStep12 : plan1Keep 12 op = (plan1Keep 11 op && !ResidentRelease.isRelease op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep12, hK11F, Bool.false_and])
      rfl (by simp only [pm12, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm12, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; simp only [added, Array.map_append, Array.toList_append, List.mem_append]; right
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          obtain ⟨i, hi, hQEq⟩ := List.mem_iff_getElem.mp hq
          have hP := hWrapIdx i hi (by omega); rw [hQEq] at hP
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨wrapList[i]'(by omega), List.getElem_mem _, hP.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm12], fun _ h => by simp at h⟩
      ⟨Or.inr hMem11, fun _ => hMem11⟩
      (fun res hNewS _ _ hMemR _ af haf => by
        have hFns12 : pm12.functions =
            (pm11.functions.map fun fn => { fn with body := fn.body.map (rrelRewriteInstr rewrites) }) ++ added := hFns12Eq
        have hExt12 : ∀ f ∈ added.toList, f ∈ (pm12.functions.extract (m.functions.size + 1) pm12.functions.size).toList := by
          intro f hf; rw [hFns12]
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          have hPre := hSt11.prefixSizeLe
          refine ⟨pm11.functions.size - (m.functions.size + 1) + k,
            by rw [Array.size_extract, Array.size_append, Array.size_map]; simp at hk; omega, ?_⟩
          rw [Array.getElem_extract, Array.getElem_append_right (by simp; omega)]
          have hIdxK : m.functions.size + 1 + (pm11.functions.size - (m.functions.size + 1) + k) -
              (pm11.functions.map fun fn => { fn with body := fn.body.map (rrelRewriteInstr rewrites) }).size = k := by simp; omega
          simp only [hIdxK, Array.getElem_toList]
        have hRecInNew12 : { recFn with body := recFn.body.map (rrelRewriteInstr rewrites) } ∈
            (pm12.functions.extract (m.functions.size + 1) pm12.functions.size).toList := by
          rw [hFns12]
          obtain ⟨k, hk, hREq⟩ := List.mem_iff_getElem.mp hRecIn
          have hkLt : m.functions.size + 1 + k < pm11.functions.size := by simp at hk; omega
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨k, by rw [Array.size_extract, Array.size_append, Array.size_map]; omega, ?_⟩
          rw [Array.getElem_extract, Array.getElem_append_left (by simp; exact hkLt), Array.getElem_map]
          have hGet := hREq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; simp [hGet]
        have hHdrCS : res.checkIndex.callSignature? (.declaration ResidentRelease.releaseHeaderName) =
            some ResidentRelease.releaseHeaderFunction.signature :=
          hNewS ResidentRelease.releaseHeaderFunction (hExt12 _ (by simp [added]))
        have hDecCS : res.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
            some { params := #[.tobject, .uint32], results := #[] } := by
          have hCS := hNewS decOnceFn (hExt12 _ (by simp [added]))
          rw [hDecOnceNm, hDecOnceSig] at hCS; exact hCS
        have hRecCS : res.checkIndex.callSignature? (.declaration ResidentAllocator.recycleName) =
            some (ResidentAllocator.recycleFunction 0).signature := by
          have hCS := hNewS _ hRecInNew12
          have hRecSigEq : (ResidentAllocator.recycleFunction 0).signature = { params := #[.uint32], results := #[] } := by
            simp [Function.signature, ResidentAllocator.recycleFunction]
          rw [hRecSigEq, ← hRecNm]
          exact hCS.trans (congrArg some hRecSig)
        simp only [added, Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haf
        rcases haf with (rfl | rfl) | hInW
        · exact validateFunction_releaseHeader res (hMemR (by simp [pm12, hMem11]))
        · exact validateFunction_decrementOnce res pm11.closureDescriptors true af
            (hMemR (by simp [pm12, hMem11])) hHdrCS hDecCS (fun _ => hRecCS) hDecOnceOk
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hInW
          have hP := hWrapIdx i (by omega) hi
          exact validateFunction_releaseOp res _ _ true _ (hMemR (by simp [pm12, hMem11]))
            hDecCS hHdrCS (fun _ => hRecCS) hP.1)
      (fun h => by omega) (fun h => by omega)

theorem plan1_step_releases
    (m pm11 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt11 : Plan1State m pm11 11) :
    ∃ pm12,
      rlApplyStep false .releases pm11 = .ok pm12 ∧
      Plan1State m pm12 12 :=
  plan1_step_releases_checked m pm11 hVal hNoExt hSrcZero hCore.eligible (.inl hCore) hSt11

end Fir.Compiler.LinkCoverageGeneral
