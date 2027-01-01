import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.Internalize
import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for closure dispatch. -/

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

open Lean Elab Command in
run_cmd do
  let priv := mkPrivateNameCore `Fir.Compiler.LinkCoverage.BuilderChecks
    `Fir.Compiler.LinkCoverageGeneral.FirstFailure.matchBounds
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ `matchBounds) priv

theorem takeClosureApp_ok_and_meta
    (descriptors : Array (Array AbiKind)) (gObj gRem c : Nat) (recycle : Bool)
    (hDescSz : descriptors.size ≤ UInt32.size)
    (hDSz : ∀ d ∈ descriptors, d.size < UInt32.size)
    (hG0 : c ≤ gObj) (hG1 : c ≤ gRem) :
    ∃ fn : Function,
      rrTakeClosureAppFn descriptors (rrClosureAppGlobalsMk gObj gRem) recycle = .ok fn ∧
      fn.name = rrTakeClosureAppName ∧
      fn.signature = { params := #[.tobject], results := #[] } ∧
      NoCacheGlobalAccessInInstrs c fn.body ∧
      (∀ op, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ descriptors.any (fun d => d.any AbiKind.isObjectField) = true) := by
  have hRetCap : ∀ (d : Array AbiKind), d ∈ descriptors.toList →
      NoCacheGlobalAccessInInstrs c (rrRetainClosureCaptures d) ∧
      (∀ op, (∃ i ∈ rrRetainClosureCaptures d, HasRuntimeOpInstr op i) →
        op = .inc 1 true ∧ descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true) := by
    intro d hdIn
    constructor
    · refine noCacheGlobal_flatMap c _ _ fun p _ => ?_
      obtain ⟨k, idx⟩ := p; dsimp only
      cases k.isObjectField
      · unfold NoCacheGlobalAccessInInstrs; trivial
      · exact noCacheGlobal_of_noGlobalAccess c _ (by
          unfold rrRetainClosureCapture rrEqualsConst
          simp [noGlobalAccessBool])
    · intro op ⟨i, hi, hI⟩
      obtain ⟨p, hp, hInP⟩ := List.mem_flatMap.mp hi
      rcases p with ⟨k, idx⟩; dsimp only at hInP
      cases hObjK : k.isObjectField with
      | false => simp [hObjK] at hInP
      | true =>
          simp only [hObjK, ↓reduceIte] at hInP
          have hAny : descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true := by
            rw [← Array.any_toList, List.any_eq_true]
            refine ⟨d, hdIn, ?_⟩
            rw [← Array.any_toList, List.any_eq_true]
            exact ⟨k, mem_fst_of_mem_zipIdx hp, hObjK⟩
          unfold rrRetainClosureCapture rrEqualsConst at hInP
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hInP
          rcases hInP with rfl | rfl | rfl | rfl | rfl
          · simp [HasRuntimeOpInstr] at hI
          · simp [HasRuntimeOpInstr] at hI
          · simp [HasRuntimeOpInstr] at hI
          · simp [HasRuntimeOpInstr] at hI
          · unfold HasRuntimeOpInstr at hI
            rcases hI with ⟨x, hx, _⟩ | ⟨x, hx, hX⟩
            · cases hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp [HasRuntimeOpInstr] at hX
              · simp [HasRuntimeOpInstr] at hX
              · simp only [HasRuntimeOpInstr] at hX; exact ⟨hX, hAny⟩
  have hBegin : ∀ (d : Array AbiKind), d ∈ descriptors.toList →
      ∃ bb, rrBeginClosureApp (rrClosureAppGlobalsMk gObj gRem) d recycle = .ok bb ∧
        NoCacheGlobalAccessInInstrs c bb ∧
        (∀ op, (∃ i ∈ bb, HasRuntimeOpInstr op i) →
          op = .inc 1 true ∧ descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true) := by
    intro d hdIn
    have hDLe : d.size < UInt32.size := hDSz d (Array.mem_toList_iff.mp hdIn)
    have hProjLe : (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1) ≤ d.size := by
      rw [← Array.foldl_toList]
      have hGo : ∀ (l : List AbiKind) (acc : Nat),
          l.foldl (fun cnt k => if k == .erased then cnt else cnt + 1) acc ≤ acc + l.length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons a tl ih =>
            intro acc; rw [List.foldl_cons]
            by_cases hE : (a == .erased) = true
            · simp only [hE, ↓reduceIte]; have := ih acc; simp at this ⊢; omega
            · simp only [hE, Bool.false_eq_true, ↓reduceIte]; have := ih (acc + 1); simp at this ⊢; omega
      have := hGo d.toList 0; simpa using this
    have hPWord : rrCheckedClosureWord .captureCount (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1) =
        .ok (UInt32.ofNat (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1)) := by
      have hLt : (d.foldl (init := 0) fun count kind => if kind == .erased then count else count + 1) < UInt32.size := by omega
      unfold rrCheckedClosureWord; simp only [hLt, ↓reduceIte]; rfl
    unfold rrBeginClosureApp rrProjectedCaptureCount
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hPWord]
    refine ⟨_, rfl, ?_, ?_⟩
    · have hGMap : ∀ idx, c ≤ (fun k => if k == 0 then gObj else gRem) idx := by
        intro idx; cases idx <;> simp [hG0, hG1]
      have hClr : NoCacheGlobalAccessInInstrs c (rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)) :=
        noCacheGlobal_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) c _ (rrClearClosureApp (rrClosureAppGlobalsMk 0 1)) rfl hGMap
      have hCan : NoCacheGlobalAccessInInstrs c (ResidentRuntime.canonicalClosureApplicationRelease recycle) :=
        noCacheGlobal_of_noGlobalAccess c _ (by cases recycle <;> decide +kernel)
      have hShPre : NoCacheGlobalAccessInInstrs c
          [.i32Const .uint32 Concrete.stickyRefCountThresholdU32, .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
            .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
              .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
              .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]] :=
        noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
      have hClrIf : ∀ (b : Bool), NoCacheGlobalAccessInInstrs c (if b = true then rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem) else []) := by
        intro b; cases b; unfold NoCacheGlobalAccessInInstrs; trivial; exact hClr
      have hExcl : ∀ (b : Bool), NoCacheGlobalAccessInInstrs c
          (if b = true then ResidentRuntime.canonicalClosureApplicationRelease recycle ++ rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)
           else [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add, .i32Const .uint32 0,
             .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]) := by
        intro b; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
        · simp only [↓reduceIte]
          exact noCacheGlobal_append c _ _ hCan hClr
      have hSh : ∀ (b : Bool), NoCacheGlobalAccessInInstrs c
          ([.i32Const .uint32 Concrete.stickyRefCountThresholdU32, .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
            .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
              .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
              .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]] ++ rrRetainClosureCaptures d ++
            (if b = true then rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem) else [])) :=
        fun b => noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ hShPre (hRetCap d hdIn).1) (hClrIf b)
      have hTop : ∀ (pCnt : UInt32), NoCacheGlobalAccessInInstrs c
          ([.globalGet gObj .tobject] ++ rrEqualsConst .tobject 0 ++
            [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet gObj .tobject,
             .i32Const .uint32 pCnt, .globalSet gRem .uint32] ++
            rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag) :=
        fun pCnt => noCacheGlobal_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) c _
          ([.globalGet 0 .tobject] ++ rrEqualsConst .tobject 0 ++
            [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet 0 .tobject,
             .i32Const .uint32 0, .globalSet 1 .uint32] ++
            rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag)
          rfl hGMap
      refine noCacheGlobal_append c _ _ (hTop _) ?_
      unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨hClrIf _, ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
      unfold NoCacheGlobalAccessInInstrs
      refine ⟨⟨by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩, ?_⟩,
        by unfold NoCacheGlobalAccessInInstrs; trivial⟩
      refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
      unfold NoCacheGlobalAccessInInstrs
      exact ⟨⟨hExcl _, hSh _⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    · intro op ⟨i, hi, hI⟩
      have hNoRt : ∀ (xs : List Instruction), xs.all noRuntimeOpBool = true → ∀ j ∈ xs, ¬ HasRuntimeOpInstr op j :=
        fun xs hAll j hj => noRuntimeOp_not_hasRuntimeOp j (noRuntimeOp_of_bool j (List.all_eq_true.mp hAll j hj)) op
      have hNoClr : ∀ j ∈ rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem), ¬ HasRuntimeOpInstr op j :=
        fun j hj => noRuntimeOp_not_hasRuntimeOp j (noRuntimeOp_of_bool j (List.all_eq_true.mp
          (noRuntimeOp_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) _ (rrClearClosureApp (rrClosureAppGlobalsMk 0 1)) rfl (by decide +kernel)) j hj)) op
      have hNoCan : ∀ j ∈ ResidentRuntime.canonicalClosureApplicationRelease recycle, ¬ HasRuntimeOpInstr op j :=
        hNoRt _ (by cases recycle <;> decide +kernel)
      have hNoTop : ∀ (pCnt : UInt32), ∀ j ∈ ([.globalGet gObj .tobject] ++ rrEqualsConst .tobject 0 ++
            [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet gObj .tobject,
             .i32Const .uint32 pCnt, .globalSet gRem .uint32] ++
            rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag),
          ¬ HasRuntimeOpInstr op j :=
        fun pCnt j hj => noRuntimeOp_not_hasRuntimeOp j (noRuntimeOp_of_bool j (List.all_eq_true.mp
          (noRuntimeOp_of_normRemap_eq (fun k => if k == 0 then gObj else gRem) _
            ([.globalGet 0 .tobject] ++ rrEqualsConst .tobject 0 ++
              [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet 0 .tobject,
               .i32Const .uint32 0, .globalSet 1 .uint32] ++
              rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag)
            rfl (by decide +kernel)) j hj)) op
      rcases List.mem_append.mp hi with hInTop | hInIf
      · exact absurd hI (hNoTop _ i hInTop)
      · simp only [List.mem_singleton] at hInIf; subst hInIf
        unfold HasRuntimeOpInstr at hI
        rcases hI with ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩
        · split at hj
          · exact absurd hJ (hNoClr j hj)
          · cases hj
        · rcases List.mem_append.mp hj with hOrdP | hOrdIf
          · exact absurd hJ (hNoRt _ (by decide +kernel) j hOrdP)
          · simp only [List.mem_singleton] at hOrdIf; subst hOrdIf
            unfold HasRuntimeOpInstr at hJ
            rcases hJ with ⟨k, hk, hK⟩ | ⟨k, hk, hK⟩
            · simp only [List.mem_singleton] at hk; subst hk; simp [HasRuntimeOpInstr] at hK
            · rcases List.mem_append.mp hk with hOrd2P | hOrd2If
              · exact absurd hK (hNoRt _ (by decide +kernel) k hOrd2P)
              · simp only [List.mem_singleton] at hOrd2If; subst hOrd2If
                unfold HasRuntimeOpInstr at hK
                rcases hK with ⟨l, hl, hL⟩ | ⟨l, hl, hL⟩
                · split at hl
                  · rcases List.mem_append.mp hl with hC1 | hC2
                    · exact absurd hL (hNoCan l hC1)
                    · exact absurd hL (hNoClr l hC2)
                  · exact absurd hL (hNoRt _ (by decide +kernel) l hl)
                · rcases List.mem_append.mp hl with hSh12 | hSh3
                  · rcases List.mem_append.mp hSh12 with hSh1 | hSh2
                    · exact absurd hL (hNoRt _ (by decide +kernel) l hSh1)
                    · exact (hRetCap d hdIn).2 op ⟨l, hSh2, hL⟩
                  · split at hSh3
                    · exact absurd hL (hNoClr l hSh3)
                    · cases hSh3
  have hDesc : ∀ (n idx : Nat), descriptors.size - idx = n →
      ∃ db, rrClosureDescAppBody descriptors (rrClosureAppGlobalsMk gObj gRem) idx recycle = .ok db ∧
        NoCacheGlobalAccessInInstrs c db ∧
        (∀ op, (∃ i ∈ db, HasRuntimeOpInstr op i) →
          op = .inc 1 true ∧ descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true) := by
    intro n; induction n with
    | zero =>
        intro idx hN
        have hGe : ¬ idx < descriptors.size := by omega
        unfold rrClosureDescAppBody
        simp only [hGe, ↓reduceDIte, pure, Except.pure]
        exact ⟨[.unreachable], rfl, by simp only [NoCacheGlobalAccessInInstrs, and_self],
          fun _ ⟨i, hi, hI⟩ => by simp only [List.mem_singleton] at hi; subst hi; simp [HasRuntimeOpInstr] at hI⟩
    | succ k ih =>
        intro idx hN
        have hLt : idx < descriptors.size := by omega
        unfold rrClosureDescAppBody
        simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure]
        have hW1 : rrCheckedClosureWord .descriptorIndex idx = .ok (UInt32.ofNat idx) := by
          have hIdxLt : idx < UInt32.size := by omega
          unfold rrCheckedClosureWord; simp only [hIdxLt, ↓reduceIte]; rfl
        have hW2 : rrCheckedClosureWord .captureCount descriptors[idx].size = .ok (UInt32.ofNat descriptors[idx].size) := by
          have hDLt := hDSz descriptors[idx] (Array.getElem_mem hLt)
          unfold rrCheckedClosureWord; simp only [hDLt, ↓reduceIte]; rfl
        obtain ⟨bb, hBB, hBNoC, hBOps⟩ := hBegin descriptors[idx] (Array.getElem_mem_toList hLt)
        obtain ⟨rdb, hRDB, hRNoC, hROps⟩ := ih (idx + 1) (by omega)
        rw [hW1, hW2, hBB, hRDB]
        refine ⟨_, rfl, ?_, ?_⟩
        · refine noCacheGlobal_append c _ _ (by simp only [rrEqualsConst, List.cons_append, List.nil_append, NoCacheGlobalAccessInInstrs, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          refine ⟨⟨?_, hRNoC⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
          refine noCacheGlobal_append c _ _ (by simp only [rrEqualsConst, List.cons_append, List.nil_append, NoCacheGlobalAccessInInstrs, and_self]) ?_
          unfold NoCacheGlobalAccessInInstrs
          exact ⟨⟨hBNoC, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
        · intro op ⟨i, hi, hI⟩
          rcases List.mem_append.mp hi with hP1 | hIf1
          · simp only [rrEqualsConst, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hP1
            rcases hP1 with rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hI
          · simp only [List.mem_singleton] at hIf1; subst hIf1
            unfold HasRuntimeOpInstr at hI
            rcases hI with ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩
            · rcases List.mem_append.mp hj with hP2 | hIf2
              · simp only [rrEqualsConst, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hP2
                rcases hP2 with rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hJ
              · simp only [List.mem_singleton] at hIf2; subst hIf2
                unfold HasRuntimeOpInstr at hJ
                rcases hJ with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                · exact hBOps op ⟨x, hx, hX⟩
                · simp only [List.mem_singleton] at hx; subst hx; simp [HasRuntimeOpInstr] at hX
            · exact hROps op ⟨j, hj, hJ⟩
  obtain ⟨db, hDB, hDNoC, hDOps⟩ := hDesc descriptors.size 0 (Nat.sub_zero _)
  unfold rrTakeClosureAppFn
  simp only [hDB, Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, rfl, by simp [Function.signature], ?_, ?_⟩
  · refine noCacheGlobal_append c _ _ ?_ (by simp only [NoCacheGlobalAccessInInstrs, and_self])
    unfold rrClosureHeapBody rrLiveClosureBody rrRequireFlag rrLoadFlags rrEqualsConst
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨by simp only [NoCacheGlobalAccessInInstrs, and_self], ?_⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨?_, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨?_, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    exact ⟨⟨hDNoC, by simp only [NoCacheGlobalAccessInInstrs, and_self]⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
  · intro op ⟨i, hi, hI⟩
    rcases List.mem_append.mp hi with hBody | hRet
    · unfold rrClosureHeapBody rrLiveClosureBody rrRequireFlag rrLoadFlags rrEqualsConst at hBody
      rcases List.mem_append.mp hBody with h1 | h1
      · exact absurd hI (noRuntimeOp_not_hasRuntimeOp i (noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i h1)) op)
      · simp only [List.mem_singleton] at h1; subst h1
        unfold HasRuntimeOpInstr at hI
        rcases hI with ⟨a, ha, hA⟩ | ⟨a, ha, hA⟩
        · simp only [List.mem_singleton] at ha; subst ha; simp [HasRuntimeOpInstr] at hA
        · rcases List.mem_append.mp ha with h2 | h2
          · exact absurd hA (noRuntimeOp_not_hasRuntimeOp a (noRuntimeOp_of_bool a (List.all_eq_true.mp (by decide +kernel) a h2)) op)
          · simp only [List.mem_singleton] at h2; subst h2
            unfold HasRuntimeOpInstr at hA
            rcases hA with ⟨b, hb, hB⟩ | ⟨b, hb, hB⟩
            · rcases List.mem_append.mp hb with h3 | h3
              · exact absurd hB (noRuntimeOp_not_hasRuntimeOp b (noRuntimeOp_of_bool b (List.all_eq_true.mp (by decide +kernel) b h3)) op)
              · simp only [List.mem_singleton] at h3; subst h3
                unfold HasRuntimeOpInstr at hB
                rcases hB with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                · rcases List.mem_append.mp hx with h4 | h4
                  · exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (noRuntimeOp_of_bool x (List.all_eq_true.mp (by decide +kernel) x h4)) op)
                  · simp only [List.mem_singleton] at h4; subst h4
                    unfold HasRuntimeOpInstr at hX
                    rcases hX with ⟨y, hy, hY⟩ | ⟨y, hy, hY⟩
                    · exact hDOps op ⟨y, hy, hY⟩
                    · simp only [List.mem_singleton] at hy; subst hy; simp [HasRuntimeOpInstr] at hY
                · simp only [List.mem_singleton] at hx; subst hx; simp [HasRuntimeOpInstr] at hX
            · simp only [List.mem_singleton] at hb; subst hb; simp [HasRuntimeOpInstr] at hB
    · simp only [List.mem_singleton] at hRet; subst hRet; simp [HasRuntimeOpInstr] at hI

/-- Stage 5 → 6: `.closureMatches`. -/
theorem plan1_step_closureMatches_checked
    (m pm5 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (checked : CheckedAt m pm5 .closureMatches)
    (hSt5 : Plan1State m pm5 5) :
    ∃ pm6,
      rlApplyStep false .closureMatches pm5 = .ok pm6 ∧
      Plan1State m pm6 6 := by
  unfold rlApplyStep rlTransform ResidentRuntime.internalizeClosureMatches rrValidateInput rrValidateOutput
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, pure, Except.pure]
  let ops := pm5.runtimeOperations.filter ResidentRuntime.isClosureMatch
  by_cases hEmp : ops.isEmpty = true
  · have hEmp' : (pm5.runtimeOperations.filter ResidentRuntime.isClosureMatch).isEmpty = true := hEmp
    simp only [hEmp', ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    have hNoCM : ∀ op ∈ m.runtimeOperations.toList, ResidentRuntime.isClosureMatch op = false := by
      intro op hOp
      cases hCM : ResidentRuntime.isClosureMatch op with
      | false => rfl
      | true =>
          have hK5 : plan1Keep 5 op = true := by cases op <;> simp [ResidentRuntime.isClosureMatch] at hCM <;> rfl
          have hIn5 : op ∈ pm5.runtimeOperations.toList := by
            rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOp, hK5⟩
          have hInOps : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn5, hCM⟩
          have hE : ops = #[] := Array.isEmpty_iff.mp hEmp
          rw [hE] at hInOps; cases hInOps
    have hAnyCMFalse : m.runtimeOperations.any ResidentRuntime.isClosureMatch = false := by
      rw [← Array.any_toList]
      cases hA : m.runtimeOperations.toList.any ResidentRuntime.isClosureMatch
      · rfl
      · obtain ⟨op, hOp, hCM⟩ := List.any_eq_true.mp hA; rw [hNoCM op hOp] at hCM; cases hCM
    have hExtra6F : plan1ExtraInc m 6 = false := by unfold plan1ExtraInc; simp [hAnyCMFalse]
    refine ⟨pm5, rfl, {
      hSt5 with
      newFnsMeta := fun nf hnf =>
        let ⟨h1, h2, h3, h4⟩ := hSt5.newFnsMeta nf hnf
        ⟨h1, by omega, h3, fun op hHas => let ⟨hA, _, hC⟩ := h4 op hHas; ⟨hA, by omega, hC⟩⟩
      rtOpsEq := by
        rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)),
            plan1RtOps_of_noExtra m hExtra6F]
        apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
        have hGo : ∀ (l : List RuntimeOp), (∀ op ∈ l, ResidentRuntime.isClosureMatch op = false) →
            l.filter (plan1Keep 5) = l.filter (plan1Keep 6) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hA; simp only [List.filter_cons]
              have hEqK : plan1Keep 5 a = plan1Keep 6 a := by simp [plan1Keep, hA a List.mem_cons_self]
              rw [hEqK, ih (fun y hy => hA y (List.mem_cons_of_mem _ hy))]
        exact hGo m.runtimeOperations.toList hNoCM
      hasIncInNewFns := fun h => by rw [hExtra6F] at h; cases h
      memoryShape := ⟨hSt5.memoryShape.1, hSt5.memoryShape.2.1, hSt5.memoryShape.2.2.1, fun _ => hSt5.memoryShape.2.2.2 (by omega)⟩
      allocatorPresent := fun _ => hSt5.allocatorPresent (by omega)
      closureGlobalsPresent := fun h => by omega
    }⟩
  · have hEmpF : ops.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    have hEmpF' : (pm5.runtimeOperations.filter ResidentRuntime.isClosureMatch).isEmpty = false := hEmpF
    simp only [hEmpF', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    have hNonEmpty : 0 < ops.size := by
      cases hSz : ops.size with
      | zero => exact absurd (Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero hSz)) hEmp
      | succ _ => omega
    have hAnyCM : m.runtimeOperations.any ResidentRuntime.isClosureMatch = true := by
      rw [← Array.any_toList, List.any_eq_true]
      have h0 : ops[0] ∈ ops.toList := Array.getElem_mem_toList hNonEmpty
      simp only [ops, Array.toList_filter, List.mem_filter] at h0
      exact ⟨ops[0], plan1State_rtOpsSub_of_noExtra hSt5 (plan1ExtraInc_false_of_lt6 m (by omega)) _ h0.1, h0.2⟩
    have hAnyApp : m.runtimeOperations.any rrIsClosureAppOp = true := by
      rw [← Array.any_toList, List.any_eq_true] at hAnyCM ⊢
      obtain ⟨op, hOp, hCM⟩ := hAnyCM
      exact ⟨op, hOp, by cases op <;> simp [ResidentRuntime.isClosureMatch] at hCM; rfl⟩
    obtain ⟨hGGe2, hGExt⟩ := hSt5.closureGlobalsPresent rfl hAnyApp
    let physBase := pm5.cacheGlobalCount + (pm5.globals.size - 2)
    let globals : rrClosureAppGlobals := rrClosureAppGlobalsMk physBase (physBase + 1)
    have hExGlobs : rrExistingClosureAppGlobals pm5 = .ok globals := by
      unfold rrExistingClosureAppGlobals
      have hSz2 : rrClosureAppGlobalDecls.size = 2 := rfl
      have hLtF : ¬ pm5.globals.size < 2 := by omega
      have hEqExt : (pm5.globals.extract (pm5.globals.size - 2) pm5.globals.size == rrClosureAppGlobalDecls) = true := by
        rw [hGExt]; decide
      simp [hSz2, hLtF, hEqExt, globals, physBase, pure, Except.pure, Bind.bind, Except.bind]
    have hRecycle : pm5.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) = true := by
      obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, _⟩, _, _, _⟩ := hSt5.allocatorPresent (by omega)
      rw [← Array.any_toList, List.any_eq_true]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hRecIn
      have hkLt : m.functions.size + 1 + k < pm5.functions.size := by simp at hk; omega
      exact ⟨pm5.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by
        have hEq := hRecNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
    have hFreshTake := plan1State_name_fresh hSt5 hVal hSrcZero rrTakeClosureAppName (by rw [coreFamilyOfName_takeClosureApp]; omega)
    have hPm5CC : pm5.cacheGlobalCount = m.cacheGlobalCount := by
      unfold Module.cacheGlobalCount; rw [hSt5.initializersSame]
    have hPm5CK : pm5.cacheGlobalKinds = m.cacheGlobalKinds := plan1State_cacheGlobalKinds hVal hNoExt hSt5
    have hPm5CKSz : pm5.cacheGlobalKinds.size = pm5.cacheGlobalCount := by
      rw [hPm5CK, hPm5CC]; exact Module.cacheGlobalKinds_size_of_validateModule hVal
    have hPhysGe : m.cacheGlobalCount ≤ physBase := by dsimp only [physBase]; rw [hPm5CC]; omega
    have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
    have bounds : pm5.closureDescriptors.size ≤ UInt32.size ∧
        (∀ d ∈ pm5.closureDescriptors, d.size < UInt32.size) ∧
        ∀ op ∈ pm5.runtimeOperations, ∀ i a b,
          ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch op = some (i,a,b) →
          i < UInt32.size ∧ a < UInt32.size ∧ b < UInt32.size := by
      rcases checked with core | no
      · rw [hSt5.closureDescriptorsSame, hSt5.closureDispatchSame]
        refine ⟨Nat.le_of_lt core.2.2.1,core.2.2.2,?_⟩
        intro op mem i a b coord
        have src := plan1State_rtOpsSub_of_noExtra hSt5 (plan1ExtraInc_false_of_lt6 m (by omega))
          op (Array.mem_toList_iff.mpr mem)
        have hC := core.1 op (Array.mem_toList_iff.mp src)
        cases op with
        | closureMatches t ar f =>
          cases eq : m.closureDispatch.findIdx? (· == t) with
          | none => simp [ResidentRuntime.closureMatchCoordinate?,eq] at coord
          | some j =>
            simp only [ResidentRuntime.closureMatchCoordinate?,eq,Option.map_some,Option.some.injEq,
              Prod.mk.injEq] at coord
            obtain ⟨rfl,rfl,rfl⟩ := coord
            exact ⟨Nat.lt_trans (Array.findIdx?_eq_some_iff_getElem.mp eq).1 core.2.1,hC⟩
        | _ => cases coord
      refine matchBounds no hEmpF' hExGlobs hFreshTake ?_
      intro op mem sel
      have src := plan1State_rtOpsSub_of_noExtra hSt5 (plan1ExtraInc_false_of_lt6 m (by omega))
        op (Array.mem_toList_iff.mpr mem)
      cases op with
      | closureMatches target ar f =>
        have hit := (hFacts.rtOpsClosures _ src).1 target rfl
        rw [hSt5.closureDispatchSame]
        cases eq : m.closureDispatch.findIdx? (· == target) with
        | some i => exact ⟨i,ar,f,by simp [ResidentRuntime.closureMatchCoordinate?,eq]⟩
        | none =>
          rw [Array.findIdx?_eq_none_iff] at eq
          exact absurd (beq_self_eq_true target) (by simpa using eq target (Array.mem_toList_iff.mp hit))
      | _ => cases sel
    obtain ⟨appFn, hAppOk, hAppNm, hAppSig, hAppNoC, hAppOps⟩ :=
      takeClosureApp_ok_and_meta pm5.closureDescriptors physBase (physBase + 1) m.cacheGlobalCount true
        bounds.1 bounds.2.1
        hPhysGe (by omega)
    have hAppHasInc : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true →
        ∃ i ∈ appFn.body, HasRuntimeOpInstr (.inc 1 true) i := by
      intro hAnyObj
      rw [← Array.any_toList, List.any_eq_true] at hAnyObj
      obtain ⟨d, hdIn, hDObj⟩ := hAnyObj
      obtain ⟨dIdx, hDLt, rfl⟩ := List.mem_iff_getElem.mp hdIn
      rw [← Array.any_toList, List.any_eq_true] at hDObj
      obtain ⟨k, hkIn, hKObj⟩ := hDObj
      obtain ⟨kIdx, hKLt, rfl⟩ := List.mem_iff_getElem.mp hkIn
      have hDLt' : dIdx < pm5.closureDescriptors.size := by simpa using hDLt
      have hHasInDesc : ∀ (n start : Nat) (db : List Instruction),
          pm5.closureDescriptors.size - start = n → start ≤ dIdx →
          rrClosureDescAppBody pm5.closureDescriptors globals start true = .ok db →
          ∃ i ∈ db, HasRuntimeOpInstr (.inc 1 true) i := by
        intro n; induction n with
        | zero => intro start _ hN hLe _; omega
        | succ r ih =>
            intro start db hN hLe hdb
            have hSLt : start < pm5.closureDescriptors.size := by omega
            unfold rrClosureDescAppBody at hdb
            simp only [hSLt, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure] at hdb
            cases hW1 : rrCheckedClosureWord .descriptorIndex start with
            | error _ => rw [hW1] at hdb; cases hdb
            | ok _ =>
                rw [hW1] at hdb; dsimp only at hdb
                cases hW2 : rrCheckedClosureWord .captureCount pm5.closureDescriptors[start].size with
                | error _ => rw [hW2] at hdb; cases hdb
                | ok _ =>
                    rw [hW2] at hdb; dsimp only at hdb
                    cases hB : rrBeginClosureApp globals pm5.closureDescriptors[start] true with
                    | error _ => rw [hB] at hdb; cases hdb
                    | ok bb =>
                        rw [hB] at hdb; dsimp only at hdb
                        cases hR : rrClosureDescAppBody pm5.closureDescriptors globals (start + 1) true with
                        | error _ => rw [hR] at hdb; cases hdb
                        | ok rdb =>
                            rw [hR] at hdb; simp only [Except.ok.injEq] at hdb; subst hdb
                            by_cases hEqD : start = dIdx
                            · subst hEqD
                              unfold rrBeginClosureApp at hB; simp only [Bind.bind, Except.bind, pure, Except.pure] at hB
                              cases hP : rrCheckedClosureWord .captureCount _ with
                              | error _ => rw [hP] at hB; cases hB
                              | ok _ =>
                                  rw [hP] at hB; simp only [Except.ok.injEq] at hB; subst hB
                                  have hRetIn : .ifElse [] [.localGet ResidentRuntime.objectParam,
                                      .i32Load .tobject (rrOffset (Concrete.headerBytes + Concrete.captureSlotBytes * kIdx)),
                                      .call (.runtime (.inc 1 true))] ∈ rrRetainClosureCaptures pm5.closureDescriptors[start] := by
                                    unfold rrRetainClosureCaptures; rw [List.mem_flatMap]
                                    refine ⟨(pm5.closureDescriptors[start][kIdx]'(by simpa using hKLt), kIdx), ?_, ?_⟩
                                    · have hZ := List.getElem_mem (l := pm5.closureDescriptors[start].toList.zipIdx) (n := kIdx) (by simpa using hKLt)
                                      simpa [List.getElem_zipIdx] using hZ
                                    · have hKObj' : (pm5.closureDescriptors[start][kIdx]'(by simpa using hKLt)).isObjectField = true := by simpa using hKObj
                                      simp [hKObj', rrRetainClosureCapture, rrEqualsConst]
                                  have hHasRet : ∃ x ∈ rrRetainClosureCaptures pm5.closureDescriptors[start], HasRuntimeOpInstr (.inc 1 true) x :=
                                    ⟨_, hRetIn, by unfold HasRuntimeOpInstr; exact Or.inr ⟨.call (.runtime (.inc 1 true)), by simp, by simp [HasRuntimeOpInstr]⟩⟩
                                  obtain ⟨x, hx, hX⟩ := hHasRet
                                  have hInIfL : ∀ (pre : List Instruction) (t e : List Instruction),
                                      (∃ z ∈ t, HasRuntimeOpInstr (.inc 1 true) z) →
                                      ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
                                    fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
                                      by unfold HasRuntimeOpInstr; exact Or.inl ⟨z, hz, hZ⟩⟩
                                  have hInIfR : ∀ (pre : List Instruction) (t e : List Instruction),
                                      (∃ z ∈ e, HasRuntimeOpInstr (.inc 1 true) z) →
                                      ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
                                    fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
                                      by unfold HasRuntimeOpInstr; exact Or.inr ⟨z, hz, hZ⟩⟩
                                  refine hInIfL _ _ rdb (hInIfL _ _ [.unreachable] (hInIfR _ _ _ (hInIfR _ _ _ (hInIfR _ _ _ ?_))))
                                  exact ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), hX⟩
                            · obtain ⟨x, hx, hX⟩ := ih (start + 1) rdb (by omega) (by omega) hR
                              have hInIfR : ∀ (pre : List Instruction) (t e : List Instruction),
                                  (∃ z ∈ e, HasRuntimeOpInstr (.inc 1 true) z) →
                                  ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
                                fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
                                  by unfold HasRuntimeOpInstr; exact Or.inr ⟨z, hz, hZ⟩⟩
                              exact hInIfR _ _ rdb ⟨x, hx, hX⟩
      have hAppOk' := hAppOk
      unfold rrTakeClosureAppFn at hAppOk'; simp only [Bind.bind, Except.bind, pure, Except.pure] at hAppOk'
      cases hD : rrClosureDescAppBody pm5.closureDescriptors globals 0 true with
      | error _ => rw [hD] at hAppOk'; cases hAppOk'
      | ok db =>
          rw [hD] at hAppOk'; simp only [Except.ok.injEq] at hAppOk'; subst hAppOk'
          obtain ⟨x, hx, hX⟩ := hHasInDesc pm5.closureDescriptors.size 0 db (Nat.sub_zero _) (Nat.zero_le _) hD
          have hInIfL : ∀ (pre : List Instruction) (t e : List Instruction),
              (∃ z ∈ t, HasRuntimeOpInstr (.inc 1 true) z) →
              ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
            fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
              by unfold HasRuntimeOpInstr; exact Or.inl ⟨z, hz, hZ⟩⟩
          have hInIfR : ∀ (pre : List Instruction) (t e : List Instruction),
              (∃ z ∈ e, HasRuntimeOpInstr (.inc 1 true) z) →
              ∃ i ∈ (pre ++ [.ifElse t e]), HasRuntimeOpInstr (.inc 1 true) i :=
            fun _ t e ⟨z, hz, hZ⟩ => ⟨.ifElse t e, List.mem_append_right _ List.mem_cons_self,
              by unfold HasRuntimeOpInstr; exact Or.inr ⟨z, hz, hZ⟩⟩
          have ⟨i, hi, hI⟩ : ∃ i ∈ rrClosureHeapBody db, HasRuntimeOpInstr (.inc 1 true) i := by
            unfold rrClosureHeapBody rrLiveClosureBody rrRequireFlag
            exact hInIfR _ [.unreachable] _ (hInIfL _ _ [.unreachable] (hInIfL _ _ [.unreachable] (hInIfL _ db [.unreachable] ⟨x, hx, hX⟩)))
          exact ⟨i, List.mem_append_left _ hi, hI⟩
    let mod5' : Fir.Wasm.Module := {
      pm5 with
      functions := pm5.functions.push appFn
      runtimeOperations := Fir.Wasm.collectRuntimeOpsFrom pm5.runtimeOperations #[appFn] }
    have hMod5'Rt : mod5'.runtimeOperations =
        if plan1ExtraInc m 6 then pm5.runtimeOperations.push (.inc 1 true) else pm5.runtimeOperations := by
      have hIncMem5 : RuntimeOp.inc 1 true ∈ pm5.runtimeOperations.toList ↔ RuntimeOp.inc 1 true ∈ m.runtimeOperations.toList := by
        rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, by decide⟩⟩
      have hBodyStep : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
          (∀ x ∈ xs, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
          let res := xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
          ((∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) →
            res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
          (¬ (∃ x ∈ xs, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
          (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
        have hInstr : ∀ (ins : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
            (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
            (∀ op, HasRuntimeOpInstr op ins → op = .inc 1 true) →
            let res := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st ins
            (HasRuntimeOpInstr (.inc 1 true) ins →
              res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
            (¬ HasRuntimeOpInstr (.inc 1 true) ins → res.1 = st.1) ∧
            (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
          intro ins; induction hSzI : sizeOf ins using Nat.strongRecOn generalizing ins with
          | _ _ ihI =>
              subst hSzI
              have hL : ∀ (l : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
                  sizeOf l < sizeOf ins → (∀ op, st.2.contains op = true ↔ op ∈ st.1.toList) →
                  (∀ x ∈ l, ∀ op, HasRuntimeOpInstr op x → op = .inc 1 true) →
                  let res := l.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st
                  ((∃ x ∈ l, HasRuntimeOpInstr (.inc 1 true) x) →
                    res.1 = if st.2.contains (.inc 1 true) then st.1 else st.1.push (.inc 1 true)) ∧
                  (¬ (∃ x ∈ l, HasRuntimeOpInstr (.inc 1 true) x) → res.1 = st.1) ∧
                  (∀ op, res.2.contains op = true ↔ op ∈ res.1.toList) := by
                intro l; induction l with
                | nil => intro st _ hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
                | cons hd tl ihL =>
                    intro st hLt hStI hOnly
                    have hH := ihI (sizeOf hd) (by simp only [List.cons.sizeOf_spec] at hLt; omega) hd rfl st hStI (fun op hO => hOnly hd List.mem_cons_self op hO)
                    have hT := ihL _ (by simp only [List.cons.sizeOf_spec] at hLt; omega) hH.2.2 (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
                    dsimp only at hH hT ⊢; rw [List.foldl_cons]
                    refine ⟨fun hEx => ?_, fun hNo => ?_, hT.2.2⟩
                    · by_cases hA : HasRuntimeOpInstr (.inc 1 true) hd
                      · have h1 := hH.1 hA
                        have hC1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                          rw [hH.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                        by_cases hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                        · rw [hT.1 hB, hC1]; simp [h1]
                        · rw [hT.2.1 hB, h1]
                      · have h1 := hH.2.1 hA
                        have hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                          rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                          rcases hx with rfl | hIn; exact absurd hX hA; exact ⟨x, hIn, hX⟩
                        have hCEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                          rw [Bool.eq_iff_iff, hH.2.2, h1, hStI]
                        rw [hT.1 hB, hCEq, h1]
                    · rw [hT.2.1 (fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩),
                          hH.2.1 (fun hA => hNo ⟨hd, List.mem_cons_self, hA⟩)]
              intro st hStI hOnly; cases ins with
              | call t => cases t with
                  | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
                  | runtime op =>
                      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                      have hEq := hOnly op (by simp [HasRuntimeOpInstr]); subst hEq
                      refine ⟨fun _ => by split <;> rfl, fun h => absurd (by simp [HasRuntimeOpInstr]) h, fun o => ?_⟩
                      split
                      · exact hStI o
                      · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push, List.mem_append, List.mem_singleton, hStI o]
                        exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
              | block _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  have hB := hL b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                  exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                    fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
              | loop _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  have hB := hL b st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩))
                  exact ⟨fun h => hB.1 (by unfold HasRuntimeOpInstr at h; obtain ⟨x, hx, hX⟩ := h; exact ⟨x, hx, hX⟩),
                    fun h => hB.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact ⟨x, hx, hX⟩)), hB.2.2⟩
              | ifElse t e =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  have hT := hL t st (by simp +arith) hStI (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩))
                  have hE := hL e _ (by simp +arith) hT.2.2 (fun x hx op hX => hOnly op (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩))
                  refine ⟨fun h => ?_, fun h => ?_, hE.2.2⟩
                  · by_cases hA : ∃ x ∈ t, HasRuntimeOpInstr (.inc 1 true) x
                    · have h1 := hT.1 hA
                      have hC1 : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = true := by
                        rw [hT.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                      by_cases hB : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x
                      · rw [hE.1 hB, hC1]; simp [h1]
                      · rw [hE.2.1 hB, h1]
                    · have h1 := hT.2.1 hA
                      have hB : ∃ x ∈ e, HasRuntimeOpInstr (.inc 1 true) x := by
                        unfold HasRuntimeOpInstr at h
                        rcases h with ⟨x, hx, hX⟩ | ⟨x, hx, hX⟩
                        · exact absurd ⟨x, hx, hX⟩ hA
                        · exact ⟨x, hx, hX⟩
                      have hCEq : (t.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                        rw [Bool.eq_iff_iff, hT.2.2, h1, hStI]
                      rw [hE.1 hB, hCEq, h1]
                  · rw [hE.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inr ⟨x, hx, hX⟩)),
                        hT.2.1 (fun ⟨x, hx, hX⟩ => h (by unfold HasRuntimeOpInstr; exact Or.inl ⟨x, hx, hX⟩))]
              | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact ⟨(fun h => by unfold HasRuntimeOpInstr at h; cases h), fun _ => rfl, hStI⟩
        intro xs; induction xs with
        | nil => intro st hStI _; exact ⟨(fun ⟨_, h, _⟩ => by cases h), fun _ => rfl, hStI⟩
        | cons hd tl ih =>
            intro st hStI hOnly
            have hH := hInstr hd st hStI (fun op hO => hOnly hd List.mem_cons_self op hO)
            have hT := ih _ hH.2.2 (fun x hx => hOnly x (List.mem_cons_of_mem _ hx))
            dsimp only at hH hT ⊢; rw [List.foldl_cons]
            refine ⟨fun hEx => ?_, fun hNo => ?_, hT.2.2⟩
            · by_cases hA : HasRuntimeOpInstr (.inc 1 true) hd
              · have h1 := hH.1 hA
                have hC1 : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = true := by
                  rw [hH.2.2, h1]; split; exact (hStI _).mp ‹_›; simp
                by_cases hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x
                · rw [hT.1 hB, hC1]; simp [h1]
                · rw [hT.2.1 hB, h1]
              · have h1 := hH.2.1 hA
                have hB : ∃ x ∈ tl, HasRuntimeOpInstr (.inc 1 true) x := by
                  rcases hEx with ⟨x, hx, hX⟩; simp only [List.mem_cons] at hx
                  rcases hx with rfl | hIn; exact absurd hX hA; exact ⟨x, hIn, hX⟩
                have hCEq : (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st hd).2.contains (.inc 1 true) = st.2.contains (.inc 1 true) := by
                  rw [Bool.eq_iff_iff, hH.2.2, h1, hStI]
                rw [hT.1 hB, hCEq, h1]
            · rw [hT.2.1 (fun ⟨x, hx, hX⟩ => hNo ⟨x, List.mem_cons_of_mem _ hx, hX⟩),
                  hH.2.1 (fun hA => hNo ⟨hd, List.mem_cons_self, hA⟩)]
      have hSeenInit : ∀ (xs : List RuntimeOp) (acc : Std.HashSet RuntimeOp),
          ∀ op, (xs.foldl (fun s o => s.insert o) acc).contains op = true ↔ acc.contains op = true ∨ op ∈ xs := by
        intro xs; induction xs with
        | nil => intro acc op; simp
        | cons hd tl ih =>
            intro acc op; rw [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
            exact ⟨fun h => by rcases h with (hEq | h1) | h2; exact Or.inr (Or.inl hEq.symm); exact Or.inl h1; exact Or.inr (Or.inr h2),
              fun h => by rcases h with h1 | (hEq | h2); exact Or.inl (Or.inr h1); exact Or.inl (Or.inl hEq.symm); exact Or.inr h2⟩
      have hInitSet : ∀ op, (pm5.runtimeOperations.foldl
          (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1))
          (fun s o => s.insert o)).contains op = true ↔ op ∈ pm5.runtimeOperations.toList := by
        intro op; rw [← Array.foldl_toList, hSeenInit]; simp [Std.HashSet.contains_emptyWithCapacity]
      have hStep := hBodyStep appFn.body (pm5.runtimeOperations,
          pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o))
        hInitSet (fun x hx op hO => (hAppOps op ⟨x, hx, hO⟩).1)
      have hUnf : mod5'.runtimeOperations = (appFn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
          (pm5.runtimeOperations, pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o))).1 := by
        dsimp only [mod5', Fir.Wasm.collectRuntimeOpsFrom]
        rw [← Array.foldl_toList (xs := #[appFn])]; rfl
      rw [hUnf]
      by_cases hObj : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true
      · have hObjM : m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true := by
          rw [← hSt5.closureDescriptorsSame]; exact hObj
        rw [hStep.1 (hAppHasInc hObj)]
        by_cases hInM : m.runtimeOperations.contains (.inc 1 true) = true
        · have hC5 : (pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o)).contains (.inc 1 true) = true :=
            (hInitSet _).mpr (hIncMem5.mpr ((array_contains_iff_mem _ _).mp hInM))
          have hEF : plan1ExtraInc m 6 = false := by simp only [plan1ExtraInc, hInM, Bool.not_true, Bool.and_false]
          simp [hC5, hEF]
        · have hInMF : m.runtimeOperations.contains (.inc 1 true) = false := Bool.eq_false_iff.mpr hInM
          have hC5 : (pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o)).contains (.inc 1 true) = false := by
            cases hC : (pm5.runtimeOperations.foldl (init := Std.HashSet.emptyWithCapacity (pm5.runtimeOperations.size + 1)) (fun s o => s.insert o)).contains (.inc 1 true)
            · rfl
            · exact absurd ((array_contains_iff_mem _ _).mpr (hIncMem5.mp ((hInitSet _).mp hC))) hInM
          have hET : plan1ExtraInc m 6 = true := by
            unfold plan1ExtraInc; rw [hAnyCM, hObjM, hInMF]; rfl
          simp [hC5, hET]
      · have hObjF : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = false := Bool.eq_false_iff.mpr hObj
        have hObjMF : m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = false := by
          rw [← hSt5.closureDescriptorsSame]; exact hObjF
        have hNoH : ¬ (∃ x ∈ appFn.body, HasRuntimeOpInstr (.inc 1 true) x) := fun hEx =>
          hObj (hAppOps (.inc 1 true) hEx).2
        have hEF : plan1ExtraInc m 6 = false := by
          simp only [plan1ExtraInc, Nat.reduceLeDiff, decide_true, Bool.true_and, hObjMF, Bool.and_false, Bool.false_and]
        rw [hStep.2.1 hNoH]; simp [hEF]
    have hBuildOne : ∀ op ∈ ops.toList,
        ∃ (nm : Name) (fn : Function),
          ResidentRuntime.closureMatchName? pm5.closureDispatch op = some nm ∧
          rrClosureMatchFn pm5.closureDispatch true op = .ok fn ∧
          fn.name = nm ∧ fn.signature = op.signature ∧
          coreFamilyOfName nm = 6 ∧
          NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧
          (∀ i ∈ fn.body, NoRuntimeOpInstr i) := by
      intro op hOp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOp
      have hInM := plan1State_rtOpsSub_of_noExtra hSt5 (plan1ExtraInc_false_of_lt6 m (by omega)) op hOp.1
      cases op with
      | closureMatches target arity fixed =>
          have hTgtIn : target ∈ m.closureDispatch.toList := (hFacts.rtOpsClosures _ hInM).1 target rfl
          have hFindSome : (m.closureDispatch.findIdx? (· == target)).isSome = true := by
            cases hF : m.closureDispatch.findIdx? (· == target) with
            | some _ => rfl
            | none =>
                rw [Array.findIdx?_eq_none_iff] at hF
                exact absurd (beq_self_eq_true target) (by simpa using hF target (Array.mem_toList_iff.mp hTgtIn))
          cases hF : pm5.closureDispatch.findIdx? (· == target) with
          | none => rw [hSt5.closureDispatchSame] at hF; rw [hF] at hFindSome; cases hFindSome
          | some tid =>
              have hCoord : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch (.closureMatches target arity fixed) =
                  some (tid, arity, fixed) := by simp [ResidentRuntime.closureMatchCoordinate?, hF]
              obtain ⟨hTidLt,hAr,hFix⟩ := bounds.2.2 _ (Array.mem_toList_iff.mp hOp.1) _ _ _ hCoord
              have hNm : ResidentRuntime.closureMatchName? pm5.closureDispatch (.closureMatches target arity fixed) =
                  some (Name.mkSimple s!"fir_cmatch_{tid}_{arity}_{fixed}") := by
                simp [ResidentRuntime.closureMatchName?, hCoord]
              have hWT : rrCheckedClosureWord .targetIndex tid = .ok (UInt32.ofNat tid) := by unfold rrCheckedClosureWord; simp only [hTidLt, ↓reduceIte]; rfl
              have hWA : rrCheckedClosureWord .closureArity arity = .ok (UInt32.ofNat arity) := by unfold rrCheckedClosureWord; simp only [hAr, ↓reduceIte]; rfl
              have hWF : rrCheckedClosureWord .captureCount fixed = .ok (UInt32.ofNat fixed) := by unfold rrCheckedClosureWord; simp only [hFix, ↓reduceIte]; rfl
              cases hFn : rrClosureMatchFn pm5.closureDispatch true (.closureMatches target arity fixed) with
              | error _ =>
                  unfold rrClosureMatchFn at hFn
                  simp only [hCoord, hNm, hWT, hWA, hWF, Bind.bind, Except.bind, pure, Except.pure] at hFn
                  cases hFn
              | ok fn =>
                  have hFnSpec : fn.name = Name.mkSimple s!"fir_cmatch_{tid}_{arity}_{fixed}" ∧
                      fn.signature = (RuntimeOp.closureMatches target arity fixed).signature := by
                    unfold rrClosureMatchFn at hFn
                    simp only [hCoord, hNm, hWT, hWA, hWF, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                    rw [← hFn]; exact ⟨rfl, by simp [Function.signature, RuntimeOp.signature]⟩
                  have hRefOk : ∃ ref : Function, rrClosureMatchFn #[`t] true (.closureMatches `t 0 0) = .ok ref ∧
                      normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                      ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                    have hDec : (match rrClosureMatchFn #[`t] true (.closureMatches `t 0 0) with
                        | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true := by decide +kernel
                    cases h0 : rrClosureMatchFn #[`t] true (.closureMatches `t 0 0) with
                    | error _ => rw [h0] at hDec; cases hDec
                    | ok ref =>
                        rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
                        refine ⟨ref, rfl, ?_, hDec.1, hDec.2⟩
                        unfold rrClosureMatchFn at h0 hFn
                        have hC0 : ResidentRuntime.closureMatchCoordinate? #[`t] (.closureMatches `t 0 0) = some (0, 0, 0) := by decide +kernel
                        have hN0 : ResidentRuntime.closureMatchName? #[`t] (.closureMatches `t 0 0) = some (Name.mkSimple "fir_cmatch_0_0_0") := by decide +kernel
                        have hW0 (field) : rrCheckedClosureWord field 0 = .ok 0 := by unfold rrCheckedClosureWord; simp [UInt32.size, pure, Except.pure]
                        simp only [hC0, hN0, hW0, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                        simp only [hCoord, hNm, hWT, hWA, hWF, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
                        rw [← hFn, ← h0]; rfl
                  obtain ⟨ref, _, hNormEq, hNoG, hNoRt⟩ := hRefOk
                  refine ⟨Name.mkSimple s!"fir_cmatch_{tid}_{arity}_{fixed}", fn, hNm, rfl, hFnSpec.1, hFnSpec.2,
                    coreFamilyOfName_closureMatch pm5.closureDispatch (.closureMatches target arity fixed) _ hNm,
                    noCacheGlobal_of_noGlobalAccess _ _ (noGlobalAccess_of_normRemap_eq id _ _ hNormEq hNoG),
                    fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hNormEq hNoRt) i hi)⟩
      | _ => simp [ResidentRuntime.isClosureMatch] at hOp
    let buildFn : RuntimeOp → Except ResidentRuntime.LinkError rrRuntimeBinding := fun operation => do
      let some name := ResidentRuntime.closureMatchName? pm5.closureDispatch operation |
        match operation.closureTarget? with
        | some function => throw (.missingClosureTarget function)
        | none => throw .unsupportedClosureMatch
      let function ← rrClosureMatchFn pm5.closureDispatch true operation
      return rrRuntimeBindingMk operation name function
    obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
      (fun op b => match b with
        | rrRuntimeBindingMk op0 nm fn =>
            op0 = op ∧ ResidentRuntime.closureMatchName? pm5.closureDispatch op = some nm ∧
            rrClosureMatchFn pm5.closureDispatch true op = .ok fn ∧
            fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 6 ∧
            NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
      ops.toList (fun op hOp => by
        obtain ⟨nm, fn, hNm, hFn, hFNm, hFSig, hFam, hNoC, hNoRt⟩ := hBuildOne op hOp
        exact ⟨rrRuntimeBindingMk op nm fn, by simp [buildFn, hNm, hFn, Bind.bind, Except.bind, pure, Except.pure],
          rfl, hNm, hFn, hFNm, hFSig, hFam, hNoC, hNoRt⟩)
    let bindings : Array rrRuntimeBinding := bsList.toArray
    have hMapMArr : ops.mapM buildFn = .ok bindings := by
      rw [Array.mapM_eq_mapM_toList, hMapML]; rfl
    have hBProps : ∀ b ∈ bindings.toList, match b with
        | rrRuntimeBindingMk op nm fn =>
            op ∈ ops.toList ∧ ResidentRuntime.closureMatchName? pm5.closureDispatch op = some nm ∧
            rrClosureMatchFn pm5.closureDispatch true op = .ok fn ∧
            fn.name = nm ∧ fn.signature = op.signature ∧ coreFamilyOfName nm = 6 ∧
            NoCacheGlobalAccessInInstrs m.cacheGlobalCount fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (by simpa [bindings] using hb)
      have h1 : i < ops.toList.length := by omega
      have hP := hBsIdx i h1 hi
      rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩
      rw [hB] at hP; obtain ⟨rfl, hRest⟩ := hP
      exact ⟨List.getElem_mem h1, hRest⟩
    have hOpsInB : ∀ op ∈ ops.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 = op := by
      intro op hOp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hOp
      have h2 : i < bsList.length := by omega
      have hP := hBsIdx i hi h2
      refine ⟨bsList[i], by simp [bindings], ?_⟩
      rcases hB : bsList[i] with ⟨op0, nm0, fn0⟩; rw [hB] at hP; exact hP.1
    have hNeTake : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ nm _ => appFn.name ≠ nm := by
      intro b hb; rcases b with ⟨op, nm, fn⟩; intro hEq
      have hNm := (hBProps _ hb).2.1
      rw [hAppNm] at hEq; subst hEq
      unfold ResidentRuntime.closureMatchName? at hNm
      cases hc : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch op with
      | none => simp [hc] at hNm
      | some p =>
          simp only [hc, Option.map_some, Option.some.injEq] at hNm
          unfold rrTakeClosureAppName Name.mkSimple at hNm; injection hNm with _ hS
          have hC := congrArg (fun s => (s.toList)[4]?) hS
          simp [toString, String.toList_append] at hC
    obtain ⟨pm6, added, names, hIntOk, hNamesSome, hNamesNone, hFnsEq, hAddNd, hAddSub, hAllInAdd,
        hRtEq, hImpsEq, hExpNd, hExpMem, hMemEmp, hMemNonEmp, hGlobs, hInits, hCD, hCDesc, hDS⟩ :=
      rrInternalizeOpsUnchecked_ok bindings mod5'
        (fun b hb => by
          rcases b with ⟨op, nm, fn⟩; have hIn := (hBProps _ hb).1
          simp only [ops, Array.toList_filter, List.mem_filter] at hIn
          change op ∈ mod5'.runtimeOperations.toList; rw [hMod5'Rt]; split
          · rw [Array.toList_push, List.mem_append]; exact Or.inl hIn.1
          · exact hIn.1)
        ⟨pm5.runtimeOperations, hSt5.importsEq⟩
        (fun hE => by
          have hSz0 : bindings.size = 0 := Array.isEmpty_iff.mp hE |>.symm ▸ rfl
          have : bindings.size = ops.size := by simp [bindings, hBsLen]
          omega)
        hSt5.memoryShape.1
        (fun b hb => by
          rcases b with ⟨op, nm, fn⟩
          have hFam := (hBProps _ hb).2.2.2.2.2.1
          have hFr := plan1State_name_fresh hSt5 hVal hSrcZero nm (by rw [hFam]; omega)
          intro g hg hEq
          simp only [mod5', Array.toList_push, List.mem_append, List.mem_singleton] at hg
          rcases hg with hOld | rfl
          · have hT : pm5.functions.any (·.name == nm) = true := by
              rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hOld, beq_iff_eq.mpr hEq⟩
            rw [hT] at hFr; cases hFr.2.1
          · exact hNeTake _ hb hEq)
        (fun b1 hb1 b2 hb2 => by
          rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
          intro hNmEq; subst hNmEq
          have hP1 := hBProps _ hb1; have hP2 := hBProps _ hb2
          have hCoordEq := closureMatchName?_inj pm5.closureDispatch o1 o2 n1 hP1.2.1 hP2.2.1
          have hF1 := hP1.2.2.1; have hF2 := hP2.2.2.1
          unfold rrClosureMatchFn at hF1 hF2
          cases hc1 : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch o1 with
          | none =>
              simp only [hc1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF1
              cases hT : o1.closureTarget? <;> rw [hT] at hF1 <;> cases hF1
          | some p1 =>
              have hc2 : ResidentRuntime.closureMatchCoordinate? pm5.closureDispatch o2 = some p1 := hCoordEq.symm.trans hc1
              simp only [hc1, hP1.2.1] at hF1; simp only [hc2, hP2.2.1] at hF2
              exact Except.ok.inj (hF1.symm.trans hF2))
        (fun b1 hb1 b2 hb2 => by
          rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
          intro hOpEq; subst hOpEq
          exact Option.some.inj ((hBProps _ hb1).2.1.symm.trans (hBProps _ hb2).2.1))
        (fun b hb => by
          rcases b with ⟨op, nm, fn⟩; have hP := hBProps _ hb
          exact ⟨hP.2.2.2.1, hP.2.2.2.2.2.2.2⟩)
        hSt5.exportsOk.1
    have hAppRewId : appFn.body.map (rrRewriteRuntimeInstrBatch names) = appFn.body := by
      apply map_runtimeCallMap_id_of_lookup_none names.get? (rrRewriteRuntimeInstrBatch names)
        (rrRewriteRuntimeInstrBatch_isRuntimeCallMap names)
      intro op hHas
      have hIncEq := (hAppOps op hHas).1; subst hIncEq
      apply hNamesNone
      intro b hb; rcases b with ⟨o0, n0, f0⟩
      have hInO := (hBProps _ hb).1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO
      intro hEq; subst hEq; cases hInO.2
    let added' : Array Function := #[appFn] ++ added
    have hFns6Eq : pm6.functions =
        (pm5.functions.map fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }) ++ added' := by
      rw [hFnsEq]; apply Array.toList_inj.mp
      simp [mod5', added', Array.toList_push, hAppRewId]
    have hAdd'Nd : (added'.map (·.name)).toList.Nodup := by
      simp only [added', Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨by simp, hAddNd, fun a ha b0 hb0 hEq => ?_⟩
      simp only [Array.toList_map, List.toList_toArray, List.map_cons, List.map_nil, List.mem_singleton] at ha; subst ha; subst hEq
      rw [Array.toList_map] at hb0
      obtain ⟨af, haf, hAfNm⟩ := List.mem_map.mp hb0
      obtain ⟨b, hb, hEqB⟩ := hAddSub af haf; rcases b with ⟨o, n, f⟩; dsimp only at hEqB; subst hEqB
      exact hNeTake _ hb (hAfNm.symm.trans (hBProps _ hb).2.2.2.1)
    have hNotBInc : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ .inc 1 true := by
      intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq
      have hInO := (hBProps _ hb).1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO; cases hInO.2
    have hNamesIncNone : names.get? (.inc 1 true) = none := hNamesNone (.inc 1 true) hNotBInc
    have hRtEq' : pm6.runtimeOperations = mod5'.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
      rw [hRtEq]; congr 1; funext op
      cases hC : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op with
      | true =>
          have hIn := (array_contains_iff_mem _ op).mp hC; rw [Array.toList_map] at hIn
          obtain ⟨b, hb, hEqB⟩ := List.mem_map.mp hIn; rcases b with ⟨op0, nm0, fn0⟩; dsimp only at hEqB; subst hEqB
          rw [hNamesSome _ hb]; rfl
      | false =>
          have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
            intro b hb; rcases b with ⟨op0, nm0, fn0⟩; intro hEq; subst hEq
            have hT : (bindings.map fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0).contains op0 = true :=
              (array_contains_iff_mem _ op0).mpr (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨_, hb, rfl⟩)
            rw [hT] at hC; cases hC
          rw [hNamesNone op hNot]; rfl
    have hKeep56 : ∀ op ∈ m.runtimeOperations.toList, (plan1Keep 5 op && (names.get? op).isNone) = plan1Keep 6 op := by
      intro op hOpM
      by_cases hK5 : plan1Keep 5 op = true
      · have hIn5 : op ∈ pm5.runtimeOperations.toList := by
          rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK5⟩
        cases hCM : ResidentRuntime.isClosureMatch op with
        | true =>
            have hInOps : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn5, hCM⟩
            obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps; rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
            rw [hK5, hNamesSome _ hb]; simp [plan1Keep, hCM]
        | false =>
            have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
              intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq
              have hInO := (hBProps _ hb).1; simp only [ops, Array.toList_filter, List.mem_filter] at hInO
              rw [hCM] at hInO; cases hInO.2
            rw [hK5, hNamesNone op hNot]; simp only [plan1Keep, hCM] at hK5 ⊢; simpa [plan1Keep] using hK5
      · have hK5F : plan1Keep 5 op = false := Bool.eq_false_iff.mpr hK5
        rw [hK5F, Bool.false_and]
        simp only [plan1Keep] at hK5F ⊢
        cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;>
          cases h3 : (!ResidentRuntime.supportsReadProjection op) <;>
          cases h4 : (!ResidentRuntime.supportsClosureProjection op) <;>
          simp [h1, h2, h3, h4] at hK5F ⊢
    have hRt6Plan : pm6.runtimeOperations = plan1RtOps m 6 := by
      have hBase := array_filter_filter_eq m.runtimeOperations (plan1Keep 5) (fun op => (names.get? op).isNone) (plan1Keep 6) hKeep56
      rw [hRtEq', hMod5'Rt]; unfold plan1RtOps
      cases hE6 : plan1ExtraInc m 6 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]; exact hBase
      | true =>
          simp only [↓reduceIte]
          apply Array.toList_inj.mp
          rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil, hNamesIncNone]
          simp only [Option.isNone_none, ↓reduceIte, Array.toList_push]
          rw [← Array.toList_filter, hSt5.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), hBase]
    refine ⟨pm6, ?_, ?_⟩
    · rw [hExGlobs, hRecycle]; dsimp only
      rw [hFreshTake.1, hFreshTake.2.1, hFreshTake.2.2]; simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [hAppOk]; dsimp only
      rw [array_mapM_eq_ok_of_forall ops bindings _ (by simp [bindings, hBsLen]) (fun i h1 h2 => by
        have hP := hBsIdx i (by simpa using h1) (by simpa [bindings] using h2)
        rcases hB : bindings[i] with ⟨o, n, f⟩
        have hBi : bsList[i]'(by simpa [bindings] using h2) = rrRuntimeBindingMk o n f := by simpa [bindings] using hB
        rw [hBi] at hP; simp only [Array.getElem_toList] at hP
        obtain ⟨rfl, hNm, hFn, _⟩ := hP
        simp only [hNm, hFn])]
      dsimp only
      rw [show { pm5 with functions := pm5.functions.push appFn, runtimeOperations := Fir.Wasm.collectRuntimeOpsFrom pm5.runtimeOperations #[appFn] } = mod5' from rfl, hIntOk]
    · have hGK5 : pm5.globalKinds[physBase]? = some .tobject ∧ pm5.globalKinds[physBase + 1]? = some .uint32 := by
        have hExt0 : pm5.globals[pm5.globals.size - 2]'(by omega) = rrClosureAppGlobalDecls[0]'(by decide) := by
          have h0 : 0 < pm5.globals.size - (pm5.globals.size - 2) := by omega
          have := congrArg (fun a => a[0]?) hGExt
          simp [Array.getElem?_extract, h0, show pm5.globals.size - 2 < pm5.globals.size by omega] at this
          exact Option.some.inj this
        have hExt1 : pm5.globals[pm5.globals.size - 1]'(by omega) = rrClosureAppGlobalDecls[1]'(by decide) := by
          have h1 : 1 < pm5.globals.size - (pm5.globals.size - 2) := by omega
          have := congrArg (fun a => a[1]?) hGExt
          simp [Array.getElem?_extract, h1, show pm5.globals.size - 2 + 1 < pm5.globals.size by omega,
            show pm5.globals.size - 2 + 1 = pm5.globals.size - 1 by omega] at this
          exact Option.some.inj this
        simp only [Module.globalKinds, physBase]
        have hGe0 : pm5.cacheGlobalKinds.size ≤ pm5.cacheGlobalCount + (pm5.globals.size - 2) := by rw [hPm5CKSz]; omega
        have hGe1 : pm5.cacheGlobalKinds.size ≤ pm5.cacheGlobalCount + (pm5.globals.size - 2) + 1 := by rw [hPm5CKSz]; omega
        rw [Array.getElem?_append_right hGe0, Array.getElem?_append_right hGe1]
        have hS0 : pm5.cacheGlobalCount + (pm5.globals.size - 2) - pm5.cacheGlobalKinds.size = pm5.globals.size - 2 := by
          rw [hPm5CKSz]; omega
        have hS1 : pm5.cacheGlobalCount + (pm5.globals.size - 2) + 1 - pm5.cacheGlobalKinds.size = pm5.globals.size - 1 := by
          rw [hPm5CKSz]; omega
        rw [hS0, hS1, Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem (by simp; omega)]
        simp [hExt0, hExt1, rrClosureAppGlobalDecls]
      have hExt6 : ∀ f ∈ added'.toList, f ∈ (pm6.functions.extract (m.functions.size + 1) pm6.functions.size).toList := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        have hPre := hSt5.prefixSizeLe
        refine ⟨pm5.functions.size - (m.functions.size + 1) + k,
          by simp only [Array.size_extract, hFns6Eq, Array.size_append, Array.size_map, Nat.min_self]; simp at hk; omega, ?_⟩
        rw [Array.getElem_extract, array_getElem_eq_of_eq hFns6Eq _ _ (by simp at hk ⊢; omega),
          Array.getElem_append_right (by simp; omega)]
        simp only [Array.size_map, Array.getElem_toList]
        congr 1; omega
      exact plan1State_step_runtimeMap_core hVal hNoExt hSt5 (by omega) (by omega) names.get?
        (rrRewriteRuntimeInstrBatch names) (rrRewriteRuntimeInstrBatch_isRuntimeCallMap names)
        added' hFns6Eq hAdd'Nd
        (fun af haf => by
          simp only [added', Array.toList_append, List.mem_append, List.mem_singleton] at haf
          rcases haf with rfl | hInA
          · refine ⟨by rw [hAppNm, coreFamilyOfName_takeClosureApp], hAppNoC, fun op hHas => ?_⟩
            obtain ⟨hEqInc, hAnyObj⟩ := hAppOps op hHas
            subst hEqInc
            refine ⟨rfl, by omega, ?_⟩
            rw [hRt6Plan, mem_plan1RtOps_iff]
            by_cases hInM : m.runtimeOperations.contains (.inc 1 true) = true
            · exact Or.inl ⟨(array_contains_iff_mem _ _).mp hInM, by decide⟩
            · have hInMF : m.runtimeOperations.contains (.inc 1 true) = false := Bool.eq_false_iff.mpr hInM
              have hObjM : m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true := by
                rw [← hSt5.closureDescriptorsSame]; exact hAnyObj
              exact Or.inr ⟨by unfold plan1ExtraInc; rw [hAnyCM, hObjM, hInMF]; rfl, rfl⟩
          · obtain ⟨b, hb, hEq⟩ := hAddSub af hInA; rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
            have hP := hBProps _ hb
            exact ⟨by rw [hP.2.2.2.1]; exact hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
              fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hP.2.2.2.2.2.2.2 i hi) op)⟩)
        (fun op nm hL _ => by
          by_cases hInOps : op ∈ ops.toList
          · obtain ⟨b, hb, hEqO⟩ := hOpsInB op hInOps; rcases b with ⟨o0, n0, f0⟩; dsimp only at hEqO; subst hEqO
            have hNmEq : n0 = nm := Option.some.inj ((hNamesSome _ hb).symm.trans hL)
            subst hNmEq; have hP := hBProps _ hb
            exact ⟨f0, by simp only [added', Array.toList_append, List.mem_append]; exact Or.inr (hAllInAdd _ hb),
              hP.2.2.2.1, hP.2.2.2.2.1⟩
          · have hNot : ∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op := by
              intro b hb; rcases b with ⟨o0, n0, f0⟩; intro hEq; subst hEq; exact hInOps (hBProps _ hb).1
            rw [hNamesNone op hNot] at hL; cases hL)
        (fun h => by omega) hRt6Plan
        (fun op hInPm hN => by
          rw [hRtEq', Array.toList_filter, List.mem_filter]
          refine ⟨?_, by rw [hN]; rfl⟩
          change op ∈ mod5'.runtimeOperations.toList; rw [hMod5'Rt]; split
          · rw [Array.toList_push, List.mem_append]; exact Or.inl hInPm
          · exact hInPm)
        (fun op hInM hIn6 => by
          rw [hRtEq', Array.toList_filter, List.mem_filter, Option.isNone_iff_eq_none] at hIn6
          refine ⟨?_, hIn6.2⟩
          have h1 := hIn6.1; rw [hMod5'Rt] at h1
          cases hE6 : plan1ExtraInc m 6 with
          | false => simp only [hE6, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
          | true =>
              simp only [hE6, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at h1
              rcases h1 with hIn5 | rfl
              · exact hIn5
              · exact absurd hInM (plan1ExtraInc_not_mem_m m hE6))
        (fun hE6 => by
          have hObj5 : pm5.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) = true := by
            unfold plan1ExtraInc at hE6
            simp only [Bool.and_eq_true] at hE6
            rw [hSt5.closureDescriptorsSame]; exact hE6.1.2
          exact ⟨appFn, hExt6 appFn (by simp [added']), hAppHasInc hObj5⟩)
        hImpsEq hExpNd
        (fun e he => by
          rcases (hExpMem e).mp he with hOld | hNew
          · exact Or.inl hOld
          · right; rw [Array.toList_map] at hNew ⊢
            obtain ⟨b, hb, hEqN⟩ := List.mem_map.mp hNew; rcases b with ⟨o, n, f⟩; dsimp only at hEqN; subst hEqN
            exact List.mem_map.mpr ⟨f, by simp only [added', Array.toList_append, List.mem_append]; exact Or.inr (hAllInAdd _ hb),
              (hBProps _ hb).2.2.2.1⟩)
        hInits hCD hCDesc hDS ⟨#[], by simp [hGlobs, mod5'], fun _ h => by simp at h⟩
        ⟨Or.inr (by
          by_cases hE : bindings.isEmpty = true
          · rw [hMemEmp hE]; exact hSt5.memoryShape.2.2.2 (by omega)
          · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)), fun _ => by
          by_cases hE : bindings.isEmpty = true
          · rw [hMemEmp hE]; exact hSt5.memoryShape.2.2.2 (by omega)
          · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)⟩
        (fun res hNewS _ hRtS hMemR hGlobR af haf => by
          have hMem6 : pm6.memory = some ResidentRuntime.residentMemory := by
            by_cases hE : bindings.isEmpty = true
            · rw [hMemEmp hE]; exact hSt5.memoryShape.2.2.2 (by omega)
            · exact hMemNonEmp (Bool.eq_false_iff.mpr hE)
          have hExt6 : ∀ f ∈ added'.toList, f ∈ (pm6.functions.extract (m.functions.size + 1) pm6.functions.size).toList := by
            intro f hf
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
            rw [Array.mem_toList_iff, Array.mem_iff_getElem]
            have hPre := hSt5.prefixSizeLe
            refine ⟨pm5.functions.size - (m.functions.size + 1) + k,
              by rw [Array.size_extract, hFns6Eq, Array.size_append, Array.size_map]; simp at hk; omega, ?_⟩
            rw [Array.getElem_extract, array_getElem_eq_of_eq hFns6Eq _ _ (by simp at hk ⊢; omega),
              Array.getElem_append_right (by simp; omega)]
            simp only [Array.size_map, Array.getElem_toList]
            congr 1; omega
          simp only [added', Array.toList_append, List.mem_append, List.mem_singleton] at haf
          rcases haf with rfl | hInA
          · obtain ⟨_, _, _, ⟨recFn, hRecIn, hRecNm, hRecSig⟩, _, _, _⟩ := hSt5.allocatorPresent (by omega)
            have hRecInNew6 : { recFn with body := recFn.body.map (rrRewriteRuntimeInstrBatch names) } ∈
                (pm6.functions.extract (m.functions.size + 1) pm6.functions.size).toList := by
              obtain ⟨k, hk, hRecEq⟩ := List.mem_iff_getElem.mp hRecIn
              have hkLt : m.functions.size + 1 + k < pm5.functions.size := by simp at hk; omega
              rw [Array.mem_toList_iff, Array.mem_iff_getElem]
              refine ⟨k, by rw [Array.size_extract, hFns6Eq, Array.size_append, Array.size_map]; omega, ?_⟩
              rw [Array.getElem_extract, array_getElem_eq_of_eq hFns6Eq _ _ (by simp; omega),
                Array.getElem_append_left (by simp; exact hkLt), Array.getElem_map]
              have hGet := hRecEq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; rw [hGet]
            have hGK6Eq : pm6.globalKinds = pm5.globalKinds := by
              have hCK6 : pm6.cacheGlobalKinds = pm5.cacheGlobalKinds := by
                have hCS : ∀ init ∈ m.initializers.toList, pm6.callSignature? (.declaration init) = pm5.callSignature? (.declaration init) := by
                  intro init hInit
                  have hFnNd : (m.functions.map (·.name)).toList.Nodup := firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
                  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport := imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
                  obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
                  have hImpNone5 : pm5.imports.find? (·.declaration? == some init) = none := by
                    rw [hSt5.importsEq, ← Array.find?_toList, List.find?_eq_none]
                    intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
                  have hImpNone6 : pm6.imports.find? (·.declaration? == some init) = none := by
                    rw [hImpsEq, ← Array.find?_toList, List.find?_eq_none]
                    intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?]
                  have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
                  rw [hDeclM] at hSig
                  cases hFindM : m.functions.find? (·.name == init) with
                  | none => rw [hFindM] at hSig; cases hSig
                  | some fnM =>
                      rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
                      obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
                      have hPre5 := hSt5.prefixSizeLe
                      have hiM : i < m.functions.size := by simpa using hi
                      have hi5 : i < pm5.functions.size := by omega
                      have hSk := hSt5.skeletonsKept i hiM hi5
                      have hFind5 : pm5.functions.find? (·.name == init) = some pm5.functions[i] := by
                        rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
                        refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, hi5, rfl, fun j hj => ?_⟩
                        have hSkJ := hSt5.skeletonsKept j (by omega) (by omega)
                        have hPrevJ := hPrevM j hj
                        rw [Array.getElem_toList, hSkJ.1]; exact hPrevJ
                      have hFind6 : pm6.functions.find? (·.name == init) = some { pm5.functions[i] with body := pm5.functions[i].body.map (rrRewriteRuntimeInstrBatch names) } := by
                        rw [hFns6Eq, ← Array.find?_toList, Array.toList_append, List.find?_append]
                        have hMapF : (pm5.functions.map fun fn => { fn with body := fn.body.map (rrRewriteRuntimeInstrBatch names) }).toList.find? (·.name == init) =
                            some { pm5.functions[i] with body := pm5.functions[i].body.map (rrRewriteRuntimeInstrBatch names) } := by
                          rw [List.find?_eq_some_iff_getElem]
                          refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, by simp; exact hi5, by simp, fun j hj => ?_⟩
                          have hSkJ := hSt5.skeletonsKept j (by omega) (by omega)
                          have hPrevJ := hPrevM j hj
                          simp only [Array.toList_map, List.getElem_map, Array.getElem_toList, hSkJ.1]; exact hPrevJ
                        rw [hMapF]; rfl
                      simp only [Module.callSignature?, hImpNone5, hImpNone6, hFind5, hFind6, Option.map_some, Function.signature]
                rw [cacheGlobalKinds_eq_foldl pm6, cacheGlobalKinds_eq_foldl pm5, hInits, hSt5.initializersSame]
                have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
                    (∀ x ∈ xs, pm6.callSignature? (.declaration x) = pm5.callSignature? (.declaration x)) →
                    xs.foldl (fun kinds name => match pm6.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc =
                    xs.foldl (fun kinds name => match pm5.callSignature? (.declaration name) with | some sig => (match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds) | none => kinds) acc := by
                  intro xs; induction xs with
                  | nil => intro _ _; rfl
                  | cons hd tl ih => intro acc hEq; simp only [List.foldl_cons, hEq hd List.mem_cons_self]; exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
                exact hGo m.initializers.toList #[] hCS
              simp only [Module.globalKinds, hCK6, hGlobs, mod5']
            exact validateFunction_takeClosureApplication res pm5.closureDescriptors physBase (physBase + 1) true af
              (hMemR (by rw [hMem6]; rfl))
              (hGlobR _ .tobject (by rw [hGK6Eq]; exact hGK5.1))
              (hGlobR _ .uint32 (by rw [hGK6Eq]; exact hGK5.2))
              (fun hAnyObj => hRtS (.inc 1 true) ⟨af, hExt6 af (by simp [added']), hAppHasInc hAnyObj⟩)
              (fun _ => by
                have hCS := hNewS _ hRecInNew6
                have hRecNmEq : ResidentRuntime.releasedBlockRecyclerName = ResidentAllocator.recycleName := rfl
                have hRecSigEq : (ResidentAllocator.recycleFunction 0).signature = { params := #[.uint32], results := #[] } := by
                  simp [Function.signature, ResidentAllocator.recycleFunction]
                rw [hRecNmEq, hRecSigEq, ← hRecNm]
                exact hCS.trans (congrArg some hRecSig))
              hAppOk
          · obtain ⟨b, hb, hEq⟩ := hAddSub af hInA; rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq
            exact validateFunction_closureMatch res pm5.closureDispatch o af
              (hMemR (by rw [hMem6]; rfl))
              (by
                have hCS := hNewS appFn (hExt6 appFn (by simp [added']))
                rw [hAppNm, hAppSig] at hCS; exact hCS)
              (hBProps _ hb).2.2.1)
        (fun h => by omega) (fun h => by omega)

theorem plan1_step_closureMatches
    (m pm5 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt5 : Plan1State m pm5 5) :
    ∃ pm6,
      rlApplyStep false .closureMatches pm5 = .ok pm6 ∧
      Plan1State m pm6 6 :=
  plan1_step_closureMatches_checked m pm5 hVal hNoExt hSrcZero (.inl hCore) hSt5

end Fir.Compiler.LinkCoverageGeneral
