import Fir.Compiler.LinkCoverage.Batch1.Names
import Fir.Compiler.LinkCoverage.Batch1.RuntimeCalls

/-! The invariant kept by the first linking plan. -/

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

/-- Module-level linkability predicate for core runtime operations under
`ResidentLinker.closedApplicationAvailablePolicy`. -/
def CoreLinkableModule (m : Fir.Wasm.Module) : Prop :=
  (∀ op ∈ m.runtimeOperations, CoreLinkableRuntimeOp op) ∧
  m.closureDispatch.size < UInt32.size ∧
  m.closureDescriptors.size < UInt32.size ∧
  (∀ d ∈ m.closureDescriptors, d.size < UInt32.size)

theorem validateFunction_runtimeCallMap
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (res1 res2 : Fir.Wasm.Module) (fn : Function)
    (hMem : res1.memory.isSome = true → res2.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind), res1.globalKinds[idx]? = some k → res2.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, res1.checkIndex.callSignature? (.declaration c) = some s →
      res2.checkIndex.callSignature? (.declaration c) = some s)
    (hRtKeep : ∀ op s, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) → lookup op = none →
      res1.checkIndex.callSignature? (.runtime op) = some s →
      res2.checkIndex.callSignature? (.runtime op) = some s)
    (hRtMap : ∀ op nm s, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) → lookup op = some nm →
      res1.checkIndex.callSignature? (.runtime op) = some s →
      res2.checkIndex.callSignature? (.declaration nm) = some s)
    (hVal : validateFunctionWithIndex res1.checkIndex res1 fn = .ok ()) :
    validateFunctionWithIndex res2.checkIndex res2 { fn with body := fn.body.map f } = .ok () := by
  unfold validateFunctionWithIndex at hVal ⊢
  simp only [Bind.bind, Except.bind] at hVal ⊢
  cases hLD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
  | some _ => rw [hLD] at hVal; simp [throw, throwThe, MonadExceptOf.throw] at hVal
  | none =>
      rw [hLD] at hVal; dsimp only at hVal ⊢
      rw [collectLabels_map_runtimeCallMap lookup f hf fn.body]
      cases hLab : firstDuplicateIndexed? (collectLabels fn.body).toArray with
      | some _ => simp [hLab, throw, throwThe, MonadExceptOf.throw] at hVal
      | none =>
          rw [hLab] at hVal; dsimp only at hVal ⊢
          cases hCk : checkInstructions (validationContext res1.checkIndex res1 fn) (some []) fn.body with
          | error _ => simp [hCk] at hVal
          | ok fl =>
              rw [hCk] at hVal
              have hCk2 := checkInstructions_runtimeCallMap lookup f hf
                (validationContext res1.checkIndex res1 fn)
                (validationContext res2.checkIndex res2 { fn with body := fn.body.map f })
                rfl rfl (fun _ => rfl) rfl hMem
                (fun idx k hg => by simpa [validationContext, CheckContext.globalKinds, Module.checkIndex] using hGlobs idx k hg)
                (fun c s hc => by simpa [validationContext, CheckContext.callSignature?] using hDecl c s hc)
                fn.body
                (fun op s hIn hN hc => by simpa [validationContext, CheckContext.callSignature?] using hRtKeep op s hIn hN hc)
                (fun op nm s hIn hS hc => by simpa [validationContext, CheckContext.callSignature?] using hRtMap op nm s hIn hS hc)
                (some []) fl hCk
              rw [hCk2]; exact hVal

/-! ### `Plan1State`: Staged Persistent-Planning Invariant for `batch1` (Stages 0..13) -/

def plan1Keep (stage : Nat) (op : RuntimeOp) : Bool :=
  (if 1 ≤ stage then op != .getTag else true) &&
  (if 2 ≤ stage then op != .isShared else true) &&
  (if 3 ≤ stage then !ResidentRuntime.supportsReadProjection op else true) &&
  (if 5 ≤ stage then !ResidentRuntime.supportsClosureProjection op else true) &&
  (if 6 ≤ stage then !ResidentRuntime.isClosureMatch op else true) &&
  (if 7 ≤ stage then !ResidentConstructor.isConstructor op else true) &&
  (if 8 ≤ stage then !ResidentLiteral.isNaturalLiteral op else true) &&
  (if 9 ≤ stage then !ResidentClosureAllocation.isPartialApplication op else true) &&
  (if 10 ≤ stage then !ResidentMutation.isSetter op else true) &&
  (if 11 ≤ stage then !ResidentReferenceCount.isIncrement op else true) &&
  (if 12 ≤ stage then !ResidentRelease.isRelease op else true) &&
  (if 13 ≤ stage then !ResidentMutation.isTagSetter op else true)

theorem plan1Keep_zero (op : RuntimeOp) : plan1Keep 0 op = true := by
  simp [plan1Keep]

/-- True iff `ResidentRuntime.internalizeClosureMatches` (`35ee1743a`) introduces a fresh
`.inc 1 true` runtime operation at stage 6 that remains in `pm.runtimeOperations` through
stage 10 until `.increments` eliminates it at stage 11. -/
def plan1ExtraInc (m : Fir.Wasm.Module) (stage : Nat) : Bool :=
  decide (6 ≤ stage ∧ stage < 11) &&
  m.runtimeOperations.any ResidentRuntime.isClosureMatch &&
  m.closureDescriptors.any (fun d => d.any AbiKind.isObjectField) &&
  !m.runtimeOperations.contains (.inc 1 true)

def plan1RtOps (m : Fir.Wasm.Module) (stage : Nat) : Array RuntimeOp :=
  let base := m.runtimeOperations.filter (plan1Keep stage)
  if plan1ExtraInc m stage then base.push (.inc 1 true) else base

theorem plan1ExtraInc_false_of_lt6 (m : Fir.Wasm.Module) {stage : Nat} (h : stage < 6) :
    plan1ExtraInc m stage = false := by
  unfold plan1ExtraInc
  have hD : decide (6 ≤ stage ∧ stage < 11) = false := decide_eq_false (by omega)
  simp [hD]

theorem plan1ExtraInc_false_of_ge11 (m : Fir.Wasm.Module) {stage : Nat} (h : 11 ≤ stage) :
    plan1ExtraInc m stage = false := by
  unfold plan1ExtraInc
  have hD : decide (6 ≤ stage ∧ stage < 11) = false := decide_eq_false (by omega)
  simp [hD]

theorem plan1RtOps_of_noExtra (m : Fir.Wasm.Module) {stage : Nat}
    (h : plan1ExtraInc m stage = false) :
    plan1RtOps m stage = m.runtimeOperations.filter (plan1Keep stage) := by
  unfold plan1RtOps; simp [h]

theorem mem_plan1RtOps_iff (m : Fir.Wasm.Module) (stage : Nat) (op : RuntimeOp) :
    op ∈ (plan1RtOps m stage).toList ↔
      (op ∈ m.runtimeOperations.toList ∧ plan1Keep stage op = true) ∨
      (plan1ExtraInc m stage = true ∧ op = .inc 1 true) := by
  unfold plan1RtOps
  cases hE : plan1ExtraInc m stage with
  | false => simp [Array.toList_filter, List.mem_filter]
  | true =>
      simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton,
        Array.toList_filter, List.mem_filter, true_and]

theorem plan1ExtraInc_not_mem_m (m : Fir.Wasm.Module) {stage : Nat}
    (h : plan1ExtraInc m stage = true) : RuntimeOp.inc 1 true ∉ m.runtimeOperations.toList := by
  unfold plan1ExtraInc at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hIn
  have hC : m.runtimeOperations.contains (.inc 1 true) = true :=
    (array_contains_iff_mem m.runtimeOperations (.inc 1 true)).mpr hIn
  rw [hC] at h; cases h.2

theorem plan1ExtraInc_same_of_range (m : Fir.Wasm.Module) {s1 s2 : Nat}
    (h1 : 6 ≤ s1 ∧ s1 < 11) (h2 : 6 ≤ s2 ∧ s2 < 11) :
    plan1ExtraInc m s1 = plan1ExtraInc m s2 := by
  unfold plan1ExtraInc
  have hd1 : decide (6 ≤ s1 ∧ s1 < 11) = true := decide_eq_true h1
  have hd2 : decide (6 ≤ s2 ∧ s2 < 11) = true := decide_eq_true h2
  rw [hd1, hd2]

theorem array_filter_filter_eq {α : Type} (xs : Array α) (p q r : α → Bool)
    (h : ∀ x ∈ xs.toList, (p x && q x) = r x) :
    (xs.filter p).filter q = xs.filter r := by
  apply Array.toList_inj.mp
  rw [Array.toList_filter, Array.toList_filter, Array.toList_filter, List.filter_filter]
  have hGo : ∀ (l : List α), (∀ x ∈ l, (q x && p x) = r x) →
      l.filter (fun x => q x && p x) = l.filter r := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro ha; simp only [List.filter_cons, ha a List.mem_cons_self]
        split <;> simp [ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
  exact hGo xs.toList (fun x hx => by rw [Bool.and_comm]; exact h x hx)

theorem plan1RtOps_filter_eq (m : Fir.Wasm.Module) {stage stage' : Nat} (p : RuntimeOp → Bool)
    (hLt : stage < stage')
    (hNot56 : stage < 6 → stage' < 6)
    (hKeepEq : ∀ op ∈ m.runtimeOperations.toList, (plan1Keep stage op && p op) = plan1Keep stage' op)
    (hIncKeep : plan1ExtraInc m stage = true → stage' < 11 → p (.inc 1 true) = true)
    (hIncDrop : plan1ExtraInc m stage = true → 11 ≤ stage' → p (.inc 1 true) = false) :
    (plan1RtOps m stage).filter p = plan1RtOps m stage' := by
  have hBase := array_filter_filter_eq m.runtimeOperations (plan1Keep stage) p (plan1Keep stage') hKeepEq
  by_cases hLt6 : stage < 6
  · have hLt6' := hNot56 hLt6
    rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m hLt6),
        plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m hLt6')]
    exact hBase
  · by_cases hLt11 : stage < 11
    · by_cases hLt11' : stage' < 11
      · have hSame := plan1ExtraInc_same_of_range m ⟨by omega, hLt11⟩ ⟨by omega, hLt11'⟩
        unfold plan1RtOps
        rw [← hSame]
        cases hE : plan1ExtraInc m stage with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hBase
        | true =>
            simp only [↓reduceIte]
            apply Array.toList_inj.mp
            rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil,
                hIncKeep hE hLt11']
            simp only [↓reduceIte, Array.toList_push]
            rw [← Array.toList_filter, hBase]
      · have hGe11' : 11 ≤ stage' := by omega
        rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m hGe11')]
        unfold plan1RtOps
        cases hE : plan1ExtraInc m stage with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hBase
        | true =>
            simp only [↓reduceIte]
            apply Array.toList_inj.mp
            rw [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons, List.filter_nil,
                hIncDrop hE hGe11']
            simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
            rw [← Array.toList_filter, hBase]
    · have hGe11 : 11 ≤ stage := by omega
      have hGe11' : 11 ≤ stage' := by omega
      rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m hGe11),
          plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m hGe11')]
      exact hBase

structure Plan1State (m pm : Fir.Wasm.Module) (stage : Nat) : Prop where
  prefixSizeLe : m.functions.size + 1 ≤ pm.functions.size
  skeletonsKept : ∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < pm.functions.size),
    pm.functions[i].name = m.functions[i].name ∧
    pm.functions[i].params = m.functions[i].params ∧
    pm.functions[i].results = m.functions[i].results ∧
    pm.functions[i].locals = m.functions[i].locals ∧
    pm.functions[i].body = []
  probeKept : ∃ (hP : m.functions.size < pm.functions.size),
    pm.functions[m.functions.size].name = rlRewriteProbeName ∧
    pm.functions[m.functions.size].body.length = m.runtimeOperations.size ∧
    ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size)
        (h2 : idx < pm.functions[m.functions.size].body.length),
      ∃ body,
        pm.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) body ∧
        collectLabels body = [] ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount body ∧
        (∀ op', (∃ k ∈ body, HasRuntimeOpInstr op' k) →
          op' = m.runtimeOperations[idx] ∧ op' ∈ pm.runtimeOperations.toList) ∧
        (body = [.call (.runtime m.runtimeOperations[idx])] ∨
          (m.runtimeOperations[idx] ∉ pm.runtimeOperations.toList ∧
            ∀ (fn' : Function) (res : Fir.Wasm.Module),
              (∀ c, c ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList →
                res.checkIndex.callSignature? (.declaration c.name) = some c.signature) →
              (∀ op, (∃ k ∈ body, HasRuntimeOpInstr op k) →
                res.checkIndex.callSignature? (.runtime op) = some op.signature) →
              (pm.memory.isSome = true → res.memory.isSome = true) →
              (∀ (gIdx : Nat) (k : AbiKind), pm.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
              (m.runtimeOperations[idx] = .getTag →
                (validationContext res.checkIndex res fn').localKind? rrInlineGetTagObjectLocal = some .tobject ∧
                (validationContext res.checkIndex res fn').localKind? rrInlineGetTagResultLocal = some .uint64) →
              StackPolymorphicFor (validationContext res.checkIndex res fn')
                m.runtimeOperations[idx].signature body))
  newFnsNodup : ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name)).toList.Nodup
  newFnsMeta : ∀ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
    1 ≤ coreFamilyOfName nf.name ∧ coreFamilyOfName nf.name ≤ stage ∧
    NoCacheGlobalAccessInInstrs m.cacheGlobalCount nf.body ∧
    (∀ op, (∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
      op = .inc 1 true ∧ stage < 11 ∧ op ∈ pm.runtimeOperations.toList)
  newFnsValid : ∀ (res : Fir.Wasm.Module),
    (∀ fn ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
    (∀ fn ∈ m.functions.toList,
      res.checkIndex.callSignature? (.declaration fn.name) = some fn.signature) →
    (∀ op, (∃ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      ∃ i ∈ nf.body, HasRuntimeOpInstr op i) →
      res.checkIndex.callSignature? (.runtime op) = some op.signature) →
    (pm.memory.isSome = true → res.memory.isSome = true) →
    (∀ (gIdx : Nat) (k : AbiKind), pm.globalKinds[gIdx]? = some k → res.globalKinds[gIdx]? = some k) →
    ∀ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      validateFunctionWithIndex res.checkIndex res nf = .ok ()
  importsEq : pm.imports = pm.runtimeOperations.mapIdx runtimeImport
  mRtNodup : m.runtimeOperations.toList.Nodup
  rtOpsEq : pm.runtimeOperations = plan1RtOps m stage
  rtOpsInProbe : ∀ op ∈ pm.runtimeOperations.toList, op ∈ m.runtimeOperations.toList →
    ∃ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (hP : m.functions.size < pm.functions.size)
      (h2 : idx < pm.functions[m.functions.size].body.length),
      m.runtimeOperations[idx] = op ∧
      pm.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx) [.call (.runtime op)]
  hasIncInNewFns : plan1ExtraInc m stage = true →
    ∃ nf ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
      ∃ i ∈ nf.body, HasRuntimeOpInstr (.inc 1 true) i
  exportsOk : firstDuplicateIndexed? pm.exports = none ∧
    ∀ e ∈ pm.exports.toList,
      e ∈ m.exports.toList ∨
      e ∈ ((pm.functions.extract (m.functions.size + 1) pm.functions.size).map (·.name)).toList
  initializersSame : pm.initializers = m.initializers
  closureDispatchSame : pm.closureDispatch = m.closureDispatch
  closureDescriptorsSame : pm.closureDescriptors = m.closureDescriptors
  dataSegmentsSame : pm.dataSegments = m.dataSegments
  globalsExtend : pm.globals.size ≥ m.globals.size ∧
    (∀ i, i < m.globals.size → pm.globals[i]? = m.globals[i]?) ∧
    (∀ g ∈ pm.globals.toList, g.kind.valueType = g.init.valueType)
  memoryShape : (pm.memory = none ∨ pm.memory = some ResidentRuntime.residentMemory) ∧
    (m.memory.isSome = true → pm.memory = some ResidentRuntime.residentMemory) ∧
    (pm.memory = none → pm.dataSegments.isEmpty = true) ∧
    (4 ≤ stage → pm.memory = some ResidentRuntime.residentMemory)
  allocatorPresent : 4 ≤ stage →
    ∃ frontierIdx,
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.frontierName ∧
        f.signature = { params := #[], results := #[.uint32] } ∧
        f.body = [.globalGet frontierIdx .uint32, .ret]) ∧
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.allocateName ∧
        f.signature = { params := #[.uint32], results := #[.uint32] }) ∧
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.recycleName ∧
        f.signature = { params := #[.uint32], results := #[] }) ∧
      (∃ f ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList,
        f.name = ResidentAllocator.rewindName ∧
        f.signature = { params := #[.uint32], results := #[] }) ∧
      pm.globalKinds[frontierIdx]? = some .uint32 ∧ m.cacheGlobalCount ≤ frontierIdx
  closureGlobalsPresent : stage = 5 →
    m.runtimeOperations.any rrIsClosureAppOp = true →
    2 ≤ pm.globals.size ∧
    pm.globals.extract (pm.globals.size - 2) pm.globals.size = rrClosureAppGlobalDecls

theorem plan1State_rtOpsSub_of_ne_inc {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage) (op : RuntimeOp) (h : op ∈ pm.runtimeOperations.toList)
    (hNe : op ≠ .inc 1 true) :
    op ∈ m.runtimeOperations.toList := by
  rw [hSt.rtOpsEq, mem_plan1RtOps_iff] at h
  rcases h with ⟨hIn, _⟩ | ⟨_, hEq⟩
  · exact hIn
  · exact absurd hEq hNe

theorem plan1State_rtOpsSub_of_noExtra {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage) (hNo : plan1ExtraInc m stage = false)
    (op : RuntimeOp) (h : op ∈ pm.runtimeOperations.toList) :
    op ∈ m.runtimeOperations.toList := by
  rw [hSt.rtOpsEq, plan1RtOps_of_noExtra m hNo, Array.toList_filter, List.mem_filter] at h; exact h.1

theorem plan1State_rtOpsNodup {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage) : pm.runtimeOperations.toList.Nodup := by
  rw [hSt.rtOpsEq]; unfold plan1RtOps
  cases hE : plan1ExtraInc m stage with
  | false => exact runtimeOps_filter_nodup m.runtimeOperations _ hSt.mRtNodup
  | true =>
      simp only [↓reduceIte, Array.toList_push, List.nodup_append]
      refine ⟨runtimeOps_filter_nodup m.runtimeOperations _ hSt.mRtNodup, by simp, fun a ha b hb hEq => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb; subst hEq
      rw [Array.toList_filter, List.mem_filter] at ha
      exact plan1ExtraInc_not_mem_m m hE ha.1

theorem plan1State_fn_coreFamily_le {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (fn : Function) (hFn : fn ∈ pm.functions.toList) :
    coreFamilyOfName fn.name ≤ stage := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hFn
  by_cases h1 : i < m.functions.size
  · have hSk := hSt.skeletonsKept i h1 hi
    rw [Array.getElem_toList, hSk.1, hSrcZero _ (Array.getElem_mem_toList h1)]
    exact Nat.zero_le _
  · by_cases hEq : i = m.functions.size
    · obtain ⟨hP, hPNm, _, _⟩ := hSt.probeKept
      subst hEq
      rw [Array.getElem_toList, hPNm, coreFamilyOfName_rewriteProbe]
      exact Nat.zero_le _
    · have hGe : m.functions.size + 1 ≤ i := by omega
      have hiPm : i < pm.functions.size := by simpa using hi
      have hInExt : pm.functions[i] ∈ (pm.functions.extract (m.functions.size + 1) pm.functions.size).toList := by
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        exact ⟨i - (m.functions.size + 1), by simp; omega, by simp [Array.getElem_extract]; congr 1; omega⟩
      exact (hSt.newFnsMeta _ hInExt).2.1

theorem plan1State_exp_coreFamily_le {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (hVal : validateModule m = .ok ())
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (e : Name) (he : e ∈ pm.exports.toList) :
    coreFamilyOfName e ≤ stage := by
  rcases hSt.exportsOk.2 e he with hInMExp | hNew
  · have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
    have hDef := hFacts.exportsInFns e hInMExp
    rw [Array.toList_map] at hDef
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hDef
    rw [hSrcZero fn hfn]; exact Nat.zero_le _
  · rw [Array.toList_map] at hNew
    obtain ⟨nf, hnf, rfl⟩ := List.mem_map.mp hNew
    exact (hSt.newFnsMeta nf hnf).2.1

theorem plan1State_name_fresh {m pm : Fir.Wasm.Module} {stage : Nat}
    (hSt : Plan1State m pm stage)
    (hVal : validateModule m = .ok ())
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (nm : Name) (hGt : stage < coreFamilyOfName nm) :
    pm.imports.any (·.declaration? == some nm) = false ∧
    pm.functions.any (·.name == nm) = false ∧
    pm.exports.contains nm = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hSt.importsEq, ← Array.any_toList]
    cases hA : (pm.runtimeOperations.mapIdx runtimeImport).toList.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨imp, hImp, hEq⟩ := List.any_eq_true.mp hA
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
        simp [runtimeImport, Import.declaration?] at hEq
  · rw [← Array.any_toList]
    cases hA : pm.functions.toList.any (·.name == nm) with
    | false => rfl
    | true =>
        obtain ⟨fn, hFn, hEq⟩ := List.any_eq_true.mp hA
        have hLe := plan1State_fn_coreFamily_le hSt hSrcZero fn hFn
        rw [beq_iff_eq.mp hEq] at hLe; omega
  · cases hC : pm.exports.contains nm with
    | false => rfl
    | true =>
        have hIn := (array_contains_iff_mem pm.exports nm).mp hC
        have hLe := plan1State_exp_coreFamily_le hSt hVal hSrcZero nm hIn
        omega

theorem plan1State_init (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory) :
    let targets := m.runtimeOperations.map CallTarget.runtime
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := targets.toList.zipIdx.map fun (target, index) =>
        .block (rlRewriteProbeLabel index) [.call target] }
    let skeletons := m.functions.map fun f => { f with body := [] }
    Plan1State m { m with functions := skeletons.push probe } 0 := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  have hRtNd : m.runtimeOperations.toList.Nodup := by
    have hK := firstDuplicateIndexed?_none_nodup _ hFacts.importKeysNodup
    rw [hMImps] at hK
    have hEq : ((m.runtimeOperations.mapIdx runtimeImport).map (·.key)) =
        m.runtimeOperations.map ImportKey.runtime := by
      apply Array.ext (by simp); intro i _ _; simp [runtimeImport]
    rw [hEq, Array.toList_map] at hK
    exact list_nodup_of_map ImportKey.runtime hK
  intro targets probe skeletons
  have hExtEmpty : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := by
    apply Array.ext (by simp [skeletons])
    intro i h1 _; simp [skeletons] at h1
  refine {
    prefixSizeLe := by simp [skeletons]
    skeletonsKept := fun i h1 h2 => by
      have h1' : i < skeletons.size := by simpa [skeletons] using h1
      rw [Array.getElem_push_lt h1']; simp [skeletons]
    probeKept := ⟨by simp [skeletons], by
      have hEq : m.functions.size = skeletons.size := by simp [skeletons]
      simp [hEq, probe], by
      have hEq : m.functions.size = skeletons.size := by simp [skeletons]
      simp [hEq, probe, targets], fun idx h1 h2 => by
        have hEq : m.functions.size = skeletons.size := by simp [skeletons]
        refine ⟨[.call (.runtime m.runtimeOperations[idx])], ?_, by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
          by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩,
          fun op' ⟨k, hk, hK⟩ => by
            simp only [List.mem_singleton] at hk; subst hk; simp only [HasRuntimeOpInstr] at hK; subst hK
            exact ⟨rfl, Array.getElem_mem_toList h1⟩, Or.inl rfl⟩
        simp only [hEq, Array.getElem_push_eq, probe, targets, List.getElem_map, List.getElem_zipIdx,
          Nat.zero_add, Array.getElem_toList, Array.getElem_map]⟩
    newFnsNodup := by
      have hE : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := hExtEmpty
      rw [hE]; simp
    newFnsMeta := fun nf hnf => by
      have hE : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := hExtEmpty
      rw [hE] at hnf; cases hnf
    newFnsValid := fun _ _ _ _ _ _ nf hnf => by
      have hE : (skeletons.push probe).extract (m.functions.size + 1) (skeletons.push probe).size = #[] := hExtEmpty
      rw [hE] at hnf; cases hnf
    importsEq := hMImps
    mRtNodup := hRtNd
    rtOpsEq := by
      rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
      apply Array.toList_inj.mp; rw [Array.toList_filter]
      have hT : (plan1Keep 0) = fun _ => true := funext plan1Keep_zero
      rw [hT]; exact (list_filter_true m.runtimeOperations.toList).symm
    rtOpsInProbe := fun op hOp _ => by
      obtain ⟨idx, h1, rfl⟩ := List.mem_iff_getElem.mp hOp
      have hEq : m.functions.size = skeletons.size := by simp [skeletons]
      refine ⟨idx, h1, by simp [skeletons], by simp [hEq, probe, targets]; exact h1, rfl, ?_⟩
      simp only [hEq, Array.getElem_push_eq, probe, targets, List.getElem_map, List.getElem_zipIdx,
        Nat.zero_add, Array.getElem_toList, Array.getElem_map]
    hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
    exportsOk := ⟨hFacts.exportsNodup, fun e he => Or.inl he⟩
    initializersSame := rfl
    closureDispatchSame := rfl
    closureDescriptorsSame := rfl
    dataSegmentsSame := rfl
    globalsExtend := ⟨Nat.le_refl _, fun _ _ => rfl, hFacts.globalsValid⟩
    memoryShape := ⟨hMem, fun hS => by rcases hMem with hN | hR; rw [hN] at hS; cases hS; exact hR,
      fun hN => hFacts.noDataWithoutMem hN, fun h => by omega⟩
    allocatorPresent := fun h => by omega
    closureGlobalsPresent := fun h => by omega
  }

theorem plan1State_cacheGlobalKinds {m pm : Fir.Wasm.Module} {stage : Nat}
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSt : Plan1State m pm stage) :
    pm.cacheGlobalKinds = m.cacheGlobalKinds := by
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
  have hFnNd : (m.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
  have hMImps : m.imports = m.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt m hFacts.importPrefixValid hNoExt
  have hCS : ∀ init ∈ m.initializers.toList,
      pm.callSignature? (.declaration init) = m.callSignature? (.declaration init) := by
    intro init hInit
    obtain ⟨sig, hSig, _, _⟩ := hFacts.initializersValid init hInit
    have hMImpNone : m.imports.find? (·.declaration? == some init) = none := by
      rw [hMImps, ← Array.find?_toList, List.find?_eq_none]
      intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
      simp [runtimeImport, Import.declaration?]
    have hPmImpNone : pm.imports.find? (·.declaration? == some init) = none := by
      rw [hSt.importsEq, ← Array.find?_toList, List.find?_eq_none]
      intro imp hImp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
      simp [runtimeImport, Import.declaration?]
    have hDeclM := (checkIndex_eq_of_runtimeImports m hMImps hFnNd).2.1 init
    rw [hDeclM] at hSig
    cases hFindM : m.functions.find? (·.name == init) with
    | none => rw [hFindM] at hSig; cases hSig
    | some fnM =>
        rw [← Array.find?_toList, List.find?_eq_some_iff_getElem] at hFindM
        obtain ⟨hNmM, i, hi, hGetM, hPrevM⟩ := hFindM
        have hi' : i < m.functions.size := hi
        have hiPm : i < pm.functions.size := by have := hSt.prefixSizeLe; omega
        have hSk := hSt.skeletonsKept i hi' hiPm
        have hFindPm : pm.functions.find? (·.name == init) = some pm.functions[i] := by
          rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
          refine ⟨by rw [hSk.1]; subst hGetM; exact hNmM, i, hiPm, rfl, fun j hj => ?_⟩
          have hj' : j < m.functions.size := by omega
          have hSkJ := hSt.skeletonsKept j hj' (by omega)
          rw [Array.getElem_toList, hSkJ.1]
          exact hPrevM j hj
        have hFindM' : m.functions.find? (·.name == init) = some m.functions[i] := by
          rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
          exact ⟨by subst hGetM; exact hNmM, i, hi', rfl, hPrevM⟩
        simp only [Module.callSignature?, hPmImpNone, hMImpNone, hFindPm, hFindM', Option.map_some]
        congr 1; simp [Function.signature, hSk.2.1, hSk.2.2.1]
  unfold Module.cacheGlobalKinds
  rw [hSt.initializersSame, ← Array.foldl_toList, ← Array.foldl_toList]
  have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
      (∀ x ∈ xs, pm.callSignature? (.declaration x) = m.callSignature? (.declaration x)) →
      xs.foldl (fun kinds name =>
        match pm.callSignature? (.declaration name) with
        | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
        | none => kinds) acc =
      xs.foldl (fun kinds name =>
        match m.callSignature? (.declaration name) with
        | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
        | none => kinds) acc := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
        intro acc hEq
        simp only [List.foldl_cons, hEq hd List.mem_cons_self]
        exact ih _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
  exact hGo m.initializers.toList #[] hCS

theorem plan1State_to_outcome (steps : Array ResidentLinker.Step)
    (m pm : Fir.Wasm.Module) (stage : Nat)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hExpNoMem : m.exports.any (·.toString == "memory") = false)
    (hMMem : m.memory = none ∨ m.memory = some ResidentRuntime.residentMemory)
    (hStepsOk :
      let targets := m.runtimeOperations.map CallTarget.runtime
      let probe : Function := {
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
        body := targets.toList.zipIdx.map fun (target, index) =>
          .block (rlRewriteProbeLabel index) [.call target] }
      let skeletons := m.functions.map fun f => { f with body := [] }
      rlApplySteps false steps.toList { m with functions := skeletons.push probe } = .ok pm)
    (hGetTagStep : m.runtimeOperations.contains .getTag = true → .getTag ∈ steps.toList)
    (hStage11 : 11 ≤ stage)
    (hSt : Plan1State m pm stage) :
    ProbePlanOutcome steps m pm := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hPmCK : pm.cacheGlobalKinds = m.cacheGlobalKinds :=
    plan1State_cacheGlobalKinds hVal hNoExt hSt
  refine {
    probeStepsOk := hStepsOk
    prefixSizeLe := hSt.prefixSizeLe
    skeletonsKept := hSt.skeletonsKept
    probeKept := by
      obtain ⟨hP, hNm, hLen, hIdx⟩ := hSt.probeKept
      refine ⟨hP, hNm, hLen, fun idx h1 h2 => ?_⟩
      obtain ⟨bd, hBlk, hLab, hNoC, _, hDisj⟩ := hIdx idx h1 h2
      exact ⟨bd, hBlk, hLab, hNoC, hDisj.imp_right (fun h => h.2)⟩
    noExtImports := by rw [hSt.importsEq]; exact runtimeImports_filter_none _
    newFnsNodup := hSt.newFnsNodup
    newFnsDisjoint := fun nf hnf hInM => by
      rw [Array.toList_map] at hInM
      obtain ⟨f, hf, hEq⟩ := List.mem_map.mp hInM
      have h0 := hSrcZero f hf
      rw [hEq] at h0
      have h1 := (hSt.newFnsMeta nf hnf).1
      omega
    newFnsNoCache := fun nf hnf => (hSt.newFnsMeta nf hnf).2.2.1
    newFnsValid := fun res _ hNewS hMS hRtS hMem hGlob hInit hCK =>
      hSt.newFnsValid res hNewS hMS hRtS (fun h => by rw [hMem]; exact h)
        (fun gIdx k hG => by simpa [Module.globalKinds, hMem, hGlob, hCK, hPmCK] using hG)
    allSurvivingRtValid := fun op hSurv => by
      have hInM : op ∈ m.runtimeOperations.toList := by
        rcases hSurv with ⟨nf, hnf, i, hi, hHas⟩ | ⟨idx, h1, hP, h2, bd, hBlk, k, hk, hK⟩
        · exact plan1State_rtOpsSub_of_noExtra hSt (plan1ExtraInc_false_of_ge11 m hStage11) op ((hSt.newFnsMeta nf hnf).2.2.2 op ⟨i, hi, hHas⟩).2.2
        · obtain ⟨_, _, _, hIdx⟩ := hSt.probeKept
          obtain ⟨bd', hBlk', _, _, hOpIn, _⟩ := hIdx idx h1 h2
          rw [hBlk] at hBlk'; injection hBlk' with _ hEq; subst hEq
          exact plan1State_rtOpsSub_of_noExtra hSt (plan1ExtraInc_false_of_ge11 m hStage11) op (hOpIn op ⟨k, hk, hK⟩).2
      have hOpVal := (validateOperations_iff m.runtimeOperations.toList 0).mp hFacts.rtOpsValid op hInM
      have hCloVal := hFacts.rtOpsClosures op hInM
      exact ⟨hOpVal.1, hOpVal.2,
        fun nm hT => by rw [hSt.closureDispatchSame]; exact hCloVal.1 nm hT,
        fun d hD => by rw [hSt.closureDescriptorsSame]; exact hCloVal.2 d hD⟩
    initializersSame := hSt.initializersSame
    closureDispatchSame := hSt.closureDispatchSame
    closureDescriptorsSame := hSt.closureDescriptorsSame
    dataSegmentsSame := hSt.dataSegmentsSame
    globalsExtend := hSt.globalsExtend
    memoryOk := ⟨fun hM => by rw [hSt.memoryShape.2.1 hM]; rfl,
      fun hN => hSt.memoryShape.2.2.1 hN,
      fun mem hMem => by
        have hEqR : mem = ResidentRuntime.residentMemory := by
          rcases hSt.memoryShape.1 with hN | hR
          · rw [hN] at hMem; cases hMem
          · rw [hR] at hMem; exact (Option.some.inj hMem).symm
        subst hEqR
        refine ⟨by decide, (fun pmMax hMax => by cases hMax), fun en hEn => ?_, fun seg hSeg => ?_⟩
        · have hEnEq : en = "memory" := Option.some.inj hEn.symm
          subst hEnEq
          rw [← Array.any_toList]
          cases hA : pm.exports.toList.any (·.toString == "memory") with
          | false => rfl
          | true =>
              obtain ⟨e, he, hEqS⟩ := List.any_eq_true.mp hA
              rcases hSt.exportsOk.2 e he with hInMExp | hInNew
              · have hMTrue : m.exports.any (·.toString == "memory") = true := by
                  rw [← Array.any_toList, List.any_eq_true]; exact ⟨e, hInMExp, hEqS⟩
                rw [hMTrue] at hExpNoMem; cases hExpNoMem
              · rw [Array.toList_map] at hInNew
                obtain ⟨nf, hnf, rfl⟩ := List.mem_map.mp hInNew
                exact absurd (beq_iff_eq.mp hEqS) (coreFamilyOfName_ne_memory (hSt.newFnsMeta nf hnf).1)
        · rw [hSt.dataSegmentsSame] at hSeg
          rcases hMMem with hMN | hMR
          · have hEmp := hFacts.noDataWithoutMem hMN
            rw [Array.isEmpty_iff] at hEmp; rw [hEmp] at hSeg; cases hSeg
          · exact (hFacts.memValid _ hMR).2.2.2 seg hSeg⟩
    exportsOk := ⟨hSt.exportsOk.1, fun e he => (hSt.exportsOk.2 e he).imp_left (hFacts.exportsInFns e)⟩
    getTagInStepsIfRewritten := fun idx h1 _ _ _ hGT _ _ => by
      apply hGetTagStep
      exact (array_contains_iff_mem m.runtimeOperations .getTag).mpr (hGT ▸ Array.getElem_mem_toList h1)
  }

end Fir.Compiler.LinkCoverageGeneral
