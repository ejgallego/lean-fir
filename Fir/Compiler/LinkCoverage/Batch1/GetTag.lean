import Fir.Compiler.LinkCoverage.Batch1.State
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for tags. -/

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

/-- Stage 0 → 1: `.getTag` (run iff `.getTag ∈ m.runtimeOperations`). -/
theorem plan1_step_getTag
    (m pm0 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hSt0 : Plan1State m pm0 0)
    (hPm0Eq : pm0 = { m with functions := (m.functions.map fun f => { f with body := [] }).push ({
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := (m.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map fun (t, i) =>
          .block (rlRewriteProbeLabel i) [.call t] }) }) :
    ∃ pm1,
      rlApplySteps false (if m.runtimeOperations.contains .getTag then [.getTag] else []) pm0 = .ok pm1 ∧
      Plan1State m pm1 1 := by
  by_cases hGT : m.runtimeOperations.contains .getTag = true
  · simp only [hGT, ↓reduceIte, rlApplySteps, rlApplyStep, rlTransform, Except.mapError,
      Bind.bind, Except.bind, pure, Except.pure, ResidentRuntime.internalizeGetTag,
      rrInternalizeOpCS, rrValidateInput, rrValidateOutput, ResidentCallSite.rewriteModuleFunctions]
    have hGTMem : RuntimeOp.getTag ∈ m.runtimeOperations.toList :=
      (array_contains_iff_mem m.runtimeOperations .getTag).mp hGT
    -- 1. `ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites pm0 = .ok ()`
    have hCSVal : ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites pm0 = .ok () := by
      have hAvail : rlAvailableCallSiteRewrites #[.getTag] pm0 = ResidentRuntime.callSiteRewrites := by
        rw [hPm0Eq]
        simp [rlAvailableCallSiteRewrites, rlCallSiteRewritesForStep, rlCallSitePolicyForStep,
          ResidentRuntime.callSiteRewrites, rrGetTagCallSiteRewrite, Array.mem_toList_iff.mp hGTMem]
      exact hAvail ▸ validateRewrites_closed_ok #[.getTag] pm0 hSt0.importsEq (by decide)
    -- 2. `pm0.functions.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites)`
    let skeletons := m.functions.map fun f => { f with body := [] }
    let targets := m.runtimeOperations.map CallTarget.runtime
    let probe0 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
    let probeCS : Function := {
      probe0 with
      locals := #[(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)]
      body := rcsRewriteInstrs ResidentRuntime.callSiteRewrites probe0.body }
    have hNoRef : ∀ rw ∈ ResidentRuntime.callSiteRewrites, rw.conditionalResultRefinement? = none := by
      intro rw hrw
      have hEq : rw = rrGetTagCallSiteRewrite := by
        have hRws : ResidentRuntime.callSiteRewrites = #[rrGetTagCallSiteRewrite] := rfl
        rw [hRws] at hrw; simpa using hrw
      rw [hEq]; rfl
    have hSkelCS : ∀ sk ∈ skeletons.toList,
        rcsRewriteFn ResidentRuntime.callSiteRewrites sk = .ok sk := by
      intro sk hsk
      rw [show skeletons.toList = m.functions.toList.map (fun f => { f with body := [] }) from Array.toList_map] at hsk
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hsk
      unfold rcsRewriteFn
      rw [refineFunctionLocals_eq_self_of_no_refinement _ _ hNoRef]
      unfold ResidentCallSite.reserveLocals
      dsimp only
      rw [← Array.forIn_toList]
      have hRws : ResidentRuntime.callSiteRewrites.toList = [rrGetTagCallSiteRewrite] := rfl
      rw [hRws]
      simp [List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure, rcsRewriteInstrs]
    have hProbeCallsGT : probe0.body.any (rcsInstructionCalls (.runtime .getTag)) = true := by
      rw [List.any_eq_true]
      obtain ⟨idx, h1, hOpEq⟩ := List.mem_iff_getElem.mp hGTMem
      refine ⟨.block (rlRewriteProbeLabel idx) [.call (.runtime .getTag)], ?_, by
        unfold rcsInstructionCalls; simp [rcsInstructionCalls]⟩
      have hMemIdx : probe0.body[idx]'(by simp [probe0, targets]; exact h1) ∈ probe0.body :=
        List.getElem_mem _
      simpa [probe0, targets, hOpEq] using hMemIdx
    have hProbeCS : rcsRewriteFn ResidentRuntime.callSiteRewrites probe0 = .ok probeCS := by
      unfold rcsRewriteFn
      rw [refineFunctionLocals_eq_self_of_no_refinement _ _ hNoRef]
      unfold ResidentCallSite.reserveLocals
      dsimp only
      rw [← Array.forIn_toList]
      have hRws : ResidentRuntime.callSiteRewrites.toList = [rrGetTagCallSiteRewrite] := rfl
      rw [hRws]
      have hLocs : rrGetTagCallSiteRewrite.locals.toList =
          [(rrInlineGetTagObjectLocal, .tobject), (rrInlineGetTagResultLocal, .uint64)] := rfl
      simp only [List.forIn_cons, List.forIn_nil, hProbeCallsGT, ↓reduceIte,
        ← Array.forIn_toList, hLocs, rrGetTagCallSiteRewrite, Bind.bind, Except.bind, pure, Except.pure]
      have hNe : (rrInlineGetTagObjectLocal == rrInlineGetTagResultLocal) = false := by decide
      simp [probe0, probeCS, rrInlineGetTagObjectLocal, rrInlineGetTagResultLocal, hNe]
    have hMapM : pm0.functions.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites) =
        .ok (skeletons.push probeCS) := by
      rw [hPm0Eq]; dsimp only
      have hSkM : skeletons.toList.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites) = .ok skeletons.toList := by
        have hGo : ∀ (xs : List Function), (∀ x ∈ xs, rcsRewriteFn ResidentRuntime.callSiteRewrites x = .ok x) →
            xs.mapM (rcsRewriteFn ResidentRuntime.callSiteRewrites) = .ok xs := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons hd tl ih =>
              intro hA; rw [List.mapM_cons, hA hd List.mem_cons_self]
              simp only [Bind.bind, Except.bind, ih (fun y hy => hA y (List.mem_cons_of_mem _ hy)), pure, Except.pure]
        exact hGo skeletons.toList hSkelCS
      rw [Array.mapM_eq_mapM_toList, Array.toList_push, List.mapM_append, hSkM]
      have hEqP : ({
          name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
          body := (m.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map (fun (t, i) =>
            .block (rlRewriteProbeLabel i) [.call t]) } : Function) = probe0 := rfl
      rw [hEqP, List.mapM_cons, List.mapM_nil, hProbeCS]
      simp only [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      congr 1; apply Array.toList_inj.mp; simp [Array.toList_push]
    -- Characterize `probeCS.body` blocks
    have hProbeCSBlk : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size),
        rcsRewriteInstr ResidentRuntime.callSiteRewrites
          (.block (rlRewriteProbeLabel idx) [.call (.runtime m.runtimeOperations[idx])]) =
        [.block (rlRewriteProbeLabel idx)
          (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])])] := by
      intro idx h1
      unfold rcsRewriteInstr rcsRewriteInstrs
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1; congr 1
      unfold rcsRewriteInstr
      have hRws : ResidentRuntime.callSiteRewrites = #[rrGetTagCallSiteRewrite] := rfl
      rw [hRws, ← Array.find?_toList]
      simp only [List.find?_cons, List.find?_nil, rrGetTagCallSiteRewrite]
      cases hEq : (CallTarget.runtime RuntimeOp.getTag == CallTarget.runtime m.runtimeOperations[idx]) with
      | true =>
          have hO : RuntimeOp.getTag = m.runtimeOperations[idx] := by
            have := beq_iff_eq.mp hEq; injection this
          simp [← hO]
      | false =>
          have hNe : (m.runtimeOperations[idx] == .getTag) = false := by
            cases hb : (m.runtimeOperations[idx] == .getTag)
            · rfl
            · rw [beq_iff_eq.mp hb] at hEq; simp at hEq
          simp [hNe]
    have hProbeCSBody : probeCS.body =
        (List.range m.runtimeOperations.size).map fun idx =>
          if h1 : idx < m.runtimeOperations.size then
            .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])])
          else .unreachable := by
      dsimp only [probeCS, probe0, targets]
      unfold rcsRewriteInstrs
      have hZip : (m.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map
          (fun (t, i) => Instruction.block (rlRewriteProbeLabel i) [.call t]) =
          (List.range m.runtimeOperations.size).map (fun idx =>
            if h1 : idx < m.runtimeOperations.size then
              Instruction.block (rlRewriteProbeLabel idx) [.call (.runtime m.runtimeOperations[idx])]
            else .unreachable) := by
        apply List.ext_getElem (by simp)
        intro idx h1 h2; simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          List.getElem_range, Array.getElem_toList, Array.getElem_map]
        have h1' : idx < m.runtimeOperations.size := by simpa using h1
        simp [h1']
      rw [hZip, List.flatMap_map]
      have hGo : ∀ (xs : List Nat), (∀ idx ∈ xs, idx < m.runtimeOperations.size) →
          xs.flatMap (fun idx => rcsRewriteInstr ResidentRuntime.callSiteRewrites
            (if h1 : idx < m.runtimeOperations.size then
              Instruction.block (rlRewriteProbeLabel idx) [.call (.runtime m.runtimeOperations[idx])]
            else .unreachable)) =
          xs.map (fun idx =>
            if h1 : idx < m.runtimeOperations.size then
              .block (rlRewriteProbeLabel idx)
                (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])])
            else .unreachable) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons hd tl ih =>
            intro hIn
            have h1 := hIn hd List.mem_cons_self
            rw [List.flatMap_cons, List.map_cons, dite_eq_left h1, dite_eq_left h1, hProbeCSBlk hd h1]
            simp only [List.singleton_append]
            congr 1; exact ih (fun y hy => hIn y (List.mem_cons_of_mem _ hy))
      exact hGo (List.range m.runtimeOperations.size) (fun _ h => List.mem_range.mp h)
    -- Show `collectRuntimeOps (skeletons.push probeCS)` contains `.getTag`
    have hRewHasGT : (Fir.Wasm.collectRuntimeOps (skeletons.push probeCS)).contains .getTag = true := by
      rw [array_contains_iff_mem, (collectRuntimeOps_nodup_and_mem _).2]
      obtain ⟨idx, h1, hOpEq⟩ := List.mem_iff_getElem.mp hGTMem
      have h1' : idx < m.runtimeOperations.size := by simpa using h1
      have hOpEq' : m.runtimeOperations[idx]'h1' = .getTag := by simpa using hOpEq
      refine ⟨probeCS, by simp, .block (rlRewriteProbeLabel idx) rrGetTagCallSiteBody, ?_, ?_⟩
      · rw [hProbeCSBody]
        exact List.mem_map.mpr ⟨idx, List.mem_range.mpr h1', by simp only [h1', ↓reduceDIte, hOpEq', beq_self_eq_true, ↓reduceIte]⟩
      · simp [rrGetTagCallSiteBody, HasRuntimeOpInstr]
    -- 3. `rrInternalizeOpUnchecked .getTag ResidentRuntime.getTagName ResidentRuntime.getTagFunction rewritten`
    have hFreshGT := plan1State_name_fresh hSt0 hVal hSrcZero ResidentRuntime.getTagName (by rw [coreFamilyOfName_getTag]; omega)
    have hSkelRew : (skeletons.push probeCS).map (rrRewriteRuntimeFn .getTag ResidentRuntime.getTagName) =
        skeletons.push { probeCS with body := probeCS.body.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) } := by
      rw [Array.map_push]
      congr 1
      apply Array.ext (by simp)
      intro i h1 h2; simp only [Array.getElem_map, skeletons, rrRewriteRuntimeFn, List.map_nil]
    let probe1 : Function := { probeCS with body := probeCS.body.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) }
    have hFindGTNone : (skeletons.push probe1).find? (·.name == ResidentRuntime.getTagName) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro fn hfn hEq
      have hNmEq := beq_iff_eq.mp hEq
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hfn
      rcases hfn with hSk | rfl
      · rw [show skeletons.toList = m.functions.toList.map (fun f => { f with body := [] }) from Array.toList_map] at hSk
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hSk
        have h0 := hSrcZero f hf; rw [hNmEq, coreFamilyOfName_getTag] at h0; cases h0
      · simp [probe1, probeCS, probe0, rlRewriteProbeName, ResidentRuntime.getTagName] at hNmEq
    -- Characterize `probe1.body` and `collectRuntimeOps ((skeletons.push probe1).push getTagFunction)`
    have hGTInstrMap : IsRuntimeCallMap
        (fun op => if op == .getTag then some ResidentRuntime.getTagName else none)
        (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) :=
      instruction_mapCalls_isRuntimeCallMap _
    have hGTBodyProps :
        collectLabels (rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)) = [] ∧
        NoCacheGlobalAccessInInstrs m.cacheGlobalCount
          (rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)) ∧
        (∀ i ∈ rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName), NoRuntimeOpInstr i) := by
      have hEqB : rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) = [
        .localSet rrInlineGetTagObjectLocal,
        .localGet rrInlineGetTagObjectLocal,
        .i32Const .uint32 1,
        .i32And,
        .ifElse
          [.localGet rrInlineGetTagObjectLocal, .i32Const .uint32 1, .i32ShrU,
            .i64ExtendI32U .uint64, .localSet rrInlineGetTagResultLocal]
          [.localGet rrInlineGetTagObjectLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
            .i32Const .uint32 Concrete.ObjectKind.constructor.code, .i32Eq,
            .ifElse
              [.localGet rrInlineGetTagObjectLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
                .i64ExtendI32U .uint64, .localSet rrInlineGetTagResultLocal]
              [.localGet rrInlineGetTagObjectLocal, .call (.declaration ResidentRuntime.getTagName),
                .localSet rrInlineGetTagResultLocal]],
        .localGet rrInlineGetTagResultLocal] := by
        simp only [rrGetTagCallSiteBody, List.map, rrRewriteRuntimeInstr, Instruction.mapCalls, beq_self_eq_true, ↓reduceIte]; rfl
      rw [hEqB]
      refine ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction], ?_, ?_⟩
      · repeat (unfold NoCacheGlobalAccessInInstrs; constructor <;> try trivial)
        all_goals repeat (unfold NoCacheGlobalAccessInInstrs; constructor <;> try trivial)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (unfold NoRuntimeOpInstr; trivial)
          | (unfold NoRuntimeOpInstr; constructor
             · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial)
             · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl | rfl | rfl | rfl
               all_goals first
                 | (unfold NoRuntimeOpInstr; trivial)
                 | (unfold NoRuntimeOpInstr; constructor <;> (intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> (unfold NoRuntimeOpInstr; trivial))))
    have hProbe1Len : probe1.body.length = m.runtimeOperations.size := by
      simp [probe1, hProbeCSBody]
    have hProbe1Idx : ∀ (idx : Nat) (h1 : idx < m.runtimeOperations.size) (h2 : idx < probe1.body.length),
        probe1.body[idx] = .block (rlRewriteProbeLabel idx)
          (if m.runtimeOperations[idx] == .getTag then
            rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
          else [.call (.runtime m.runtimeOperations[idx])]) := by
      intro idx h1 h2
      simp only [probe1, List.getElem_map, hProbeCSBody, List.getElem_range, h1, ↓reduceDIte]
      have hB := hGTInstrMap (.block (rlRewriteProbeLabel idx)
        (if m.runtimeOperations[idx] == .getTag then rrGetTagCallSiteBody else [.call (.runtime m.runtimeOperations[idx])]))
      rw [hB]; congr 1
      cases hE : (m.runtimeOperations[idx] == .getTag) with
      | true => rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
          have hC := hGTInstrMap (.call (.runtime m.runtimeOperations[idx]))
          simp only [hE, Bool.false_eq_true, ↓reduceIte] at hC; rw [hC]
    have hGTFnNoRt : ∀ i ∈ ResidentRuntime.getTagFunction.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    -- Assemble `pm1`
    let fns1 := (skeletons.push probe1).push ResidentRuntime.getTagFunction
    have hAtPFns1 : fns1[m.functions.size]'(by simp [fns1, skeletons]; omega) = probe1 := by
      have hEqS : m.functions.size = skeletons.size := by simp [skeletons]
      dsimp only [fns1]
      rw [Array.getElem_push_lt (by simp [skeletons])]
      simp [hEqS]
    have hBodyPFns1 : (fns1[m.functions.size]'(by simp [fns1, skeletons]; omega)).body = probe1.body :=
      congrArg Function.body hAtPFns1
    have hRt1Eq : Fir.Wasm.collectRuntimeOps fns1 = m.runtimeOperations.filter (· != .getTag) := by
      refine collectRuntimeOps_plan1_eq m fns1 (· != .getTag) (by simp [fns1, skeletons]) ?_ ?_ ?_ ?_ hSt0.mRtNodup
      · intro i h1 h2
        have h1' : i < (skeletons.push probe1).size := by simp [skeletons]; omega
        have h1'' : i < skeletons.size := by simpa [skeletons] using h1
        have hAtI : fns1[i] = skeletons[i] := by
          dsimp only [fns1]; rw [Array.getElem_push_lt h1', Array.getElem_push_lt h1'']
        rw [hAtI]; simp [skeletons]
      · rw [hBodyPFns1]; exact hProbe1Len
      · intro idx h1 h2
        have h2' : idx < probe1.body.length := by rw [← hBodyPFns1]; exact h2
        have hBlkAt : (fns1[m.functions.size]'(by simp [fns1, skeletons]; omega)).body[idx]'h2 =
            .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then
                rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
              else [.call (.runtime m.runtimeOperations[idx])]) := by
          simpa [hBodyPFns1] using hProbe1Idx idx h1 h2'
        refine ⟨_, hBlkAt, fun hK => ?_, fun hK => ?_⟩
        · have hF : (m.runtimeOperations[idx] == .getTag) = false := by simpa [bne] using hK
          simp [hF]
        · have hT : (m.runtimeOperations[idx] == .getTag) = true := by
            cases hb : (m.runtimeOperations[idx] == .getTag); simp [bne, hb] at hK; rfl
          simp only [hT, ↓reduceIte]; exact hGTBodyProps.2.2
      · intro i hi hGe op ⟨x, hx, hX⟩
        have hIEq : i = (skeletons.push probe1).size := by simp [fns1, skeletons] at hi ⊢; omega
        have hAt : fns1[i] = ResidentRuntime.getTagFunction := by
          have : fns1[i] = fns1[(skeletons.push probe1).size]'(by simp [fns1]) := by congr 1
          rw [this]; dsimp only [fns1]; exact Array.getElem_push_eq
        rw [hAt] at hx
        exact absurd hX (noRuntimeOp_not_hasRuntimeOp x (hGTFnNoRt x hx) op)
    have hExtEmp : pm0.imports.filter (·.operation?.isNone) = #[] := by
      rw [hSt0.importsEq]; exact runtimeImports_filter_none _
    let rt1 := m.runtimeOperations.filter (· != .getTag)
    let pm1 : Fir.Wasm.Module := {
      pm0 with
      imports := rt1.mapIdx runtimeImport
      functions := fns1
      exports := Fir.Wasm.addUnique pm0.exports ResidentRuntime.getTagName
      runtimeOperations := rt1
      memory := some ResidentRuntime.residentMemory }
    have hExt1 : pm1.functions.extract (m.functions.size + 1) pm1.functions.size =
        #[ResidentRuntime.getTagFunction] := by
      have hSzS : (skeletons.push probe1).size = m.functions.size + 1 := by simp [skeletons]
      change ((skeletons.push probe1).push ResidentRuntime.getTagFunction).extract (m.functions.size + 1) _ = _
      rw [← hSzS]
      apply Array.ext (by simp [pm1, fns1, skeletons])
      intro i h1 h2
      have hi0 : i = 0 := by simp at h2; omega
      subst hi0; simp only [Array.getElem_extract, Nat.add_zero]
      exact Array.getElem_push_eq
    refine ⟨pm1, ?_, ?_⟩
    · rw [hCSVal]; dsimp only
      rw [hMapM]; dsimp only
      unfold rrInternalizeOpUnchecked
      simp only [hRewHasGT, Bool.false_eq_true, ↓reduceIte,
        hFreshGT.1, Bind.bind, Except.bind]
      rcases hSt0.memoryShape.1 with hMemN | hMemR
      · simp only [hMemN, pure, Except.pure, hSkelRew]
        dsimp only [probe1] at hFindGTNone
        rw [hFindGTNone]; dsimp only
        simp [pm1, fns1, probe1, rt1, hRt1Eq, hExtEmp]
      · have hRefl : (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true := by decide
        simp only [hMemR, hRefl, ↓reduceIte, pure, Except.pure, hSkelRew]
        dsimp only [probe1] at hFindGTNone
        rw [hFindGTNone]; dsimp only
        simp [pm1, fns1, probe1, rt1, hRt1Eq, hExtEmp]
    · have hExpNd1 : firstDuplicateIndexed? pm1.exports = none :=
        firstDuplicateIndexed?_none_of_nodup_poly _ (addUnique_nodup _ _ (firstDuplicateIndexed?_none_nodup _ hSt0.exportsOk.1))
      refine {
        prefixSizeLe := by simp [pm1, fns1, skeletons]
        skeletonsKept := fun i h1 h2 => by
          have h1' : i < (skeletons.push probe1).size := by simp [skeletons]; omega
          have h1'' : i < skeletons.size := by simpa [skeletons] using h1
          simp [pm1, fns1, Array.getElem_push_lt h1', Array.getElem_push_lt h1'', skeletons]
        probeKept := by
          have hP1 : m.functions.size < pm1.functions.size := by simp [pm1, fns1, skeletons]; omega
          refine ⟨hP1, by simp only [pm1]; rw [hAtPFns1], by simp only [pm1]; rw [hBodyPFns1]; exact hProbe1Len, fun idx h1 h2 => ?_⟩
          have h2' : idx < probe1.body.length := by simp only [pm1] at h2; rw [← hBodyPFns1]; exact h2
          have hBlk1 : pm1.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then
                rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
              else [.call (.runtime m.runtimeOperations[idx])]) := by
            simp only [pm1, hBodyPFns1]; exact hProbe1Idx idx h1 h2'
          cases hE : (m.runtimeOperations[idx] == .getTag) with
          | false =>
              simp only [hE, Bool.false_eq_true, ↓reduceIte] at hBlk1
              refine ⟨[.call (.runtime m.runtimeOperations[idx])], hBlk1,
                by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
                by simp only [NoCacheGlobalAccessInInstrs, and_self],
                fun op' ⟨k, hk, hK⟩ => by
                  simp only [List.mem_singleton] at hk; subst hk; simp only [HasRuntimeOpInstr] at hK; subst hK
                  refine ⟨rfl, ?_⟩
                  simp only [pm1, rt1, Array.toList_filter, List.mem_filter, bne, hE, Bool.not_false]
                  exact ⟨Array.getElem_mem_toList h1, trivial⟩,
                Or.inl rfl⟩
          | true =>
              have hOpGT : m.runtimeOperations[idx] = .getTag := beq_iff_eq.mp hE
              simp only [hE, ↓reduceIte] at hBlk1
              refine ⟨rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName),
                hBlk1, hGTBodyProps.1, hGTBodyProps.2.1,
                fun op' ⟨k, hk, hK⟩ => absurd hK (noRuntimeOp_not_hasRuntimeOp k (hGTBodyProps.2.2 k hk) op'),
                Or.inr ⟨by simp [pm1, rt1, hOpGT, Array.toList_filter], fun fn' res hNewS _ hMemR _ hGTLoc => by
                  rw [hOpGT]
                  have ⟨hObj, hRes⟩ := hGTLoc hOpGT
                  have hCall := hNewS ResidentRuntime.getTagFunction (by rw [hExt1]; simp)
                  exact stackPolymorphicFor_getTag_inline (validationContext res.checkIndex res fn')
                    (hMemR rfl) hObj hRes (by simpa [validationContext, CheckContext.callSignature?, ResidentRuntime.getTagFunction, Function.signature, RuntimeOp.signature] using hCall)⟩⟩
        newFnsNodup := by rw [hExt1]; simp
        newFnsMeta := fun nf hnf => by
          rw [hExt1] at hnf; simp only [List.mem_singleton] at hnf; subst hnf
          refine ⟨by rw [show ResidentRuntime.getTagFunction.name = ResidentRuntime.getTagName from rfl, coreFamilyOfName_getTag]; omega,
            by rw [show ResidentRuntime.getTagFunction.name = ResidentRuntime.getTagName from rfl, coreFamilyOfName_getTag]; omega,
            noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
            fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hGTFnNoRt i hi) op)⟩
        newFnsValid := fun res _ _ _ hMemR _ nf hnf => by
          rw [hExt1] at hnf; simp only [List.mem_singleton] at hnf; subst hnf
          exact validateFunction_getTag res (hMemR rfl)
        importsEq := rfl
        mRtNodup := hSt0.mRtNodup
        rtOpsEq := by
          rw [plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
          simp only [pm1, rt1]
          congr 1; funext op; simp [plan1Keep]
        rtOpsInProbe := fun op hOp _ => by
          simp only [pm1, rt1, Array.toList_filter, List.mem_filter] at hOp
          obtain ⟨idx, h1, hOpEq⟩ := List.mem_iff_getElem.mp hOp.1
          have hP1 : m.functions.size < pm1.functions.size := by simp [pm1, fns1, skeletons]; omega
          have h2 : idx < pm1.functions[m.functions.size].body.length := by simp only [pm1]; rw [hBodyPFns1, hProbe1Len]; exact h1
          have hBlk1 : pm1.functions[m.functions.size].body[idx] = .block (rlRewriteProbeLabel idx)
              (if m.runtimeOperations[idx] == .getTag then
                rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)
              else [.call (.runtime m.runtimeOperations[idx])]) := by
            simp only [pm1, hBodyPFns1]; exact hProbe1Idx idx h1 (by rw [hProbe1Len]; exact h1)
          have hF : (m.runtimeOperations[idx] == .getTag) = false := by
            have hEqA : m.runtimeOperations[idx] = op := by simpa using hOpEq
            rw [hEqA]; simpa [bne] using hOp.2
          simp only [hF, Bool.false_eq_true, ↓reduceIte] at hBlk1
          have hOpEq' : m.runtimeOperations[idx] = op := by simpa using hOpEq
          rw [hOpEq'] at hBlk1
          exact ⟨idx, h1, hP1, h2, hOpEq', hBlk1⟩
        hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
        exportsOk := ⟨hExpNd1, fun e he => by
          rw [show pm1.exports = Fir.Wasm.addUnique pm0.exports ResidentRuntime.getTagName from rfl, addUnique_mem_iff] at he
          rcases he with hOld | rfl
          · exact Or.inl (by rw [hPm0Eq] at hOld; exact hOld)
          · right; rw [hExt1]; simp [ResidentRuntime.getTagFunction]⟩
        initializersSame := hSt0.initializersSame
        closureDispatchSame := hSt0.closureDispatchSame
        closureDescriptorsSame := hSt0.closureDescriptorsSame
        dataSegmentsSame := hSt0.dataSegmentsSame
        globalsExtend := hSt0.globalsExtend
        memoryShape := ⟨Or.inr rfl, fun _ => rfl, (fun h => by cases h), fun h => by omega⟩
        allocatorPresent := fun h => by omega
        closureGlobalsPresent := fun h => by omega
      }
  · simp only [hGT, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure]
    refine ⟨pm0, rfl, {
      hSt0 with
      newFnsMeta := fun nf hnf =>
        let ⟨h1, h2, h3, h4⟩ := hSt0.newFnsMeta nf hnf
        ⟨h1, by omega, h3, fun op hHas => let ⟨hA, _, hC⟩ := h4 op hHas; ⟨hA, by omega, hC⟩⟩
      rtOpsEq := by
        rw [hSt0.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)),
            plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
        apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
        have hGo : ∀ (l : List RuntimeOp), (∀ op ∈ l, op ≠ .getTag) →
            l.filter (plan1Keep 0) = l.filter (plan1Keep 1) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hNe
              have hNeA : (a != .getTag) = true := by
                simp [bne, hNe a List.mem_cons_self]
              simp only [List.filter_cons, plan1Keep, hNeA]
              simp [ih (fun y hy => hNe y (List.mem_cons_of_mem _ hy))]
        exact hGo m.runtimeOperations.toList (fun op hOp hEq => by
          subst hEq; exact hGT ((array_contains_iff_mem m.runtimeOperations .getTag).mpr hOp))
      hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
      memoryShape := ⟨hSt0.memoryShape.1, hSt0.memoryShape.2.1, hSt0.memoryShape.2.2.1, fun h => by omega⟩
      allocatorPresent := fun h => by omega
      closureGlobalsPresent := fun h => by omega
    }⟩

end Fir.Compiler.LinkCoverageGeneral
