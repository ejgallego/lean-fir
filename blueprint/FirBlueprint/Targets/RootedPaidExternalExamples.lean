import FirBlueprint.Targets.RootedPaidExternal
import FirBlueprint.Targets.RootedExternalBinding
import FirBlueprint.Targets.TaggedCallsPromotion
import FirBlueprint.Targets.EffectfulNamedReturn
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.NamedFrame
import FirTalos.ConcreteSupportedPipeline

/-! Two structurally distinct real consumers of `Rooted.paidExternalAdvance`:

1. **Positive-cost promoted `Nat.add 2147483647 + 1` (charge `40`, both operands
   immediate)** on `TaggedCalls.program .plus`:
   - `promotedNatAdd_paidExternal_step` retains the direct `paidExternalAdvance`
     step check (`40` fits `40 ≤ 40`, consumes `reserve = 40` into `0`, moves
     `heapCursor` from `1024` to `1064`, while `39` fails `¬ (40 ≤ 39)`);
   - `promotedNatAdd_paidExternal_export` consumes the general returning-path
     export combinator `returningExternalLet_return_export_wide` (via
     `returningExternalLet_return_export` + `paidExternalAdvance_of_returning` +
     `ExternalSite.currentRows` + `ExternalSite.Rows.returning` +
     `paidExternalAdvance_of_rows` + `focus_return_local_compatible` +
     `returnFocus` + `terminalExport_of_rootedYield`), dropping `TaggedCalls.site`
     and `localEq` while preserving exact fuel threshold `6`, `40`/`39` boundary,
     cursor `1064`, and arbitrary caller stack suffixes.

2. **Effectful world-mutating `tick` (`EffectfulNamedReturn.effectProgram`)**:
   - `counter_paidExternalHandler` satisfies `PaidExternalHandler` at zero cost
     via `PaidResponseAt.ofNonAllocating` and `EffectfulNamedReturn.counter_response_refines`;
   - `shifted_fails_paidExternalHandler` refutes `PaidExternalHandler` on
     `shiftedConcreteImpl` for every payable price and `extra`;
   - `tick_paidExternal_step` retains the arbitrary-tail single-step lemma via
     `paidExternalAdvance_of_rows` + `rows_directional_of_signature`;
   - `effectProgram_body_returning_via_paidExternal` and
     `effectProgram_returning_via_paidExternal` provide parametric two-call
     returning-path consumers (arbitrary `impl`, installed handler, `price` with
     `c1 + c2 ≤ reserve`, and `extra`) chaining `returningExternalLet_then_wide`
     (call 1) → `paidExternalAdvance_of_returning_wide` (call 2) →
     `focus_return_local_compatible` + `returnFocus`;
   - `counter_effectful_via_paidExternal_of_layout` specializes
     `effectProgram_returning_via_paidExternal` from an independent pure-source
     8-step evaluation, omitting `rt.globals = []` via
     `empty_globals_of_empty_layout`, dropping both `tick_paidExternal_step` calls
     and manual `cases` splicing, and retaining exact `world = rt.world + 2`,
     **literal concrete trace prefix equality**, unchanged cursor, fuel threshold
     `9`, and arbitrary caller stack suffixes;
   - `counter_effectful_via_paidExternal` delegates to
     `counter_effectful_via_paidExternal_of_layout`, and
     `EffectfulNamedReturn.counter_effectful_invocation` is retained untouched.

3. **Returning-path negative controls and checked domain separations**:
   - `staging_does_not_imply_returning_or_responds` inhabits `Focus` and
     `ExternalSite.Rows` (`directional = true`) on `effectProgram` with
     `rejectExternals`, proving step-1 staging + `.external` boundary while
     refuting `Responds`, `Advances`, `Shaped`, and returning `ExecEvaluates`;
   - `DirectionalCounterexample.coarseTObject_to_preciseObject_refutes_dropping_dir`
     constructs a compiled export, inhabited `Focus` at `initialStore`,
     `PaidExternalHandler`, 4-step returning source run, and actual
     `ExternalSite.Rows` (`raw = emitted = #[.tobject]`, `params = #[.object]`,
     `declared = result = .uint64`, `directional = false`), refuting
     `SemanticValuesAtAbi`, `ConcreteExternalRequestRel`, and `ExternalCallShape`;
   - `concreteRuntimeRel_not_implies_addressSpaceBudget_zero`,
     `overLimitCursor_direct_but_no_paid_or_focus`, `dirtyFailure_direct_but_no_focus`,
     `unusedGlobal_direct_but_no_focus`, and
     `witnessChoice_fixed_witness_tables_disagree` are retained intact. -/

set_option autoImplicit false

open private validationExternals from Fir.Validation.LCNF

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.Rooted

namespace FirBlueprint.Targets.RootedPaidExternalExamples

/-! ### Client 1: Positive-cost promoted `Nat.add 2147483647 + 1` (charge 40 vs 39) -/

/-- Exact `paidExternalAdvance` step on the promoted `Nat.add 2147483647 + 1`
call in `TaggedCalls.program .plus`, reusing the existing compiled export,
immediate-operand entry preparation (`heapCursor = 1024`), `TaggedCalls.site`,
and `TaggedCalls.charge` (`40`), consuming `reserve = 40` into `0` at the
continuation `Focus`, and proving exact cursor displacement `1024 + 40 = 1064`. -/
theorem promotedNatAdd_paidExternal_step :
    ∃ sym target hosts ctx fn,
      lowerSupported (TaggedCalls.program .plus) = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ∃ (_row : TaggedCalls.Row .plus ctx sym fn target)
        (spec : TaggedCalls.Export .plus ctx sym fn target hosts),
        let start := initialStore sym target.wasmModule (TaggedCalls.handler .plus)
        let entryCode := TaggedCalls.code .plus
        let env0 := TaggedCalls.inputs 2147483647 1
        let afterRt := TaggedCalls.final .plus 2147483647 1 {}
        let outVal := TaggedCalls.output .plus 2147483647 1 {}
        let resumed := sourceCodeState ctx afterRt
          (Fir.LeanIR.Impure.bind env0 TaggedCalls.out outVal) (.return TaggedCalls.out)
        ∃ middle heap l r w,
          let st := replaceHeap start heap
          let physical := concreteStructuredFunctionEntry spec.targetFunction st
            (TaggedCalls.params l r)
          allocateNatural start.host.runtime.heap 2147483647 = .ok (middle, l) ∧
          allocateNatural middle 1 = .ok (heap, r) ∧
          heap.heapCursor = 1024 ∧
          LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 40 {} env0
            st w (TaggedCalls.params l r) ∧
          LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 39 {} env0
            st w (TaggedCalls.params l r) ∧
          (TaggedCalls.result .plus 2147483647 1).cost = 40 ∧
          ¬ ((TaggedCalls.result .plus 2147483647 1).cost ≤ 39) ∧
          ExecSteps (TaggedCalls.implementation .plus) 3
            (sourceCodeState ctx {} env0 entryCode) resumed ∧
          ∃ prefixLength last,
            FinitePath (StructuredWasmStep target.wasmModule hosts.env)
              (prefixLength + 1 + 1) physical last ∧
            Focus spec.toConcreteSupportedFunction (TaggedCalls.implementation .plus)
              resumed (.return TaggedCalls.out) 0 last ∧
            last.store.host.externals = st.host.externals ∧
            last.store.host.runtime.heap.heapCursor = 1064 := by
  obtain ⟨sym, target, hosts, ctx, fn, low, valid, ad, res, row, spec, same, _root, localEq⟩ :=
    TaggedCalls.compiled .plus
  have ha : 2147483647 ≤ 4294967295 := by decide
  have hb : 1 ≤ 4294967295 := by decide
  obtain ⟨middle, heap, l, r, w, first, second, cursor, _hl, _hr, ready⟩ :=
    TaggedCalls.prepare row spec same ha hb
  have atBase : heap.heapCursor = 1024 := cursor
  have hCost : (TaggedCalls.result .plus 2147483647 1).cost = 40 := by
    rw [TaggedCalls.charge .plus ha hb]
    rfl
  have hPrice40 : TaggedCalls.price (TaggedCalls.answer .plus 2147483647 1) = 40 := rfl
  let st := replaceHeap (initialStore sym target.wasmModule (TaggedCalls.handler .plus)) heap
  have ready40 : LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 40 {}
      (TaggedCalls.inputs 2147483647 1) st w (TaggedCalls.params l r) := by
    simpa only [hPrice40] using ready
  have ready39 : LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 39 {}
      (TaggedCalls.inputs 2147483647 1) st w (TaggedCalls.params l r) := by
    refine (NumericBody.reprice spec ready40).mpr ?_
    change heap.heapCursor + 39 ≤ wordModulus
    rw [atBase]
    decide
  have aligned : Focus spec.toConcreteSupportedFunction (TaggedCalls.implementation .plus)
      (sourceCodeState ctx {} (TaggedCalls.inputs 2147483647 1) (TaggedCalls.code .plus))
      (TaggedCalls.code .plus) 40
      (concreteStructuredFunctionEntry spec.targetFunction st (TaggedCalls.params l r)) :=
    focus (spec.validatedCodeRoot row.contextCaches ready40.2)
      (spec.validatedCodeRoot_rootResult row.contextCaches ready40.2)
  obtain ⟨hKind, hCallImpl, _⟩ := TaggedCalls.response .plus {} ha hb
  obtain ⟨site, hSiteKind, hSiteResp, _⟩ :=
    TaggedCalls.site spec.contextProgram localEq hKind hCallImpl
  have hPure := ready40.2.cacheFrame.1.1.2
  have hFits : (TaggedCalls.result .plus 2147483647 1).cost ≤ 40 := by omega
  have hAdv := paidExternalAdvance
    (extra := fun _ crt cResp =>
      cResp.heap.heapCursor = crt.heap.heapCursor + (TaggedCalls.result .plus 2147483647 1).cost)
    (cost := (TaggedCalls.result .plus 2147483647 1).cost)
    site
    (by
      rw [hSiteResp]
      exact PaidResponseAt.ofPureShape hPure.1 hPure.2.1 hPure.2.2 hSiteKind)
    hFits aligned
  obtain ⟨hSrc, len, last, cReq, cResp, hPath, hNext, hExt, _, _, _, _, hRtAfter, _, hCur⟩ := hAdv
  have hZero : 40 - (TaggedCalls.result .plus 2147483647 1).cost = 0 := by omega
  rw [hZero] at hNext
  have hCur1064 : last.store.host.runtime.heap.heapCursor = 1064 := by
    rw [hRtAfter]
    change cResp.heap.heapCursor = 1064
    rw [hCur]
    change heap.heapCursor + (TaggedCalls.result .plus 2147483647 1).cost = 1064
    rw [atBase, hCost]
  refine ⟨sym, target, hosts, ctx, fn, low, valid, ad, res, row, spec,
    middle, heap, l, r, w, first, second, atBase, ready40, ready39, hCost, by omega,
    hSrc, len, last, hPath, hNext, hExt, hCur1064⟩

/-- Full named export execution for promoted `Nat.add 2147483647 + 1` (charge 40)
assembled through the general returning-path external binding consumer
`returningExternalLet_return_export_wide` (consuming `ExternalSite.currentRows`,
`ExternalSite.Rows.returning`, `PaidExternalHandler`, `paidExternalAdvance_of_rows`,
`returnFocus`, and `terminalExport_of_rootedYield`) +
`NamedEvidence.namedReturn_of_bodyTrace`, dropping `TaggedCalls.site`, `localEq`,
and manual `cases` trace-splicing while preserving exact fuel threshold `6`
(`5 → .outOfFuel`), the `40`/`39` reserve boundary, and arbitrary caller stack
suffix preservation with exact final cursor `1064`. -/
theorem promotedNatAdd_paidExternal_export :
    ∃ sym target hosts ctx fn,
      lowerSupported (TaggedCalls.program .plus) = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ∃ spec : TaggedCalls.Export .plus ctx sym fn target hosts,
        let start := initialStore sym target.wasmModule (TaggedCalls.handler .plus)
        let args := #[TaggedCalls.input 2147483647, TaggedCalls.input 1]
        ∃ middle heap l r w src,
          let st := replaceHeap start heap
          allocateNatural start.host.runtime.heap 2147483647 = .ok (middle, l) ∧
          allocateNatural middle 1 = .ok (heap, r) ∧
          heap.heapCursor = 1024 ∧
          LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 40 {}
            (TaggedCalls.inputs 2147483647 1) st w (TaggedCalls.params l r) ∧
          LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 39 {}
            (TaggedCalls.inputs 2147483647 1) st w (TaggedCalls.params l r) ∧
          (TaggedCalls.result .plus 2147483647 1).cost = 40 ∧
          ¬ ((TaggedCalls.result .plus 2147483647 1).cost ≤ 39) ∧
          runProgram 5 validationExternals (TaggedCalls.program .plus)
            TaggedCalls.name args {} = .outOfFuel src ∧
          src.runtime = TaggedCalls.final .plus 2147483647 1 {} ∧
          src.frames = [] ∧
          (∀ fuel obs,
            runProgram fuel validationExternals (TaggedCalls.program .plus)
              TaggedCalls.name args {} = .done obs ↔
              6 ≤ fuel ∧ obs = TaggedCalls.expected .plus 2147483647 1 {}) ∧
          ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule
            TaggedCalls.name.toString st (TaggedCalls.params l r ++ tail)
            (fun last vs =>
              RefinedReturnPost src.runtime (TaggedCalls.output .plus 2147483647 1 {})
                .tobject tail last vs ∧
              last.host.runtime.heap.heapCursor = 1064) := by
  obtain ⟨sym, target, hosts, ctx, fn, low, valid, ad, res, row, spec, same, root, _localEq⟩ :=
    TaggedCalls.compiled .plus
  have ha : 2147483647 ≤ 4294967295 := by decide
  have hb : 1 ≤ 4294967295 := by decide
  obtain ⟨middle, heap, l, r, w, first, second, cursor, _hl, _hr, ready⟩ :=
    TaggedCalls.prepare row spec same ha hb
  have atBase : heap.heapCursor = 1024 := cursor
  have hCost : (TaggedCalls.result .plus 2147483647 1).cost = 40 := by
    rw [TaggedCalls.charge .plus ha hb]
    rfl
  have hPrice40 : TaggedCalls.price (TaggedCalls.answer .plus 2147483647 1) = 40 := rfl
  let st := replaceHeap (initialStore sym target.wasmModule (TaggedCalls.handler .plus)) heap
  have ready40 : LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 40 {}
      (TaggedCalls.inputs 2147483647 1) st w (TaggedCalls.params l r) := by
    simpa only [hPrice40] using ready
  have ready39 : LCNFEntryCondition spec (TaggedCalls.implementation .plus) [] 39 {}
      (TaggedCalls.inputs 2147483647 1) st w (TaggedCalls.params l r) := by
    refine (NumericBody.reprice spec ready40).mpr ?_
    change heap.heapCursor + 39 ≤ wordModulus
    rw [atBase]
    decide
  have aligned := focus (spec.validatedCodeRoot row.contextCaches ready40.2)
    (spec.validatedCodeRoot_rootResult row.contextCaches ready40.2)
  -- Independent pure-source 4-step returning body run (no Wasm, no `ExternalCallShape`).
  obtain ⟨hKind0, hCall0, _⟩ := TaggedCalls.response .plus {} ha hb
  let env0 := TaggedCalls.inputs 2147483647 1
  let req0 := declarationExternalRequest (TaggedCalls.foreign .plus)
    #[TaggedCalls.input 2147483647, TaggedCalls.input 1]
  let sResp0 := (TaggedCalls.result .plus 2147483647 1).response {}
  have hReq0Eq : req0 = TaggedCalls.request .plus 2147483647 1 := rfl
  have hRead0 : evalArgs env0 (TaggedCalls.args .plus) =
      .ok #[TaggedCalls.input 2147483647, TaggedCalls.input 1] := by
    simp [env0, TaggedCalls.inputs, TaggedCalls.args, TaggedCalls.operands, evalArgs, evalArg,
      lookup, Fir.LeanIR.Impure.bind, TaggedCalls.x, TaggedCalls.y,
      Bind.bind, Except.bind, pure, Except.pure]
  have hFound : ctx.program.findDecl? (TaggedCalls.symbol .plus) = some (TaggedCalls.foreign .plus) := by
    rw [spec.contextProgram]; rfl
  have hCall0' : (TaggedCalls.implementation .plus).call req0 {} = .ok sResp0 := by
    simpa only [hReq0Eq] using hCall0
  let s0 := sourceCodeState ctx {} env0 (TaggedCalls.code .plus)
  let s1 := ExternalSite.staged s0 (TaggedCalls.binder .plus) (.return TaggedCalls.out)
    (TaggedCalls.symbol .plus) #[TaggedCalls.input 2147483647, TaggedCalls.input 1]
  have hStep1 : executeStep (TaggedCalls.implementation .plus) s0 = .next s1 :=
    ExternalSite.stage rfl rfl hRead0
  obtain ⟨envCallee, hBind⟩ := bindParams_exists_of_size_eq
    (TaggedCalls.foreign .plus).params #[TaggedCalls.input 2147483647, TaggedCalls.input 1] rfl
  let waiting0 : MachineState :=
    { s1 with env := envCallee, joins := [] }
  have hCore1 : coreStep s1 = .external req0 waiting0 := by
    have hParamsSize : (TaggedCalls.foreign .plus).params.size = 2 := rfl
    have hVal : (TaggedCalls.foreign .plus).value = .extern { entries := [] } := rfl
    have hName : (TaggedCalls.foreign .plus).name = TaggedCalls.symbol .plus := rfl
    simp [s1, waiting0, ExternalSite.staged, pushBindFrame, s0, sourceCodeState,
      coreStep, invokeDecl, hFound, hBind, hParamsSize, hVal, hName, req0,
      declarationExternalRequest]
  have hStep2 : executeStep (TaggedCalls.implementation .plus) s1 =
      .next (resumeExternal req0 waiting0 sResp0) := by
    have hWaitRt0 : waiting0.runtime = {} := rfl
    simp [executeStep, hCore1, hWaitRt0, hCall0']
  let afterRt := semanticExternalRuntimeAfter req0 {} sResp0
  let resumed := sourceCodeState ctx afterRt
    (Fir.LeanIR.Impure.bind env0 TaggedCalls.out sResp0.value) (.return TaggedCalls.out)
  have hStep3 : executeStep (TaggedCalls.implementation .plus)
      (resumeExternal req0 waiting0 sResp0) = .next resumed := by
    simp [executeStep, coreStep, resumeExternal, MachineState.withValue,
      waiting0, s1, ExternalSite.staged, pushBindFrame, s0, sourceCodeState,
      resumed, afterRt, semanticExternalRuntimeAfter, TaggedCalls.binder, semanticExternalEvent]
  let src0 : MachineState :=
    { resumed with control := .yielded sResp0.value }
  have hStep4 : executeStep (TaggedCalls.implementation .plus) resumed = .next src0 := by
    simp [executeStep, coreStep, resumed, sourceCodeState, lookupValue, lookup,
      Fir.LeanIR.Impure.bind, src0]
  have hSrc4 : ExecSteps (TaggedCalls.implementation .plus) 4 s0 src0 :=
    .step hStep1 (.step hStep2 (.step hStep3 (.step hStep4 (.refl _))))
  have hDone0 : executeStep (TaggedCalls.implementation .plus) src0 =
      .done (ReturnedObservation afterRt sResp0.value) := by
    simp [executeStep, coreStep, src0, resumed, sourceCodeState, observe, ReturnedObservation]
  -- Handler law via `PaidResponseAt.ofPureShape` over all runtimes/reserves at `(2147483647, 1)`.
  have hPure := ready40.2.cacheFrame.1.1.2
  have hHandler : PaidExternalHandler
      (fun req kind => req = TaggedCalls.request .plus 2147483647 1 ∧ kind = .tobject)
      st.host.externals (TaggedCalls.implementation .plus)
      (fun _ _ _ => 40)
      (fun _ crt cResp => cResp.heap.heapCursor = crt.heap.heapCursor + 40) := by
    intro req kind rt sResp reserve ⟨hReqEq, hKindEq⟩ crt w' cReq hRt hReq hReqKind hCall hBudget hFits
    obtain ⟨hK, hOk, _⟩ := TaggedCalls.response .plus rt ha hb
    have hRespEq : sResp = (TaggedCalls.result .plus 2147483647 1).response rt :=
      Except.ok.inj ((hReqEq ▸ hCall).symm.trans hOk)
    subst hRespEq
    have hLaw : PaidResponseAt req kind st.host.externals (TaggedCalls.implementation .plus) rt
        ((TaggedCalls.result .plus 2147483647 1).response rt) reserve
        (TaggedCalls.result .plus 2147483647 1).cost
        (fun _ crt cResp =>
          cResp.heap.heapCursor = crt.heap.heapCursor + (TaggedCalls.result .plus 2147483647 1).cost) :=
      PaidResponseAt.ofPureShape hPure.1 hPure.2.1 hPure.2.2 (hKindEq.trans hK.symm)
    simpa only [hCost] using hLaw hRt hReq hReqKind hCall hBudget (hCost ▸ hFits)
  have hSig : ExternalTypes.signature
      { params := (TaggedCalls.foreign .plus).params.map (·.type)
        result := (TaggedCalls.foreign .plus).type } =
      .ok { params := #[.tobject, .tobject], results := #[.tobject] } := by cbv
  -- Consume `returningExternalLet_return_export_wide` directly (no `TaggedCalls.site`, no `localEq`).
  obtain ⟨vs, resp, _hRead', _hCall', hRetValEq, _hObsEq, hFinalRtEq, _, _, _, hEmptyExport⟩ :=
    returningExternalLet_return_export_wide
      (spec := spec) (decl := TaggedCalls.binder .plus)
      (admits := fun req kind => req = TaggedCalls.request .plus 2147483647 1 ∧ kind = .tobject)
      (price := fun _ _ _ => 40)
      (extra := fun _ crt cResp => cResp.heap.heapCursor = crt.heap.heapCursor + 40)
      (storePost := fun finalSt => finalSt.host.runtime.heap.heapCursor = 1064)
      ready40.1 rfl hFound ⟨_, rfl⟩ rfl hSig rfl
      ⟨by simp, by simp⟩ (by rw [root]; exact ⟨by simp, by simp⟩)
      hSrc4 hDone0 rfl hHandler
      (fun vs' _ hR _ _ => by
        have hVsEq := Except.ok.inj (hR.symm.trans hRead0)
        subst hVsEq
        exact ⟨rfl, rfl⟩)
      (fun _ _ _ _ _ => Nat.le_refl 40)
      aligned
      (fun _ _ cReq cResp lastSt _ _ _ _ _ _ hRtEq _ hCur => by
        rw [hRtEq]
        change cResp.heap.heapCursor = 1064
        rw [hCur]
        change heap.heapCursor + 40 = 1064
        rw [atBase])
  rw [← hFinalRtEq, ← hRetValEq] at hEmptyExport
  have hStart : executeStep validationExternals
      (initialState (TaggedCalls.program .plus) TaggedCalls.name
        #[TaggedCalls.input 2147483647, TaggedCalls.input 1] {}) =
      .next s0 := by
    simp only [s0, sourceCodeState, spec.contextProgram]
    rfl
  have hAfterEq : afterRt = TaggedCalls.final .plus 2147483647 1 {} := by
    change semanticExternalRuntimeAfter req0 {} sResp0 =
      semanticExternalRuntimeAfter (TaggedCalls.request .plus 2147483647 1) {} sResp0
    rw [hReq0Eq]
  have hValEq : sResp0.value = TaggedCalls.output .plus 2147483647 1 {} := rfl
  obtain ⟨_, hSteps5, _, _, hEmpty, _, hRuns, hExported⟩ :=
    namedReturn_of_bodyTrace hStart (TaggedCalls.included .plus) hSrc4 hDone0
      (show (ReturnedObservation afterRt sResp0.value).outcome = .returned sResp0.value from rfl)
      spec.exported spec.notImport spec.targetFunctionFound ready40.1 hEmptyExport
  rw [root, hValEq] at hExported
  rw [hAfterEq, hValEq] at hRuns
  refine ⟨sym, target, hosts, ctx, fn, low, valid, ad, res, spec,
    middle, heap, l, r, w, src0, first, second, atBase, ready40, ready39, hCost, by omega,
    SourceFuel.exhausted_iff.mpr hSteps5, hAfterEq, hEmpty, hRuns, hExported⟩

/-- Under-pricing negative control for Client 1: `PaidExternalHandler` rejects
charging `39` bytes for the `40`-byte promoted `Nat.add 2147483647 + 1` call
(for any postcondition `extra`), because at the attainable `wordModulus - 40`
frontier (`reserve = 40`) the allocator moves `heapCursor` to `wordModulus`,
falsifying `AddressSpaceBudget (40 - 39)`. -/
theorem promotedNatAdd_underpriced_fails_handler
    (extra : ConcreteExternalRequest → ConcreteRuntimeState → ConcreteExternalResponse → Prop) :
    ¬ PaidExternalHandler
      (fun req kind => req = TaggedCalls.request .plus 2147483647 1 ∧ kind = .tobject)
      (TaggedCalls.handler .plus) (TaggedCalls.implementation .plus)
      (fun _ _ _ => 39) extra := by
  intro hLaw
  obtain ⟨sym, target, hosts, ctx, fn, low, _, ad, res, row, spec, same, _, _⟩ :=
    TaggedCalls.compiled .plus
  have ha : 2147483647 ≤ maxImmediatePayload := by decide
  have hb : 1 ≤ maxImmediatePayload := by decide
  have haNat : 2147483647 ≤ 4294967295 := by decide
  have hbNat : 1 ≤ 4294967295 := by decide
  have entry := MixedArithmetic.prepareAt row spec (TaggedCalls.signature .plus).2.1 rfl
    (TaggedCalls.empty low) same TaggedCalls.promotionFrontiers.1 ha hb
    (TaggedCalls.providerLaws .plus)
  let st := MixedArithmetic.startAt sym target.wasmModule (TaggedCalls.handler .plus)
    (wordModulus - 40)
  let w := NatFragment.Provider.witness sym
  have hRt : ConcreteRuntimeRel st.host.runtime w {} :=
    entry.2.cacheFrame.stateRelated.stateRelated.1
  have hCost : (TaggedCalls.result .plus 2147483647 1).cost = 40 := by
    rw [TaggedCalls.charge .plus haNat hbNat]
    rfl
  obtain ⟨hKind, hCallImpl, _⟩ := TaggedCalls.response .plus {} haNat hbNat
  have hReqRel := TaggedCalls.related .plus (Unpaid.widen w ha) (Unpaid.widen w hb)
  have hCurEq : st.host.runtime.heap.heapCursor = wordModulus - 40 := rfl
  have hBudget40 : st.host.runtime.heap.AddressSpaceBudget 40 := by
    refine ⟨?_, ?_⟩ <;> (rw [hCurEq]; unfold wordModulus; omega)
  have hLaws := TaggedCalls.providerLaws .plus
  obtain ⟨_, cResp1, hcCall1, _, _, _, _, _, hCur1⟩ :=
    PaidResponseAt.ofPureShape
      (req := TaggedCalls.request .plus 2147483647 1) (kind := .tobject)
      (rt := {}) (reserve := 40) hLaws.1 hLaws.2.1 hLaws.2.2 hKind.symm
      hRt hReqRel rfl hCallImpl hBudget40 (by omega)
  obtain ⟨_, cResp2, hcCall2, _, _, _, _, hBudgetRem, _⟩ :=
    hLaw (TaggedCalls.request .plus 2147483647 1) .tobject {}
      ((TaggedCalls.result .plus 2147483647 1).response {}) 40
      ⟨rfl, rfl⟩ hRt hReqRel rfl hCallImpl hBudget40 (by decide)
  have hSameResp : cResp2 = cResp1 := Except.ok.inj (hcCall2.symm.trans hcCall1)
  rw [hSameResp] at hBudgetRem
  have hBound := hBudgetRem.2
  rw [hCur1, hCurEq, hCost] at hBound
  simp [wordModulus] at hBound

/-! ### Client 2: Effectful world-mutating `tick` (`EffectfulNamedReturn.effectProgram`) -/

open EffectfulNamedReturn

/-- Admitted request predicate for `tick : UInt64 → UInt64`. -/
def tickAdmits (req : ExternalRequest) (kind : AbiKind) : Prop :=
  req.name = `tick ∧ req.paramTypes = #[u64Type] ∧ req.resultType = u64Type ∧ kind = .uint64

/-- Handler-proved postcondition for `counterConcreteImpl` on `tick`:
unchanged heap (zero cursor movement), `world` incremented by `1`, and exact
wrapped `UInt64` output `a + UInt64.ofNat crt.world`. -/
def tickExtra (cReq : ConcreteExternalRequest) (crt : ConcreteRuntimeState)
    (cResp : ConcreteExternalResponse) : Prop :=
  cResp.heap = crt.heap ∧
  cResp.world = crt.world + 1 ∧
  ∀ a : UInt64, cReq.args = #[.word64 a] →
    cResp.value = .word64 (a + UInt64.ofNat crt.world)

private theorem tickConcreteRequest_eq_of_rel {w : RefinementWitness}
    {cReq : ConcreteExternalRequest} {arg : UInt64}
    (hName : cReq.name = `tick)
    (hPTypes : cReq.paramTypes = #[u64Type])
    (hRType : cReq.resultType = u64Type)
    (hRKind : cReq.resultKind = .uint64)
    (hRel : ConcreteExternalRequestRel w cReq (tickRequest arg)) :
    cReq = tickConcreteRequest arg := by
  have hCKSize : cReq.paramKinds.size = 1 := by
    have := hRel.paramTypesSize
    rw [hPTypes] at this
    exact this.symm
  have hCASize : cReq.args.size = 1 := by
    simpa [tickRequest] using hRel.argsSize
  cases hReq : cReq with
  | mk nm pTypes rType pKinds rKind args =>
      simp only [hReq] at hName hPTypes hRType hRKind hCKSize hCASize hRel
      subst hName hPTypes hRType hRKind
      cases pKinds with
      | mk kl =>
          cases kl with
          | nil => simp at hCKSize
          | cons k0 kr =>
              cases kr with
              | cons _ _ => simp at hCKSize
              | nil =>
                  cases args with
                  | mk al =>
                      cases al with
                      | nil => simp at hCASize
                      | cons a0 ar =>
                          cases ar with
                          | cons _ _ => simp at hCASize
                          | nil =>
                              have hV : ValueRel w k0 a0 (.scalar (.uint64 arg)) :=
                                hRel.arguments 0 k0 a0 (.scalar (.uint64 arg))
                                  rfl rfl rfl
                              cases hV with
                              | uint64 => rfl

/-- The strictly non-pure world-reading/mutating `counterConcreteImpl` /
`counterSourceImpl` pair satisfies `PaidExternalHandler` at zero cost, reusing
the below-frame response refinement `EffectfulNamedReturn.counter_response_refines`
so that `AddressSpaceBudget` obligations stay purely with clients. -/
theorem counter_paidExternalHandler :
    PaidExternalHandler tickAdmits counterConcreteImpl counterSourceImpl
      (fun _ _ _ => 0) tickExtra := by
  intro req kind rt sResp reserve ⟨hName, hPTypes, hRType, hKindEq⟩
  subst hKindEq
  apply PaidResponseAt.ofNonAllocating
  intro crt w cReq hRt hReq hKind hCall
  have hArgsSize : req.args.size = 1 := by
    have h1 := hReq.paramTypesSize
    rw [hReq.paramTypes, hPTypes] at h1
    have h2 : cReq.paramKinds.size = 1 := by simpa using h1.symm
    have h3 := hReq.paramKindsSize
    simpa [h2] using h3.symm
  cases hArgs : req.args with
  | mk l =>
      cases l with
      | nil => simp [hArgs] at hArgsSize
      | cons v0 rest =>
          cases rest with
          | cons _ _ => simp [hArgs] at hArgsSize
          | nil =>
              cases v0 with
              | scalar sc =>
                  cases sc with
                  | uint64 a =>
                      have hReqEq : req = tickRequest a := by
                        cases req
                        simp only [tickRequest] at hName hPTypes hRType hArgs ⊢
                        simp [hName, hPTypes, hRType, hArgs]
                      have hcReqEq : cReq = tickConcreteRequest a :=
                        tickConcreteRequest_eq_of_rel (hReq.name.trans hName)
                          (hReq.paramTypes.trans hPTypes) (hReq.resultType.trans hRType) hKind
                          (hReqEq ▸ hReq)
                      rw [hReqEq] at hCall
                      obtain ⟨hSResp, hConc, hRespRel⟩ := counter_response_refines hRt hCall
                      refine ⟨{ value := .word64 (a + UInt64.ofNat crt.world)
                                heap := crt.heap
                                world := crt.world + 1 },
                        ?_, rfl, ?_, ?_, hRespRel.world, hRespRel.value, rfl, rfl, ?_⟩
                      · rw [hcReqEq]; exact hConc
                      · simp [hSResp]
                      · simp [hSResp]
                      · intro a' hEq
                        rw [hcReqEq] at hEq
                        have hA : a' = a := by
                          have := congrArg (fun arr => arr[0]?) hEq
                          simp [tickConcreteRequest] at this
                          exact this.symm
                        subst hA
                        rfl
                  | _ => simp [counterSourceImpl, hName, hArgs] at hCall
              | _ => simp [counterSourceImpl, hName, hArgs] at hCall

/-- Negative control: `shiftedConcreteImpl` (which satisfies all three legacy
pure laws vacuously by `EffectfulNamedReturn.pure_laws_do_not_select_tick`)
**fails** `PaidExternalHandler` for `tick` for **any** payable price
(`price ≤ wordModulus - heapBase`) and **any** postcondition `extra`. -/
theorem shifted_fails_paidExternalHandler
    (price : ExternalRequest → RuntimeState → ExternalResponse → Nat)
    (extra : ConcreteExternalRequest → ConcreteRuntimeState → ConcreteExternalResponse → Prop)
    (hPayable :
      price (tickRequest 0) {}
        { value := .scalar (.uint64 0), heap := [], nextLocation := 0, world := 1 } ≤
        wordModulus - heapBase) :
    ¬ PaidExternalHandler tickAdmits shiftedConcreteImpl counterSourceImpl price extra := by
  intro hLaw
  let rt : RuntimeState := {}
  let crt : ConcreteRuntimeState :=
    { heap := MemoryState.initial, globals := ConcreteGlobals.declare [] }
  let w := initialWitness #[] #[]
  let sResp : ExternalResponse :=
    { value := .scalar (.uint64 0), heap := [], nextLocation := 0, world := 1 }
  have hRt : ConcreteRuntimeRel crt w rt := ConcreteRuntimeRel.moduleInitial #[] #[] []
  have hReq : ConcreteExternalRequestRel w (tickConcreteRequest 0) (tickRequest 0) := by
    refine {
      name := rfl, paramTypes := rfl, resultType := rfl,
      paramTypesSize := rfl, paramKindsSize := rfl, argsSize := rfl,
      arguments := ?_ }
    intro idx kind lane val hk hl hv
    cases idx with
    | zero =>
        have hk0 : kind = .uint64 := Option.some.inj (hk.symm.trans rfl)
        have hl0 : lane = .word64 0 := Option.some.inj (hl.symm.trans rfl)
        have hv0 : val = .scalar (.uint64 0) := Option.some.inj (hv.symm.trans rfl)
        subst hk0 hl0 hv0
        exact .uint64
    | succ _ => simp [tickConcreteRequest] at hk
  have hCall : counterSourceImpl.call (tickRequest 0) rt = .ok sResp := rfl
  let p := price (tickRequest 0) rt sResp
  have hBudget : crt.heap.AddressSpaceBudget p := by
    refine ⟨?_, ?_⟩
    · change 0 < heapBase
      decide
    · change heapBase + p ≤ wordModulus
      have hBase : heapBase ≤ wordModulus := by decide
      have hP : p ≤ wordModulus - heapBase := hPayable
      omega
  obtain ⟨w', cResp, hcCall, hRespRel, _, _, _, _, _⟩ :=
    hLaw (tickRequest 0) .uint64 rt sResp p ⟨rfl, rfl, rfl, rfl⟩
      hRt hReq rfl hCall hBudget (Nat.le_refl p)
  have hShifted : cResp = { value := .word64 1, heap := crt.heap, world := 1 } :=
    Except.ok.inj (hcCall.symm.trans rfl)
  have hVal := hRespRel.value
  rw [hShifted] at hVal
  cases hVal

private theorem sameBoolRec (b : Bool) :
    Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

private theorem mainPrinted : (`main : Name).toString = "main" := by
  unfold Name.toString Name.toStringWithToken
  have render : ∀ escape : Bool, Name.toStringWithSep "." escape `main = "main" := by
    intro escape
    cases escape <;> cbv
    simp only [sameBoolRec, ↓reduceIte]
  exact render _

private def effectMainSymFn : Fir.Wasm.Function :=
  { name := `main
    params := #[(x, .uint64)]
    locals := #[(r, .uint64), (s, .uint64)]
    results := #[.uint64]
    body := [.localGet x, .call (.declaration `tick), .localSet r,
             .localGet r, .call (.declaration `tick), .localSet s,
             .localGet s, .ret] }

private def effectSym : Fir.Wasm.Module :=
  { imports := #[{
      key := .external `tick
      moduleName := "lean.extern"
      itemName := (`tick : Name).toString
      signature := { params := #[.uint64], results := #[.uint64] }
      externalTypes? := some { params := #[u64Type], result := u64Type } }]
    functions := #[effectMainSymFn]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[] }

attribute [local cbv_opaque] Lean.Name.toString in
private theorem effectProgram_lowered_eq : lowerSupported effectProgram = .ok effectSym := by
  cbv

attribute [local cbv_opaque] Lean.Name.toString in
private theorem effectProgram_initializers_empty :
    (lowerSupported effectProgram).map (·.initializers) = .ok #[] := by
  cbv

private theorem effectProgram_generated_export :
    ∃ sym target hosts ctx fn,
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      target.wasmModule = physicalModule ∧
      ∃ row : ConcreteGeneratedInternalDeclaration effectProgram mainDecl ctx mainBody
          sym fn target,
      ∃ spec : ConcreteSupportedExport effectProgram ctx mainBody
          sym fn target hosts "main",
        spec.targetFunction = row.targetFunction ∧
        ctx.cachedDeclarations = Fir.Wasm.cachedDeclarationNames effectProgram ∧
        spec.sourceDeclaration = mainDecl ∧
        spec.sourceResultKind = .uint64 ∧
        spec.targetFunctionIndex = 1 := by
  obtain ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes, hMod, hExp, _, _⟩ := compiled
  have hClosure : Fir.Wasm.closureFlowSafeProgram effectProgram = true := by cbv
  have hChecked :
      FirBlueprint.Targets.UnifiedFragment.checkUnifiedCompilation effectProgram =
        .ok ⟨sym, target, hosts⟩ := by
    simp [FirBlueprint.Targets.UnifiedFragment.checkUnifiedCompilation,
      hLow, hAdapt, hRes, Except.mapError, Bind.bind, Except.bind]
    rfl
  have hFound : effectProgram.findDecl? `main = some mainDecl := rfl
  have hKind : Fir.Wasm.abiKind? mainDecl.type = .ok (some .uint64) := by cbv
  obtain ⟨ctx, fn, row, spec0, hDecl, hSame, hKindEq, _, _, _⟩ :=
    named_generated_export (body := mainBody) hClosure hChecked hFound rfl hKind
  let spec : ConcreteSupportedExport effectProgram ctx mainBody sym fn target hosts "main" :=
    { spec0.toConcreteSupportedFunction with
      exported := (congrArg target.wasmModule.findExport mainPrinted.symm).trans spec0.exported }
  have hEff : Fir.Wasm.effectiveDeclarationResultKind? mainDecl = some .uint64 := by cbv
  have hResKind : spec.sourceResultKind = .uint64 :=
    hKindEq.trans (Option.some.inj (row.sourceResultSelected.symm.trans hEff))
  have hTargetIdx : spec.targetFunctionIndex = 1 :=
    Option.some.inj (spec.exported.symm.trans hExp)
  exact ⟨sym, target, hosts, ctx, fn, hLow, hVal, hAdapt, hRes, hMod,
    row, spec, hSame, row.contextCaches, hDecl, hResKind, hTargetIdx⟩

/-- Production `ConcreteSupportedExport` handle for `EffectfulNamedReturn.effectProgram`
at `"main"`, derived from the shared `NamedEntry.named_generated_export` construction
(`effectProgram_generated_export`). -/
theorem effectProgram_supported_export :
    ∃ sym target hosts ctx fn,
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      target.wasmModule = physicalModule ∧
      ∃ spec : ConcreteSupportedExport effectProgram ctx mainBody sym fn target hosts "main",
        ctx.cachedDeclarations = Fir.Wasm.cachedDeclarationNames effectProgram ∧
        spec.sourceDeclaration = mainDecl ∧
        spec.sourceResultKind = .uint64 ∧
        spec.targetFunctionIndex = 1 ∧
        ctx.localKinds = [(x, .uint64), (r, .uint64), (s, .uint64)] ∧
        fn.params = #[(x, .uint64)] ∧
        fn.locals = #[(r, .uint64), (s, .uint64)] := by
  obtain ⟨sym, target, hosts, ctx, fn, hLow, hVal, hAdapt, hRes, hMod,
      _row, spec, _hSame, hCaches, hDecl, hResKind, hTargetIdx⟩ :=
    effectProgram_generated_export
  have hSymEq : sym = effectSym := Except.ok.inj (hLow.symm.trans effectProgram_lowered_eq)
  have hFnEq : fn = effectMainSymFn := by
    have hFound : sym.functions[spec.sourceFunctionIndex]? = some fn := spec.sourceFunctionFound
    generalize spec.sourceFunctionIndex = idx at hFound
    rw [hSymEq] at hFound
    cases idx with
    | zero =>
        simp [effectSym] at hFound
        exact hFound.symm
    | succ k =>
        simp [effectSym] at hFound
  have hLocs : ctx.localKinds = [(x, .uint64), (r, .uint64), (s, .uint64)] := by
    rw [spec.localKindsExact, hFnEq]
    rfl
  exact ⟨sym, target, hosts, ctx, fn, hLow, hVal, hAdapt, hRes, hMod,
    spec, hCaches, hDecl, hResKind, hTargetIdx, hLocs,
    by rw [hFnEq]; rfl, by rw [hFnEq]; rfl⟩

/-- Single-call paid external step on `effectProgram` using `paidExternalAdvance_of_rows`:
derives all static `ExternalCallShape` facts from `Focus`'s validated compiler
state via `ExternalSite.currentRows` (shared by both call 1 `r := tick x` and
call 2 `s := tick r`), advances `world` by `1`, keeps `heapCursor` unchanged,
and preserves **literal concrete trace prefix equality**. -/
theorem tick_paidExternal_step
    {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
    {spec : ConcreteSupportedFunction effectProgram ctx mainBody sym fn target hosts}
    {rt : RuntimeState} {env : Env} {dst argVar : FVarId} {tail : LCNF.Code .impure}
    {arg : UInt64} {reserve : Nat} {physical : StructuredWasmState Host}
    (hExt : physical.store.host.externals = counterConcreteImpl)
    (hLook : lookup env argVar = some (.scalar (.uint64 arg)))
    (aligned : Focus spec counterSourceImpl
      (sourceCodeState ctx rt env (.let (letDecl dst u64Type (.fap `tick #[.fvar argVar])) tail))
      (.let (letDecl dst u64Type (.fap `tick #[.fvar argVar])) tail) reserve physical) :
    let v := arg + UInt64.ofNat rt.world
    let nextRt := { rt with
      world := rt.world + 1
      trace := rt.trace.push (semanticExternalEvent (tickRequest arg) (.scalar (.uint64 v))) }
    let resumed := sourceCodeState ctx nextRt
      (Fir.LeanIR.Impure.bind env dst (.scalar (.uint64 v))) tail
    ExecSteps counterSourceImpl 3
      (sourceCodeState ctx rt env (.let (letDecl dst u64Type (.fap `tick #[.fvar argVar])) tail))
      resumed ∧
    ∃ prefixLength last,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env)
        (prefixLength + 1 + 1) physical last ∧
      Focus spec counterSourceImpl resumed tail reserve last ∧
      last.store.host.externals = counterConcreteImpl ∧
      last.store.host.runtime.world = physical.store.host.runtime.world + 1 ∧
      last.store.host.runtime.trace =
        physical.store.host.runtime.trace.push ((tickConcreteRequest arg).event (.word64 v)) ∧
      last.store.host.runtime.heap.heapCursor = physical.store.host.runtime.heap.heapCursor := by
  intro v nextRt resumed
  have hFound : ctx.program.findDecl? `tick = some tickDecl := by
    rw [spec.contextProgram]; rfl
  have hRead : evalArgs env #[.fvar argVar] = .ok #[.scalar (.uint64 arg)] := by
    simp [evalArgs, evalArg, hLook]
  let sResp : ExternalResponse :=
    { value := .scalar (.uint64 v), heap := rt.heap, nextLocation := rt.nextLocation,
      world := rt.world + 1 }
  have hReqEq : declarationExternalRequest tickDecl #[.scalar (.uint64 arg)] = tickRequest arg := by
    simp [declarationExternalRequest, tickDecl, decl, param, tickRequest]
  have hCalled : counterSourceImpl.call
      (declarationExternalRequest tickDecl #[.scalar (.uint64 arg)]) rt = .ok sResp := by
    rw [hReqEq]; rfl
  have hLetKind : Fir.Wasm.letValueKind (letDecl dst u64Type (.fap `tick #[.fvar argVar])) =
      .ok .uint64 := by cbv
  have hTickSig : ExternalTypes.signature
      { params := tickDecl.params.map (·.type), result := tickDecl.type } =
      .ok { params := #[.uint64], results := #[.uint64] } := by cbv
  have hDir : ∀ r : ExternalSite.Rows ctx
      (letDecl dst u64Type (.fap `tick #[.fvar argVar])) `tick #[.fvar argVar] tickDecl,
      r.profile.directional = true :=
    fun row => (rows_directional_of_signature row hTickSig rfl ⟨by simp, by simp⟩).2.2.2
  have hLaw : PaidResponseAt (declarationExternalRequest tickDecl #[.scalar (.uint64 arg)])
      .uint64 physical.store.host.externals counterSourceImpl rt sResp reserve 0 tickExtra := by
    rw [hExt, hReqEq]
    exact counter_paidExternalHandler (tickRequest arg) .uint64 rt sResp reserve
      ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hSrc, len, last, cReq, cResp, hPath, hNext, hExt', hN, hP, hR, hK,
      hRtAfter, ⟨w, _, hRtRel, hReqRel, _⟩, ⟨hHeapEq, hWorldEq, hValEq⟩⟩ :=
    paidExternalAdvance_of_rows (extra := tickExtra) (cost := 0)
      (decl := letDecl dst u64Type (.fap `tick #[.fvar argVar])) (tail := tail)
      rfl hFound ⟨{ entries := [] }, rfl⟩ rfl hLetKind hDir hRead hCalled hLaw
      (Nat.zero_le reserve) aligned
  have hcReqEq : cReq = tickConcreteRequest arg :=
    tickConcreteRequest_eq_of_rel hN (by simpa [tickDecl, decl, param] using hP) hR hK
      (by simpa only [hReqEq] using hReqRel)
  have hcVal : cResp.value = .word64 v := by
    have h := hValEq arg (by rw [hcReqEq]; rfl)
    rw [h, hRtRel.world]
  have hNextRtEq :
      semanticExternalRuntimeAfter (declarationExternalRequest tickDecl #[.scalar (.uint64 arg)])
        rt sResp = nextRt := by
    simp [semanticExternalRuntimeAfter, hReqEq, sResp, nextRt]
  have hSubZero : reserve - 0 = reserve := Nat.sub_zero reserve
  rw [hNextRtEq] at hSrc hNext
  rw [hSubZero] at hNext
  refine ⟨hSrc, len, last, hPath, hNext, hExt'.trans hExt, ?_, ?_, ?_⟩
  · rw [hRtAfter]
    exact hWorldEq
  · simp [hRtAfter, ConcreteRuntimeState.applyExternalResponse, hcReqEq, hcVal]
  · rw [hRtAfter]
    exact congrArg MemoryState.heapCursor hHeapEq

/-- Empty source globals follow directly from `ConcreteRuntimeRel` and an empty
concrete global `staticLayout` (the converse fails on a declared uninitialized slot,
see `unusedGlobal_direct_but_no_focus`). -/
theorem empty_globals_of_empty_layout {crt : ConcreteRuntimeState}
    {rt : RuntimeState} {w : RefinementWitness}
    (rel : ConcreteRuntimeRel crt w rt)
    (layout : crt.globals.staticLayout = []) : rt.globals = [] := by
  have empty : crt.globals = [] := by simpa [ConcreteGlobals.staticLayout] using layout
  cases hs : rt.globals with
  | nil => rfl
  | cons p xs =>
    rcases p with ⟨name, v⟩
    obtain ⟨_, _, h, _⟩ := rel.globals.semanticToConcrete name v (by simp [hs, findGlobal?])
    simp [empty, ConcreteGlobals.find?] at h

/-- Parametric two-call returning-path body consumer for `effectProgram` over
`Rooted.Focus`: quantifies over ANY source/concrete external implementation pair
satisfying `PaidExternalHandler tickAdmits`, ANY pricing function `price` with
two-call total `c1 + c2 ≤ reserve`, ANY response postcondition `extra`, and ANY
returning source body execution (`hSteps`, `hDone`, `hRet`).

Use `returningExternalLet_then_wide` for the first call and
`paidExternalAdvance_of_returning_wide` for the second (peeling 3 steps
and consuming `price` at each step: `count → count - 3 → count - 6`,
`reserve → reserve - c1 → reserve - c1 - c2`) into `focus_return_local_compatible`
+ `returnFocus`, without assuming `counterSourceImpl` or hardcoding either call's
response. -/
theorem effectProgram_body_returning_via_paidExternal
    {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
    {spec : ConcreteSupportedFunction effectProgram ctx mainBody sym fn target hosts}
    {impl : ExternalImpl} {rt : RuntimeState}
    {reserve count : Nat} {physical : StructuredWasmState Host}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (a : UInt64)
    (hResKind : spec.sourceResultKind = .uint64)
    (hHandler : PaidExternalHandler tickAdmits physical.store.host.externals impl price extra)
    (hSteps : ExecSteps impl count
      (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody) final)
    (hDone : executeStep impl final = .done obs)
    (hRet : obs.outcome = .returned retVal)
    (hPayable : ∀ resp1,
      impl.call (tickRequest a) rt = .ok resp1 →
      let c1 := price (tickRequest a) rt resp1
      c1 ≤ reserve ∧
      ∀ v1 resp2,
        resp1.value = .scalar (.uint64 v1) →
        let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt resp1
        impl.call (tickRequest v1) rt1 = .ok resp2 →
        c1 + price (tickRequest v1) rt1 resp2 ≤ reserve)
    (aligned : Focus spec impl
      (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody)
      mainBody reserve physical) :
    ∃ (v1 v2 : UInt64) (resp1 resp2 : ExternalResponse),
      let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt resp1
      let rt2 := semanticExternalRuntimeAfter (tickRequest v1) rt1 resp2
      impl.call (tickRequest a) rt = .ok resp1 ∧
      resp1.value = .scalar (.uint64 v1) ∧
      impl.call (tickRequest v1) rt1 = .ok resp2 ∧
      resp2.value = .scalar (.uint64 v2) ∧
      retVal = .scalar (.uint64 v2) ∧
      obs = ReturnedObservation rt2 (.scalar (.uint64 v2)) ∧
      final.runtime = rt2 ∧
      count = 7 ∧
      ∃ (totalSteps : Nat) (mid1 last : StructuredWasmState Host)
          (witness : RefinementWitness) (cReq1 : ConcreteExternalRequest)
          (cResp1 : ConcreteExternalResponse) (cReq2 : ConcreteExternalRequest)
          (cResp2 : ConcreteExternalResponse),
        FinitePath (StructuredWasmStep target.wasmModule hosts.env) totalSteps physical last ∧
        ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt effectProgram sym target hosts impl
          spec.sourceResultKind witness final last ∧
        mid1.store.host.runtime =
          physical.store.host.runtime.applyExternalResponse cReq1 cResp1 ∧
        last.store.host.runtime =
          mid1.store.host.runtime.applyExternalResponse cReq2 cResp2 ∧
        cReq1.name = `tick ∧
        cReq1.paramTypes = tickDecl.params.map (·.type) ∧
        cReq1.resultType = tickDecl.type ∧
        cReq1.resultKind = .uint64 ∧
        cReq2.name = `tick ∧
        cReq2.paramTypes = tickDecl.params.map (·.type) ∧
        cReq2.resultType = tickDecl.type ∧
        cReq2.resultKind = .uint64 ∧
        (∃ w1 w1',
          ConcreteRuntimeRel physical.store.host.runtime w1 rt ∧
          ConcreteExternalRequestRel w1 cReq1 (tickRequest a) ∧
          ConcreteExternalResponseRel w1 w1' (tickRequest a) rt .uint64 cResp1 resp1) ∧
        (∃ w2 w2',
          ConcreteRuntimeRel mid1.store.host.runtime w2 rt1 ∧
          ConcreteExternalRequestRel w2 cReq2 (tickRequest v1) ∧
          ConcreteExternalResponseRel w2 w2' (tickRequest v1) rt1 .uint64 cResp2 resp2) ∧
        extra cReq1 physical.store.host.runtime cResp1 ∧
        extra cReq2 mid1.store.host.runtime cResp2 := by
  have hFound : ctx.program.findDecl? `tick = some tickDecl := by
    rw [spec.contextProgram]; rfl
  have hTickSig : ExternalTypes.signature
      { params := tickDecl.params.map (·.type), result := tickDecl.type } =
      .ok { params := #[.uint64], results := #[.uint64] } := by cbv
  have hWideRes : (AbiKind.uint64 ≠ .object) ∧ (AbiKind.uint64 ≠ .tagged) :=
    ⟨by simp, by simp⟩
  have hReqTick : ∀ u : UInt64,
      declarationExternalRequest tickDecl #[.scalar (.uint64 u)] = tickRequest u := by
    intro u
    simp [declarationExternalRequest, tickDecl, decl, param, tickRequest]
  -- Call 1 (`r := tick x`) via `returningExternalLet_then_wide`, passing the
  -- strictly shorter residual source execution (`count - 3 < count`) and
  -- continuation `Focus` (`reserve - c1`) into Call 2 (`paidExternalAdvance_of_returning_wide`)
  -- and `.return s` (`focus_return_local_compatible` + `returnFocus`).
  have hRead1 : evalArgs (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) #[.fvar x] =
      .ok #[.scalar (.uint64 a)] := by
    simp [evalArgs, evalArg, lookup, Fir.LeanIR.Impure.bind]
  let Post : StructuredWasmState Host → Prop := fun last =>
    ∃ (v1 v2 : UInt64) (resp1 resp2 : ExternalResponse),
      let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt resp1
      let rt2 := semanticExternalRuntimeAfter (tickRequest v1) rt1 resp2
      impl.call (tickRequest a) rt = .ok resp1 ∧
      resp1.value = .scalar (.uint64 v1) ∧
      impl.call (tickRequest v1) rt1 = .ok resp2 ∧
      resp2.value = .scalar (.uint64 v2) ∧
      retVal = .scalar (.uint64 v2) ∧
      obs = ReturnedObservation rt2 (.scalar (.uint64 v2)) ∧
      final.runtime = rt2 ∧
      count = 7 ∧
      ∃ (mid1 : StructuredWasmState Host)
          (witness : RefinementWitness) (cReq1 : ConcreteExternalRequest)
          (cResp1 : ConcreteExternalResponse) (cReq2 : ConcreteExternalRequest)
          (cResp2 : ConcreteExternalResponse),
        ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt effectProgram sym target hosts impl
          spec.sourceResultKind witness final last ∧
        mid1.store.host.runtime =
          physical.store.host.runtime.applyExternalResponse cReq1 cResp1 ∧
        last.store.host.runtime =
          mid1.store.host.runtime.applyExternalResponse cReq2 cResp2 ∧
        cReq1.name = `tick ∧
        cReq1.paramTypes = tickDecl.params.map (·.type) ∧
        cReq1.resultType = tickDecl.type ∧
        cReq1.resultKind = .uint64 ∧
        cReq2.name = `tick ∧
        cReq2.paramTypes = tickDecl.params.map (·.type) ∧
        cReq2.resultType = tickDecl.type ∧
        cReq2.resultKind = .uint64 ∧
        (∃ w1 w1',
          ConcreteRuntimeRel physical.store.host.runtime w1 rt ∧
          ConcreteExternalRequestRel w1 cReq1 (tickRequest a) ∧
          ConcreteExternalResponseRel w1 w1' (tickRequest a) rt .uint64 cResp1 resp1) ∧
        (∃ w2 w2',
          ConcreteRuntimeRel mid1.store.host.runtime w2 rt1 ∧
          ConcreteExternalRequestRel w2 cReq2 (tickRequest v1) ∧
          ConcreteExternalResponseRel w2 w2' (tickRequest v1) rt1 .uint64 cResp2 resp2) ∧
        extra cReq1 physical.store.host.runtime cResp1 ∧
        extra cReq2 mid1.store.host.runtime cResp2
  obtain ⟨totalSteps, last, hTotalPath, hPost⟩ :=
    returningExternalLet_then_wide (extra := extra) (Post := Post)
      (decl := letDecl r u64Type (.fap `tick #[.fvar x]))
      (tail := .let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s))
      rfl hFound ⟨{ entries := [] }, rfl⟩ rfl hTickSig rfl hWideRes
      hSteps hDone hRet hHandler
      (fun vs _ hR _ _ => by
        have hVsEq := Except.ok.inj (hR.symm.trans hRead1)
        subst hVsEq
        rw [hReqTick]
        exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun vs resp hR _ hC => by
        have hVsEq := Except.ok.inj (hR.symm.trans hRead1)
        subst hVsEq
        rw [hReqTick] at hC ⊢
        exact (hPayable resp hC).1)
      aligned
      (fun vs1 resp1 mid1 cReq1 cResp1 hRead1' hCall1 _ _ hVal1Typed _ hGe3 _ hTail1 _ hFocus1
          hExt1 hcN1 hcP1 hcR1 hcK1 hRtAfter1 hRel1 hExtra1 => by
        have hVs1Eq : vs1 = #[.scalar (.uint64 a)] := Except.ok.inj (hRead1'.symm.trans hRead1)
        subst hVs1Eq
        have hCall1Tick : impl.call (tickRequest a) rt = .ok resp1 := by
          simpa only [hReqTick] using hCall1
        obtain ⟨v1, hV1Eq⟩ : ∃ v1 : UInt64, resp1.value = .scalar (.uint64 v1) := by
          generalize hVal : resp1.value = val at hVal1Typed
          cases hVal1Typed
          exact ⟨_, rfl⟩
        let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt resp1
        have hRt1Eq : semanticExternalRuntimeAfter
            (declarationExternalRequest tickDecl #[.scalar (.uint64 a)]) rt resp1 = rt1 := by
          simp [rt1, hReqTick]
        have hCost1Eq : price (declarationExternalRequest tickDecl #[.scalar (.uint64 a)]) rt resp1 =
            price (tickRequest a) rt resp1 := by
          rw [hReqTick]
        -- Call 2: `s := tick r` via `paidExternalAdvance_of_returning_wide` on residual tail (`count - 3`).
        have hHandler1 : PaidExternalHandler tickAdmits mid1.store.host.externals impl price extra := by
          rw [hExt1]; exact hHandler
        have hRead2 : evalArgs
            (Fir.LeanIR.Impure.bind (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) r resp1.value)
            #[.fvar r] = .ok #[.scalar (.uint64 v1)] := by
          simp [evalArgs, evalArg, lookup, Fir.LeanIR.Impure.bind, hV1Eq]
        rw [hRt1Eq] at hTail1 hFocus1
        rw [hCost1Eq] at hFocus1
        obtain ⟨vs2, resp2, hRead2', hCall2, _, _, hVal2Typed, _, hGe3', _, hTail2, _,
            _, mid2, cReq2, cResp2, hPath2, hFocus2, _, hcN2, hcP2, hcR2, hcK2,
            hRtAfter2, hRel2, hExtra2⟩ :=
          paidExternalAdvance_of_returning_wide (extra := extra)
            (decl := letDecl s u64Type (.fap `tick #[.fvar r]))
            (tail := .return s)
            rfl hFound ⟨{ entries := [] }, rfl⟩ rfl hTickSig rfl hWideRes
            hTail1 hDone hRet hHandler1
            (fun vs _ hR _ _ => by
              have hVsEq := Except.ok.inj (hR.symm.trans hRead2)
              subst hVsEq
              rw [hReqTick]
              exact ⟨rfl, rfl, rfl, rfl⟩)
            (fun vs resp hR _ hC => by
              have hVsEq := Except.ok.inj (hR.symm.trans hRead2)
              subst hVsEq
              rw [hReqTick] at hC ⊢
              have hSum := (hPayable resp1 hCall1Tick).2 v1 resp hV1Eq hC
              dsimp only [rt1] at hSum ⊢
              omega)
            hFocus1
        have hVs2Eq : vs2 = #[.scalar (.uint64 v1)] := Except.ok.inj (hRead2'.symm.trans hRead2)
        subst hVs2Eq
        have hCall2Tick : impl.call (tickRequest v1) rt1 = .ok resp2 := by
          simpa only [hReqTick] using hCall2
        obtain ⟨v2, hV2Eq⟩ : ∃ v2 : UInt64, resp2.value = .scalar (.uint64 v2) := by
          generalize hVal : resp2.value = val at hVal2Typed
          cases hVal2Typed
          exact ⟨_, rfl⟩
        let rt2 := semanticExternalRuntimeAfter (tickRequest v1) rt1 resp2
        have hRt2Eq : semanticExternalRuntimeAfter
            (declarationExternalRequest tickDecl #[.scalar (.uint64 v1)]) rt1 resp2 = rt2 := by
          simp [rt2, hReqTick]
        rw [hRt2Eq] at hTail2 hFocus2
        -- Return `.return s` via `focus_return_local_compatible` + `returnFocus`.
        obtain ⟨actual, hSLoc, hCompat⟩ := focus_return_local_compatible hFocus2
        obtain ⟨src, retCount, last, witness, hSrcRet, hRtEq, hDoneRet, hPath3, hTerm, hStore3⟩ :=
          returnFocus (id := s) (val := .scalar (.uint64 v2)) (actual := actual)
            (by simp only [letDecl, lookup, Fir.LeanIR.Impure.bind, beq_self_eq_true, ↓reduceIte, hV2Eq])
            hSLoc hCompat (by rw [hResKind]; exact .uint64) hFocus2
        have hFinalEq : final = src :=
          ExecSteps.final_eq_of_done hTail2 hDone hSrcRet hDoneRet
        have hObsEq : obs = ReturnedObservation rt2 (.scalar (.uint64 v2)) := by
          rw [hFinalEq, hDoneRet] at hDone
          exact (ExecResult.done.inj hDone).symm
        have hRetValEq : retVal = .scalar (.uint64 v2) := by
          rw [hObsEq] at hRet
          exact (Outcome.returned.inj hRet).symm
        have hCount7 : count = 7 := by
          have hSplit1 := execSteps_split_of_done hSrcRet hTail2 hDone
          cases hRem : count - 3 - 3 - 1 with
          | zero => omega
          | succ k =>
              have hSt := hSplit1.2
              rw [hRem] at hSt
              cases hSt with
              | step hStep _ =>
                  rw [hDoneRet] at hStep
                  cases hStep
        exact ⟨_, last, hPath2.trans hPath3,
          v1, v2, resp1, resp2, hCall1Tick, hV1Eq, hCall2Tick, hV2Eq,
          hRetValEq, hObsEq, by rw [hFinalEq]; exact hRtEq, hCount7,
          mid1, witness, cReq1, cResp1, cReq2, cResp2,
          by rw [hFinalEq]; exact hTerm,
          hRtAfter1, by rw [hStore3]; exact hRtAfter2,
          hcN1, hcP1, hcR1, hcK1, hcN2, hcP2, hcR2, hcK2,
          by simpa only [hReqTick] using hRel1,
          by simpa only [hReqTick] using hRel2,
          hExtra1, hExtra2⟩)
  obtain ⟨v1, v2, resp1, resp2, hC1, hV1, hC2, hV2, hRV, hObs, hRtF, hCnt,
      mid1, witness, cReq1, cResp1, cReq2, cResp2, hTerm, hMidRt, hLastRt,
      hcN1, hcP1, hcR1, hcK1, hcN2, hcP2, hcR2, hcK2, hRel1, hRel2, hEx1, hEx2⟩ := hPost
  exact ⟨v1, v2, resp1, resp2, hC1, hV1, hC2, hV2, hRV, hObs, hRtF, hCnt,
    totalSteps, mid1, last, witness, cReq1, cResp1, cReq2, cResp2,
    hTotalPath, hTerm, hMidRt, hLastRt, hcN1, hcP1, hcR1, hcK1, hcN2, hcP2, hcR2, hcK2,
    hRel1, hRel2, hEx1, hEx2⟩

/-- Export-level parametric returning-path consumer for `effectProgram`:
quantifies over ANY `(impl, price, extra)` pair satisfying `PaidExternalHandler`
(plus the three legacy pure-law slots required by `NamedEntry.entryFrame`),
ANY returning source execution `ExecEvaluates impl (initialState ...) obs`, and
ANY two-call payable reserve `c1 + c2 ≤ reserve`. Derives exact fuel threshold `9`
and `ConcreteExportTerminatesWith` across all caller stack suffixes. -/
theorem effectProgram_returning_via_paidExternal
    {impl : ExternalImpl} {rt : RuntimeState} {st : Wasm.Store Host}
    {w : RefinementWitness} {reserve : Nat}
    {obs : Observation} {retVal : Value}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    {storePost : Wasm.Store Host → Prop}
    (a : UInt64)
    (hHandler : PaidExternalHandler tickAdmits st.host.externals impl price extra)
    (hPureInt : st.host.externals.IntegerResultRefines impl)
    (hPureNat : ConcreteExternalImpl.NaturalResultRefines st.host.externals impl)
    (hPureScalar : ConcreteExternalImpl.ScalarResultRefines st.host.externals impl)
    (hRt : ConcreteRuntimeRel st.host.runtime w rt)
    (hClear : st.host.failure? = none)
    (hTables : ClosureTablesAgree st w)
    (hAbi : ClosureAllocationsAbiAligned effectProgram w)
    (hBudget : st.host.runtime.heap.AddressSpaceBudget reserve)
    (hGlobalsSt : st.host.runtime.globals.staticLayout = [])
    (hEval : ExecEvaluates impl
      (initialState effectProgram `main #[.scalar (.uint64 a)] rt) obs)
    (hRet : obs.outcome = .returned retVal)
    (hPayable : ∀ resp1,
      impl.call (tickRequest a) rt = .ok resp1 →
      let c1 := price (tickRequest a) rt resp1
      c1 ≤ reserve ∧
      ∀ v1 resp2,
        resp1.value = .scalar (.uint64 v1) →
        let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt resp1
        impl.call (tickRequest v1) rt1 = .ok resp2 →
        c1 + price (tickRequest v1) rt1 resp2 ≤ reserve)
    (hPost : ∀ (v1 v2 : UInt64) (resp1 resp2 : ExternalResponse)
        (cReq1 cReq2 : ConcreteExternalRequest)
        (cResp1 cResp2 : ConcreteExternalResponse)
        (mid1Rt : ConcreteRuntimeState) (lastSt : Wasm.Store Host),
      let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt resp1
      impl.call (tickRequest a) rt = .ok resp1 →
      resp1.value = .scalar (.uint64 v1) →
      impl.call (tickRequest v1) rt1 = .ok resp2 →
      resp2.value = .scalar (.uint64 v2) →
      mid1Rt = st.host.runtime.applyExternalResponse cReq1 cResp1 →
      lastSt.host.runtime = mid1Rt.applyExternalResponse cReq2 cResp2 →
      cReq1.name = `tick →
      cReq1.paramTypes = tickDecl.params.map (·.type) →
      cReq1.resultType = tickDecl.type →
      cReq1.resultKind = .uint64 →
      cReq2.name = `tick →
      cReq2.paramTypes = tickDecl.params.map (·.type) →
      cReq2.resultType = tickDecl.type →
      cReq2.resultKind = .uint64 →
      (∃ w1 w1',
        ConcreteRuntimeRel st.host.runtime w1 rt ∧
        ConcreteExternalRequestRel w1 cReq1 (tickRequest a) ∧
        ConcreteExternalResponseRel w1 w1' (tickRequest a) rt .uint64 cResp1 resp1) →
      (∃ w2 w2',
        ConcreteRuntimeRel mid1Rt w2 rt1 ∧
        ConcreteExternalRequestRel w2 cReq2 (tickRequest v1) ∧
        ConcreteExternalResponseRel w2 w2' (tickRequest v1) rt1 .uint64 cResp2 resp2) →
      extra cReq1 st.host.runtime cResp1 →
      extra cReq2 mid1Rt cResp2 →
      storePost lastSt) :
    ∃ sym target hosts,
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ∃ (v1 v2 : UInt64) (resp1 resp2 : ExternalResponse),
        let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt resp1
        let rt2 := semanticExternalRuntimeAfter (tickRequest v1) rt1 resp2
        impl.call (tickRequest a) rt = .ok resp1 ∧
        resp1.value = .scalar (.uint64 v1) ∧
        impl.call (tickRequest v1) rt1 = .ok resp2 ∧
        resp2.value = .scalar (.uint64 v2) ∧
        obs = ReturnedObservation rt2 (.scalar (.uint64 v2)) ∧
        (∀ k actual,
          runProgram k impl effectProgram `main #[.scalar (.uint64 a)] rt = .done actual ↔
            9 ≤ k ∧ actual = ReturnedObservation rt2 (.scalar (.uint64 v2))) ∧
        ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
          ([.i64 a] ++ tail)
          (fun last vs =>
            RefinedReturnPost rt2 (.scalar (.uint64 v2)) .uint64 tail last vs ∧
            storePost last) := by
  obtain ⟨sym, target, hosts, ctx, fn, hLow, hVal, hAdapt, hRes, _hMod,
      row, spec, hSame, hCaches, _hDecl, hResKind, _hIdx⟩ :=
    effectProgram_generated_export
  have hGlobalsRt : rt.globals = [] := empty_globals_of_empty_layout hRt hGlobalsSt
  have hInitEmpty : sym.initializers = #[] := by
    have hMap := effectProgram_initializers_empty
    rw [hLow] at hMap
    exact Except.ok.inj hMap
  have hCacheChecked : LazyCacheValidationFacts sym := by
    refine ⟨by simp [hInitEmpty, listAllUnique], ?_⟩
    intro decl hMem
    simp [hInitEmpty] at hMem
  have hCache : LazyCacheGlobalsRel w sym rt st := by
    refine LazyCacheGlobalsRel.empty hCacheChecked hGlobalsRt
      (by simpa [cacheDeclarations, hInitEmpty] using hGlobalsSt) ?_ ?_ <;>
      simp [hInitEmpty]
  have hKnown : Fir.Wasm.declarationParameterKinds? effectProgram mainDecl = some #[.uint64] := by
    cbv
  have hBound : bindParams mainDecl.params #[.scalar (.uint64 a)] =
      .ok (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) := rfl
  have hRepr : ConstructorArgumentsRelated w [.uint64] ([Wasm.Value.i64 a]).reverse
      [.scalar (.uint64 a)] := .cons (.word64 .uint64) .nil
  obtain ⟨hFrameRow, hArityRow⟩ :=
    entryFrame row hKnown hBound hRepr hRt hClear hTables hBudget hCache hAbi
      hPureInt hPureNat hPureScalar
  have hFrame : ConcreteReuseCapacityCacheAbiFrame ctx sym fn impl [] reserve
      rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) st
      (spec.targetFunction.toLocals ([Wasm.Value.i64 a]).reverse) w := by
    simpa only [hSame] using hFrameRow
  have hArity : ([Wasm.Value.i64 a]).length = spec.targetFunction.numParams := by
    simpa only [hSame] using hArityRow
  have hFocus0 : Focus spec.toConcreteSupportedFunction impl
      (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody)
      mainBody reserve
      (concreteStructuredFunctionEntry spec.targetFunction st [.i64 a]) :=
    focus (spec.validatedCodeRoot hCaches hFrame)
      (spec.validatedCodeRoot_rootResult hCaches hFrame)
  have hStart : executeStep impl
      (initialState effectProgram `main #[.scalar (.uint64 a)] rt) =
      .next (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody) := by
    simp only [sourceCodeState, spec.contextProgram]
    rfl
  obtain ⟨nAll, final, hStepsAll, hDone⟩ := hEval
  obtain ⟨_, hBodySteps⟩ :=
    execSteps_split_of_done (.step hStart (.refl _)) hStepsAll hDone
  obtain ⟨v1, v2, resp1, resp2, hCall1, hV1, hCall2, hV2, _, hObsEq, hRtEq, hCount7,
      _, mid1, last, witness, cReq1, cResp1, cReq2, cResp2, hPath, hTerm,
      hRtAfter1, hRtAfter2, hcN1, hcP1, hcR1, hcK1, hcN2, hcP2, hcR2, hcK2,
      hRel1, hRel2, hExtra1, hExtra2⟩ :=
    effectProgram_body_returning_via_paidExternal (extra := extra) a hResKind hHandler
      hBodySteps hDone hRet hPayable hFocus0
  have hBody7 : ExecSteps impl 7
      (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody) final :=
    hCount7 ▸ hBodySteps
  have hDoneRet : executeStep impl final =
      .done (ReturnedObservation
        (semanticExternalRuntimeAfter (tickRequest v1)
          (semanticExternalRuntimeAfter (tickRequest a) rt resp1) resp2)
        (.scalar (.uint64 v2))) := by
    rw [← hObsEq]; exact hDone
  have hStorePost : storePost last.store :=
    hPost v1 v2 resp1 resp2 cReq1 cReq2 cResp1 cResp2 mid1.store.host.runtime last.store
      hCall1 hV1 hCall2 hV2 hRtAfter1 hRtAfter2
      hcN1 hcP1 hcR1 hcK1 hcN2 hcP2 hcR2 hcK2 hRel1 hRel2 hExtra1 hExtra2
  obtain ⟨_, _, hEmptyExport⟩ :=
    terminalExport_of_rootedYield (extra := storePost) spec hArity hRtEq hDoneRet
      hPath hTerm hStorePost
  obtain ⟨_, _, _, _, _, _, hRuns, hExported⟩ :=
    namedReturn_of_bodyTrace hStart (ExternalReplay.Included.refl impl) hBody7 hDoneRet
      (show (ReturnedObservation _ (.scalar (.uint64 v2))).outcome =
        .returned (.scalar (.uint64 v2)) from rfl)
      spec.exported spec.notImport spec.targetFunctionFound hArity
      (by simpa only [hRtEq] using hEmptyExport)
  rw [hResKind, hRtEq] at hExported
  exact ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes,
    v1, v2, resp1, resp2, hCall1, hV1, hCall2, hV2, hObsEq, hRuns, hExported⟩

/-- Independent pure-source 8-step returning execution of `effectProgram` under
`counterSourceImpl` (uses only source semantics, zero Wasm/`Focus`). -/
private theorem counterSourceImpl_effectProgram_evaluates (a : UInt64) (rt : RuntimeState) :
    let v1 := a + UInt64.ofNat rt.world
    let v2 := v1 + UInt64.ofNat (rt.world + 1)
    let rt1 : RuntimeState :=
      { rt with
        world := rt.world + 1
        trace := rt.trace.push (semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1))) }
    let rt2 : RuntimeState :=
      { rt1 with
        world := rt.world + 2
        trace := rt1.trace.push (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))) }
    ExecEvaluates counterSourceImpl
      (initialState effectProgram `main #[.scalar (.uint64 a)] rt)
      (ReturnedObservation rt2 (.scalar (.uint64 v2))) := by
  intro v1 v2 rt1 rt2
  let env0 : Env := Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))
  let env1 : Env := Fir.LeanIR.Impure.bind env0 r (.scalar (.uint64 v1))
  let env2 : Env := Fir.LeanIR.Impure.bind env1 s (.scalar (.uint64 v2))
  let tail1 : LCNF.Code .impure := .let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s)
  let s0 : MachineState := initialState effectProgram `main #[.scalar (.uint64 a)] rt
  let s1 : MachineState := { program := effectProgram, control := .code mainBody, env := env0, runtime := rt }
  let s2 : MachineState :=
    { program := effectProgram, control := .invokeName `tick #[.scalar (.uint64 a)],
      env := env0, frames := [.bind r tail1 env0 []], runtime := rt }
  let s3 : MachineState :=
    { program := effectProgram, control := .yielded (.scalar (.uint64 v1)),
      env := Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a)),
      frames := [.bind r tail1 env0 []], runtime := rt1 }
  let s4 : MachineState := { program := effectProgram, control := .code tail1, env := env1, runtime := rt1 }
  let s5 : MachineState :=
    { program := effectProgram, control := .invokeName `tick #[.scalar (.uint64 v1)],
      env := env1, frames := [.bind s (.return s) env1 []], runtime := rt1 }
  let s6 : MachineState :=
    { program := effectProgram, control := .yielded (.scalar (.uint64 v2)),
      env := Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 v1)),
      frames := [.bind s (.return s) env1 []], runtime := rt2 }
  let s7 : MachineState := { program := effectProgram, control := .code (.return s), env := env2, runtime := rt2 }
  let s8 : MachineState := { program := effectProgram, control := .yielded (.scalar (.uint64 v2)), env := env2, runtime := rt2 }
  have hFindTick : effectProgram.findDecl? `tick = some tickDecl := rfl
  have h1 : executeStep counterSourceImpl s0 = .next s1 := rfl
  have h2 : executeStep counterSourceImpl s1 = .next s2 := by
    simp [s1, s2, executeStep, coreStep, mainBody, tail1, letDecl, evalLetValue, evalArgs, evalArg,
      lookup, env0, Fir.LeanIR.Impure.bind, pushBindFrame]
  have h3 : executeStep counterSourceImpl s2 = .next s3 := by
    have hCore2 : coreStep s2 = .external (tickRequest a)
        { s2 with env := Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a)), joins := [] } := by
      have hBind1 : bindParams tickDecl.params #[.scalar (.uint64 a)] =
          .ok (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) := rfl
      have hParams1 : tickDecl.params.size = 1 := rfl
      have hVal1 : tickDecl.value = .extern { entries := [] } := rfl
      simp [s2, coreStep, invokeDecl, hFindTick, hBind1, hParams1, hVal1, tickRequest]
      exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    unfold executeStep
    rw [hCore2]
    simp [s2, s3, counterSourceImpl, resumeExternal, MachineState.withValue,
      rt1, v1, tickRequest, semanticExternalEvent]
  have h4 : executeStep counterSourceImpl s3 = .next s4 := rfl
  have h5 : executeStep counterSourceImpl s4 = .next s5 := by
    simp [s4, s5, executeStep, coreStep, tail1, letDecl, evalLetValue, evalArgs, evalArg,
      lookup, env1, Fir.LeanIR.Impure.bind, pushBindFrame]
  have h6 : executeStep counterSourceImpl s5 = .next s6 := by
    have hCore5 : coreStep s5 = .external (tickRequest v1)
        { s5 with env := Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 v1)), joins := [] } := by
      have hBind2 : bindParams tickDecl.params #[.scalar (.uint64 v1)] =
          .ok (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 v1))) := rfl
      have hParams2 : tickDecl.params.size = 1 := rfl
      have hVal2 : tickDecl.value = .extern { entries := [] } := rfl
      simp [s5, coreStep, invokeDecl, hFindTick, hBind2, hParams2, hVal2, tickRequest]
      exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    unfold executeStep
    rw [hCore5]
    simp [s5, s6, counterSourceImpl, resumeExternal, MachineState.withValue,
      rt1, rt2, v2, tickRequest, semanticExternalEvent]
  have h7 : executeStep counterSourceImpl s6 = .next s7 := rfl
  have h8 : executeStep counterSourceImpl s7 = .next s8 := by
    simp [s7, s8, executeStep, coreStep, lookupValue, lookup, env2, Fir.LeanIR.Impure.bind]
  have hDone : executeStep counterSourceImpl s8 = .done (ReturnedObservation rt2 (.scalar (.uint64 v2))) := rfl
  exact ⟨8, s8,
    .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8 (.refl _)))))))),
    hDone⟩

/-- End-to-end two-call effectful execution of `EffectfulNamedReturn.effectProgram`
under `counterSourceImpl` / `counterConcreteImpl`, proved as a direct
specialization of `effectProgram_returning_via_paidExternal`. The independent
source execution supplies both responses. The paid proof uses the general
binding rule and its continuation for the two calls.

Retains the exact 7 premises (no `rt.globals = []`), exact `world = rt.world + 2`,
**literal concrete trace prefix equality**, unchanged `heapCursor`, least source
fuel threshold `9`, and arbitrary caller stack suffixes. -/
theorem counter_effectful_via_paidExternal_of_layout
    {rt : RuntimeState} {st : Wasm.Store Host} {w : RefinementWitness}
    {reserve : Nat} (a : UInt64)
    (hExt : st.host.externals = counterConcreteImpl)
    (hRt : ConcreteRuntimeRel st.host.runtime w rt)
    (hClear : st.host.failure? = none)
    (hTables : ClosureTablesAgree st w)
    (hAbi : ClosureAllocationsAbiAligned effectProgram w)
    (hBudget : st.host.runtime.heap.AddressSpaceBudget reserve)
    (hGlobalsSt : st.host.runtime.globals.staticLayout = []) :
    let v1 := a + UInt64.ofNat rt.world
    let v2 := v1 + UInt64.ofNat (rt.world + 1)
    let rt1 : RuntimeState :=
      { rt with
        world := rt.world + 1
        trace := rt.trace.push (semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1))) }
    let rt2 : RuntimeState :=
      { rt1 with
        world := rt.world + 2
        trace := rt1.trace.push (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))) }
    ∃ sym target hosts,
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      (∀ k actual,
        runProgram k counterSourceImpl effectProgram `main #[.scalar (.uint64 a)] rt = .done actual ↔
          9 ≤ k ∧ actual = ReturnedObservation rt2 (.scalar (.uint64 v2))) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        ([.i64 a] ++ tail)
        (fun last vs =>
          RefinedReturnPost rt2 (.scalar (.uint64 v2)) .uint64 tail last vs ∧
          last.host.runtime.world = rt.world + 2 ∧
          last.host.runtime.trace =
            (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
              ((tickConcreteRequest v1).event (.word64 v2)) ∧
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor) := by
  intro v1 v2 rt1 rt2
  have hPureVac := pure_laws_do_not_select_tick.1 st.host.externals
  have hHandler : PaidExternalHandler tickAdmits st.host.externals counterSourceImpl
      (fun _ _ _ => 0) tickExtra := by
    rw [hExt]; exact counter_paidExternalHandler
  have hEval := counterSourceImpl_effectProgram_evaluates a rt
  obtain ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes,
      v1', v2', resp1, resp2, hCall1, hV1, hCall2, hV2, _, hRuns, hExported⟩ :=
    effectProgram_returning_via_paidExternal
      (price := fun _ _ _ => 0) (extra := tickExtra)
      (storePost := fun last =>
        last.host.runtime.world = rt.world + 2 ∧
        last.host.runtime.trace =
          (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
            ((tickConcreteRequest v1).event (.word64 v2)) ∧
        last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor)
      a hHandler hPureVac.1 hPureVac.2.1 hPureVac.2.2
      hRt hClear hTables hAbi hBudget hGlobalsSt
      hEval rfl
      (fun _ _ => ⟨Nat.zero_le reserve, fun _ _ _ _ => Nat.zero_le reserve⟩)
      (fun v1' v2' resp1 resp2 cReq1 cReq2 cResp1 cResp2 mid1Rt lastSt
          hC1 hVal1 hC2 hVal2 hMidRt hLastRt hcN1 hcP1 hcR1 hcK1 hcN2 hcP2 hcR2 hcK2
          ⟨w1, _, hRt1Rel, hReq1Rel, _⟩ ⟨w2, _, hRt2Rel, hReq2Rel, _⟩
          ⟨hHeap1, hW1, hValEq1⟩ ⟨hHeap2, hW2, hValEq2⟩ => by
        have hResp1Eq : resp1 =
            { value := .scalar (.uint64 v1), heap := rt.heap, nextLocation := rt.nextLocation,
              world := rt.world + 1 } :=
          Except.ok.inj (hC1.symm.trans rfl)
        have hV1Eq : v1' = v1 := by
          rw [hResp1Eq] at hVal1
          exact ScalarValue.uint64.inj (Value.scalar.inj hVal1.symm)
        subst hV1Eq
        have hRt1Eq : semanticExternalRuntimeAfter (tickRequest a) rt resp1 = rt1 := by
          simp [semanticExternalRuntimeAfter, hResp1Eq, rt1]
        have hResp2Eq : resp2 =
            { value := .scalar (.uint64 v2)
              heap := rt1.heap
              nextLocation := rt1.nextLocation
              world := rt.world + 2 } := by
          rw [hRt1Eq] at hC2
          have hStep2 : counterSourceImpl.call (tickRequest v1) rt1 =
              .ok { value := .scalar (.uint64 v2)
                    heap := rt1.heap
                    nextLocation := rt1.nextLocation
                    world := rt.world + 2 } := by
            simp [counterSourceImpl, tickRequest, rt1, v2, Nat.add_assoc]
          exact Except.ok.inj (hC2.symm.trans hStep2)
        have hcReq1Eq : cReq1 = tickConcreteRequest a :=
          tickConcreteRequest_eq_of_rel hcN1 (by simpa [tickDecl, decl, param] using hcP1)
            hcR1 hcK1 hReq1Rel
        have hcReq2Eq : cReq2 = tickConcreteRequest v1 :=
          tickConcreteRequest_eq_of_rel hcN2 (by simpa [tickDecl, decl, param] using hcP2)
            hcR2 hcK2 hReq2Rel
        have hcVal1 : cResp1.value = .word64 v1 := by
          rw [hValEq1 a (by rw [hcReq1Eq]; rfl), hRt1Rel.world]
        have hMidWorld : mid1Rt.world = rt.world + 1 := by
          rw [hMidRt]
          change cResp1.world = rt.world + 1
          rw [hW1, hRt1Rel.world]
        have hcVal2 : cResp2.value = .word64 v2 := by
          rw [hValEq2 v1 (by rw [hcReq2Eq]; rfl), hMidWorld]
        refine ⟨?_, ?_, ?_⟩
        · rw [hLastRt]
          change cResp2.world = rt.world + 2
          rw [hW2, hMidWorld]
        · rw [hLastRt, hMidRt]
          simp [ConcreteRuntimeState.applyExternalResponse, hcReq1Eq, hcReq2Eq, hcVal1, hcVal2]
        · rw [hLastRt]
          change cResp2.heap.heapCursor = st.host.runtime.heap.heapCursor
          rw [hHeap2, hMidRt]
          change cResp1.heap.heapCursor = st.host.runtime.heap.heapCursor
          rw [hHeap1])
  have hResp1Eq : resp1 =
      { value := .scalar (.uint64 v1), heap := rt.heap, nextLocation := rt.nextLocation,
        world := rt.world + 1 } :=
    Except.ok.inj (hCall1.symm.trans rfl)
  have hV1Eq : v1' = v1 := by
    rw [hResp1Eq] at hV1
    exact ScalarValue.uint64.inj (Value.scalar.inj hV1.symm)
  subst hV1Eq
  have hRt1Eq : semanticExternalRuntimeAfter (tickRequest a) rt resp1 = rt1 := by
    simp [semanticExternalRuntimeAfter, hResp1Eq, rt1]
  have hResp2Eq : resp2 =
      { value := .scalar (.uint64 v2)
        heap := rt1.heap
        nextLocation := rt1.nextLocation
        world := rt.world + 2 } := by
    rw [hRt1Eq] at hCall2
    have hStep2 : counterSourceImpl.call (tickRequest v1) rt1 =
        .ok { value := .scalar (.uint64 v2)
              heap := rt1.heap
              nextLocation := rt1.nextLocation
              world := rt.world + 2 } := by
      simp [counterSourceImpl, tickRequest, rt1, v2, Nat.add_assoc]
    exact Except.ok.inj (hCall2.symm.trans hStep2)
  have hV2Eq : v2' = v2 := by
    rw [hResp2Eq] at hV2
    exact ScalarValue.uint64.inj (Value.scalar.inj hV2.symm)
  subst hV2Eq
  have hRt2Eq : semanticExternalRuntimeAfter (tickRequest v1)
      (semanticExternalRuntimeAfter (tickRequest a) rt resp1) resp2 = rt2 := by
    rw [hRt1Eq]
    simp [semanticExternalRuntimeAfter, hResp2Eq, rt2]
  rw [hRt2Eq] at hRuns hExported
  exact ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes, hRuns, hExported⟩

/-- Compatibility wrapper for `counter_effectful_via_paidExternal_of_layout`,
preserving the earlier public signature with explicit `hGlobalsRt : rt.globals = []`
(now derived internally by `empty_globals_of_empty_layout`). The direct theorem
`EffectfulNamedReturn.counter_effectful_invocation` is retained untouched. -/
theorem counter_effectful_via_paidExternal
    {rt : RuntimeState} {st : Wasm.Store Host} {w : RefinementWitness}
    {reserve : Nat} (a : UInt64)
    (hExt : st.host.externals = counterConcreteImpl)
    (hRt : ConcreteRuntimeRel st.host.runtime w rt)
    (hClear : st.host.failure? = none)
    (hTables : ClosureTablesAgree st w)
    (hAbi : ClosureAllocationsAbiAligned effectProgram w)
    (hBudget : st.host.runtime.heap.AddressSpaceBudget reserve)
    (hGlobalsRt : rt.globals = [])
    (hGlobalsSt : st.host.runtime.globals.staticLayout = []) :
    let v1 := a + UInt64.ofNat rt.world
    let v2 := v1 + UInt64.ofNat (rt.world + 1)
    let rt1 : RuntimeState :=
      { rt with
        world := rt.world + 1
        trace := rt.trace.push (semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1))) }
    let rt2 : RuntimeState :=
      { rt1 with
        world := rt.world + 2
        trace := rt1.trace.push (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))) }
    ∃ sym target hosts,
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      (∀ k actual,
        runProgram k counterSourceImpl effectProgram `main #[.scalar (.uint64 a)] rt = .done actual ↔
          9 ≤ k ∧ actual = ReturnedObservation rt2 (.scalar (.uint64 v2))) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        ([.i64 a] ++ tail)
        (fun last vs =>
          RefinedReturnPost rt2 (.scalar (.uint64 v2)) .uint64 tail last vs ∧
          last.host.runtime.world = rt.world + 2 ∧
          last.host.runtime.trace =
            (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
              ((tickConcreteRequest v1).event (.word64 v2)) ∧
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor) := by
  have _ := hGlobalsRt
  exact counter_effectful_via_paidExternal_of_layout a hExt hRt hClear hTables hAbi hBudget hGlobalsSt

/-- Zero-extra-hypothesis initial-store instantiation of
`counter_effectful_via_paidExternal_of_layout` at `reserve = 0`, showing every `Focus`
premise is constructively satisfiable on `initialStore` while retaining both
the exact source fuel threshold `9` and Wasm export termination across all
caller stack suffixes. -/
theorem counter_effectful_initial_via_paidExternal (a : UInt64) :
    ∃ sym target hosts,
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      let st := initialStore sym target.wasmModule counterConcreteImpl
      let v1 := a
      let v2 := a + 1
      let rt1 : RuntimeState :=
        { world := 1
          trace := #[semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1))] }
      let rt2 : RuntimeState :=
        { rt1 with
          world := 2
          trace := rt1.trace.push (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))) }
      (∀ k actual,
        runProgram k counterSourceImpl effectProgram `main #[.scalar (.uint64 a)] {} =
          .done actual ↔
        9 ≤ k ∧ actual = ReturnedObservation rt2 (.scalar (.uint64 v2))) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        ([.i64 a] ++ tail)
        (fun last vs =>
          RefinedReturnPost rt2 (.scalar (.uint64 v2)) .uint64 tail last vs ∧
          last.host.runtime.world = 2 ∧
          last.host.runtime.trace =
            #[(tickConcreteRequest a).event (.word64 v1),
              (tickConcreteRequest v1).event (.word64 v2)] ∧
          last.host.runtime.heap.heapCursor = 1024) := by
  obtain ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes, hMod, _, _, _⟩ := compiled
  let st := initialStore sym target.wasmModule counterConcreteImpl
  let w := initialWitness (closureDispatch sym) (closureDescriptors sym)
  have hRt : ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have hInitEmpty : sym.initializers = #[] := by
    have hMap := effectProgram_initializers_empty
    rw [hLow] at hMap
    exact Except.ok.inj hMap
  have hStGlob : st.host.runtime.globals.staticLayout = [] := by
    simp [st, initialStore, initialHost, ConcreteGlobals.staticLayout_declare,
      cacheDeclarations, hInitEmpty]
  have hBudget0 : st.host.runtime.heap.AddressSpaceBudget 0 := by
    refine ⟨?_, ?_⟩
    · simp [st, initialStore, initialHost, heapBase]
    · simp [st, initialStore, initialHost, heapBase, wordModulus]
  obtain ⟨sym', target', hosts', hLow', _, hAdapt', hRes', hRuns, hExported⟩ :=
    counter_effectful_via_paidExternal_of_layout (rt := {}) (st := st) (w := w) (reserve := 0) a
      rfl hRt rfl ⟨rfl, rfl⟩ (ClosureAllocationsAbiAligned.initial _ _ _)
      hBudget0 hStGlob
  have hSymEq : sym' = sym := Except.ok.inj (hLow'.symm.trans hLow)
  subst sym'
  have hTargetEq : target' = target := Except.ok.inj (hAdapt'.symm.trans hAdapt)
  subst target'
  have hHostsEq : hosts' = hosts := Except.ok.inj (hRes'.symm.trans hRes)
  subst hosts'
  refine ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes, ?_, ?_⟩
  · simpa [UInt64.add_zero] using hRuns
  · dsimp only
    intro tail
    simpa [st, initialStore, initialHost, MemoryState.initial, heapBase, UInt64.add_zero] using
      hExported tail

/-- Negative control separating a staged external prefix from returning
execution: on the exact validated `effectProgram` site with `rejectExternals`,
`Focus` is inhabited at `reserve = 0`, `ExternalSite.currentRows` succeeds with
`r.profile.directional = true`, step 1 stages cleanly to `.invokeName \`tick`,
and `coreStep` reaches `.external (declarationExternalRequest tickDecl _)`, yet
`Responds`, `Advances`, `Shaped`, and every returning `ExecEvaluates` fail. -/
theorem staging_does_not_imply_returning_or_responds :
    ∃ sym target hosts ctx fn,
      ∃ spec : ConcreteSupportedExport effectProgram ctx mainBody sym fn target hosts "main",
      let decl1 := letDecl r u64Type (.fap `tick #[.fvar x])
      let tail1 : LCNF.Code .impure :=
        .let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s)
      let env0 : Env := Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 0))
      let s0 := sourceCodeState ctx {} env0 mainBody
      let st := initialStore sym target.wasmModule counterConcreteImpl
      Focus spec.toConcreteSupportedFunction rejectExternals s0 mainBody 0
        (concreteStructuredFunctionEntry spec.targetFunction st [.i64 0]) ∧
      (∃ row : ExternalSite.Rows ctx decl1 `tick #[.fvar x] tickDecl,
        row.profile.directional = true) ∧
      executeStep rejectExternals s0 =
        .next (ExternalSite.staged s0 decl1 tail1 `tick #[.scalar (.uint64 0)]) ∧
      (∃ waiting,
        coreStep (ExternalSite.staged s0 decl1 tail1 `tick #[.scalar (.uint64 0)]) =
          .external (declarationExternalRequest tickDecl #[.scalar (.uint64 0)]) waiting ∧
        waiting.runtime = {}) ∧
      ¬ ExternalSite.Responds rejectExternals s0 #[.fvar x] tickDecl ∧
      ¬ ExternalSite.Advances rejectExternals s0 ∧
      ¬ ExternalSite.Shaped ctx decl1 rejectExternals s0 ∧
      ∀ obs v, ExecEvaluates rejectExternals s0 obs → obs.outcome ≠ .returned v := by
  obtain ⟨sym, target, hosts, ctx, fn, hLow, _hVal, _hAdapt, _hRes, _hMod,
      row, spec, hSame, hCaches, _hDecl, _hResKind, _hIdx⟩ :=
    effectProgram_generated_export
  let decl1 := letDecl r u64Type (.fap `tick #[.fvar x])
  let tail1 : LCNF.Code .impure :=
    .let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s)
  let env0 : Env := Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 0))
  let s0 := sourceCodeState ctx {} env0 mainBody
  let st := initialStore sym target.wasmModule counterConcreteImpl
  let w := initialWitness (closureDispatch sym) (closureDescriptors sym)
  have hRt : ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have hInitEmpty : sym.initializers = #[] := by
    have hMap := effectProgram_initializers_empty
    rw [hLow] at hMap
    exact Except.ok.inj hMap
  have hCacheChecked : LazyCacheValidationFacts sym := by
    refine ⟨by simp [hInitEmpty, listAllUnique], ?_⟩
    intro d hMem
    simp [hInitEmpty] at hMem
  have hStGlob : st.host.runtime.globals.staticLayout = [] := by
    simp [st, initialStore, initialHost, ConcreteGlobals.staticLayout_declare,
      cacheDeclarations, hInitEmpty]
  have hCache : LazyCacheGlobalsRel w sym ({} : RuntimeState) st := by
    refine LazyCacheGlobalsRel.empty hCacheChecked rfl
      (by simpa [cacheDeclarations, hInitEmpty] using hStGlob) ?_ ?_ <;>
      simp [hInitEmpty]
  have hBudget0 : st.host.runtime.heap.AddressSpaceBudget 0 := by
    refine ⟨?_, ?_⟩
    · simp [st, initialStore, initialHost, heapBase]
    · simp [st, initialStore, initialHost, heapBase, wordModulus]
  have hKnown : Fir.Wasm.declarationParameterKinds? effectProgram mainDecl = some #[.uint64] := by
    cbv
  have hBound : bindParams mainDecl.params #[.scalar (.uint64 0)] = .ok env0 := rfl
  have hRepr : ConstructorArgumentsRelated w [.uint64] ([Wasm.Value.i64 0]).reverse
      [.scalar (.uint64 0)] := .cons (.word64 .uint64) .nil
  have hPureInt : st.host.externals.IntegerResultRefines rejectExternals := by
    intro _ _ _ _ _ _ _ _ _ _ hCall
    simp [rejectExternals] at hCall
  have hPureNat : ConcreteExternalImpl.NaturalResultRefines st.host.externals rejectExternals := by
    intro _ _ _ _ _ _ _ _ _ _ hCall
    simp [rejectExternals] at hCall
  have hPureScalar : ConcreteExternalImpl.ScalarResultRefines st.host.externals rejectExternals := by
    intro _ _ _ _ _ _ _ _ hCall
    simp [rejectExternals] at hCall
  obtain ⟨hFrameRow, _⟩ :=
    entryFrame row hKnown hBound hRepr hRt rfl ⟨rfl, rfl⟩ hBudget0 hCache
      (ClosureAllocationsAbiAligned.initial _ _ _) hPureInt hPureNat hPureScalar
  have hFrame : ConcreteReuseCapacityCacheAbiFrame ctx sym fn rejectExternals [] 0
      {} env0 st (spec.targetFunction.toLocals ([Wasm.Value.i64 0]).reverse) w := by
    simpa only [hSame] using hFrameRow
  have hFocus0 : Focus spec.toConcreteSupportedFunction rejectExternals s0 mainBody 0
      (concreteStructuredFunctionEntry spec.targetFunction st [.i64 0]) :=
    focus (spec.validatedCodeRoot hCaches hFrame)
      (spec.validatedCodeRoot_rootResult hCaches hFrame)
  have hFocus0Keep := hFocus0
  have hFound : ctx.program.findDecl? `tick = some tickDecl := by
    rw [spec.contextProgram]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := hFocus0
  obtain ⟨rSite⟩ := ExternalSite.currentRows current (decl := decl1) (tail := tail1)
    rfl hFound ⟨{ entries := [] }, rfl⟩ rfl
  have hTickSig : ExternalTypes.signature
      { params := tickDecl.params.map (·.type), result := tickDecl.type } =
      .ok { params := #[.uint64], results := #[.uint64] } := by cbv
  have hDir : rSite.profile.directional = true :=
    (rows_directional_of_signature rSite hTickSig rfl ⟨by simp, by simp⟩).2.2.2
  have hRead : evalArgs s0.env #[.fvar x] = .ok #[.scalar (.uint64 0)] := by
    simp [s0, sourceCodeState, env0, evalArgs, evalArg, lookup, Fir.LeanIR.Impure.bind]
  have hStage := ExternalSite.stage (impl := rejectExternals) (s := s0)
    (decl := decl1) (tail := tail1) rfl rfl hRead
  have hReq := rSite.request (s := s0) rfl rfl hRead tail1
  have hNoResp : ¬ ExternalSite.Responds rejectExternals s0 #[.fvar x] tickDecl := by
    rintro ⟨vs, resp, _, hCall⟩
    simp [rejectExternals] at hCall
  have hNoAdv : ¬ ExternalSite.Advances rejectExternals s0 :=
    (rSite.advances_iff (s := s0) (tail := tail1) rfl rfl rfl).not.mpr hNoResp
  have hNoShaped : ¬ ExternalSite.Shaped ctx decl1 rejectExternals s0 :=
    (rSite.shape_iff (s := s0) (tail := tail1) rfl rfl rfl).not.mpr (fun h => hNoAdv h.1)
  have hNoRet : ∀ obs v, ExecEvaluates rejectExternals s0 obs → obs.outcome ≠ .returned v := by
    intro obs v hEval hRet
    exact hNoResp (rSite.returning (s := s0) (tail := tail1) rfl rfl rfl hEval hRet)
  exact ⟨sym, target, hosts, ctx, fn, spec,
    hFocus0Keep, ⟨rSite, hDir⟩, hStage, hReq, hNoResp, hNoAdv, hNoShaped, hNoRet⟩

/-! ### Directional ABI Counterexample (inhabited `Focus` + `Rows`, refutes dropping `dir`) -/

namespace DirectionalCounterexample

private def xId : FVarId := ⟨`dirCxX⟩
private def yId : FVarId := ⟨`dirCxY⟩
private def pId : FVarId := ⟨`dirCxP⟩

private def objType : Expr := LCNF.ImpureType.object
private def tobjType : Expr := LCNF.ImpureType.tobject
private def u64Type : Expr := LCNF.ImpureType.uint64

/-- External declaration expecting a precise heap `.object` parameter. -/
def needObjDecl : LCNF.Decl .impure :=
  { name := `needObj
    levelParams := []
    type := u64Type
    params := #[⟨pId, `p, objType, false⟩]
    value := .extern { entries := [] }
    inlineAttr? := none }

/-- Let declaration calling `needObj` on a coarse `.tobject` local `x`. -/
def callLetDecl : LCNF.LetDecl .impure :=
  ⟨yId, `y, u64Type, .fap `needObj #[.fvar xId]⟩

def mainBody : LCNF.Code .impure :=
  .let callLetDecl (.return yId)

def mainDecl : LCNF.Decl .impure :=
  { name := `main
    levelParams := []
    type := u64Type
    params := #[⟨xId, `x, tobjType, false⟩]
    value := .code mainBody
    inlineAttr? := none }

def program : Fir.LeanIR.ImpureProgram :=
  ⟨#[needObjDecl, mainDecl]⟩

/-- Returning source implementation accepting any request and returning `0 : UInt64`
(with `world := rt.world + 1` so `Focus`'s legacy world-preserving pure-law slots
hold vacuously while `PaidExternalHandler` holds genuinely at zero cost). -/
def sourceImpl : ExternalImpl :=
  ⟨fun _ rt =>
    .ok { value := .scalar (.uint64 0)
          heap := rt.heap
          nextLocation := rt.nextLocation
          world := rt.world + 1 }⟩

/-- Non-allocating concrete implementation returning `0 : UInt64` and incrementing `world`. -/
def concreteImpl : ConcreteExternalImpl :=
  ⟨fun _ crt =>
    .ok { value := .word64 0
          heap := crt.heap
          world := crt.world + 1 }⟩

private def tag0 : Word32 := Word32.encodeImmediate 0 (by decide)

private def pipelineOk : Bool :=
  match lowerSupported program with
  | .error _ => false
  | .ok sym =>
      match validateModule sym with
      | .error _ => false
      | .ok () =>
          match FirTalos.adapt sym with
          | .error _ => false
          | .ok _ =>
              match FirTalos.Concrete.resolveHosts sym with
              | .error _ => false
              | .ok _ => true

attribute [local cbv_opaque] Lean.Name.toString in
private theorem pipelineOk_eq_true : pipelineOk = true := by cbv

attribute [local cbv_opaque] Lean.Name.toString in
private theorem program_initializers_empty :
    (lowerSupported program).map (·.initializers) = .ok #[] := by
  cbv

/-- Fully inhabited counterexample refuting dropping `dir` (directional ABI
refinement) in `paidExternalAdvance_of_returning`:

On `needObj (p : object) : uint64` called from `main (x : tobject) : uint64`:
1. Full 4-stage compilation succeeds (`lowerSupported`, `validateModule`,
   `adapt`, `resolveHosts`) and constructs a real `ConcreteSupportedExport`.
2. `Focus` is **constructively inhabited** at `reserve = 0` on `initialStore`
   with `concreteImpl` installed and `.object (.tagged 0)` passed as `x`.
3. `PaidExternalHandler` holds genuinely at zero cost for `(concreteImpl, sourceImpl)`.
4. The source program executes to `.returned (.scalar (.uint64 0))` in 4 steps.
5. `ExternalSite.currentRows` produces an **actual** `r : ExternalSite.Rows`
   satisfying `r.raw = #[.tobject]`, `r.emitted = #[.tobject]`,
   `r.params = #[.object]`, `r.declared = .uint64`, `r.result = .uint64`, and
   `r.profile.directional = false`.
6. Yet `SemanticValuesAtAbi [.object] [.object (.tagged 0)]`,
   `ConcreteExternalRequestRel` (at `cReq.paramKinds = #[.object]`), and
   `ExternalCallShape` are all uninhabited. -/
theorem coarseTObject_to_preciseObject_refutes_dropping_dir :
    ∃ sym target hosts ctx fn,
      lowerSupported program = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ∃ spec : ConcreteSupportedExport program ctx mainBody sym fn target hosts (`main : Name).toString,
        let env : Env := Fir.LeanIR.Impure.bind [] xId (.object (.tagged 0))
        let s0 := sourceCodeState ctx {} env mainBody
        let st := initialStore sym target.wasmModule concreteImpl
        let req := declarationExternalRequest needObjDecl #[.object (.tagged 0)]
        let rt1 := semanticExternalRuntimeAfter req {}
          { value := .scalar (.uint64 0), heap := [], nextLocation := 0, world := 1 }
        Focus spec.toConcreteSupportedFunction sourceImpl s0 mainBody 0
          (concreteStructuredFunctionEntry spec.targetFunction st [physicalOfLane (.word32 tag0)]) ∧
        PaidExternalHandler (fun _ k => k = .uint64) st.host.externals sourceImpl
          (fun _ _ _ => 0) (fun _ _ _ => True) ∧
        (∃ final,
          ExecSteps sourceImpl 4 s0 final ∧
          executeStep sourceImpl final =
            .done (ReturnedObservation rt1 (.scalar (.uint64 0)))) ∧
        (∃ r : ExternalSite.Rows ctx callLetDecl `needObj #[.fvar xId] needObjDecl,
          r.raw = #[.tobject] ∧
          r.emitted = #[.tobject] ∧
          r.params = #[.object] ∧
          r.declared = .uint64 ∧
          r.result = .uint64 ∧
          r.profile.directional = false) ∧
        (¬ SemanticValuesAtAbi [.object] [.object (.tagged 0)]) ∧
        (∀ w cReq,
          cReq.paramKinds = #[.object] →
          ¬ ConcreteExternalRequestRel w cReq req) ∧
        (∀ after val,
          ¬ Nonempty (ExternalCallShape ctx sourceImpl {} env callLetDecl after val)) := by
  have hOk := pipelineOk_eq_true
  unfold pipelineOk at hOk
  cases hLow : lowerSupported program with
  | error e => simp [hLow] at hOk
  | ok sym =>
      simp only [hLow] at hOk
      cases hVal : validateModule sym with
      | error e => simp [hVal] at hOk
      | ok u =>
          cases u
          simp only [hVal] at hOk
          cases hAdapt : FirTalos.adapt sym with
          | error e => simp [hAdapt] at hOk
          | ok target =>
              simp only [hAdapt] at hOk
              cases hRes : FirTalos.Concrete.resolveHosts sym with
              | error e => simp [hRes] at hOk
              | ok hosts =>
                  have hClosure : Fir.Wasm.closureFlowSafeProgram program = true := by cbv
                  have hChecked :
                      FirBlueprint.Targets.UnifiedFragment.checkUnifiedCompilation program =
                        .ok ⟨sym, target, hosts⟩ := by
                    simp [FirBlueprint.Targets.UnifiedFragment.checkUnifiedCompilation,
                      hLow, hAdapt, hRes, Except.mapError, Bind.bind, Except.bind]
                    rfl
                  have hFoundMain : program.findDecl? `main = some mainDecl := rfl
                  have hKindMain : Fir.Wasm.abiKind? mainDecl.type = .ok (some .uint64) := by cbv
                  obtain ⟨ctx, fn, row, spec, _, hSame, _, _, _, _⟩ :=
                    named_generated_export (body := mainBody) hClosure hChecked hFoundMain rfl hKindMain
                  let env0 : Env := Fir.LeanIR.Impure.bind [] xId (.object (.tagged 0))
                  let s0 := sourceCodeState ctx {} env0 mainBody
                  let st := initialStore sym target.wasmModule concreteImpl
                  let w := initialWitness (closureDispatch sym) (closureDescriptors sym)
                  have hRt : ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) :=
                    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
                  have hInitEmpty : sym.initializers = #[] := by
                    have hMap := program_initializers_empty
                    rw [hLow] at hMap
                    exact Except.ok.inj hMap
                  have hCacheChecked : LazyCacheValidationFacts sym := by
                    refine ⟨by simp [hInitEmpty, listAllUnique], ?_⟩
                    intro d hMem
                    simp [hInitEmpty] at hMem
                  have hStGlob : st.host.runtime.globals.staticLayout = [] := by
                    simp [st, initialStore, initialHost, ConcreteGlobals.staticLayout_declare,
                      cacheDeclarations, hInitEmpty]
                  have hCache : LazyCacheGlobalsRel w sym ({} : RuntimeState) st := by
                    refine LazyCacheGlobalsRel.empty hCacheChecked rfl
                      (by simpa [cacheDeclarations, hInitEmpty] using hStGlob) ?_ ?_ <;>
                      simp [hInitEmpty]
                  have hBudget0 : st.host.runtime.heap.AddressSpaceBudget 0 := by
                    refine ⟨?_, ?_⟩
                    · simp [st, initialStore, initialHost, heapBase]
                    · simp [st, initialStore, initialHost, heapBase, wordModulus]
                  have hKnown : Fir.Wasm.declarationParameterKinds? program mainDecl =
                      some #[.tobject] := by cbv
                  have hBound : bindParams mainDecl.params #[.object (.tagged 0)] = .ok env0 := rfl
                  have hRepr : ConstructorArgumentsRelated w [.tobject]
                      ([physicalOfLane (.word32 tag0)]).reverse [.object (.tagged 0)] :=
                    .cons (physicalOfLane_related (.tobject (.tagged (.immediate 0 (by decide))))) .nil
                  have hChanges : ∀ {req : ExternalRequest} {rt : RuntimeState} {resp : ExternalResponse},
                      sourceImpl.call req rt = .ok resp → resp.world ≠ rt.world := by
                    intro _ rt resp hC
                    have hEq := Except.ok.inj hC.symm
                    rw [hEq]
                    exact Nat.succ_ne_self _
                  have hPureInt : st.host.externals.IntegerResultRefines sourceImpl := by
                    intro _ _ _ _ _ _ _ _ _ _ ok
                    exact False.elim (hChanges ok rfl)
                  have hPureNat : ConcreteExternalImpl.NaturalResultRefines st.host.externals sourceImpl := by
                    intro _ _ _ _ _ _ _ _ _ _ ok
                    exact False.elim (hChanges ok rfl)
                  have hPureScalar : ConcreteExternalImpl.ScalarResultRefines st.host.externals sourceImpl := by
                    intro _ _ _ _ _ _ _ _ ok
                    exact False.elim (hChanges ok rfl)
                  obtain ⟨hFrameRow, _⟩ :=
                    entryFrame row hKnown hBound hRepr hRt rfl ⟨rfl, rfl⟩ hBudget0 hCache
                      (ClosureAllocationsAbiAligned.initial _ _ _) hPureInt hPureNat hPureScalar
                  have hFrame : ConcreteReuseCapacityCacheAbiFrame ctx sym fn sourceImpl [] 0
                      {} env0 st (spec.targetFunction.toLocals ([physicalOfLane (.word32 tag0)]).reverse) w := by
                    simpa only [hSame] using hFrameRow
                  have hFocus0 : Focus spec.toConcreteSupportedFunction sourceImpl s0 mainBody 0
                      (concreteStructuredFunctionEntry spec.targetFunction st [physicalOfLane (.word32 tag0)]) :=
                    focus (spec.validatedCodeRoot row.contextCaches hFrame)
                      (spec.validatedCodeRoot_rootResult row.contextCaches hFrame)
                  have hFocus0Keep := hFocus0
                  -- Extract actual `ExternalSite.Rows` from inhabited `Focus`.
                  have hFoundNeed : ctx.program.findDecl? `needObj = some needObjDecl := by
                    rw [spec.contextProgram]; rfl
                  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := hFocus0
                  obtain ⟨rSite⟩ := ExternalSite.currentRows current (decl := callLetDecl)
                    (tail := .return yId) rfl hFoundNeed ⟨{ entries := [] }, rfl⟩ rfl
                  have hSigNeed : ExternalTypes.signature
                      { params := needObjDecl.params.map (·.type), result := needObjDecl.type } =
                      .ok { params := #[.object], results := #[.uint64] } := by cbv
                  have hSigEq := Except.ok.inj (rSite.sig.symm.trans hSigNeed)
                  have hParamsEq : rSite.params = #[.object] := congrArg Signature.params hSigEq
                  have hResultEq : rSite.result = .uint64 := by
                    simpa using congrArg Signature.results hSigEq
                  have hDeclaredEq : rSite.declared = .uint64 :=
                    (rows_declared_eq_result rSite (by rw [hResultEq]; exact ⟨by simp, by simp⟩)).trans hResultEq
                  have hRawEq : rSite.raw = #[.tobject] := by
                    have hComp := ConstructorArgsCompiled.ofCompileArgs rSite.rawCompiled
                    generalize hRC : rSite.rawCode = rc at hComp
                    generalize hRL : rSite.raw.toList = rl at hComp
                    cases hComp with
                    | fvar hLocX hRest =>
                        cases hRest with
                        | nil =>
                            have hParamList : fn.params.toList = [(xId, .tobject)] := by
                              simpa [mainDecl] using row.sourceParameterBindings hKnown
                            have hBindings : functionBindings fn = (xId, .tobject) :: fn.locals.toList := by
                              simp [functionBindings, hParamList]
                            rename_i k
                            have hGetX : getLocal ctx xId = .ok (.localGet xId, k) := by
                              simp [getLocal, hLocX]
                            obtain ⟨idx, hIdx, hKindIdx⟩ := spec.localsAligned hGetX
                            rw [hBindings] at hIdx hKindIdx
                            have hIdx0 : idx = 0 := by
                              have hFind0 : findFVar? ((xId, .tobject) :: fn.locals.toList) xId = some 0 := by
                                simp [findFVar?]
                              exact Option.some.inj (hIdx.symm.trans hFind0)
                            subst hIdx0
                            have hK : k = AbiKind.tobject := by
                              simpa using hKindIdx.symm
                            exact Array.ext' (by simp [hRL, hK])
                  have hEmittedEq : rSite.emitted = #[.tobject] := by
                    have hLanes := rSite.lanes
                    have hRawList : rSite.raw.toList = [.tobject] := by simp [hRawEq]
                    have hParamsList : rSite.params.toList = [.object] := by simp [hParamsEq]
                    generalize hE : rSite.emitted.toList = es at hLanes
                    rw [hRawList, hParamsList] at hLanes
                    cases hLanes with
                    | erased hNoAbi =>
                        have hSome : abiValueKind? objType = some .object := by cbv
                        simp [hSome] at hNoAbi
                    | value _ _ _ _ rest =>
                        cases rest
                        exact Array.ext' hE
                  have hDirFalse : rSite.profile.directional = false := by
                    simp [ExternalSite.Profile.directional, ExternalSite.Rows.profile,
                      kindsRefine, hRawEq, hEmittedEq, hParamsEq, hDeclaredEq, hResultEq,
                      AbiKind.refines]
                  have hHandler : PaidExternalHandler (fun _ k => k = .uint64)
                      st.host.externals sourceImpl (fun _ _ _ => 0) (fun _ _ _ => True) := by
                    intro req kind rt sResp reserve hK
                    subst hK
                    apply PaidResponseAt.ofNonAllocating
                    intro crt w' cReq hRt' _ _ hCall
                    have hRespEq : sResp =
                        { value := .scalar (.uint64 0)
                          heap := rt.heap
                          nextLocation := rt.nextLocation
                          world := rt.world + 1 } :=
                      Except.ok.inj hCall.symm
                    refine ⟨{ value := .word64 0, heap := crt.heap, world := crt.world + 1 },
                      rfl, rfl, by rw [hRespEq], by rw [hRespEq],
                      by rw [hRespEq, hRt'.world], by rw [hRespEq]; exact .uint64, trivial⟩
                  refine ⟨sym, target, hosts, ctx, fn, rfl, hVal, hAdapt, hRes, spec,
                    hFocus0Keep, hHandler, ?_,
                    ⟨rSite, hRawEq, hEmittedEq, hParamsEq, hDeclaredEq, hResultEq, hDirFalse⟩,
                    ?_, ?_, ?_⟩
                  · -- 4-step returning source execution on `.object (.tagged 0)`
                    let req0 := declarationExternalRequest needObjDecl #[.object (.tagged 0)]
                    let rt1 := semanticExternalRuntimeAfter req0 {}
                      { value := .scalar (.uint64 0), heap := [], nextLocation := 0, world := 1 }
                    let s1 : MachineState :=
                      ExternalSite.staged s0 callLetDecl (.return yId) `needObj #[.object (.tagged 0)]
                    let s2 : MachineState :=
                      { s1 with
                        env := Fir.LeanIR.Impure.bind [] pId (.object (.tagged 0))
                        control := .yielded (.scalar (.uint64 0))
                        runtime := rt1 }
                    let s3 : MachineState :=
                      { program := ctx.program, control := .code (.return yId),
                        env := Fir.LeanIR.Impure.bind env0 yId (.scalar (.uint64 0)), runtime := rt1 }
                    let s4 : MachineState :=
                      { program := ctx.program, control := .yielded (.scalar (.uint64 0)),
                        env := Fir.LeanIR.Impure.bind env0 yId (.scalar (.uint64 0)), runtime := rt1 }
                    have hRead0 : evalArgs s0.env #[.fvar xId] = .ok #[.object (.tagged 0)] := by
                      simp [s0, sourceCodeState, env0, evalArgs, evalArg, lookup,
                        Fir.LeanIR.Impure.bind, Bind.bind, Except.bind, pure, Except.pure]
                    have h1 : executeStep sourceImpl s0 = .next s1 :=
                      ExternalSite.stage (impl := sourceImpl) rfl rfl hRead0
                    have hCore1 : coreStep s1 = .external req0
                        { s1 with env := Fir.LeanIR.Impure.bind [] pId (.object (.tagged 0)), joins := [] } := by
                      have hBind1 : bindParams needObjDecl.params #[.object (.tagged 0)] =
                          .ok (Fir.LeanIR.Impure.bind [] pId (.object (.tagged 0))) := rfl
                      have hParams1 : needObjDecl.params.size = 1 := rfl
                      have hVal1 : needObjDecl.value = .extern { entries := [] } := rfl
                      simp [s1, ExternalSite.staged, pushBindFrame, s0, sourceCodeState,
                        coreStep, invokeDecl, hFoundNeed, hBind1, hParams1, hVal1,
                        req0, declarationExternalRequest]
                      rfl
                    have h2 : executeStep sourceImpl s1 = .next s2 := by
                      unfold executeStep
                      rw [hCore1]
                      simp [s1, s2, ExternalSite.staged, pushBindFrame, s0, sourceCodeState,
                        sourceImpl, resumeExternal, MachineState.withValue, rt1,
                        semanticExternalRuntimeAfter, semanticExternalEvent]
                    have h3 : executeStep sourceImpl s2 = .next s3 := by
                      simp [s2, s3, s1, ExternalSite.staged, pushBindFrame, s0, sourceCodeState,
                        executeStep, coreStep, callLetDecl]
                    have h4 : executeStep sourceImpl s3 = .next s4 := by
                      simp [s3, s4, executeStep, coreStep, lookupValue, lookup,
                        Fir.LeanIR.Impure.bind]
                    refine ⟨s4, .step h1 (.step h2 (.step h3 (.step h4 (.refl _)))), ?_⟩
                    simp [s4, executeStep, coreStep, observe, ReturnedObservation]
                    exact ⟨rfl, rfl, rfl⟩
                  · -- `¬ SemanticValuesAtAbi [.object] [.object (.tagged 0)]`
                    intro hSem
                    cases hSem with
                    | cons hHead _ => cases hHead
                  · -- `¬ ConcreteExternalRequestRel` when `cReq.paramKinds = #[.object]`
                    intro w' cReq hPK hRel
                    have hArgsSize : cReq.args.size = 1 := hRel.argsSize
                    have hLaneEx : ∃ lane, cReq.args[0]? = some lane := by
                      cases hA : cReq.args[0]? with
                      | some lane => exact ⟨lane, rfl⟩
                      | none =>
                          have hLt : 0 < cReq.args.size := by omega
                          simp [Array.getElem?_eq_getElem hLt] at hA
                    obtain ⟨lane, hLane⟩ := hLaneEx
                    have hValRel := hRel.arguments 0 .object lane (.object (.tagged 0))
                      (by simp [hPK]) hLane rfl
                    cases hValRel
                  · -- `¬ Nonempty (ExternalCallShape ...)`
                    rintro after val ⟨call⟩
                    obtain ⟨_, _, _, hRawU, _, hParamsU, _, _⟩ := rSite.unique call
                    have hRef := call.argumentsRefine
                    rw [← hRawU, ← hParamsU, hRawEq, hParamsEq] at hRef
                    simp [kindsRefine, AbiKind.refines] at hRef

end DirectionalCounterexample

/-! ### Checked Domain Separations: Direct Counter Domain vs Frozen `PaidResponseAt` / `Focus`

These theorems pin the first missing implication and three independent obstructions
on the empty-heap (`rt = {}`) slice between the direct counter domain
(`EffectfulNamedReturn.counter_effectful_invocation`: only `ConcreteRuntimeRel` and
`st.host.externals = counterConcreteImpl`) and the frozen `RootedPaidExternal` stack
(on non-empty heaps, `Focus` additionally demands `ClosureTablesAgree` and
`ClosureAllocationsAbiAligned effectProgram` for live closures, while `rt.globals = []`
already follows from `ConcreteRuntimeRel` together with `staticLayout = []`):

1. **First missing implication (`PaidResponseAt` / `paidExternalEvidence` entry premise):**
   `ConcreteRuntimeRel crt w rt` implies `0 < crt.heap.heapCursor` (`frontierBase`),
   but does **not** imply `crt.heap.heapCursor ≤ wordModulus`, i.e., `AddressSpaceBudget 0`.
2. **Second separation (`paidCallEvidence` / `StateRelated` layer):**
   Even with `AddressSpaceBudget 0` and all other empty-heap frame invariants,
   `counter_effectful_invocation` does not require `st.host.failure? = none`,
   whereas `Focus` forces `st.host.failure? = none`.
3. **Third separation (`Focus` / `LazyCacheGlobalsRel` layer — `Control.lean` regression):**
   Even with `AddressSpaceBudget 0`, `failure? = none`, `ClosureTablesAgree`,
   `ClosureAllocationsAbiAligned`, and `rt.globals = []`, a declared uninitialized concrete
   global (`staticLayout = [(\`foreign, .uint64)]`) is admitted by `counter_effectful_invocation`
   yet makes `Focus` uninhabited for every `reserve : Nat`. -/

private def overLimitRuntime : ConcreteRuntimeState :=
  { heap := { memory := Array.replicate (wordModulus + 8) 0, heapCursor := wordModulus + 8 }
    globals := ConcreteGlobals.declare [] }

private theorem overLimitRuntime_rel :
    ConcreteRuntimeRel overLimitRuntime (initialWitness #[] #[]) ({} : RuntimeState) := by
  have hInit := ConcreteRuntimeRel.moduleInitial #[] #[] []
  have hFront : overLimitRuntime.heap.FrontierInvariant := by
    refine ⟨?_, ?_, ?_⟩
    · change (wordModulus + 8) % target.heapAlignment = 0
      decide
    · simp [overLimitRuntime]
    · intro addr hLo hHi
      simp [overLimitRuntime] at hLo hHi
      omega
  have hLive : LiveHeapRel overLimitRuntime.heap (initialWitness #[] #[]) ({} : RuntimeState) :=
    { frontier := hFront
      frontierBase := by
        change heapBase ≤ wordModulus + 8
        decide
      witnessWellFormed := hInit.heap.witnessWellFormed
      locationsBeforeNext := fun _ _ h => by simp [findCell?] at h
      releaseFuelBound := by
        change 0 * headerBytes ≤ wordModulus + 8
        decide
      descriptorsOwned := fun _ _ h => nomatch h
      descriptorRegion := fun _ _ h => nomatch h
      descriptorDisjoint := fun _ _ _ _ h => nomatch h
      semanticToConcrete := fun _ _ h => by simp [findCell?] at h
      concreteToSemantic := fun _ _ h => nomatch h
      promoted := fun _ _ h => nomatch h }
  exact ⟨hLive, hInit.globals, rfl, hInit.trace⟩

/-- Purely symbolic witness for the first missing implication: `ConcreteRuntimeRel`
does **not** imply `AddressSpaceBudget 0` (nor any `reserve : Nat`), because
`LiveHeapRel` / `FrontierInvariant` carries no upper bound `heapCursor ≤ wordModulus`. -/
theorem concreteRuntimeRel_not_implies_addressSpaceBudget_zero :
    ∃ (crt : ConcreteRuntimeState) (w : RefinementWitness),
      ConcreteRuntimeRel crt w ({} : RuntimeState) ∧
      ∀ reserve : Nat, ¬ crt.heap.AddressSpaceBudget reserve := by
  refine ⟨overLimitRuntime, initialWitness #[] #[], overLimitRuntime_rel, ?_⟩
  intro reserve hBud
  have hEnd := hBud.endWithinAddressSpace
  change wordModulus + 8 + reserve ≤ wordModulus at hEnd
  omega

/-- Separation 1 (blocks applying `PaidResponseAt` / calling `paidExternalEvidence`
via an uninhabited `AddressSpaceBudget` premise, AND makes `Focus` uninhabited):
on the symbolic over-limit-cursor store (`heapCursor = wordModulus + 8`), every other
`Focus` invariant (`failure? = none`, `ClosureTablesAgree`, `ClosureAllocationsAbiAligned`,
empty `globals.staticLayout`) holds and `counter_effectful_invocation` gives full compiled
execution for all inputs and caller suffixes, yet `AddressSpaceBudget reserve` and
`Focus ... reserve` are both uninhabited for every `reserve : Nat`. -/
theorem overLimitCursor_direct_but_no_paid_or_focus (a : UInt64) :
    ∃ sym target hosts ctx fn,
      ∃ (spec : ConcreteSupportedExport effectProgram ctx mainBody sym fn target hosts "main")
        (st : _root_.Wasm.Store Host) (w : RefinementWitness),
      lowerSupported effectProgram = .ok sym ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) ∧
      st.host.externals = counterConcreteImpl ∧
      st.host.failure? = none ∧
      ClosureTablesAgree st w ∧
      ClosureAllocationsAbiAligned effectProgram w ∧
      st.host.runtime.globals.staticLayout = [] ∧
      (∀ reserve : Nat, ¬ st.host.runtime.heap.AddressSpaceBudget reserve) ∧
      (∀ reserve : Nat,
        ¬ Focus spec.toConcreteSupportedFunction counterSourceImpl
            (sourceCodeState ctx {} (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody)
            mainBody reserve
            (concreteStructuredFunctionEntry spec.targetFunction st [.i64 a])) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        ([.i64 a] ++ tail)
        (fun last vs =>
          let rt1 : RuntimeState :=
            { world := 1
              trace := #[semanticExternalEvent (tickRequest a) (.scalar (.uint64 a))] }
          let rt2 : RuntimeState :=
            { rt1 with
              world := 2
              trace := rt1.trace.push
                (semanticExternalEvent (tickRequest a) (.scalar (.uint64 (a + 1)))) }
          RefinedReturnPost rt2 (.scalar (.uint64 (a + 1))) .uint64 tail last vs ∧
          last.host.runtime.world = 2 ∧
          last.host.runtime.trace =
            #[(tickConcreteRequest a).event (.word64 a),
              (tickConcreteRequest a).event (.word64 (a + 1))]) := by
  obtain ⟨sym, target, hosts, ctx, fn, hLow, _, hAdapt, hRes, _, spec, _, _, _, _, _, _, _⟩ :=
    effectProgram_supported_export
  let st : _root_.Wasm.Store Host :=
    { physicalModule.initialStore (α := Host) with
      host := { externals := counterConcreteImpl
                runtime := overLimitRuntime } }
  let w := initialWitness #[] #[]
  have hRt : ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) := overLimitRuntime_rel
  have hNoBud : ∀ reserve : Nat, ¬ st.host.runtime.heap.AddressSpaceBudget reserve := by
    intro reserve hBud
    have hEnd := hBud.endWithinAddressSpace
    change wordModulus + 8 + reserve ≤ wordModulus at hEnd
    omega
  obtain ⟨sym', target', hosts', hLow', _, hAdapt', hRes', _, hRun⟩ :=
    counter_effectful_invocation ({} : RuntimeState) st w hRt rfl a
  have hSymEq : sym' = sym := Except.ok.inj (hLow'.symm.trans hLow)
  subst sym'
  have hTargetEq : target' = target := Except.ok.inj (hAdapt'.symm.trans hAdapt)
  subst target'
  have hHostsEq : hosts' = hosts := Except.ok.inj (hRes'.symm.trans hRes)
  subst hosts'
  refine ⟨sym, target, hosts, ctx, fn, spec, st, w, hLow, hAdapt, hRes, hRt, rfl, rfl,
    ⟨rfl, rfl⟩, ClosureAllocationsAbiAligned.initial _ _ _, rfl, hNoBud, ?_, ?_⟩
  · intro reserve hFocus
    rcases hFocus with ⟨_, _, _, _, st', _, _, _, hOut, _⟩
    have hEq : st' = st := hOut.core.core.focus.targetStoreEq.symm
    have hBud : st'.host.runtime.heap.AddressSpaceBudget reserve :=
      hOut.core.core.resources.current.1.1.budget
    rw [hEq] at hBud
    exact hNoBud reserve hBud
  · intro tail
    simpa [st, overLimitRuntime, UInt64.add_zero] using hRun tail

/-- Separation 2 (enters at `paidCallEvidence` / `StateRelated` inside `Focus`):
even with `AddressSpaceBudget 0`, `ClosureTablesAgree`, `ClosureAllocationsAbiAligned`,
and empty `globals.staticLayout`, a pre-existing `st.host.failure? = some ...` is
admitted by `counter_effectful_invocation` (since `externalStep` clears failure via
`replaceRuntime`) yet makes `Focus` uninhabited for every `reserve : Nat`. -/
theorem dirtyFailure_direct_but_no_focus (a : UInt64) :
    ∃ sym target hosts ctx fn,
      ∃ (spec : ConcreteSupportedExport effectProgram ctx mainBody sym fn target hosts "main")
        (st : _root_.Wasm.Store Host) (w : RefinementWitness),
      lowerSupported effectProgram = .ok sym ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) ∧
      st.host.externals = counterConcreteImpl ∧
      st.host.runtime.heap.AddressSpaceBudget 0 ∧
      ClosureTablesAgree st w ∧
      ClosureAllocationsAbiAligned effectProgram w ∧
      st.host.runtime.globals.staticLayout = [] ∧
      st.host.failure? ≠ none ∧
      (∀ reserve : Nat,
        ¬ Focus spec.toConcreteSupportedFunction counterSourceImpl
            (sourceCodeState ctx {} (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody)
            mainBody reserve
            (concreteStructuredFunctionEntry spec.targetFunction st [.i64 a])) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        ([.i64 a] ++ tail)
        (fun last vs =>
          let rt1 : RuntimeState :=
            { world := 1
              trace := #[semanticExternalEvent (tickRequest a) (.scalar (.uint64 a))] }
          let rt2 : RuntimeState :=
            { rt1 with
              world := 2
              trace := rt1.trace.push
                (semanticExternalEvent (tickRequest a) (.scalar (.uint64 (a + 1)))) }
          RefinedReturnPost rt2 (.scalar (.uint64 (a + 1))) .uint64 tail last vs ∧
          last.host.runtime.world = 2 ∧
          last.host.runtime.trace =
            #[(tickConcreteRequest a).event (.word64 a),
              (tickConcreteRequest a).event (.word64 (a + 1))]) := by
  obtain ⟨sym, target, hosts, ctx, fn, hLow, _, hAdapt, hRes, _, spec, _, _, _, _, _, _, _⟩ :=
    effectProgram_supported_export
  let st : _root_.Wasm.Store Host :=
    { physicalModule.initialStore (α := Host) with
      host := { externals := counterConcreteImpl
                failure? := some (.arityMismatch 0 0) } }
  let w := initialWitness #[] #[]
  have hRt : ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial #[] #[] []
  obtain ⟨sym', target', hosts', hLow', _, hAdapt', hRes', _, hRun⟩ :=
    counter_effectful_invocation ({} : RuntimeState) st w hRt rfl a
  have hSymEq : sym' = sym := Except.ok.inj (hLow'.symm.trans hLow)
  subst sym'
  have hTargetEq : target' = target := Except.ok.inj (hAdapt'.symm.trans hAdapt)
  subst target'
  have hHostsEq : hosts' = hosts := Except.ok.inj (hRes'.symm.trans hRes)
  subst hosts'
  refine ⟨sym, target, hosts, ctx, fn, spec, st, w, hLow, hAdapt, hRes, hRt, rfl,
    ⟨by decide, by decide⟩, ⟨rfl, rfl⟩, ClosureAllocationsAbiAligned.initial _ _ _, rfl,
    by simp [st], ?_, ?_⟩
  · intro reserve hFocus
    rcases hFocus with ⟨_, _, _, _, st', _, _, _, hOut, _⟩
    have hEq : st' = st := hOut.core.core.focus.targetStoreEq.symm
    have hClear : st'.host.failure? = none := hOut.core.core.focus.stateRelated.2.1
    rw [hEq] at hClear
    simp [st] at hClear
  · intro tail
    simpa [st, UInt64.add_zero] using hRun tail

/-- Separation 3 (`Control.lean` regression — enters at `LazyCacheGlobalsRel.hostLayout`
inside `Focus`): even when `AddressSpaceBudget 0`, `failure? = none`, `ClosureTablesAgree`,
`ClosureAllocationsAbiAligned`, and `rt.globals = []` ALL hold, declaring one unused
uninitialized concrete global `[(\`foreign, .uint64)]` is admitted by
`counter_effectful_invocation` across all inputs and caller suffixes, yet makes `Focus`
uninhabited for every `reserve : Nat`. -/
theorem unusedGlobal_direct_but_no_focus (a : UInt64) :
    ∃ sym target hosts ctx fn,
      ∃ (spec : ConcreteSupportedExport effectProgram ctx mainBody sym fn target hosts "main")
        (st : _root_.Wasm.Store Host) (w : RefinementWitness),
      lowerSupported effectProgram = .ok sym ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) ∧
      st.host.externals = counterConcreteImpl ∧
      st.host.failure? = none ∧
      ClosureTablesAgree st w ∧
      ClosureAllocationsAbiAligned effectProgram w ∧
      st.host.runtime.heap.AddressSpaceBudget 0 ∧
      st.host.runtime.globals.staticLayout ≠ [] ∧
      (∀ reserve : Nat,
        ¬ Focus spec.toConcreteSupportedFunction counterSourceImpl
            (sourceCodeState ctx {} (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody)
            mainBody reserve
            (concreteStructuredFunctionEntry spec.targetFunction st [.i64 a])) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        ([.i64 a] ++ tail)
        (fun last vs =>
          let rt1 : RuntimeState :=
            { world := 1
              trace := #[semanticExternalEvent (tickRequest a) (.scalar (.uint64 a))] }
          let rt2 : RuntimeState :=
            { rt1 with
              world := 2
              trace := rt1.trace.push
                (semanticExternalEvent (tickRequest a) (.scalar (.uint64 (a + 1)))) }
          RefinedReturnPost rt2 (.scalar (.uint64 (a + 1))) .uint64 tail last vs ∧
          last.host.runtime.world = 2 ∧
          last.host.runtime.trace =
            #[(tickConcreteRequest a).event (.word64 a),
              (tickConcreteRequest a).event (.word64 (a + 1))]) := by
  obtain ⟨sym, target, hosts, ctx, fn, hLow, _, hAdapt, hRes, _, spec, _, _, _, _, _, _, _⟩ :=
    effectProgram_supported_export
  let st : _root_.Wasm.Store Host :=
    { physicalModule.initialStore (α := Host) with
      host := { externals := counterConcreteImpl
                runtime := { globals := ConcreteGlobals.declare [(`foreign, .uint64)] } } }
  let w := initialWitness #[] #[]
  have hRt : ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial #[] #[] [(`foreign, .uint64)]
  have hInitEmpty : sym.initializers = #[] := by
    have hMap := effectProgram_initializers_empty
    rw [hLow] at hMap
    exact Except.ok.inj hMap
  obtain ⟨sym', target', hosts', hLow', _, hAdapt', hRes', _, hRun⟩ :=
    counter_effectful_invocation ({} : RuntimeState) st w hRt rfl a
  have hSymEq : sym' = sym := Except.ok.inj (hLow'.symm.trans hLow)
  subst sym'
  have hTargetEq : target' = target := Except.ok.inj (hAdapt'.symm.trans hAdapt)
  subst target'
  have hHostsEq : hosts' = hosts := Except.ok.inj (hRes'.symm.trans hRes)
  subst hosts'
  refine ⟨sym, target, hosts, ctx, fn, spec, st, w, hLow, hAdapt, hRes, hRt, rfl, rfl,
    ⟨rfl, rfl⟩, ClosureAllocationsAbiAligned.initial _ _ _, ⟨by decide, by decide⟩,
    ?_, ?_, ?_⟩
  · intro hEq
    change [(`foreign, AbiKind.uint64)] = [] at hEq
    cases hEq
  · intro reserve hFocus
    rcases hFocus with ⟨_, _, _, _, st', _, _, _, hOut, _⟩
    have hEq : st' = st := hOut.core.core.focus.targetStoreEq.symm
    have hLayout : st'.host.runtime.globals.staticLayout = cacheDeclarations sym :=
      hOut.core.core.resources.current.1.1.2.1.hostLayout
    rw [hEq] at hLayout
    simp [st, ConcreteGlobals.staticLayout_declare, cacheDeclarations, hInitEmpty] at hLayout
  · intro tail
    simpa [st, UInt64.add_zero] using hRun tail

/-! ### Fixed-Witness vs Store-Level Control (`witnessChoice`)

Unlike the three store-level separations above (which mutate `st` and prove
`∀ reserve, ¬ Focus ... st ...` across **every** witness), the control below keeps
the store `st`, source runtime `{}`, and program `p` completely unchanged and varies
only the supplied proof witness. It refutes deriving `ClosureTablesAgree` for an
arbitrary fixed witness without excluding `st` from `Focus` (`good` satisfies
`ClosureTablesAgree` on the exact same store). -/

/-- Two-witness control on the unchanged `initialStore`: appending an extra name to
the witness dispatch table alone preserves `ConcreteRuntimeRel` and
`ClosureAllocationsAbiAligned` on `{}`, while breaking `ClosureTablesAgree`.
Distinguishes fixed-witness failure from store-level `Focus` exclusion. -/
theorem witnessChoice_fixed_witness_tables_disagree (sym : Fir.Wasm.Module)
    (m : _root_.Wasm.Module) (provider : ConcreteExternalImpl)
    (p : Fir.LeanIR.ImpureProgram) :
    let st := initialStore sym m provider
    let good := initialWitness (closureDispatch sym) (closureDescriptors sym)
    let other := initialWitness ((closureDispatch sym).push `extra) (closureDescriptors sym)
    ConcreteRuntimeRel st.host.runtime good {} ∧
    ConcreteRuntimeRel st.host.runtime other {} ∧
    ClosureAllocationsAbiAligned p good ∧
    ClosureAllocationsAbiAligned p other ∧
    ClosureTablesAgree st good ∧
    ¬ ClosureTablesAgree st other := by
  intro st good other
  refine ⟨ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym),
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym),
    ClosureAllocationsAbiAligned.initial _ _ _,
    ClosureAllocationsAbiAligned.initial _ _ _,
    ⟨rfl, rfl⟩, ?_⟩
  intro bad
  have mismatch : (closureDispatch sym).push `extra = closureDispatch sym := bad.dispatch
  have lengths := congrArg Array.size mismatch
  simp at lengths

end FirBlueprint.Targets.RootedPaidExternalExamples
