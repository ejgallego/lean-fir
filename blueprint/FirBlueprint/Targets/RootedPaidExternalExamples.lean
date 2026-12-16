import FirBlueprint.Targets.RootedPaidExternal
import FirBlueprint.Targets.TaggedCallsPromotion
import FirBlueprint.Targets.EffectfulNamedReturn
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.NamedFrame
import FirTalos.ConcreteSupportedPipeline

/-! Two structurally distinct real consumers of `Rooted.paidExternalAdvance`:

1. **Positive-cost promoted `Nat.add 2147483647 + 1` (charge `40`, both operands
   immediate)** on `TaggedCalls.program .plus`:
   - `40` fits (`40 ≤ 40`), consumes the exact `40`-byte reserve into `0` at the
     continuation `Focus`, moves `heapCursor` from `1024` to `1064`, and lifts
     to `ConcreteExportTerminatesWith` across all caller stack suffixes;
   - `39` (the actual `LCNFEntryCondition ... 39` certificate on the same fresh
     store) fails the fit test `¬ (40 ≤ 39)`, while `TaggedCalls.promotedBoundary`
     records the separate physical cutoff (`cursor + 40 ≤ wordModulus`).

2. **Effectful world-mutating `tick` (`EffectfulNamedReturn.effectProgram`)**
   under `counterSourceImpl` / `counterConcreteImpl`:
   - `counter_paidExternalHandler` satisfies `PaidExternalHandler` at zero cost
     via `PaidResponseAt.ofNonAllocating` and the shared below-frame response
     lemma `EffectfulNamedReturn.counter_response_refines`;
   - `shifted_fails_paidExternalHandler` proves `shiftedConcreteImpl` fails the
     local paid external condition for any payable price and any `extra`;
   - `effectProgram_supported_export` and `counter_effectful_via_paidExternal_of_layout`
     share one `NamedEntry.named_generated_export` construction for the generated
     internal declaration row and `"main"` export;
   - `counter_effectful_via_paidExternal_of_layout` omits the redundant
     `rt.globals = []` premise (deriving it via `empty_globals_of_empty_layout`),
     builds its initial `Focus` and parameter arity from the generated row via
     `NamedEntry.entryFrame`, chains two `paidExternalAdvance_of_rows` steps
     (deriving static call-site layout directly from `Focus` via
     `ExternalSite.currentRows`), reads local `s` directly from the continuation
     `Focus`'s validated state for `returnFocus`, and finishes via
     `terminalExport_of_rootedYield` + `namedReturn_of_bodyTrace`,
     preserving exact `world = rt.world + 2`, **literal concrete trace prefix
     equality**, unchanged cursor, and arbitrary caller stack suffixes;
   - `counter_effectful_via_paidExternal` preserves the earlier compatibility
     signature by delegating to `counter_effectful_via_paidExternal_of_layout`;
   - `EffectfulNamedReturn.counter_effectful_invocation` is retained untouched.

3. **Checked domain separations (empty-heap `rt = {}` slice) and witness control**:
   - `concreteRuntimeRel_not_implies_addressSpaceBudget_zero` pins the first
     missing implication (`ConcreteRuntimeRel ↛ AddressSpaceBudget 0`);
   - `overLimitCursor_direct_but_no_paid_or_focus`, `dirtyFailure_direct_but_no_focus`,
     and `unusedGlobal_direct_but_no_focus` (`Control.lean` regression) prove
     three independent store-level obstructions where `counter_effectful_invocation`
     succeeds yet `Focus` is uninhabited for every `reserve : Nat`;
   - `witnessChoice_fixed_witness_tables_disagree` separates fixed-witness
     `ClosureTablesAgree` failure on the unchanged `initialStore` from store-level
     `Focus` exclusion. -/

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
assembled directly from `paidExternalAdvance` + `returnFocus` +
`terminalExport_of_rootedYield` + `NamedEvidence.namedReturn_of_bodyTrace`,
yielding exact fuel threshold `6` (`5 → .outOfFuel`) and arbitrary caller stack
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
  obtain ⟨sym, target, hosts, ctx, fn, low, valid, ad, res, row, spec, same, root, localEq⟩ :=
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
  obtain ⟨hKind, hCallImpl, _⟩ := TaggedCalls.response .plus {} ha hb
  obtain ⟨site, hSiteKind, hSiteResp, _⟩ :=
    TaggedCalls.site spec.contextProgram localEq hKind hCallImpl
  have hPure := ready40.2.cacheFrame.1.1.2
  have hFits : (TaggedCalls.result .plus 2147483647 1).cost ≤ 40 := by omega
  obtain ⟨hSrc3, len, mid, cReq, cResp, hPath1, hFocus1, _, _, _, _, _, hRtAfter, _, hCur⟩ :=
    paidExternalAdvance
      (extra := fun _ crt cResp =>
        cResp.heap.heapCursor = crt.heap.heapCursor + (TaggedCalls.result .plus 2147483647 1).cost)
      (cost := (TaggedCalls.result .plus 2147483647 1).cost)
      site
      (by
        rw [hSiteResp]
        exact PaidResponseAt.ofPureShape hPure.1 hPure.2.1 hPure.2.2 hSiteKind)
      hFits aligned
  have hOutLoc : getLocal ctx TaggedCalls.out = .ok (.localGet TaggedCalls.out, .tobject) := by
    simp [getLocal, findLocalKind?, localEq, TaggedCalls.bindings,
      TaggedCalls.out, TaggedCalls.x, TaggedCalls.y]
  have hOutTyped : SemanticValueAtAbi spec.sourceResultKind
      (TaggedCalls.output .plus 2147483647 1 {}) := by
    rw [root]
    exact .tobject _
  obtain ⟨src, retCount, last, witness, hSrcRet, hRtEq, hDone, hPathRet, hTerm, hStoreEq⟩ :=
    returnFocus (id := TaggedCalls.out) (actual := .tobject)
      (by simp [lookup, Fir.LeanIR.Impure.bind, TaggedCalls.binder, TaggedCalls.out, TaggedCalls.output])
      hOutLoc (by rw [root]; rfl) hOutTyped hFocus1
  have hSrc4 : ExecSteps (TaggedCalls.implementation .plus) 4
      (sourceCodeState ctx {} (TaggedCalls.inputs 2147483647 1) (TaggedCalls.code .plus)) src := by
    cases hSrc3 with
    | step s1 r1 =>
      cases r1 with
      | step s2 r2 =>
        cases r2 with
        | step s3 r3 =>
          cases r3
          exact .step s1 (.step s2 (.step s3 hSrcRet))
  have hCur1064 : last.store.host.runtime.heap.heapCursor = 1064 := by
    rw [hStoreEq, hRtAfter]
    change cResp.heap.heapCursor = 1064
    rw [hCur]
    change heap.heapCursor + (TaggedCalls.result .plus 2147483647 1).cost = 1064
    rw [atBase, hCost]
  obtain ⟨_, _, hEmptyExport⟩ := terminalExport_of_rootedYield
    (extra := fun st => st.host.runtime.heap.heapCursor = 1064)
    spec ready40.1 hRtEq hDone (hPath1.trans hPathRet) hTerm hCur1064
  have hStart : executeStep validationExternals
      (initialState (TaggedCalls.program .plus) TaggedCalls.name
        #[TaggedCalls.input 2147483647, TaggedCalls.input 1] {}) =
      .next (sourceCodeState ctx {} (TaggedCalls.inputs 2147483647 1) (TaggedCalls.code .plus)) := by
    simp only [sourceCodeState, spec.contextProgram]
    rfl
  obtain ⟨_, hSteps5, _, _, hEmpty, _, hRuns, hExported⟩ :=
    namedReturn_of_bodyTrace hStart (TaggedCalls.included .plus) hSrc4 hDone
      (show (ReturnedObservation (TaggedCalls.final .plus 2147483647 1 {})
        (TaggedCalls.output .plus 2147483647 1 {})).outcome =
        .returned (TaggedCalls.output .plus 2147483647 1 {}) from rfl)
      spec.exported spec.notImport spec.targetFunctionFound ready40.1
      (by simpa only [hRtEq] using hEmptyExport)
  rw [root] at hExported
  refine ⟨sym, target, hosts, ctx, fn, low, valid, ad, res, spec,
    middle, heap, l, r, w, src, first, second, atBase, ready40, ready39, hCost, by omega,
    SourceFuel.exhausted_iff.mpr hSteps5, hRtEq, hEmpty, hRuns, hExported⟩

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
  have hDir : ∀ r : ExternalSite.Rows ctx
      (letDecl dst u64Type (.fap `tick #[.fvar argVar])) `tick #[.fvar argVar] tickDecl,
      r.profile.directional = true := by
    intro row
    have hSig : row.params = #[.uint64] ∧ row.result = .uint64 := by
      have h1 := row.sig
      have h2 : ExternalTypes.signature
          { params := tickDecl.params.map (·.type), result := tickDecl.type } =
          .ok { params := #[.uint64], results := #[.uint64] } := by cbv
      have hEq := Except.ok.inj (h1.symm.trans h2)
      have hP : row.params = #[.uint64] := congrArg Signature.params hEq
      have hR : row.result = .uint64 := by
        simpa using congrArg Signature.results hEq
      exact ⟨hP, hR⟩
    have hWide : row.params.toList.all ExternalSite.wide = true := by
      rw [hSig.1]; rfl
    obtain ⟨hSame, hRef⟩ := ExternalSite.agree row.lanes hWide
    have hRawEq : row.raw = row.emitted := by simpa using congrArg List.toArray hSame
    have hLen : row.raw.size = row.params.size := by
      simpa [← hRawEq] using row.lanes.normalizedLength
    have hDeclKind : row.declared = .uint64 :=
      Except.ok.inj (row.annotation.symm.trans hLetKind)
    simp only [ExternalSite.Profile.directional, ExternalSite.Rows.profile, kindsRefine,
      ← Array.all_toList, Array.toList_zip, hLen, hRef, hDeclKind, hSig.2,
      beq_iff_eq, Bool.and_eq_true]
    simp [hRawEq]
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

/-- End-to-end two-call effectful execution of `EffectfulNamedReturn.effectProgram`
under `counterSourceImpl` / `counterConcreteImpl` proved 100% through
`NamedEntry.named_generated_export` + `NamedEntry.entryFrame` + two applications of
`Rooted.paidExternalAdvance_of_rows` + `returnFocus` +
`terminalExport_of_rootedYield` + `NamedEvidence.namedReturn_of_bodyTrace`.

Unlike the compatibility wrapper `counter_effectful_via_paidExternal`, this core
theorem omits the redundant `rt.globals = []` premise and derives it internally from
`ConcreteRuntimeRel` and `st.host.runtime.globals.staticLayout = []` via
`empty_globals_of_empty_layout`. Target function, parameter arity, `StateRelated`,
and `ConcreteLocalFrameAligned` are supplied by `NamedEntry.entryFrame` on the
generated declaration row, and final local lookup for `s` is read directly from the
continuation `Focus`'s validated state. Retains exact `world = rt.world + 2`,
**literal concrete trace prefix equality**, unchanged `heapCursor`, least source fuel
threshold `9`, and arbitrary caller stack suffixes. -/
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
  obtain ⟨sym, target, hosts, ctx, fn, hLow, hVal, hAdapt, hRes, _hMod,
      row, spec, hSame, hCaches, _hDecl, hResKind, _hIdx⟩ :=
    effectProgram_generated_export
  -- Derive empty source globals where `hRt` and `hGlobalsSt` meet.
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
  -- Build initial `Focus` and parameter arity from the generated row via `NamedEntry.entryFrame`.
  have hKnown : Fir.Wasm.declarationParameterKinds? effectProgram mainDecl = some #[.uint64] := by
    cbv
  have hBound : bindParams mainDecl.params #[.scalar (.uint64 a)] =
      .ok (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) := rfl
  have hRepr : ConstructorArgumentsRelated w [.uint64] ([Wasm.Value.i64 a]).reverse
      [.scalar (.uint64 a)] := .cons (.word64 .uint64) .nil
  have hPureVac := pure_laws_do_not_select_tick.1 st.host.externals
  obtain ⟨hFrameRow, hArityRow⟩ :=
    entryFrame row hKnown hBound hRepr hRt hClear hTables hBudget hCache hAbi
      hPureVac.1 hPureVac.2.1 hPureVac.2.2
  have hFrame : ConcreteReuseCapacityCacheAbiFrame ctx sym fn counterSourceImpl [] reserve
      rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) st
      (spec.targetFunction.toLocals ([Wasm.Value.i64 a]).reverse) w := by
    simpa only [hSame] using hFrameRow
  have hArity : ([Wasm.Value.i64 a]).length = spec.targetFunction.numParams := by
    simpa only [hSame] using hArityRow
  have hFocus0 : Focus spec.toConcreteSupportedFunction counterSourceImpl
      (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody)
      mainBody reserve
      (concreteStructuredFunctionEntry spec.targetFunction st [.i64 a]) :=
    focus (spec.validatedCodeRoot hCaches hFrame)
      (spec.validatedCodeRoot_rootResult hCaches hFrame)
  -- Call 1: `r := tick x` via `tick_paidExternal_step` (`paidExternalAdvance_of_rows`)
  obtain ⟨hSrc1, len1, mid1, hPath1, hFocus1, hExt1, hW1, hT1, hC1⟩ :=
    tick_paidExternal_step
      (dst := r) (argVar := x) (tail := .let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s))
      (arg := a) hExt rfl hFocus0
  -- Call 2: `s := tick r` via `tick_paidExternal_step` (`paidExternalAdvance_of_rows`)
  obtain ⟨hSrc2, len2, mid2, hPath2, hFocus2, _hExt2, hW2, hT2, hC2⟩ :=
    tick_paidExternal_step
      (dst := s) (argVar := r) (tail := .return s) (arg := v1) hExt1
      (by simp [lookup, Fir.LeanIR.Impure.bind]; rfl) hFocus1
  have hRt2Match :
      { rt1 with
        world := rt1.world + 1
        trace := rt1.trace.push
          (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 (v1 + UInt64.ofNat rt1.world)))) } =
        rt2 := by
    simp [rt1, rt2, v2, Nat.add_assoc]
  rw [hRt2Match] at hSrc2 hFocus2
  -- Return: `.return s` via `returnFocus`, reading `getLocal ctx s` directly from `hFocus2`.
  obtain ⟨actual, hSLoc, hCompat⟩ :
      ∃ actual, getLocal ctx s = .ok (.localGet s, actual) ∧
        actual.leanCompatible spec.sourceResultKind = true := by
    obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := hFocus2
    obtain ⟨_, locals, _, _, valFocus, agrees, _⟩ := current.core.validation
    have hSup := valFocus.supported
    cases hFind : findLocalKind? locals s with
    | none => simp [supportedCodeWithJoins, hFind] at hSup
    | some actual =>
        exact ⟨actual, agrees hFind, by simpa [supportedCodeWithJoins, hFind] using hSup⟩
  obtain ⟨src, retCount, last, witness, hSrc3, hRtEq, hDone, hPath3, hTerm, hStore3⟩ :=
    returnFocus (id := s) (val := .scalar (.uint64 v2)) (actual := actual)
      (by simp only [lookup, Fir.LeanIR.Impure.bind, beq_self_eq_true, ↓reduceIte]; rfl)
      hSLoc hCompat (by rw [hResKind]; exact .uint64) hFocus2
  -- Chain 3 + 3 + 1 = 7 body steps
  have hBody7 : ExecSteps counterSourceImpl 7
      (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody) src := by
    cases hSrc1 with
    | step a1 r1 =>
      cases r1 with
      | step a2 r2 =>
        cases r2 with
        | step a3 r3 =>
          cases r3
          cases hSrc2 with
          | step b1 s1 =>
            cases s1 with
            | step b2 s2 =>
              cases s2 with
              | step b3 s3 =>
                cases s3
                exact .step a1 (.step a2 (.step a3 (.step b1 (.step b2 (.step b3 hSrc3)))))
  have hExtraLast :
      last.store.host.runtime.world = rt.world + 2 ∧
      last.store.host.runtime.trace =
        (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
          ((tickConcreteRequest v1).event (.word64 v2)) ∧
      last.store.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor := by
    rw [hStore3]
    refine ⟨?_, ?_, ?_⟩
    · rw [hW2, hW1]
      change st.host.runtime.world + 1 + 1 = rt.world + 2
      rw [hRt.world]
    · rw [hT2, hT1]; rfl
    · rw [hC2, hC1]; rfl
  obtain ⟨_, _, hEmptyExport⟩ :=
    terminalExport_of_rootedYield
      (extra := fun s =>
        s.host.runtime.world = rt.world + 2 ∧
        s.host.runtime.trace =
          (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
            ((tickConcreteRequest v1).event (.word64 v2)) ∧
        s.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor)
      spec hArity hRtEq hDone ((hPath1.trans hPath2).trans hPath3) hTerm hExtraLast
  have hStart : executeStep counterSourceImpl
      (initialState effectProgram `main #[.scalar (.uint64 a)] rt) =
      .next (sourceCodeState ctx rt (Fir.LeanIR.Impure.bind [] x (.scalar (.uint64 a))) mainBody) := by
    simp only [sourceCodeState, spec.contextProgram]
    rfl
  obtain ⟨_, _, _, _, _, _, hRuns, hExported⟩ :=
    namedReturn_of_bodyTrace hStart (ExternalReplay.Included.refl counterSourceImpl)
      hBody7 hDone
      (show (ReturnedObservation rt2 (.scalar (.uint64 v2))).outcome =
        .returned (.scalar (.uint64 v2)) from rfl)
      spec.exported spec.notImport spec.targetFunctionFound hArity
      (by simpa only [hRtEq] using hEmptyExport)
  rw [hResKind, hRtEq] at hExported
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
