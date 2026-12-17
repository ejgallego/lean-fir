import FirBlueprint.Targets.RootedPaidExternalExamples

/-! Executable control and axiom audit for `RootedPaidExternal` and
`RootedPaidExternalExamples`:
1. Client 1 (`TaggedCalls.program .plus` at `(2147483647, 1)`, charge `40`):
   - source fuel cutoff (`5 → .outOfFuel`, `6 → .done`),
   - fresh-heap Wasm execution moves `heapCursor` from `1024` to `1064` (+40),
     preserves caller stack sentinel `[.i64 99]`, and decodes to `2147483648`,
   - physical exhaustion control: `wordModulus - 32` traps with
     `.target (.memory (.addressSpaceExhausted (wordModulus + 8)))` before growing
     linear memory (complementary `wordModulus - 40` fit proved by
     `TaggedCalls.promotedBoundary`).
2. Client 2 (`EffectfulNamedReturn.effectProgram`, `counterConcreteImpl`):
   - source fuel cutoff (`8 → .outOfFuel`, `9 → .done`),
   - Wasm execution across `(0, 0)`, `(5, 3)`, `(UInt64.max, 7)` increments `world`
     by `+2`, records the exact ordered 2-event concrete trace, leaves
     `heapCursor = 1024` unchanged, and preserves caller stack sentinel `[.i64 77]`,
   - negative control: `shiftedConcreteImpl` returns `3` vs source `1` at `(0, 0)`,
   - domain regressions (low-memory fresh heaps): declared uninitialized global
     `[(\`foreign, .uint64)]` (`Control.lean` witness), dirty `failure? := some ...`,
     and nonempty prior concrete trace prefix `#[priorEv]` all succeed on the
     compiled export preserving history, `world`, and `failure?.isNone`.
3. Retention checks on `EffectfulNamedReturn.counter_effectful_invocation`,
   `TaggedCalls.promotedBoundary`, the returning-path external binding stack
   (`paidExternalAdvance_of_returning(_wide)`, `returningExternalLet_then(_wide)`,
   `returningExternalLet_return_export(_wide)`), parametric `effectProgram`
   returning-path consumers, negative controls (`staging_does_not_imply_returning_or_responds`
   and `DirectionalCounterexample.coarseTObject_to_preciseObject_refutes_dropping_dir`),
   the stronger `hGlobalsRt`-free `counter_effectful_via_paidExternal_of_layout`
   core theorem, and the fixed-witness `witnessChoice_fixed_witness_tables_disagree`
   control, plus `#print axioms` on all 50 core, returning-path, extracted, direct,
   client, negative-control, domain-separation, and witness-control theorems. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete
open FirBlueprint.Targets.Rooted
open FirBlueprint.Targets.RootedPaidExternalExamples
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Tests.RootedPaidExternal

run_cmd do
  -- Client 1: promoted Nat.add (2147483647 + 1), positive cost 40
  let .ok sm1 := lowerSupported (FirBlueprint.Targets.TaggedCalls.program .plus)
    | throwError "lowering failed for TaggedCalls.plus"
  let .ok () := validateModule sm1
    | throwError "validation failed for TaggedCalls.plus"
  let .ok target1 := FirTalos.adapt sm1
    | throwError "adaptation failed for TaggedCalls.plus"
  let .ok hosts1 := FirTalos.Concrete.resolveHosts sm1
    | throwError "host resolution failed for TaggedCalls.plus"
  let m1 := target1.wasmModule
  let some idx1 := m1.findExport FirBlueprint.Targets.TaggedCalls.name.toString
    | throwError "missing export for TaggedCalls.plus"
  let args1 : Array Value :=
    #[FirBlueprint.Targets.TaggedCalls.input 2147483647,
      FirBlueprint.Targets.TaggedCalls.input 1]
  let .outOfFuel _ :=
      runProgram 5 validationExternals (FirBlueprint.Targets.TaggedCalls.program .plus)
        FirBlueprint.Targets.TaggedCalls.name args1 {}
    | throwError "TaggedCalls.plus source finished too early at fuel 5"
  let .done obs1 :=
      runProgram 6 validationExternals (FirBlueprint.Targets.TaggedCalls.program .plus)
        FirBlueprint.Targets.TaggedCalls.name args1 {}
    | throwError "TaggedCalls.plus source did not finish at fuel 6"
  unless obs1.outcome == .returned (FirBlueprint.Targets.TaggedCalls.output .plus 2147483647 1 {}) do
    throwError "unexpected TaggedCalls.plus source outcome"
  let start1 := initialStore sm1 m1 (FirBlueprint.Targets.TaggedCalls.handler .plus)
  let .ok (midHeap, lWord) := allocateNatural start1.host.runtime.heap 2147483647
    | throwError "failed to allocate left immediate operand"
  let .ok (inHeap, rWord) := allocateNatural midHeap 1
    | throwError "failed to allocate right immediate operand"
  unless inHeap.heapCursor == 1024 do
    throwError "expected immediate operands at cursor 1024, got {inHeap.heapCursor}"
  let st1 : _root_.Wasm.Store Host :=
    { start1 with
      host := { start1.host with
        runtime := { start1.host.runtime with heap := inHeap } } }
  let params1 := FirBlueprint.Targets.TaggedCalls.params lWord rWord
  let .Success [.i32 outWord, .i64 99] final1 :=
      _root_.Wasm.run 64 m1 idx1 st1 (params1 ++ [.i64 99]) hosts1.env
    | throwError "TaggedCalls.plus Wasm run failed or disturbed caller stack"
  unless final1.host.failure?.isNone do
    throwError "TaggedCalls.plus set unexpected host failure"
  unless final1.host.runtime.heap.heapCursor == 1064 do
    throwError "expected cursor 1064 (+40), got {final1.host.runtime.heap.heapCursor}"
  unless FirBlueprint.Targets.TaggedCalls.read? .plus final1 [.i32 outWord] == some 2147483648 do
    throwError "TaggedCalls.plus decoded wrong result"
  -- Physical exhaustion control: cursor at wordModulus - 32 traps BEFORE growing memory
  -- with `addressSpaceExhausted (wordModulus + 8)` (the complementary `wordModulus - 40`
  -- fit side is proved symbolically by `TaggedCalls.promotedBoundary`).
  let stShort : _root_.Wasm.Store Host :=
    { start1 with
      host := { start1.host with
        runtime := { start1.host.runtime with
          heap := { start1.host.runtime.heap with heapCursor := wordModulus - 32 } } } }
  match _root_.Wasm.run 64 m1 idx1 stShort params1 hosts1.env with
  | .Trap trapStore _ =>
      match trapStore.host.failure? with
      | some (.runtime (.target (.memory (.addressSpaceExhausted needed)))) =>
          unless needed == wordModulus + 8 do
            throwError "expected addressSpaceExhausted (wordModulus + 8), got {needed}"
      | _ => throwError "wordModulus - 32 trapped without addressSpaceExhausted"
  | _ => throwError "wordModulus - 32 unexpectedly succeeded"

  -- Client 2: effectful tick (`EffectfulNamedReturn.effectProgram`)
  let .ok sm2 := lowerSupported FirBlueprint.Targets.EffectfulNamedReturn.effectProgram
    | throwError "lowering failed for effectProgram"
  let .ok () := validateModule sm2
    | throwError "validation failed for effectProgram"
  let .ok target2 := FirTalos.adapt sm2
    | throwError "adaptation failed for effectProgram"
  let .ok hosts2 := FirTalos.Concrete.resolveHosts sm2
    | throwError "host resolution failed for effectProgram"
  let m2 := target2.wasmModule
  let some idx2 := m2.findExport "main"
    | throwError "missing main export for effectProgram"
  let checkEvent (ev : ConcreteExternalEvent) (argVal resVal : UInt64) :
      Elab.Command.CommandElabM Unit := do
    unless ev.name == `tick && ev.paramKinds == #[.uint64] && ev.resultKind == .uint64 do
      throwError "unexpected concrete event metadata"
    match ev.args.toList, ev.result with
    | [.word64 gotArg], .word64 gotRes =>
        unless gotArg == argVal && gotRes == resVal do
          throwError "concrete event payload mismatch"
    | _, _ => throwError "unexpected concrete event lane shape"
  for (a, w0) in ([(0, 0), (5, 3), (18446744073709551615, 7)] : List (UInt64 × Nat)) do
    let rt0 : RuntimeState := { ({} : RuntimeState) with world := w0 }
    let v1 : UInt64 := a + UInt64.ofNat w0
    let v2 : UInt64 := v1 + UInt64.ofNat (w0 + 1)
    let .outOfFuel _ :=
        runProgram 8 FirBlueprint.Targets.EffectfulNamedReturn.counterSourceImpl
          FirBlueprint.Targets.EffectfulNamedReturn.effectProgram `main
          #[.scalar (.uint64 a)] rt0
      | throwError "effectProgram source finished too early at fuel 8"
    let .done obs2 :=
        runProgram 9 FirBlueprint.Targets.EffectfulNamedReturn.counterSourceImpl
          FirBlueprint.Targets.EffectfulNamedReturn.effectProgram `main
          #[.scalar (.uint64 a)] rt0
      | throwError "effectProgram source did not finish at fuel 9"
    unless obs2.outcome == .returned (.scalar (.uint64 v2)) && obs2.world == w0 + 2 do
      throwError "unexpected effectProgram source outcome or world"
    let base2 := initialStore sm2 m2 FirBlueprint.Targets.EffectfulNamedReturn.counterConcreteImpl
    let st2 : _root_.Wasm.Store Host :=
      { base2 with
        host := { base2.host with
          runtime := { base2.host.runtime with world := w0 } } }
    let .Success [.i64 got2, .i64 77] final2 :=
        _root_.Wasm.run 64 m2 idx2 st2 [.i64 a, .i64 77] hosts2.env
      | throwError "effectProgram Wasm run failed or disturbed caller stack"
    unless got2 == v2 && final2.host.failure?.isNone do
      throwError "effectProgram Wasm return mismatch"
    unless final2.host.runtime.world == w0 + 2 do
      throwError "effectProgram Wasm world mismatch"
    unless final2.host.runtime.heap.heapCursor == 1024 do
      throwError "effectProgram unexpectedly moved heapCursor"
    match final2.host.runtime.trace.toList with
    | [ev1, ev2] =>
        checkEvent ev1 a v1
        checkEvent ev2 v1 v2
    | _ => throwError "effectProgram literal concrete trace mismatch"
  -- Negative control: shiftedConcreteImpl returns 3 at (0, 0) while source returns 1
  let shiftedStore := initialStore sm2 m2 FirBlueprint.Targets.EffectfulNamedReturn.shiftedConcreteImpl
  let .Success [.i64 shiftedGot] shiftedFinal :=
      _root_.Wasm.run 64 m2 idx2 shiftedStore [.i64 0] hosts2.env
    | throwError "shiftedConcreteImpl failed unexpectedly"
  unless shiftedGot == 3 && shiftedFinal.host.runtime.world == 2 do
    throwError "unexpected shiftedConcreteImpl output"
  -- Domain regression 1 (`Control.lean` unused global): declared uninitialized global
  -- violates Focus's empty staticLayout yet runs cleanly on the direct counter domain.
  let unusedGlobalStore : _root_.Wasm.Store Host :=
    { m2.initialStore (α := Host) with
      host := { externals := FirBlueprint.Targets.EffectfulNamedReturn.counterConcreteImpl
                runtime := { globals := ConcreteGlobals.declare [(`foreign, .uint64)] } } }
  let .Success [.i64 ugGot, .i64 77] ugFinal :=
      _root_.Wasm.run 64 m2 idx2 unusedGlobalStore [.i64 5, .i64 77] hosts2.env
    | throwError "unusedGlobal store failed or disturbed caller stack"
  unless ugGot == 6 && ugFinal.host.failure?.isNone && ugFinal.host.runtime.world == 2 &&
      ugFinal.host.runtime.globals.staticLayout == [(`foreign, .uint64)] do
    throwError "unexpected unusedGlobal post-state"
  match ugFinal.host.runtime.trace.toList with
  | [ev1, ev2] =>
      checkEvent ev1 5 5
      checkEvent ev2 5 6
  | _ => throwError "unexpected unusedGlobal trace"
  -- Domain regression 2 (dirty failure channel): pre-existing failure? violates Focus's
  -- StateRelated yet is cleared by externalStep and runs cleanly on the direct domain.
  let dirtyFailureStore : _root_.Wasm.Store Host :=
    { m2.initialStore (α := Host) with
      host := { externals := FirBlueprint.Targets.EffectfulNamedReturn.counterConcreteImpl
                failure? := some (.arityMismatch 0 0) } }
  let .Success [.i64 dfGot, .i64 77] dfFinal :=
      _root_.Wasm.run 64 m2 idx2 dirtyFailureStore [.i64 5, .i64 77] hosts2.env
    | throwError "dirtyFailure store failed or disturbed caller stack"
  unless dfGot == 6 && dfFinal.host.failure?.isNone && dfFinal.host.runtime.world == 2 do
    throwError "unexpected dirtyFailure post-state"
  match dfFinal.host.runtime.trace.toList with
  | [ev1, ev2] =>
      checkEvent ev1 5 5
      checkEvent ev2 5 6
  | _ => throwError "unexpected dirtyFailure trace"
  -- Domain regression 3 (nonempty concrete trace prefix): prior concrete history is
  -- preserved verbatim before both appended tick events.
  let priorEv : ConcreteExternalEvent :=
    (FirBlueprint.Targets.EffectfulNamedReturn.tickConcreteRequest 99).event (.word64 123)
  let baseHist := initialStore sm2 m2 FirBlueprint.Targets.EffectfulNamedReturn.counterConcreteImpl
  let histStore : _root_.Wasm.Store Host :=
    { baseHist with
      host := { baseHist.host with
        runtime := { baseHist.host.runtime with world := 3, trace := #[priorEv] } } }
  let .Success [.i64 histGot, .i64 77] histFinal :=
      _root_.Wasm.run 64 m2 idx2 histStore [.i64 5, .i64 77] hosts2.env
    | throwError "nonempty-history store failed or disturbed caller stack"
  unless histGot == 12 && histFinal.host.failure?.isNone &&
      histFinal.host.runtime.world == 5 && histFinal.host.runtime.heap.heapCursor == 1024 do
    throwError "unexpected nonempty-history post-state"
  match histFinal.host.runtime.trace.toList with
  | [ev0, ev1, ev2] =>
      checkEvent ev0 99 123
      checkEvent ev1 5 8
      checkEvent ev2 8 12
  | _ => throwError "expected 3 concrete trace events on nonempty-history store"

-- Direct counter client, physical frontier proof, stronger core theorem (no `hGlobalsRt`),
-- compatibility wrapper, initial-store corollary, returning-path external binding stack,
-- negative controls (staging-vs-returning & directional ABI counterexample), and
-- fixed-witness vs store-exclusion control
#check @FirBlueprint.Targets.EffectfulNamedReturn.counter_effectful_invocation
#check @FirBlueprint.Targets.TaggedCalls.promotedBoundary
#check @FirBlueprint.Targets.Rooted.execSteps_split_of_done
#check @FirBlueprint.Targets.Rooted.rows_directional_iff
#check @FirBlueprint.Targets.Rooted.rows_directional_of_wide
#check @FirBlueprint.Targets.Rooted.rows_semanticValuesAtAbi
#check @FirBlueprint.Targets.Rooted.paidExternalAdvance_of_returning
#check @FirBlueprint.Targets.Rooted.paidExternalAdvance_of_returning_wide
#check @FirBlueprint.Targets.Rooted.returningExternalLet_then
#check @FirBlueprint.Targets.Rooted.returningExternalLet_then_wide
#check @FirBlueprint.Targets.Rooted.returningExternalLet_return_export
#check @FirBlueprint.Targets.Rooted.returningExternalLet_return_export_wide
#check @FirBlueprint.Targets.RootedPaidExternalExamples.DirectionalCounterexample.coarseTObject_to_preciseObject_refutes_dropping_dir
#check @FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_body_returning_via_paidExternal
#check @FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_returning_via_paidExternal
#check @FirBlueprint.Targets.RootedPaidExternalExamples.staging_does_not_imply_returning_or_responds
#check @FirBlueprint.Targets.RootedPaidExternalExamples.empty_globals_of_empty_layout
#check @FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_via_paidExternal_of_layout
#check @FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_via_paidExternal
#check @FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_initial_via_paidExternal
#check @FirBlueprint.Targets.RootedPaidExternalExamples.witnessChoice_fixed_witness_tables_disagree

-- Compile-time specialization check: `paidExternalAdvance_of_returning_wide` drops
-- `read`, `called`, `resKindEq`, and `dir`, and delivers both continuation `Focus`
-- at `reserve - cost` and the strictly shorter residual source run `count - 3 < count`.
example {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure}
    {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
    {physical : FirTalos.Correctness.StructuredWasmState Host} {reserve count : Nat}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {params : Array AbiKind} {resKind : AbiKind}
    {admits : ExternalRequest → AbiKind → Prop}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState → ConcreteExternalResponse → Prop}
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (sig : ExternalTypes.signature { params := callee.params.map (·.type), result := callee.type } =
      .ok { params, results := #[resKind] })
    (wideParams : params.toList.all FirBlueprint.Targets.ExternalSite.wide = true)
    (wideResult : resKind ≠ .object ∧ resKind ≠ .tagged)
    (steps : ExecSteps impl count (FirTalos.Correctness.sourceCodeState ctx rt env (.let decl tail)) final)
    (done : executeStep impl final = .done obs)
    (returned : obs.outcome = .returned retVal)
    (handler : PaidExternalHandler admits physical.store.host.externals impl price extra)
    (admitted : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) resKind)
    (payable : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve)
    (aligned : Focus spec impl
      (FirTalos.Correctness.sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    ∃ vs resp last,
      let req := declarationExternalRequest callee vs
      let resumed := FirTalos.Correctness.sourceCodeState ctx
        (semanticExternalRuntimeAfter req rt resp)
        (Fir.LeanIR.Impure.bind env decl.fvarId resp.value) tail
      evalArgs env xs = .ok vs ∧ impl.call req rt = .ok resp ∧
      count - 3 < count ∧ ExecSteps impl (count - 3) resumed final ∧
      ExecEvaluates impl resumed obs ∧
      Focus spec impl resumed tail (reserve - price req rt resp) last := by
  obtain ⟨vs, resp, read, called, _, _, _, _, three, _, rest, eval,
      _, last, _, _, _, nextFocus, _⟩ :=
    paidExternalAdvance_of_returning_wide fap found ext nonempty sig wideParams wideResult
      steps done returned handler admitted payable aligned
  exact ⟨vs, resp, last, read, called, by omega, rest, eval, nextFocus⟩

-- Compile-time check that `counter_effectful_via_paidExternal_of_layout` takes no `rt.globals = []` premise
example {rt : RuntimeState} {st : _root_.Wasm.Store Host} {w : RefinementWitness} {reserve : Nat}
    (a : UInt64)
    (hExt : st.host.externals = FirBlueprint.Targets.EffectfulNamedReturn.counterConcreteImpl)
    (hRt : ConcreteRuntimeRel st.host.runtime w rt)
    (hClear : st.host.failure? = none)
    (hTables : ClosureTablesAgree st w)
    (hAbi : ClosureAllocationsAbiAligned FirBlueprint.Targets.EffectfulNamedReturn.effectProgram w)
    (hBudget : st.host.runtime.heap.AddressSpaceBudget reserve)
    (hGlobalsSt : st.host.runtime.globals.staticLayout = []) :=
  counter_effectful_via_paidExternal_of_layout a hExt hRt hClear hTables hAbi hBudget hGlobalsSt

-- Axiom audit for core, returning-path external binding, extracted, direct, client,
-- negative-control, domain-separation, and witness-control declarations
#print axioms FirBlueprint.Targets.EffectfulNamedReturn.effectful_return_preservation
#print axioms FirBlueprint.Targets.EffectfulNamedReturn.counter_effectful_invocation
#print axioms FirBlueprint.Targets.EffectfulNamedReturn.counterSourceImpl_satisfies_tickNondetSpec
#print axioms FirBlueprint.Targets.EffectfulNamedReturn.counter_response_refines
#print axioms FirBlueprint.Targets.EffectfulNamedReturn.counter_handler_refines
#print axioms FirBlueprint.Targets.EffectfulNamedReturn.nondeterministic_spec_insufficient
#print axioms FirBlueprint.Targets.EffectfulNamedReturn.pure_laws_do_not_select_tick
#print axioms FirBlueprint.Targets.Rooted.PaidResponseAt.ofNonAllocating
#print axioms FirBlueprint.Targets.Rooted.PaidResponseAt.ofPureShape
#print axioms FirBlueprint.Targets.Rooted.paidExternalEvidence
#print axioms FirBlueprint.Targets.Rooted.paidCallEvidence
#print axioms FirBlueprint.Targets.Rooted.paidExternalAdvance
#print axioms FirBlueprint.Targets.Rooted.paidExternalAdvance_of_rows
#print axioms FirBlueprint.Targets.Rooted.pureAdvance_via_paidExternal
#print axioms FirBlueprint.Targets.Rooted.returnFocus
#print axioms FirBlueprint.Targets.Rooted.terminalExport_of_rootedYield
#print axioms FirBlueprint.Targets.Rooted.execSteps_split_of_done
#print axioms FirBlueprint.Targets.Rooted.rows_raw_eq_emitted_of_kindsRefine
#print axioms FirBlueprint.Targets.Rooted.rows_directional_iff
#print axioms FirBlueprint.Targets.Rooted.rows_declared_eq_result
#print axioms FirBlueprint.Targets.Rooted.rows_directional_of_wide
#print axioms FirBlueprint.Targets.Rooted.rows_directional_of_signature
#print axioms FirBlueprint.Targets.Rooted.rows_semanticValuesAtAbi
#print axioms FirBlueprint.Targets.Rooted.paidExternalAdvance_of_returning
#print axioms FirBlueprint.Targets.Rooted.paidExternalAdvance_of_returning_wide
#print axioms FirBlueprint.Targets.Rooted.returningExternalLet_then
#print axioms FirBlueprint.Targets.Rooted.returningExternalLet_then_wide
#print axioms FirBlueprint.Targets.Rooted.returningExternalLet_return_export
#print axioms FirBlueprint.Targets.Rooted.focus_return_local_compatible
#print axioms FirBlueprint.Targets.Rooted.returningExternalLet_return_export_wide
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.DirectionalCounterexample.coarseTObject_to_preciseObject_refutes_dropping_dir
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_paidExternal_step
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_paidExternal_export
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_underpriced_fails_handler
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.counter_paidExternalHandler
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.shifted_fails_paidExternalHandler
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_supported_export
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.tick_paidExternal_step
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.empty_globals_of_empty_layout
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_body_returning_via_paidExternal
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_returning_via_paidExternal
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_via_paidExternal_of_layout
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_via_paidExternal
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_initial_via_paidExternal
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.staging_does_not_imply_returning_or_responds
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.concreteRuntimeRel_not_implies_addressSpaceBudget_zero
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.overLimitCursor_direct_but_no_paid_or_focus
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.dirtyFailure_direct_but_no_focus
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.unusedGlobal_direct_but_no_focus
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.witnessChoice_fixed_witness_tables_disagree

end FirBlueprint.Tests.RootedPaidExternal
