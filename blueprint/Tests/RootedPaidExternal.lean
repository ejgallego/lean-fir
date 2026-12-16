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
   - negative control: `shiftedConcreteImpl` returns `3` vs source `1` at `(0, 0)`.
3. Retention check on `EffectfulNamedReturn.counter_effectful_invocation` and
   `#print axioms` on all exported theorems. -/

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
    let checkEvent (ev : ConcreteExternalEvent) (argVal resVal : UInt64) :
        Elab.Command.CommandElabM Unit := do
      unless ev.name == `tick && ev.paramKinds == #[.uint64] && ev.resultKind == .uint64 do
        throwError "unexpected concrete event metadata"
      match ev.args.toList, ev.result with
      | [.word64 gotArg], .word64 gotRes =>
          unless gotArg == argVal && gotRes == resVal do
            throwError "concrete event payload mismatch"
      | _, _ => throwError "unexpected concrete event lane shape"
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

-- Direct counter client and physical frontier proof remain untouched
#check @FirBlueprint.Targets.EffectfulNamedReturn.counter_effectful_invocation
#check @FirBlueprint.Targets.TaggedCalls.promotedBoundary

-- Axiom audit for core and client declarations
#print axioms FirBlueprint.Targets.Rooted.PaidResponseAt.ofNonAllocating
#print axioms FirBlueprint.Targets.Rooted.PaidResponseAt.ofPureShape
#print axioms FirBlueprint.Targets.Rooted.paidExternalEvidence
#print axioms FirBlueprint.Targets.Rooted.paidCallEvidence
#print axioms FirBlueprint.Targets.Rooted.paidExternalAdvance
#print axioms FirBlueprint.Targets.Rooted.paidExternalAdvance_of_rows
#print axioms FirBlueprint.Targets.Rooted.pureAdvance_via_paidExternal
#print axioms FirBlueprint.Targets.Rooted.returnFocus
#print axioms FirBlueprint.Targets.Rooted.terminalExport_of_rootedYield
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_paidExternal_step
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_paidExternal_export
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_underpriced_fails_handler
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.counter_paidExternalHandler
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.shifted_fails_paidExternalHandler
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_supported_export
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.tick_paidExternal_step
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_via_paidExternal
#print axioms FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_initial_via_paidExternal

end FirBlueprint.Tests.RootedPaidExternal
