import FirBlueprint.Targets.PapResumeConcrete
import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.WarmPlan
import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.UnifiedFragmentAcceptance
import Fir.Wasm.Emit.ClosureDispatch

/-! Compare the total selector with the emitter, then run the ordinary
lowerer, the filtered lowerer and the emitter's post-lowering pruning pass.
The last two paths have different contracts for stable metadata. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

namespace FirBlueprint.Tests.PapTargets

private def nested : Fir.LeanIR.ImpureProgram :=
  let ty := PairProgram.ty
  let site (name : Name) (k : LCNF.Code .impure) :=
    LCNF.Code.let (letDecl c ty (.pap name #[.fvar u])) k
  let body := LCNF.Code.jp (.mk j `j #[param p ty] ty (site `second (.return c))) <|
    .cases (.mk ``Bool ty u #[
      .ctorAlt falseInfo (site `first (.return c)),
      .default (site `second (.return c))])
  let projection (name : Name) := { PairProgram.project true with name }
  ⟨#[projection `first, projection `second, decl `root #[param u ty] ty (.code body)]⟩

run_cmd do
  for (prog, expected) in [(nested, #[`second, `first]), (closureCallProgram, #[`first]),
      (caseProgram, #[]), (joinProgram, #[])] do
    unless targets prog == expected &&
        Emit.ClosureDispatch.partialApplicationTargets prog == expected do
      throwError "unexpected PAP target order"
  unless (candidates nested).map (·.name) == #[`first, `second] do
    throwError "candidate declarations were reordered"

run_cmd do
  let many := (List.replicate 8 [(true, 1), (false, 1)]).flatten
  let schedules : List (List (Bool × Nat) × Nat) :=
    [([], 1), ([(true, 0), (false, 0)], 1), ([(true, 2)], 3),
     ([(true, 2), (false, 1)], 2), (many, 1), (many ++ [(true, 2)], 3)]
  let inputs : List (UInt64 × UInt64) :=
    [(0, 2147483647), (0, 2147483648), (2147483648, 0),
     (2147483648, 2147483648), (18446744073709551615, 9223372036854775808)]
  for (steps, owners) in schedules do
    for first in [true, false] do
      let prog := PairProgram.program first steps
      let names := targets prog
      unless names == #[`project] && Emit.ClosureDispatch.partialApplicationTargets prog == names do
        throwError "wrong scheduled selection"
      let .ok full := lowerSupported prog | throwError "ordinary lowering failed"
      let .ok small := lowerSupportedWithClosureTargets prog names
        | throwError "filtered lowering failed"
      let .ok (pruned, stats) := Emit.ClosureDispatch.pruneClosedProgram prog full
        | throwError "pruning failed"
      unless stats.sourceTargets == names && stats.retainedCandidates == 2 &&
          stats.removedCandidates == 2 && small.functions == pruned.functions &&
          small.functions == #[PairProgram.projectRow first, pairRow steps] &&
          small.runtimeOperations == pruned.runtimeOperations && small.imports == pruned.imports &&
          small.imports.size == 4 + steps.eraseDups.length &&
          full.imports.size == small.imports.size + 4 &&
          full.closureDispatch == #[`project, `main] && pruned.closureDispatch == full.closureDispatch &&
          small.closureDispatch == names && small.closureDescriptors == #[#[.tobject]] &&
          pruned.closureDescriptors == small.closureDescriptors do
        throwError "unexpected pruning or stable table change"
      unless small.imports == full.imports.extract 0 small.imports.size do
        throwError "filter changed a retained import"
      for op in small.runtimeOperations do
        let some i := FirTalos.callIndex? small (.runtime op)
          | throwError "missing filtered import"
        unless FirTalos.callIndex? full (.runtime op) == some i do
          throwError "filter changed an operation index"
      for (name, offset) in [(`project, 0), (`main, 1)] do
        unless FirTalos.callIndex? small (.declaration name) == some (small.imports.size + offset) &&
            FirTalos.callIndex? full (.declaration name) == some (small.imports.size + offset + 4) do
          throwError "wrong relocation of {name}"
      let .ok same := lowerSupportedWithClosureTargets prog #[`other, `project, `project]
        | throwError "redundant filter rejected"
      unless small == same do
        throwError "redundant names changed the result"
      let .ok retained := resolveHosts small | throwError "filtered resolution failed"
      let mut reference : Array (MemoryState × UInt32 × Word32) := #[]
      for (label, sym) in [("ordinary", full), ("filtered", small), ("pruned", pruned)] do
        let .ok target := FirTalos.adapt sym | throwError "{label} adaptation failed"
        let .ok hosts := resolveHosts sym | throwError "{label} resolution failed"
        let m := target.wasmModule
        let some idx := m.findExport "main" | throwError "{label} missing main"
        let start := initialStore sym m
        let mut sample := 0
        for (a, b) in inputs do
          let cfg := s!"{label} {first} {repr steps} {a} {b}"
          let args := #[Value.object (.tagged a), .object (.tagged b)]
          let .done obs := runProgram (steps.length + 8) rejectExternals prog `main args
            | throwError "{cfg} source exhausted fuel"
          let some (encoded, stack) :=
              NamedEntry.embedInputs? prog (PairProgram.entry steps) args start.host.runtime.heap
            | throwError "{cfg} input encoding failed"
          -- Distinct addresses carrying the same tag reveal a swapped return
          -- even when both semantic values and both decoded results agree.
          let mut cases := [("entry", encoded, stack)]
          if a == b && a.toNat > maxImmediatePayload then
            for share in [true, false] do
              let .ok (heap, x, y) :=
                  ObjectBoundary.Shape.prepareTags start.host.runtime.heap share a b
                | throwError "{cfg} failed to promote both inputs"
              unless (x == y) == share do throwError "{cfg} wrong sharing"
              cases := (s!"share={share}", heap,
                [Wasm.Value.i32 y.value.toUInt32, .i32 x.value.toUInt32]) :: cases
          for (policy, heap, stack) in cases do
            let cfg := s!"{cfg} {policy}"
            let [rhs, lhs] := stack | throwError "{cfg} wrong parameter count"
            let startArgs := stack ++ [.i64 83]
            let ready := replaceHeap start heap
            for fuel in [0, 1, 2, 3] do
              let .OutOfFuel := Wasm.run fuel m idx ready startArgs hosts.env
                | throwError "{cfg} unexpected result with fuel {fuel}"
            let .Success [.i32 bits, .i64 83] st := Wasm.run 4 m idx ready startArgs hosts.env
              | throwError "{cfg} failed return or suffix"
            unless Wasm.Value.i32 bits == (if first then lhs else rhs) do
              throwError "{cfg} returned a different representation"
            let some snapshot := st.host.closureApplication? | throwError "{cfg} missing snapshot"
            let #[.word32 captured] := snapshot.captures | throwError "{cfg} missing capture"
            unless Wasm.Value.i32 captured.value.toUInt32 == lhs && snapshot.function == `project do
              throwError "{cfg} the reported capture differs from the original argument"
            let after := st.host.runtime.heap
            let .ok result := readTag after (Word32.ofUInt32 bits) | throwError "{cfg} missing result"
            let some addr := Word32.ofNat? heap.heapCursor | throwError "{cfg} bad address"
            unless snapshot.object == addr && after.heapCursor == heap.heapCursor + 40 do
              throwError "{cfg} allocation or snapshot address mismatch"
            let .ok header := Header.read after.memory addr | throwError "{cfg} missing header"
            unless result == (if first then a else b) &&
                obs.outcome == .returned (.object (.tagged result)) && st.host.failure?.isNone &&
                header.live == (owners > 1) && header.refCount.toNat == owners - 1 do
              throwError "{cfg} result or header mismatch"
            -- A correct returned tag alone would miss differences in the
            -- released header, saved capture or allocation history.
            unless st.functionIds == List.range (sym.imports.size + 2) &&
                st.host.closureDispatch == sym.closureDispatch do
              throwError "{cfg} wrong function ids or dispatch table"
            if label == "ordinary" then
              -- Exercise the ordinary caller with just the retained host prefix.
              let .Success [.i32 sameBits, .i64 83] trimmed :=
                  Wasm.run 4 m idx ready startArgs retained.env
                | throwError "{cfg} consulted the omitted hosts"
              let other := trimmed.host.runtime.heap
              unless bits == sameBits && after.heapCursor == other.heapCursor &&
                  after.memory == other.memory do
                throwError "{cfg} changed behaviour with the shorter host prefix"
              reference := reference.push (after, bits, captured)
            else
              let some (baseline, word, field) := reference[sample]?
                | throwError "{cfg} no corresponding ordinary execution"
              unless after.heapCursor == baseline.heapCursor && after.memory == baseline.memory &&
                  bits == word && captured == field do
                throwError "{cfg} disagrees with ordinary execution"
            sample := sample + 1
        unless sample == reference.size do
          throwError "{label} ran a different number of cases"

-- Each preceding binary declaration contributes two tests. The
-- interpreter fuel measures nesting depth, independently of the
-- exact number of transitions in the structured semantics.
run_cmd do
  let cases : List (List (Bool × Nat) × UInt64 × UInt64) :=
    [([], 11, 23), ([(true, 2), (false, 2)], 2147483648, 0),
     ([(true, 2), (false, 1)], 0, 18446744073709551615)]
  for n in [0, 1, 2, 5, 12, 24] do
    for first in [true, false] do
      let extra := (List.range n).map fun i => (Name.mkSimple s!"other{i}", !first)
      for (steps, a, b) in cases do
        let prog := resumeFilteredProgram first steps extra
        unless supportedProgram prog && targets prog == #[`project] &&
            (candidates prog).size == 1 do
          throwError "incorrect program classification with {n} extra functions"
        let args := #[Value.object (.tagged a), .object (.tagged b)]
        let .outOfFuel _ := runProgram (steps.length + 7) rejectExternals prog `main args
          | throwError "source returned too early"
        let .done obs := runProgram (steps.length + 8) rejectExternals prog `main args
          | throwError "source timed out"
        let .ok full := lowerSupported prog | throwError "ordinary lowering failed"
        let .ok small := lowerSupportedWithClosureTargets prog (targets prog)
          | throwError "filtered lowering failed"
        for (fuel, sym) in [(6 + 2 * n, full), (4, small)] do
          let cfg := s!"n={n} first={first} steps={steps} threshold={fuel}"
          let .ok target := FirTalos.adapt sym | throwError "{cfg} adapter failed"
          let .ok hosts := resolveHosts sym | throwError "{cfg} host failed"
          let m := target.wasmModule
          let some idx := m.findExport "main" | throwError "{cfg} no main"
          let start := initialStore sym m
          let some (heap, stack) :=
            NamedEntry.embedInputs? prog (PairProgram.entry steps) args start.host.runtime.heap
            | throwError "{cfg} encoding failed"
          let [rhs, lhs] := stack | throwError "{cfg} wrong parameter count"
          let ready := replaceHeap start heap
          let operands := stack ++ [.i64 83]
          for i in [:fuel] do
            let .OutOfFuel := Wasm.run i m idx ready operands hosts.env
              | throwError "{cfg} expected exhaustion at {i}"
          for i in [fuel, fuel + 1] do
            let .Success [.i32 bits, .i64 83] st := Wasm.run i m idx ready operands hosts.env
              | throwError "{cfg} missing result or stack suffix at {i}"
            let .ok tag := readTag st.host.runtime.heap (Word32.ofUInt32 bits)
              | throwError "{cfg} unreadable result"
            unless Wasm.Value.i32 bits == (if first then lhs else rhs) &&
                tag == (if first then a else b) && obs.outcome == .returned (.object (.tagged tag)) do
              throwError "{cfg} wrong projection after testing earlier candidates"

end FirBlueprint.Tests.PapTargets
