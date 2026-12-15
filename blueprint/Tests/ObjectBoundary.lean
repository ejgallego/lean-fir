import FirBlueprint.Targets.ObjectBoundaryLayout
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary

run_cmd do
  for paramFlag in [false, true] do
    for binderFlag in [false, true] do
      let s : Shape := ⟨paramFlag, binderFlag⟩
      let label := s!"param={paramFlag}, binder={binderFlag}"
      unless supportedProgram s.source do throwError m!"{label} unsupported"
      let .ok compiled := checkUnifiedCompilation s.source | throwError m!"{label} failed"
      let m := compiled.target.wasmModule
      let calls (w : Wasm.Module) := w.funcs.flatMap fun f =>
        f.body.allInstrs.filterMap fun x => match x with | .call j => some j | _ => none
      unless calls m == calls (s.physical compiled.symbolic) do
        throwError m!"{label} unexpected calls {repr (calls m)}"
      let some idx := m.findExport "main" | throwError m!"{label} no entry"
      unless compiled.symbolic.functions == #[s.targetRow, s.callerRow] do
        throwError m!"{label} wrong rows"
      unless m.imports.length == (if binderFlag then 9 else 8) do
        throwError m!"{label} unexpected runtime import count"
      let start := initialStore compiled.symbolic m
      for (a, b) in ([(11, 23), (0, 0), (2147483647, 0), (0, 2147483647)] :
          List (UInt64 × UInt64)) do
        let caseName := s!"{label} a={a} b={b}"
        let args : Array Value := #[.object (.tagged a), .object (.tagged b)]
        let .outOfFuel _ := runProgram 7 rejectExternals s.source `main args
          | throwError m!"{caseName} source finished early"
        let .done obs := runProgram 8 rejectExternals s.source `main args
          | throwError m!"{caseName} source failed"
        unless obs.outcome == .returned (.object (.tagged b)) do
          throwError m!"{caseName} bad source"
        let word (n : UInt64) := Wasm.Value.i32 (UInt32.ofNat (n.toNat * 2 + 1))
        let inputs := [word b, word a, Wasm.Value.i64 83]
        for fuel in [:4] do
          let .OutOfFuel := Wasm.run fuel m idx start inputs compiled.hosts.env
            | throwError m!"{caseName} expected exhaustion at {fuel}"
        for fuel in [4, 64] do
          let .Success result st := Wasm.run fuel m idx start inputs compiled.hosts.env
            | throwError m!"{caseName} target failed at {fuel}"
          unless result == [word b, .i64 83] && st.host.failure?.isNone do
            throwError m!"{caseName} wrong result or host failure at {fuel}"
          let heap := st.host.runtime.heap
          let addr : Word32 := ⟨heapBase, by decide⟩
          unless heap.heapCursor == heapBase + 40 do
            throwError m!"{caseName} unexpected frontier at {fuel}"
          let .error (.deadObject released) := heap.readLiveHeader addr
            | throwError m!"{caseName} expected a released closure at {fuel}"
          unless released == addr do throwError m!"{caseName} wrong released address"
          let .ok header := Header.read heap.memory addr
            | throwError m!"{caseName} missing header"
          unless header.isCanonicalFreedAt heap addr do
            throwError m!"{caseName} malformed freed header"
