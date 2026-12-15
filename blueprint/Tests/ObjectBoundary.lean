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
      let .done obs := runProgram 8 rejectExternals s.source `main
          #[.object (.tagged 11), .object (.tagged 23)] | throwError m!"{label} source failed"
      unless obs.outcome == .returned (.object (.tagged 23)) do throwError m!"{label} bad source"
      let m := compiled.target.wasmModule
      let calls (w : Wasm.Module) := w.funcs.flatMap fun f =>
        f.body.allInstrs.filterMap fun x => match x with | .call j => some j | _ => none
      unless calls m == calls (s.physical compiled.symbolic) do
        throwError m!"{label} unexpected calls {repr (calls m)}"
      let some idx := m.findExport "main" | throwError m!"{label} no entry"
      let .Success [.i32 47, .i64 83] st := Wasm.run 64 m idx
         (initialStore compiled.symbolic m) [.i32 47,.i32 23,.i64 83] compiled.hosts.env
        | throwError m!"{label} target did not return 23"
      unless st.host.failure?.isNone do throwError m!"{label} host error"
      unless compiled.symbolic.functions == #[s.targetRow, s.callerRow] do
        throwError m!"{label} wrong rows"
      unless m.imports.length == (if binderFlag then 9 else 8) do
        throwError m!"{label} unexpected runtime import count"
