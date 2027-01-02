module

public import Fir.Wasm.Emit.Source
meta import Fir.Wasm.Emit.Source
public import Fir.Wasm.Emit.SourceEvictionExamples
public import Fir.Wasm.Emit.SourceEvictionFixture
public import Lean.Elab.Command
meta import Lean.Elab.Command

/-!
Keep this module's imports production-only. A test in SourceExamples itself
cannot detect a dependency regression because that module deliberately loads
the validation harness.
-/

public section

open Lean Elab Command

run_cmd do
  let validationModules := (← getEnv).header.moduleNames.filter fun name =>
    (`Fir.Validation).isPrefixOf name
  unless validationModules.isEmpty do
    throwError "production source compilation imported validation modules: {validationModules}"

-- Legacy capture names are aliases, not a second implementation or a reason
-- for production consumers to import the validation harness.
example : Fir.Validation.Lcnf.Artifact = Fir.Compiler.Lcnf.Artifact := rfl

example : Fir.Validation.Lcnf.compileEntry = Fir.Compiler.Lcnf.compileEntry := rfl

example : Fir.Validation.Lcnf.collectForms = Fir.Compiler.Lcnf.collectForms := rfl

example : Fir.Validation.Lcnf.Artifact.format = Fir.Compiler.Lcnf.Artifact.format := rfl

run_cmd liftCoreM do
  let root := ``FirSourceEvictionFixture.selected
  let artifact ← Fir.Wasm.Emit.Source.compileEntryFinalCapturedInternalized root
  let some compiled := artifact.program.findDecl? root |
    throwError "synthetic compilation did not capture the evicted source root"
  if artifact.externalNames.contains root then
    throwError "evicted source root remained external after synthetic compilation"
  let .code _ := compiled.value |
    throwError "synthetic compilation lost the evicted source body"
  logInfo "synthetic compilation captured the evicted source body"
