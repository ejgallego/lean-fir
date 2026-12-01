import Fir.Wasm.Emit.Source
import Fir.Wasm.Emit.SourceClosedFixture
import Lean.Elab.Command

/-!
Keep this module's imports production-only. A test in SourceExamples itself
cannot detect a dependency regression because that module deliberately loads
the validation harness.
-/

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
  let env ← getEnv
  let root := ``Fir.Wasm.Emit.SourceClosedFixture.packedTable
  let sibling := ``Fir.Wasm.Emit.SourceClosedFixture.wordTable
  let some owner := env.getModuleIdxFor? root |
    throwError "selective reset fixture must have an imported owner"
  unless env.getModuleIdxFor? sibling == some owner do
    throwError "selective reset fixture lost its same-module dependency"
  let some (.defnInfo before) := env.find? root |
    throwError "selective reset fixture has no checked body"
  -- The above queries warm both provenance and constant-value lookups.
  let reset ← Fir.Wasm.Emit.CompilerPrivate.forgetGeneratedCompilerModuleMappings
    env #[owner] #[root]
  unless (reset.getModuleIdxFor? root).isNone &&
      reset.getModuleIdxFor? sibling == some owner &&
      env.getModuleIdxFor? root == some owner do
    throwError "selective reset did not preserve the two imported snapshots"
  let some (.defnInfo after) := reset.find? root |
    throwError "selective reset lost the checked declaration"
  unless after.type == before.type && after.value == before.value do
    throwError "selective reset changed the checked declaration"
