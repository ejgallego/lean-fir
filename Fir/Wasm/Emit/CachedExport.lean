import Fir.Wasm.Emit.Binary

/-!
# Exports of cached constants

Lowering gives a constant a lazy cache slot when some function refers to it.
Those references read the slot, but the constant's own export would evaluate
the body again: it would return a second object and repeat a panic report.

`route` moves the body of such an exported constant to `evaluateName`, and lets
the export read or fill the slot. References inside the module stay as they
are. On a miss they now fill the slot twice with one value, which is harmless:
marking an object persistent is idempotent.

A constant without a slot keeps its body. Nothing caches it, so each call
evaluates it.
-/

namespace Fir.Wasm.Emit.CachedExport

open Lean
open Fir.Wasm

/-- The function that evaluates the constant `name`. -/
def evaluateName (name : Name) : Name := name ++ `_fir_evaluate

/-- Read slot `slot`, after filling it if necessary. -/
def loadBody (name : Name) (slot : Nat) (kind : AbiKind) : List Instruction := [
  .globalGet (2 * slot) .uint32,
  .ifElse
    []
    [.call (.declaration (evaluateName name)),
      .call (.runtime (.cacheSet name kind)),
      .globalSet (2 * slot + 1) kind,
      .i32Const .uint32 1,
      .globalSet (2 * slot) .uint32],
  .globalGet (2 * slot + 1) kind,
  .ret]

private def routeOne (module : Module) (name : Name) : Except String Module := do
  let some slot := module.initializers.findIdx? (· == name) | return module
  -- An imported constant has no body here, and a routed one needs no change.
  let some index := module.functions.findIdx? (·.name == name) | return module
  if module.functions.any (·.name == evaluateName name) then return module
  let function := module.functions[index]!
  let #[kind] := function.results
    | throw s!"cached constant {name} does not have one result"
  unless module.runtimeOperations.contains (.cacheSet name kind) do
    throw s!"cached constant {name} has no cache operation"
  if module.imports.any (·.declaration? == some (evaluateName name)) then
    throw s!"reserved name {evaluateName name} is imported"
  let load := { function with locals := #[], body := loadBody name slot kind }
  return { module with
    functions := (module.functions.set! index load).push
      { function with name := evaluateName name } }

/-- Route the given exports through their cache slots. -/
def route (module : Module) (exports : Array Name) : Except String Module :=
  exports.foldlM routeOne module

private def sample : Module := {
  imports := #[runtimeImport 0 (.cacheSet `constant .tobject)]
  functions := #[
    { name := `constant, params := #[], results := #[.tobject], locals := #[]
      body := [.i32Const .tobject 85, .ret] },
    { name := `reader, params := #[], results := #[.tobject], locals := #[]
      body := [
        .globalGet 0 .uint32,
        .ifElse []
          [.call (.declaration `constant), .call (.runtime (.cacheSet `constant .tobject)),
            .globalSet 1 .tobject, .i32Const .uint32 1, .globalSet 0 .uint32],
        .globalGet 1 .tobject, .ret] }]
  exports := #[`constant, `reader]
  initializers := #[`constant]
  runtimeOperations := #[.cacheSet `constant .tobject] }

#guard (validateModule sample).isOk
#guard match route sample sample.exports with
  | .error _ => false
  | .ok routed =>
      (validateModule routed).isOk &&
      routed.functions.map (·.name) == #[`constant, `reader, evaluateName `constant] &&
      routed.functions[0]!.body == loadBody `constant 0 .tobject &&
      routed.functions[1]! == sample.functions[1]! &&
      routed.functions[2]!.body == sample.functions[0]!.body &&
      -- Routing twice changes nothing.
      (match route routed sample.exports with | .ok again => again == routed | .error _ => false)
#guard match route sample #[`reader] with
  | .ok module => module == sample
  | .error _ => false

end Fir.Wasm.Emit.CachedExport
