import Fir.Wasm.Symbol
import Fir.Wasm.Lower

/-!
# Separate source names from resident helpers

The closed binary pipeline owns the `memory` export and the `fir_` helper
namespace. Rename definitions before installing helpers. Keep all references
to a definition in sync, including the cache key, closure target and dispatch
table. The ordering of functions, import slots and closure descriptors stays
fixed. Local variable and label names are scoped to a function.
-/

namespace Fir.Wasm.Emit.BinaryNames

open Lean Fir.Wasm.Symbol

private def operation (rename : Name → Name) : RuntimeOp → RuntimeOp
  | .cacheSet n k => .cacheSet (rename n) k
  | .partialApply n arity fixed fields result => .partialApply (rename n) arity fixed fields result
  | .closureMatches n arity fixed => .closureMatches (rename n) arity fixed
  | .closureProj n arity fixed i k => .closureProj (rename n) arity fixed i k
  | op => op

private def instructions (rename : Name → Name) : List Instruction → List Instruction
  | [] => []
  | .call (.declaration n) :: rest =>
      .call (.declaration (rename n)) :: instructions rename rest
  | .call (.runtime op) :: rest =>
      .call (.runtime (operation rename op)) :: instructions rename rest
  | .block label body :: rest =>
      .block label (instructions rename body) :: instructions rename rest
  | .loop label body :: rest =>
      .loop label (instructions rename body) :: instructions rename rest
  | .ifElse t e :: rest =>
      .ifElse (instructions rename t) (instructions rename e) :: instructions rename rest
  | i :: rest => i :: instructions rename rest
termination_by code => sizeOf code
decreasing_by all_goals simp_wf <;> omega

private def rewrite (m : Module) (rename : Name → Name) : Module :=
  { m with
    functions := m.functions.map fun f =>
      { f with name := rename f.name, body := instructions rename f.body }
    exports := m.exports.map rename
    initializers := m.initializers.map rename
    closureDispatch := m.closureDispatch.map rename
    runtimeOperations := m.runtimeOperations.map (operation rename)
    imports := m.imports.map fun i =>
      match i.key with
      | .runtime op => { i with key := .runtime (operation rename op) }
      | .external _ => i }

/-- Only source definitions get new names. In particular, external names
still identify the primitive whose semantics the linker must implement. -/
def prepare (m : Module) : Module :=
  let replacements := m.functions.foldl (init := ({} : NameMap Name)) fun out f =>
    if binaryPlain f.name then out else out.insert f.name (binaryName f.name)
  if replacements.isEmpty then m
  else rewrite m fun n => (replacements.find? n).getD n

end Fir.Wasm.Emit.BinaryNames
