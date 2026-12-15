import FirBlueprint.Targets.PapTargets
import FirBlueprint.Targets.PairInvariant

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram

/-- Only the projection can be allocated by a partial application.
Both arity branches of that declaration remain in the chain. -/
def pairDispatch : List Instruction :=
  branches `project [.unreachable] ++ [.localGet r]

/-- Expected caller after selecting just the projection. -/
def pairRow (steps : List (Bool × Nat)) : Fir.Wasm.Function :=
  { entryRow steps with
    body := [.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
      countCode steps ++ pairDispatch ++ [.localSet r, .localGet r, .ret] }

/-- Recompute all module tables from the smaller caller. -/
def pairModule (q : Invocation) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps #[projectRow q.first, pairRow q.steps]
  { functions := #[projectRow q.first, pairRow q.steps]
    exports := #[`project, `main]
    initializers := #[]
    imports := ops.mapIdx runtimeImport
    runtimeOperations := ops
    closureDispatch := collectClosureDispatch ops
    closureDescriptors := collectClosureDescriptors ops }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
