import FirBlueprint.Targets.ObjectBoundary
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

/-- The first call creates the closure with the general object result.
A tagged result binder adds a different partial-application import in
the first alternative of the dispatcher. -/
def entryTape : Wasm.Program :=
  let dispatch := if s.taggedBinder then
      Invocation.dispatchTape 1 2 3 4 5 6 7 8 9
    else
      Invocation.dispatchTape 1 0 2 3 4 5 6 7 8
  [.localGet 0, .call 0, .localSet 2] ++ dispatch ++ [.localSet 3, .localGet 3, .ret]

/-- The two lowered functions share their physical parameter and result
types across all four choices of the object kinds. -/
def physical (sym : Fir.Wasm.Module) : Wasm.Module :=
  { funcs := [Invocation.projectionFunc false,
      { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := s.entryTape }]
    imports := sym.imports.toList.map FirTalos.importDecl
    exports := [{name := "project", funcIdx := sym.imports.size},
      {name := "main", funcIdx := sym.imports.size + 1}] }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
