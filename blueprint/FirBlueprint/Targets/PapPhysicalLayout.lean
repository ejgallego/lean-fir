import FirBlueprint.Targets.PapCheckFiltered

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- The physical module predicted for filtered lowering. Its function
signatures and projection are unchanged. Only imports, export indices and
the supplied caller body differ from the ordinary layout. -/
def filteredPhysical (q : Invocation) (b : Wasm.Program) : Wasm.Module :=
  { q.physicalModule b with
    imports := (pairModule q).imports.toList.map FirTalos.importDecl
    exports :=
      [ { name := "project", funcIdx := (pairModule q).imports.size },
        { name := "main", funcIdx := (pairModule q).imports.size + 1 } ] }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
