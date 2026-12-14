import FirBlueprint.Targets.RcFlowTail
import Fir.LeanIR.InterpreterExamples

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

def ty := LCNF.ImpureType.tobject

def project (first : Bool) : LCNF.Decl .impure :=
  decl `project #[param x ty, param y ty] ty (.code (.return (if first then x else y)))

def capture : LCNF.LetDecl .impure := letDecl c ty (.pap `project #[.fvar u])

def applyPair : LCNF.LetDecl .impure := letDecl r ty (.fvar c #[.fvar p])

def body (steps : List (Bool × Nat)) : LCNF.Code .impure :=
  .let capture (rcPrefix c steps (.let applyPair (.return r)))

def entry (steps : List (Bool × Nat)) : LCNF.Decl .impure :=
  decl `main #[param u ty, param p ty] ty (.code (body steps))

def program (first : Bool) (steps : List (Bool × Nat)) : Fir.LeanIR.ImpureProgram :=
  ⟨#[project first, entry steps]⟩

def schedule : List (Bool × Nat) := [(true, 1), (false, 1)]

def projectRow (first : Bool) : Fir.Wasm.Function :=
  { name := `project, params := #[(x, .tobject), (y, .tobject)], locals := #[]
    results := #[.tobject], body := [.localGet (if first then x else y), .ret] }

def partialOp (name : Name) : RuntimeOp :=
  .partialApply name 2 1 #[.tobject] .tobject

def fieldOp (name : Name) : RuntimeOp :=
  .closureProj name 2 1 0 .tobject

/-- Each declaration contributes an underapplication branch followed by a
saturated branch, even though only one of the four branches runs here. -/
def branches (name : Name) (rest : List Instruction) : List Instruction :=
  [.localGet c, .call (.runtime (.closureMatches name 2 0)),
   .ifElse [.localGet p, .call (.runtime (partialOp name)), .localSet r]
     [.localGet c, .call (.runtime (.closureMatches name 2 1)),
      .ifElse [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
               .call (.declaration name), .localSet r] rest]]

def dispatch : List Instruction :=
  branches `project (branches `main [.unreachable]) ++ [.localGet r]

def countCode (steps : List (Bool × Nat)) : List Instruction :=
  steps.flatMap fun (inc, n) =>
    [.localGet c, .call (.runtime (if inc then .inc n true else .dec n true none))]

def entryRow (steps : List (Bool × Nat)) : Fir.Wasm.Function :=
  { name := `main, params := #[(u, .tobject), (p, .tobject)]
    locals := #[(c, .tobject), (r, .tobject)], results := #[.tobject]
    body := [.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
      countCode steps ++ dispatch ++ [.localSet r, .localGet r, .ret] }

def operations : Array RuntimeOp :=
  #[partialOp `project, .inc 1 true, .dec 1 true none,
    .closureMatches `project 2 0, .closureMatches `project 2 1, fieldOp `project,
    .closureMatches `main 2 0, partialOp `main, .closureMatches `main 2 1, fieldOp `main]

def symbolic (first : Bool) : Fir.Wasm.Module :=
  { functions := #[projectRow first, entryRow schedule], exports := #[`project, `main]
    initializers := #[], imports := operations.mapIdx runtimeImport, runtimeOperations := operations
    closureDispatch := collectClosureDispatch operations
    closureDescriptors := collectClosureDescriptors operations }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
