import Fir.LeanIR.Spec
import Fir.Compiler.LCNF
import Lean.Elab.Command

open Lean Fir.LeanIR Fir.LeanIR.Spec
open Lean.Compiler

namespace Fir.LeanIR.Spec.OwnershipCallTests

structure PairStrings where
  fst : String
  snd : String

@[noinline] def keepString (s : String) : String := s

def updateFst (p : PairStrings) : PairStrings :=
  {p with fst := keepString p.fst}

run_cmd Lean.Elab.Command.liftCoreM do
  let entry := ``Fir.LeanIR.Spec.OwnershipCallTests.updateFst
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry #[]
  let some d := art.program.findDecl? entry
    | throwError "compiled {entry} is missing"
  let .code _ := d.value
    | throwError "compiled {entry} is not executable code"
  let module := Module.ofProgram art.program
  unless (Fir.LeanIR.Spec.RC.bodyCallees module entry).contains
      ``Fir.LeanIR.Spec.OwnershipCallTests.keepString do
    throwError "compiled {entry} lost the named keepString call"
  for a in [WordSize.bits32,.bits64] do
    if let .error why := checkTier1Ownership a module entry then
      throwError "A7 call probe rejected {entry} at {repr a}: {why}"

end Fir.LeanIR.Spec.OwnershipCallTests
