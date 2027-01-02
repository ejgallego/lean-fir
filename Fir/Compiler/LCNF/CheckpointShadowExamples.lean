module

public import Fir.Compiler.LCNF.CheckpointExamples
public import Lean.Elab.Command
meta import Fir.Compiler.LCNF.CheckpointExamples
meta import Lean.Elab.Command

public section

open Lean Elab Command

/- The same key in a different owning module must not replace an explicit
lookup in the first module, even when merged extension state shadows it. -/
run_cmd do
  let some artifact ← liftCoreM <|
      Fir.Compiler.Lcnf.Checkpoint.getModule?
        `Fir.Compiler.LCNF.CheckpointExamples `zeta
    | throwError "checkpoint producer was not loaded"
  liftCoreM <| Fir.Compiler.Lcnf.Checkpoint.add `alpha artifact
