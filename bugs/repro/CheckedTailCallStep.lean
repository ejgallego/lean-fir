import Fir.Wasm.Emit.ResidentLinker

/-! The strict tail-call step gives the same answer with and without a check after each step. -/

open Lean Fir.Wasm Fir.Wasm.Emit

/-- `f x := f x` -/
def spin : Fir.Wasm.Module :=
  let x : FVarId := ⟨`x⟩
  { imports := #[]
    functions := #[{
      name := `f, params := #[(x, .tobject)], results := #[.tobject], locals := #[]
      body := [.localGet x, .call (.declaration `f), .ret] }]
    exports := #[`f]
    initializers := #[]
    runtimeOperations := #[]
    memory := some ResidentRuntime.residentMemory }

def links (validateEachStep : Bool) : Bool :=
  (ResidentLinker.linkModule { steps := #[.directSelfTailCallsRequired], validateEachStep } spin).isOk

/-- info: (true, true) -/
#guard_msgs in #eval (links false, links true)
