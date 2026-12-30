module

public import Lean.Compiler.ExternAttr

@[expose] public section

namespace Fir.LeanIR.Spec

open Lean

def isPanicCore (name : Name) (attr : ExternAttrData) : Bool :=
  name == `panicCore || match getExternEntryFor attr `c with
    | some (.standard _ "lean_panic_fn_borrowed") => true
    | _ => false

end Fir.LeanIR.Spec
