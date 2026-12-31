module

public import Fir.Compiler.Contract

/-!
# Transfer small source runs between equal private replies

The binary headroom result is about the source module.  A smallness witness
for another oracle can be transferred when the two oracles agree on private
requests made at every state reached by that witness.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalOracleTransfer

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
  {entry : Name} {input : SourceInput}

end FirTalos.Binary.ExternalOracleTransfer
