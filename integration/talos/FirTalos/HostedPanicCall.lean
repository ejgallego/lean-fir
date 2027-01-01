module

public import FirTalos.HostedOracleTraps

/-!
# Hosted panicCore calls

`panicCore` is handled by the source machine's reporting protocol. It is not
an admissible external-oracle request. These lemmas expose that source
transition and the exact boundary left to the hosted target adapter.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete

/-! The first conjunct of `Request.wellFormed` excludes panicCore. -/

/-! The source `external` reduction, with the operational conditions made
explicit. `reportPanic` itself checks the argument shape, loan modes, message
string, and the retain/release operations. -/

end FirTalos.HostedSteps
