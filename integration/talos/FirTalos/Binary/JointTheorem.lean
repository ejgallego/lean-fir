import FirTalos.Binary.JointAll
import FirTalos.Binary.JointApplication
import FirTalos.Binary.ClosureEntry

/-!
# The contract of the final binary for the table of helpers

One theorem for all programs whose imports the table covers. It has no case for a family of helpers:
a new entry of `All.entry` extends it without a new proof. `ClosureEntry.pair` covers the two closure operations.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Fir.Compiler.Primitives

/-- **The binary meets the contract** for every accepted program whose private imports are closure operations or
operations of `All.entry`. The premises are listed at `JointContract`. `Accepted` also admits programs that create and
apply closures. -/
theorem tableContract : JointContract tablePrimitives tableHostIn All.entry (.pair tableHostIn) :=
  jointContract_closures All.entry (.pair tableHostIn) rfl

end FirTalos.Linking.Joint
