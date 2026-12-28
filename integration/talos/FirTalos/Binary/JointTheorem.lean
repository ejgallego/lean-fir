import FirTalos.Binary.JointAll
import FirTalos.Binary.JointPlacement

/-!
# The contract of the final binary for the table of helpers

One theorem for all programs whose imports the table covers. It has no case for a family of helpers:
a new entry of `All.entry` extends it without a new proof.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Fir.Compiler.Primitives

/-- **The binary meets the contract** for every accepted program without closures whose private imports
`All.entry` covers. The premises are listed at `JointContract`. -/
theorem tableContract : JointContract tablePrimitives tableHostIn All.entry (.none tableHostIn) :=
  jointContract All.entry

end FirTalos.Linking.Joint
