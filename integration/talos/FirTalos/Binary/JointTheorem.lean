import FirTalos.Binary.JointAll
import FirTalos.Binary.JointApplication
import FirTalos.Binary.ClosureEntry

/-!
# The contract of the final binary for the table of helpers

One theorem for the table `All.entry` and the host `tableHostIn`. It has no case for a family of helpers:
a new entry of `All.entry` extends it without a new proof. `ClosureEntry.pair` covers the two closure operations.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Fir.Compiler.Primitives

/-- **The binary meets the contract** with the primitives `tablePrimitives` and the host `tableHostIn`. For a compiled
artifact of an `Accepted` program, which may create and apply closures, the premises are:

- `PrivateScalarImports`: no external declaration is public.
- `Admissible` and `Interprets`: the source host is admissible and gives private primitives the meaning of
  `tablePrimitives`.
- `CoversExternals`: `All.entry` covers each external declaration, with its signature.
- `ImportsCovered`: each import of the lowered module is a core operation, a cache write, an operation of `All.entry`
  or a closure operation of `ClosureEntry.pair`.
- `WarmUnchanged`: the linker has no checked decrement to specialize in the routed functions of this artifact.

`JointCheck` tests the premises on the program. Those on the source host stay open there. The table has no entry for `Nat.div`, `Nat.mod` and `Nat.pow`. -/
theorem tableContract : JointContract tablePrimitives tableHostIn All.entry (.pair tableHostIn) :=
  jointContract_closures All.entry (.pair tableHostIn) rfl

end FirTalos.Linking.Joint
