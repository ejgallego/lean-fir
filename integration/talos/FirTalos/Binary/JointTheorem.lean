import FirTalos.Binary.JointAll
import FirTalos.Binary.JointApplication
import FirTalos.Binary.ClosureEntry

/-!
# The contract of the final binary for the table of helpers

One theorem for the table `All.entry`. It has no case for a family of helpers:
a new entry of `All.entry` extends it without a new proof. `ClosureEntry.pair` covers the two closure operations.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Fir.Compiler.Primitives

/-- **The binary meets the contract** with the primitives `callPrimitives`. For a compiled artifact of an `Accepted`
program, which may create and apply closures, the premises are:

- `PrivatePrimitives`: no external declaration except `panicCore` is public.
- `Admissible` and `Interprets`: the source host is admissible and gives private primitives the meaning of
  `callPrimitives`, which releases the owned arguments.
- `InScope`: `All.entry` covers each external declaration that a run can enter, with its signature. The program may
  declare others. No import has a name of one part.
- `ImportsCovered`: each import that a function calls is a core operation, a cache write, an operation of `All.entry`
  or a closure operation of `ClosureEntry.pair`.
- `WarmUnchanged`: the linker has no checked decrement to specialize in the routed functions of this artifact. It holds for
  every program while that pass is off: `warmUnchanged`.

`JointCheck` tests the premises on the program. Those on the source host stay open there. The table has no entry for `Nat.div`, `Nat.mod` and `Nat.pow`. -/
theorem tableContract : JointContract callPrimitives All.entry.scope fun m t => All.entry.covers m t ∨ ClosureCall t :=
  jointContract_closures All.entry All.entry_declared (.pair _) rfl

end FirTalos.Linking.Joint
