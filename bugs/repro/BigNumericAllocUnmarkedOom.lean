import Fir.Wasm.Emit.ResidentBigNumeric

/-!
Regression for `bugs/FIR-BUG-wasm-none-big-numeric-alloc-unmarked-oom.md`.
The first unrepresentable count must go to the allocator's OOM helper
before any arithmetic on the limb count.
-/

open Fir.Wasm Fir.Wasm.Emit

namespace BigNumericAllocUnmarkedOom

#guard match ResidentBigNumeric.allocateFunction.body with
  | .localGet count :: .i32Const .uint32 limit :: .i32LtU ::
      .ifElse [] [.call (.declaration target)] :: _ =>
    count == ResidentBigNumeric.allocateFunction.params[3]!.1 &&
    limit == 536870908 && target == ResidentAllocator.oomTrapName
  | _ => false

end BigNumericAllocUnmarkedOom
