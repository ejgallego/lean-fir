import Fir.Wasm.Emit.ResidentString
import Fir.Wasm.Emit.ResidentByteArray

/-!
Reproduces `bugs/FIR-BUG-wasm-none-string-bytearray-2gb-tagged-limit.md`:
`ResidentString.allocateCapacityFunction` and `ResidentByteArray.allocateFunction`
accept capacities up to `0xFFFFFFD8` (`> 2^31 - 1`), while `utf8ByteSizeFunction`
returns `.tagged` directly from `makeNaturalName` without checking `< 2^31`.
-/

open Fir.Wasm Fir.Wasm.Emit

namespace StringByteArray2GbTaggedLimit

private def containsConst (target : UInt32) : List Instruction → Bool
  | [] => false
  | .i32Const _ v :: rest => (v == target) || containsConst target rest
  | .block _ body :: rest => containsConst target body || containsConst target rest
  | .loop _ body :: rest => containsConst target body || containsConst target rest
  | .ifElse t e :: rest => containsConst target t || containsConst target e || containsConst target rest
  | _ :: rest => containsConst target rest

#guard ResidentString.utf8ByteSizeFunction.results == #[.tagged]
#guard containsConst 0x80000000 ResidentString.utf8ByteSizeFunction.body == false
#guard containsConst 0x80000000 ResidentByteArray.sizeFunction.body == false
#guard containsConst 0x80000000 ResidentString.allocateCapacityFunction.body == false
#guard containsConst 0x80000000 ResidentByteArray.allocateFunction.body == false

end StringByteArray2GbTaggedLimit
