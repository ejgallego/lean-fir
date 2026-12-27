import Fir.Wasm.Emit.ResidentString

/-!
Regression test for `bugs/FIR-BUG-wasm-none-string-posof-offsetofpos-leak.md`:
`ResidentString.posOfFunction` releases its owned `sourceParam` and
`offsetOfPosFunction` releases both `sourceParam` and `positionParam`.
-/

open Fir.Wasm Fir.Wasm.Emit

namespace StringPosOfOffsetOfPosLeak

private def countDecrements : List Instruction → Nat
  | [] => 0
  | .call (.declaration n) :: rest =>
      (if n == ResidentRelease.decrementOnceName then 1 else 0) + countDecrements rest
  | .call (.runtime (.dec ..)) :: rest => 1 + countDecrements rest
  | .block _ body :: rest => countDecrements body + countDecrements rest
  | .loop _ body :: rest => countDecrements body + countDecrements rest
  | .ifElse t e :: rest => countDecrements t + countDecrements e + countDecrements rest
  | _ :: rest => countDecrements rest

#guard countDecrements ResidentString.posOfFunction.body == 1
#guard countDecrements ResidentString.offsetOfPosFunction.body == 2

end StringPosOfOffsetOfPosLeak
