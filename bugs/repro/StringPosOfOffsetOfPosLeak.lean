import Fir.Wasm.Emit.ResidentString

/-!
Reproduces `bugs/FIR-BUG-wasm-none-string-posof-offsetofpos-leak.md`:
`ResidentString.posOfFunction` and `offsetOfPosFunction` never release their
owned `sourceParam` (and `positionParam`) arguments.
-/

open Fir.Wasm Fir.Wasm.Emit

namespace StringPosOfOffsetOfPosLeak

private def hasDecrement : List Instruction → Bool
  | [] => false
  | .call (.declaration n) :: rest =>
      (n == ResidentRelease.decrementOnceName) || hasDecrement rest
  | .call (.runtime (.dec ..)) :: _ => true
  | .block _ body :: rest => hasDecrement body || hasDecrement rest
  | .loop _ body :: rest => hasDecrement body || hasDecrement rest
  | .ifElse t e :: rest => hasDecrement t || hasDecrement e || hasDecrement rest
  | _ :: rest => hasDecrement rest

#guard hasDecrement ResidentString.posOfFunction.body == false
#guard hasDecrement ResidentString.offsetOfPosFunction.body == false

end StringPosOfOffsetOfPosLeak
