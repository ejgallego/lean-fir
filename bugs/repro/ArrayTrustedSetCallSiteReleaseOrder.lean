import Fir.Wasm.Emit.ResidentArray

/-!
Regression test for `bugs/FIR-BUG-wasm-none-array-trusted-set-callsite-release-order.md`:
Both rewrites in `ResidentArray.trustedCallSiteRewrites` (`Array.set` and
`Array.set!`) emit `fir_dec_once` before `i32Store .tobject 0`.
-/

open Fir.Wasm Fir.Wasm.Emit

namespace ArrayTrustedSetCallSiteReleaseOrder

private def flatten : List Instruction → List Instruction
  | [] => []
  | .block _ body :: rest => flatten body ++ flatten rest
  | .loop _ body :: rest => flatten body ++ flatten rest
  | .ifElse t e :: rest => flatten t ++ flatten e ++ flatten rest
  | i :: rest => i :: flatten rest

private def decBeforeStore (body : List Instruction) : Bool :=
  let flat := flatten body
  let firstStore := flat.findIdx? fun
    | .i32Store .tobject 0 => true
    | _ => false
  let firstDec := flat.findIdx? fun
    | .call (.declaration n) => n == ResidentRelease.decrementOnceName
    | _ => false
  match firstDec, firstStore with
  | some d, some s => d < s
  | _, _ => false

#guard ResidentArray.trustedCallSiteRewrites.size == 2
#guard ResidentArray.trustedCallSiteRewrites.all (fun r => decBeforeStore r.body) == true

end ArrayTrustedSetCallSiteReleaseOrder
