import Fir.Wasm.Emit.ResidentBigNumeric

/-!
Reproduces `bugs/FIR-BUG-wasm-none-big-numeric-alloc-unmarked-oom.md`:
`ResidentBigNumeric.allocateFunction` traps on `countParam >= 536870908`
without calling `ResidentAllocator.oomTrapName`.
-/

open Fir.Wasm Fir.Wasm.Emit

namespace BigNumericAllocUnmarkedOom

private def callsName (target : Lean.Name) : List Instruction → Bool
  | [] => false
  | .call (.declaration n) :: rest => (n == target) || callsName target rest
  | .block _ body :: rest => callsName target body || callsName target rest
  | .loop _ body :: rest => callsName target body || callsName target rest
  | .ifElse t e :: rest => callsName target t || callsName target e || callsName target rest
  | _ :: rest => callsName target rest

private def hasUnreachable : List Instruction → Bool
  | [] => false
  | .unreachable :: _ => true
  | .block _ body :: rest => hasUnreachable body || hasUnreachable rest
  | .loop _ body :: rest => hasUnreachable body || hasUnreachable rest
  | .ifElse t e :: rest => hasUnreachable t || hasUnreachable e || hasUnreachable rest
  | _ :: rest => hasUnreachable rest

#guard hasUnreachable ResidentBigNumeric.allocateFunction.body == true
#guard callsName ResidentAllocator.oomTrapName ResidentBigNumeric.allocateFunction.body == false

end BigNumericAllocUnmarkedOom
