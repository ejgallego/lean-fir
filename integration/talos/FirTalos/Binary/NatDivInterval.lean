module

public import Fir.Wasm.Emit.ResidentNatArithmetic
import Fir.LeanIR.CoreBodies
import all Fir.Wasm.Emit.ResidentNatArithmetic

/-!
# The instruction interval that borrows the dividend

This syntactic check excludes calls, explicit traps, returns, growth,
escaping branches and trapping arithmetic. The remaining memory accesses
require separate bounds in the execution proof.
-/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivInterval

open Lean Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentNatArithmetic

@[expose] public section
mutual
def allowed (labels : List FVarId) : Instruction → Bool
  | .block l body | .loop l body => localOnly (l :: labels) body
  | .ifElse t f => localOnly labels t && localOnly labels f
  | .br l => labels.contains l
  | .localGet _ | .localSet _ | .i32Const .. | .i64Const ..
  | .i32Eq | .i32Eqz | .i32LtU | .i32Add | .i32Sub | .i32Shl | .i32Or
  | .i64Ne | .i64Eqz | .i64LtU | .i64Add | .i64Sub | .i64And | .i64Or
  | .i64Shl | .i64ShrU | .i64ExtendI32U _ | .i32WrapI64 _
  | .i64Load .. | .i64Store .. => true
  | _ => false

def localOnly (labels : List FVarId) : List Instruction → Bool
  | [] => true
  | i :: is => allowed labels i && localOnly labels is
end
end

public def interval (q : Bool) : List Instruction :=
  divScan ++ [.localGet divOutLocal, .i32Eqz,
    .ifElse (divMeasure q) (divCopyResult q)] ++ divRestore

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
public theorem interval_closed (q : Bool) : localOnly [] (interval q) = true := by
  letI := Fir.LeanIR.CoreBodies.fvarId_lawfulBEq
  cases q <;>
    simp [interval, divScan, divRestore, divMeasure, divCopyResult, divScanWords, divScanWord,
      divMultiStep, divUndoBit, divTopWord, divReadResult, limbAddress, localOnly, allowed]

/-- Only the result allocation can call out, after the restoration loop. -/
theorem wide_shape (q : Bool) :
    divWide q = [.i32Const .uint32 0, .localSet divOutLocal,
      .loop (divLocal "wide") (interval q ++ [
        .localGet divOutLocal, .i32Eqz,
        .ifElse (allocateNaturalLimbs countLocal divOutLocal ++ [.br (divLocal "wide")]) []]),
      .localGet divOutLocal] ++ asNaturalObject ++ [.ret] := by rfl

end FirTalos.Binary.NatDivInterval
