module

/-! # Target limits reported by the binary backend -/

@[expose] public section

namespace Fir.Wasm.Concrete

inductive TargetSizeLimit where
  | stringBytes | naturalLimbs | naturalBytes | closureArity | captureCount
  | closureBytes | projectionOffset | targetIndex | descriptorIndex
  | descriptorCount | binaryBytes
  deriving Inhabited, DecidableEq, Repr

/-- Inclusive byte limit on the complete encoded artifact. -/
def binaryByteLimit : Nat := 2 ^ 28

/-- Inclusive maximum of the operand at each target check. -/
def TargetSizeLimit.maximum : TargetSizeLimit → Nat
  | .stringBytes => 2147483647
  | .binaryBytes => binaryByteLimit
  | .naturalLimbs | .naturalBytes | .closureArity | .captureCount
  | .closureBytes | .projectionOffset | .targetIndex | .descriptorIndex
  | .descriptorCount => UInt32.size - 1

end Fir.Wasm.Concrete

namespace Fir.Compiler.Contract
open Fir.Wasm.Concrete

inductive BinaryCompileError where
  | tooLarge (k : TargetSizeLimit) (n : Nat)
  | other (message : String)
  deriving Inhabited, DecidableEq, Repr

instance : ToString BinaryCompileError where
  toString
    | .tooLarge k n => s!"{repr k}: {n} exceeds {k.maximum}"
    | .other message => message

end Fir.Compiler.Contract
