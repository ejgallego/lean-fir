module

public import Fir.LeanIR.Runtime
meta import Fir.LeanIR.Runtime

/-!
# Executable reference runtime checks
-/

@[expose] public section

namespace Fir.LeanIR.Impure

open Lean
open Lean.Compiler

#guard ScalarValue.rawBits (.float32Bits 0x80000000) == 0x80000000
#guard ScalarValue.rawBits (.float64Bits 0x7ff8000000000001) == 0x7ff8000000000001

private def takeClosureApplicationGuard (shared : Bool) : Bool :=
  let (runtime, capture) := alloc {} (.natural 1)
  let (runtime, closure) := alloc runtime (.closure `closureTarget 2 #[.object capture])
  match capture, closure with
  | .heap captureLocation, .heap closureLocation =>
      let runtime :=
        if shared then incLocation runtime closureLocation 1 else .ok runtime
      match runtime >>= (takeClosureApplication · closureLocation) with
      | .ok (runtime, function, arity, fixed) =>
          match findCell? runtime.heap captureLocation,
              findCell? runtime.heap closureLocation with
          | some captureCell, some closureCell =>
              function == `closureTarget && arity == 2 &&
                fixed == #[.object capture] &&
                captureCell.live && captureCell.rc == (if shared then 2 else 1) &&
                closureCell.live == shared &&
                closureCell.rc == (if shared then 1 else 0)
          | _, _ => false
      | .error _ => false
  | _, _ => false

#guard takeClosureApplicationGuard false
#guard takeClosureApplicationGuard true

private def absoluteUSizeSlotGuard : Bool :=
  let info : LCNF.CtorInfo := {
    name := `MixedLayout
    cidx := 0
    size := 3
    usize := 1
    ssize := 4 }
  match allocCtor {} info #[.object (.tagged 1), .object (.tagged 2), .object (.tagged 3)] with
  | .error _ => false
  | .ok (runtime, object) =>
      match setUSizeSlot runtime object 3 (.usize 77) with
      | .error _ => false
      | .ok runtime =>
          match getUSizeSlot runtime object 3, getUSizeSlot runtime object 2 with
          | .ok (.usize 77), .error (.usizeFieldOutOfBounds 2 4) => true
          | _, _ => false

#guard absoluteUSizeSlotGuard

#guard !boxUsesTaggedRepresentation LCNF.ImpureType.uint32 5
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.uint32 0xdeadbeef
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.uint64 0
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.uint64 41
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.uint64 0xffffffffffffffff
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.usize 0
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.usize 41
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.usize 0xffffffffffffffff
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.float32 0
#guard !boxUsesTaggedRepresentation LCNF.ImpureType.float 0

private def floatingBoxGuard : Bool :=
  match box {} LCNF.ImpureType.float32 (.scalar (.float32Bits 0)),
      box {} LCNF.ImpureType.float (.scalar (.float64Bits 0)) with
  | .ok (_, .object (.heap _)), .ok (_, .object (.heap _)) => true
  | _, _ => false

#guard floatingBoxGuard

private def uint64BoxGuard : Bool :=
  match box {} LCNF.ImpureType.uint64 (.scalar (.uint64 41)),
      box {} LCNF.ImpureType.uint64 (.scalar (.uint64 0xffffffffffffffff)) with
  | .ok (smallRuntime, .object (.heap smallLocation)),
      .ok (largeRuntime, .object (.heap largeLocation)) =>
      match unbox smallRuntime LCNF.ImpureType.uint64 (.object (.heap smallLocation)),
          unbox largeRuntime LCNF.ImpureType.uint64 (.object (.heap largeLocation)) with
      | .ok (.scalar (.uint64 41)),
          .ok (.scalar (.uint64 0xffffffffffffffff)) => true
      | _, _ => false
  | _, _ => false

#guard uint64BoxGuard

#guard match unbox {} LCNF.ImpureType.uint64 (.object (.tagged 41)) with
  | .error .expectedScalar => true
  | _ => false

private def usizeBoxGuard : Bool :=
  match box {} LCNF.ImpureType.usize (.usize 41),
      box {} LCNF.ImpureType.usize (.usize 0xffffffffffffffff) with
  | .ok (smallRuntime, .object (.heap smallLocation)),
      .ok (largeRuntime, .object (.heap largeLocation)) =>
      match unbox smallRuntime LCNF.ImpureType.usize (.object (.heap smallLocation)),
          unbox largeRuntime LCNF.ImpureType.usize (.object (.heap largeLocation)) with
      | .ok (.usize 41), .ok (.usize 0xffffffffffffffff) => true
      | _, _ => false
  | _, _ => false

#guard usizeBoxGuard

#guard match unbox {} LCNF.ImpureType.usize (.object (.tagged 41)) with
  | .error .expectedScalar => true
  | _ => false

end Fir.LeanIR.Impure
