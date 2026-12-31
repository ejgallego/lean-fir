module

public import Fir.Wasm.Concrete.RuntimeLayout
public import Fir.Wasm.Lower
meta import Fir.Wasm.Concrete.RuntimeLayout
meta import Fir.Wasm.Lower

@[expose] public section

namespace Fir.Wasm.Emit.ResidentContainerLayout

open Fir.Wasm
open Lean

/-- ASCII `ARRY`, stored in an ordinary resident Array's `opaque.aux0`. -/
def arrayMarker : UInt32 := 0x41525259

/-- ASCII `BYTE`, stored in a packed resident ByteArray's `aux0`. -/
def byteArrayMarker : UInt32 := 0x42595445

/-- Maximum logical byte capacity (`2^31 - 1`) for resident `String` and
`ByteArray` objects on Wasm32 so byte sizes and capacities stay within the
immediate tagged `Nat` range (`≤ maxImmediatePayload`). -/
def maxContainerBytes : Nat := 2 ^ 31 - 1

#guard maxContainerBytes == 0x7fffffff

/-- Zero the 8-byte-aligned suffix `[cursor .. endOffset)` of an 8-byte-aligned
block `address` using `i64.store 0` (8 bytes per iteration). Requires
`address % 8 == 0`, `cursor % 8 == 0`, `endOffset % 8 == 0`, and
`cursor ≤ endOffset < 2^32`. -/
def zeroTailAligned64Body (address cursor endOffset wordLoopLabel : FVarId) :
    List Instruction := [
  .loop wordLoopLabel [
    .localGet cursor,
    .localGet endOffset,
    .i32LtU,
    .ifElse [
      .localGet address,
      .localGet cursor,
      .i32Add,
      .i64Const .uint64 0,
      .i64Store .uint64 0,
      .localGet cursor,
      .i32Const .uint32 8,
      .i32Add,
      .localSet cursor,
      .br wordLoopLabel] []]]

/-- Zero `[cursor .. endOffset)` of an 8-byte-aligned block `address` where
`endOffset` is 8-byte aligned and `cursor ≤ endOffset < 2^32`: clears 0–7
leading bytes up to the next 8-byte boundary, then clears remaining 8-byte
words with `i64.store 0`. -/
def zeroTailBytesBody
    (address cursor endOffset byteLoopLabel wordLoopLabel : FVarId) :
    List Instruction := [
  .loop byteLoopLabel [
    .localGet cursor,
    .i32Const .uint32 7,
    .i32And,
    .ifElse [
      .localGet address,
      .localGet cursor,
      .i32Add,
      .i32Const .uint32 0,
      .i32Store8 .uint32 0,
      .localGet cursor,
      .i32Const .uint32 1,
      .i32Add,
      .localSet cursor,
      .br byteLoopLabel] []]] ++
  zeroTailAligned64Body address cursor endOffset wordLoopLabel

/-- Zero `[cursor .. endOffset)` of an 8-byte-aligned block `address` where
`cursor` is 4-byte aligned, `endOffset` is 8-byte aligned, and
`cursor ≤ endOffset < 2^32`: clears at most one 4-byte word to reach 8-byte
alignment, then clears remaining 8-byte words with `i64.store 0`. -/
def zeroTailWords32Body (address cursor endOffset wordLoopLabel : FVarId) :
    List Instruction := [
  .localGet cursor,
  .i32Const .uint32 4,
  .i32And,
  .ifElse [
    .localGet address,
    .localGet cursor,
    .i32Add,
    .i32Const .uint32 0,
    .i32Store .uint32 0,
    .localGet cursor,
    .i32Const .uint32 4,
    .i32Add,
    .localSet cursor] []] ++
  zeroTailAligned64Body address cursor endOffset wordLoopLabel

end Fir.Wasm.Emit.ResidentContainerLayout
