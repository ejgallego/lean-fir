module

public import Fir.Wasm.Emit.ResidentBigNumeric

@[expose] public section

namespace Fir.Wasm.Emit.ResidentNatMultiplication
open Lean Fir.Wasm Fir.Wasm.Concrete

/-! Exact-size Comba (column-by-column) multiplication in base 2^32 over the
existing little-endian 64-bit limb payload. Inputs are borrowed and never
aliased by heap results (`1 * x` on a heap natural returns a fresh copy).

The exact 64-bit output limb count `count ∈ {na + nb - 1, na + nb}` is
determined before allocation (in O(1) via the top 64-bit limbs whenever
`(topA + 1) * (topB + 1) ≤ 2^64` or `topA * topB ≥ 2^64`, and via a
zero-allocation Comba dry-run in the rare carry-boundary case). The output
object is therefore allocated once at its exact final extent with zero
construction-buffer scratch overhead.

In each 32-bit output column `k`, at most `min(2*na, 2*nb) < 2^30` products
of 32-bit digits (`≤ (2^32 - 1)^2 < 2^64`) are accumulated into `(accLo, accHi)`,
so `accHi < 2^31` and shifting right by 32 bits never overflows or loses bits. -/

private def v (s : String) : FVarId := ⟨Name.str `mul s⟩
private def a := v "a"
private def b := v "b"
private def na := v "na"
private def nb := v "nb"
private def na32 := v "na32"
private def nb32 := v "nb32"
private def count := v "count"
private def capacity := v "capacity"
private def nOut32 := v "nOut32"
private def out := v "out"
private def i := v "i"
private def iEnd := v "iEnd"
private def j := v "j"
private def k := v "k"
private def x := v "x"
private def y := v "y"
private def topA := v "topA"
private def topB := v "topB"
private def a0 := v "a0"
private def a1 := v "a1"
private def b0 := v "b0"
private def b1 := v "b1"
private def p00 := v "p00"
private def p01 := v "p01"
private def p10 := v "p10"
private def p11 := v "p11"
private def mid := v "mid"
private def lo64 := v "lo64"
private def hi64 := v "hi64"
private def s1 := v "s1"
private def s2 := v "s2"
private def accLo := v "accLo"
private def accHi := v "accHi"
private def prod := v "prod"
private def newLo := v "newLo"
private def topNonzero := v "topNonzero"
private def copyLoopA := v "copyA"
private def doneCopyA := v "doneCopyA"
private def copyLoopB := v "copyB"
private def doneCopyB := v "doneCopyB"
private def colLoop := v "col"
private def doneCol := v "doneCol"
private def innerLoop := v "inner"
private def doneInner := v "doneInner"
private def dryColLoop := v "dryCol"
private def doneDryCol := v "doneDryCol"
private def dryInnerLoop := v "dryInner"
private def doneDryInner := v "doneDryInner"

private def set32 (local_ : FVarId) (n : UInt32) : List Instruction :=
  [.i32Const .uint32 n, .localSet local_]

private def advance (local_ : FVarId) : List Instruction :=
  [.localGet local_, .i32Const .uint32 1, .i32Add, .localSet local_]

private def address (ptr index : FVarId) (shift : UInt32) : List Instruction := [
  .localGet ptr, .i32Const .uint32 (UInt32.ofNat headerBytes), .i32Add,
  .localGet index, .i32Const .uint32 shift, .i32Shl, .i32Add]

private def asObject : List Instruction :=
  [.i64ExtendI32U .uint64, .i32WrapI64 .tobject]

private def allocate (n dest : FVarId) : List Instruction := [
  .i32Const .uint32 ObjectKind.natural.code,
  .i32Const .uint32 bigNaturalMarker, .i32Const .uint32 0,
  .localGet n, .call (.declaration ResidentBigNumeric.allocateName), .localSet dest]

/-- Load 64-bit limb `idx` from a validated natural `ptr` (immediate or heap). -/
private def loadLimb64 (ptr idx dest : FVarId) : List Instruction := [
  .localGet ptr, .i32Const .uint32 1, .i32And,
  .ifElse
    [.localGet ptr, .i32Const .uint32 1, .i32ShrU,
      .i64ExtendI32U .uint64, .localSet dest]
    (address ptr idx 3 ++ [.i64Load .uint64 0, .localSet dest])]

/-- Load 32-bit digit `index` (below `2 * count`) from validated `ptr`. -/
private def digit (ptr index dest : FVarId) : List Instruction := [
  .localGet ptr, .i32Const .uint32 1, .i32And,
  .ifElse
    [.localGet index, .i32Eqz,
      .ifElse
        [.localGet ptr, .i32Const .uint32 1, .i32ShrU, .localSet dest]
        (set32 dest 0)]
    (address ptr index 2 ++ [.i32Load .uint32 0, .localSet dest])]

/-- Fresh copy of `other` when `unit == 1` (`3`): returns `other` directly if
immediate, or allocates an exact-size copy if heap-backed (never aliasing). -/
private def copyOtherIfOne (unit other loopLbl doneLbl : FVarId) : List Instruction := [
  .localGet unit, .i32Const .tobject 3, .i32Eq,
  .ifElse [
    .localGet other, .i32Const .uint32 1, .i32And,
    .ifElse [.localGet other, .ret] ([
      .localGet other, .call (.declaration ResidentBigNumeric.naturalCountName),
      .localSet count] ++ allocate count out ++ set32 i 0 ++ [
      .block doneLbl [
        .loop loopLbl ([
          .localGet i, .localGet count, .i32Eq, .ifElse [.br doneLbl] []] ++
          address out i 3 ++ address other i 3 ++ [
            .i64Load .uint64 0, .i64Store .uint64 0] ++
          advance i ++ [.br loopLbl])],
      .localGet out] ++ asObject ++ [.ret])] []]

/-- Exact 64×64 → 128-bit unsigned product `(topA, topB) ↦ (lo64, hi64)`. -/
private def mul128Top : List Instruction := [
  .localGet topA, .i64Const .uint64 0xFFFFFFFF, .i64And, .localSet a0,
  .localGet topA, .i64Const .uint64 32, .i64ShrU, .localSet a1,
  .localGet topB, .i64Const .uint64 0xFFFFFFFF, .i64And, .localSet b0,
  .localGet topB, .i64Const .uint64 32, .i64ShrU, .localSet b1,
  .localGet a0, .localGet b0, .i64Mul, .localSet p00,
  .localGet a0, .localGet b1, .i64Mul, .localSet p01,
  .localGet a1, .localGet b0, .i64Mul, .localSet p10,
  .localGet a1, .localGet b1, .i64Mul, .localSet p11,
  .localGet p00, .i64Const .uint64 32, .i64ShrU,
  .localGet p01, .i64Const .uint64 0xFFFFFFFF, .i64And, .i64Add,
  .localGet p10, .i64Const .uint64 0xFFFFFFFF, .i64And, .i64Add,
  .localSet mid,
  .localGet p00, .i64Const .uint64 0xFFFFFFFF, .i64And,
  .localGet mid, .i64Const .uint64 32, .i64Shl, .i64Or,
  .localSet lo64,
  .localGet p11,
  .localGet p01, .i64Const .uint64 32, .i64ShrU, .i64Add,
  .localGet p10, .i64Const .uint64 32, .i64ShrU, .i64Add,
  .localGet mid, .i64Const .uint64 32, .i64ShrU, .i64Add,
  .localSet hi64]

/-- Exact 1×1 limb fast path (handles both immediate and 1/2-limb heap results
with zero temporary buffers). -/
private def oneByOnePath : List Instruction := [
  .localGet na, .i32Const .uint32 1, .i32Eq,
  .localGet nb, .i32Const .uint32 1, .i32Eq, .i32And,
  .ifElse (set32 k 0 ++ loadLimb64 a k topA ++ loadLimb64 b k topB ++ mul128Top ++ [
    .localGet hi64, .i64Eqz,
    .ifElse ([
      .localGet lo64, .i32WrapI64 .uint32,
      .localGet lo64, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
      .call (.declaration ResidentNumeric.makeNaturalName)] ++ asObject ++ [.ret])
      (set32 count 2 ++ allocate count out ++ [
        .localGet out, .localGet lo64, .i64Store .uint64 (UInt32.ofNat headerBytes),
        .localGet out, .localGet hi64, .i64Store .uint64 (UInt32.ofNat (headerBytes + 8)),
        .localGet out] ++ asObject ++ [.ret])]) []]

/-- Comba column pass over `k = 0 .. nOut32 - 1`. When `writeOut = true`, writes
each 32-bit digit directly to `out`. When `writeOut = false`, performs a
zero-allocation dry-run and sets `topNonzero = 1` iff either 32-bit half of the
top 64-bit limb (`k ≥ nOut32 - 2`) is nonzero. -/
private def combaPass (writeOut : Bool) (outerLbl doneOuter innerLbl doneInner : FVarId) :
    List Instruction :=
  [.i64Const .uint64 0, .localSet accLo,
   .i64Const .uint64 0, .localSet accHi] ++
  (if writeOut then [] else set32 topNonzero 0) ++
  set32 k 0 ++ [
  .block doneOuter [
    .loop outerLbl ([
      .localGet k, .localGet nOut32, .i32Eq, .ifElse [.br doneOuter] [],
      -- iStart = if k < nb32 then 0 else k - nb32 + 1
      .localGet k, .localGet nb32, .i32LtU,
      .ifElse (set32 i 0) [
        .localGet k, .localGet nb32, .i32Sub, .i32Const .uint32 1, .i32Add,
        .localSet i],
      -- iEnd = min(na32, k + 1)
      .localGet k, .i32Const .uint32 1, .i32Add, .localSet iEnd,
      .localGet na32, .localGet iEnd, .i32LtU,
      .ifElse [.localGet na32, .localSet iEnd] [],
      .block doneInner [
        .loop innerLbl ([
          .localGet i, .localGet iEnd, .i32GeU, .ifElse [.br doneInner] [],
          .localGet k, .localGet i, .i32Sub, .localSet j] ++
          digit a i x ++ digit b j y ++ [
          .localGet x, .i64ExtendI32U .uint64,
          .localGet y, .i64ExtendI32U .uint64, .i64Mul, .localSet prod,
          .localGet accLo, .localGet prod, .i64Add, .localSet newLo,
          .localGet newLo, .localGet accLo, .i64LtU,
          .ifElse [
            .localGet accHi, .i64Const .uint64 1, .i64Add, .localSet accHi] [],
          .localGet newLo, .localSet accLo] ++
          advance i ++ [.br innerLbl])]] ++
      (if writeOut then
        address out k 2 ++ [.localGet accLo, .i32WrapI64 .uint32, .i32Store .uint32 0]
      else [
        .localGet k, .localGet nOut32, .i32Const .uint32 2, .i32Sub, .i32GeU,
        .ifElse [
          .localGet accLo, .i32WrapI64 .uint32,
          .ifElse (set32 topNonzero 1) []] []]) ++ [
      -- Shift (accLo, accHi) right by 32 bits.
      .localGet accLo, .i64Const .uint64 32, .i64ShrU,
      .localGet accHi, .i64Const .uint64 32, .i64Shl, .i64Or, .localSet accLo,
      .localGet accHi, .i64Const .uint64 32, .i64ShrU, .localSet accHi] ++
      advance k ++ [.br outerLbl])]]

/-- Determine exact `count ∈ {capacity - 1, capacity}` before allocating `out`. -/
private def determineExactCount : List Instruction := [
  .localGet na, .i32Const .uint32 1, .i32Sub, .localSet k] ++
  loadLimb64 a k topA ++ [
  .localGet nb, .i32Const .uint32 1, .i32Sub, .localSet k] ++
  loadLimb64 b k topB ++ mul128Top ++ [
  .localGet hi64, .i64Eqz,
  .ifElse [
    -- Check if (topA + 1) * (topB + 1) = lo64 + topA + topB + 1 ≤ 2^64.
    .localGet lo64, .localGet topA, .i64Add, .localSet s1,
    .localGet s1, .localGet topB, .i64Add, .localSet s2,
    .localGet s1, .localGet lo64, .i64LtU,
    .localGet s2, .localGet s1, .i64LtU, .i32Or,
    .ifElse
      ([.localGet capacity, .i32Const .uint32 1, .i32Shl, .localSet nOut32] ++
        combaPass false dryColLoop doneDryCol dryInnerLoop doneDryInner ++ [
        .localGet topNonzero,
        .ifElse
          [.localGet capacity, .localSet count]
          [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]])
      [.localGet capacity, .i32Const .uint32 1, .i32Sub, .localSet count]]
    [.localGet capacity, .localSet count]]

private def productLocals : Array (FVarId × AbiKind) := #[(na, .uint32), (nb, .uint32), (na32, .uint32), (nb32, .uint32),
    (count, .uint32), (capacity, .uint32), (nOut32, .uint32), (out, .uint32),
    (i, .uint32), (iEnd, .uint32), (j, .uint32), (k, .uint32),
    (x, .uint32), (y, .uint32),
    (topA, .uint64), (topB, .uint64),
    (a0, .uint64), (a1, .uint64), (b0, .uint64), (b1, .uint64),
    (p00, .uint64), (p01, .uint64), (p10, .uint64), (p11, .uint64),
    (mid, .uint64), (lo64, .uint64), (hi64, .uint64),
    (s1, .uint64), (s2, .uint64),
    (accLo, .uint64), (accHi, .uint64), (prod, .uint64), (newLo, .uint64),
    (topNonzero, .uint32)]

/-- Same generic helper signature and borrowed-input contract as the bit walker. -/
@[no_expose] def function (name : Name) : Function := {
  name
  params := #[(a, .tobject), (b, .tobject)]
  results := #[.tobject]
  locals := productLocals
  body := [
    .localGet a, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet b, .call (.declaration ResidentBigNumeric.validateNaturalName),
    .localGet a, .i32Const .tobject 1, .i32Eq,
    .localGet b, .i32Const .tobject 1, .i32Eq, .i32Or,
    .ifElse [.i32Const .tobject 1, .ret] []] ++
    copyOtherIfOne a b copyLoopA doneCopyA ++ copyOtherIfOne b a copyLoopB doneCopyB ++ [
    .localGet a, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet na,
    .localGet b, .call (.declaration ResidentBigNumeric.naturalCountName), .localSet nb] ++
    oneByOnePath ++ [
    .localGet na, .localGet nb, .i32Add, .localSet capacity,
    .localGet na, .i32Const .uint32 1, .i32Shl, .localSet na32,
    .localGet nb, .i32Const .uint32 1, .i32Shl, .localSet nb32] ++
    determineExactCount ++
    allocate count out ++ [
    .localGet count, .i32Const .uint32 1, .i32Shl, .localSet nOut32] ++
    combaPass true colLoop doneCol innerLoop doneInner ++ [
    .localGet out] ++ asObject ++ [.ret] }

private def negative := v "negative"

/-- Only the immediate encoding differs for the digit readers. A negative
tag w has magnitude (1 - w)/2, so the corresponding natural tag is 2 - w.
This also covers the most negative small integer. Heap payloads already
store the unsigned magnitude. Only change the local copy of each tag. -/
private def magnitudeTag (arg : FVarId) : List Instruction := [
  .localGet arg, .i32Const .uint32 31, .i32ShrU,
  .localGet arg, .i32And,
  .ifElse ([.i32Const .uint32 2, .localGet arg, .i32Sub] ++
    asObject ++ [.localSet arg]) []]

private def allocateSigned : List Instruction := [
  .i32Const .uint32 ObjectKind.integer.code,
  .i32Const .uint32 integerSignMagnitudeMarker,
  .localGet negative, .localGet count,
  .call (.declaration ResidentBigNumeric.allocateName), .localSet out]

private def finishSignedLimb : List Instruction :=
  [
      .localGet negative, .localGet lo64, .i32WrapI64 .uint32,
      .localGet lo64, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
      .call (.declaration ResidentNumeric.makeIntegerName)] ++ asObject ++ [.ret]

/-- Zero annihilates even wide operands. Only the single-limb case can return a tag. -/
private def wideProduct : List Instruction := [
    .localGet a, .i32Const .tobject 1, .i32Eq,
    .localGet b, .i32Const .tobject 1, .i32Eq, .i32Or,
    .ifElse [.i32Const .tobject 1, .ret] []] ++
    magnitudeTag a ++ magnitudeTag b ++ [
    .localGet na, .localGet nb, .i32Add, .localSet capacity,
    .localGet na, .i32Const .uint32 1, .i32Shl, .localSet na32,
    .localGet nb, .i32Const .uint32 1, .i32Shl, .localSet nb32] ++
    determineExactCount ++ [
    .localGet count, .i32Const .uint32 1, .i32Eq,
    .ifElse finishSignedLimb []] ++
    allocateSigned ++ [
    .localGet count, .i32Const .uint32 1, .i32Shl, .localSet nOut32] ++
    combaPass true colLoop doneCol innerLoop doneInner ++ [
    .localGet out] ++ asObject ++ [.ret]

/-- Two 32-bit magnitudes multiply exactly in a register. Use
makeInteger to handle the asymmetric tag range. -/
private def wordProduct : List Instruction := [
  .localGet a, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.integerLowName),
  .i64ExtendI32U .uint64,
  .localGet b, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.integerLowName),
  .i64ExtendI32U .uint64, .i64Mul, .localSet lo64] ++ finishSignedLimb

/-- Multiply signed integers without materializing either magnitude.
Use the same Comba passes as Nat.mul for wide products. -/
@[no_expose] def integerFunction (name : Name) : Function := {
  name
  params := #[(a, .tobject), (b, .tobject)]
  results := #[.tobject]
  locals := productLocals.push (negative, .uint32)
  body := [
    .localGet a, .call (.declaration ResidentBigNumeric.validateIntegerName),
    .localGet b, .call (.declaration ResidentBigNumeric.validateIntegerName),
    .localGet a, .call (.declaration ResidentBigNumeric.integerSignName),
    .localGet b, .call (.declaration ResidentBigNumeric.integerSignName),
    .i32Xor, .localSet negative,
    .localGet a, .call (.declaration ResidentBigNumeric.integerCountName), .localSet na,
    .localGet b, .call (.declaration ResidentBigNumeric.integerCountName), .localSet nb,
    .localGet na, .i32Const .uint32 1, .i32Eq,
    .localGet nb, .i32Const .uint32 1, .i32Eq, .i32And,
    .localGet a, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.integerHighName),
    .localGet b, .i32Const .uint32 0, .call (.declaration ResidentBigNumeric.integerHighName),
    .i32Or, .i32Eqz, .i32And,
    .ifElse wordProduct wideProduct] }

end Fir.Wasm.Emit.ResidentNatMultiplication
