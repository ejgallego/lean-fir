import FirBlueprint.Targets.CapturedAffinePressure
import FirBlueprint.Targets.CapturedAffineIterate

/-! Exercise the real readback, allocator, generated function and result decoder.
Run with `lake env lean Tests/CapturedAffine.lean` from the built Blueprint.
The executable takes the checked capture as data to avoid the closed-projection
code generator failure in FIR-BUG-wasm-none-retained-projection-codegen. -/

open Lean Elab Command FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.CapturedRealAlgorithms.Affine

run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``capturedAffineNat
  let pairs : List (UInt32 × UInt32) :=
    [(0, 0), (1, 39), (2147483647, 0), (2147483648, 1),
     (4294967295, 4294967295), (0, 4294967295)]
  for (a, b) in pairs do
    let want := sourceAffineNat a.toNat b.toNat
    let got := evaluate? program 1 a b
    unless got == some want do
      throwError "affine export on {a}, {b} returned {got}, expected {want}"
    unless (evaluate? program 0 a b).isNone do
      throwError "affine export on {a}, {b} returned at depth zero"

  let big : List (Nat × Nat) :=
    [(2^63 - 1, 0), (2^63, 1), (2^64 - 1, 2^64 - 1), (2^64, 0),
     (2^129 - 1, 2^130 + 1), (2^255 + 3, 2^256 - 1)]
  for (a, b) in big do
    let want := sourceAffineNat a b
    let got := evaluateNat? program 1 a b
    unless got == some want do
      throwError "multi-limb affine export on {a}, {b} returned {got}, expected {want}"
    let some .OutOfFuel := invoke? program 0 a b
      | throwError "expected a real zero-gas invocation for {a}, {b}"
    unless (evaluateNat? program 0 a b).isNone do
      throwError "multi-limb affine export returned at depth zero"

run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``capturedAffineNat
  let mixed : List Batch.Args := [(0, 0), (2147483647, 1), (2^64, 3),
    (2^128 - 1, 2^128), (2^32 - 1, 2^32 - 1), (7, 9), (0, 2^255)]
  for pairs in [[], [Batch.filler], [Batch.crossing], mixed, mixed.reverse, mixed ++ mixed] do
    for gas in [0, 1, 2] do
      let prediction := Batch.predict gas Fir.Wasm.Concrete.heapBase 0 pairs
      let actual := Batch.evaluate? program gas pairs
      unless actual == some prediction do
        throwError "affine sequence at {gas} gave {repr actual}, expected {repr prediction}"
  let .ok c := FirBlueprint.Targets.UnifiedFragment.checkUnifiedCompilation program
    | throwError "could not compile the captured affine export for iteration"
  for (a, b) in mixed do
    for n in [0, 1, 2, 7] do
      let actual := evaluateIterations? c.symbolic c.target c.hosts n a b
      let mut expected := a
      for _ in [:n] do
        expected := sourceAffineNat expected b
      unless actual == some expected do
        throwError "iteration {n} on {a}, {b} returned {actual}, expected {expected}"
