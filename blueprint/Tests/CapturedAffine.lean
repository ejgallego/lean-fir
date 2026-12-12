import FirBlueprint.Targets.CapturedAffineDepth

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
