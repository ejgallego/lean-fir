import FirBlueprint.Targets.CapturedListExecutable

/-! Run both captured list exports with their own real imports. Check the
raw result just below the expected fuel threshold as well as the decoded answer.
As in CapturedAffine, read the checked definition to avoid closed projections. -/

open Lean Elab Command FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.CapturedRealAlgorithms

run_cmd do
  let cases : List (List Nat) :=
    [[], [0], [1, 2], [2147483647, 1], [2147483648, 0],
      [4294967295, 4294967295], [1, 2, 3, 4, 5], List.range 100,
      [2^64 - 1, 2^64 - 1], [2^63 - 1, 1], [2^63, 2^64], [2^256 - 1, 2^255, 17, 2^129]]
  for (program, entry, reference) in
      [(``capturedRecursiveLength, ``sourceRecursiveLength, sourceRecursiveLength),
       (``capturedListSum, ``sourceListSum, sourceListSum)] do
    let p ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition program
    for xs in cases do
      let gas := 3 * xs.length + 2
      let some .OutOfFuel := ListEntry.invoke? p entry (gas - 1) xs
        | throwError "{entry} on {xs} did not run out of fuel at {gas - 1}"
      let got := ListEntry.evaluate? p entry gas xs
      unless got == some (reference xs) do
        throwError "{entry} on {xs} returned {got}, expected {reference xs}"
