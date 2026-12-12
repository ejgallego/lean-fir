import FirBlueprint.Targets.CapturedRepeatedSum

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
      if entry == ``sourceListSum then
        for fuel in [gas - 1, gas, gas + 3] do
          let actual := ListEntry.inspect? (ListEntry.invoke? p entry fuel xs)
          let predicted := ListEntry.predictSum fuel xs
          unless actual == some predicted do
            throwError "sum on {xs} at {fuel} gave {repr actual}, expected {repr predicted}"
        let many := ListEntry.repeat? p entry gas 2 xs
        let expected := ListEntry.Receipt.returned xs.sum
          (Fir.Wasm.Concrete.heapBase + ListEntry.bytes xs + 3 * sumBytes xs) (3 * xs.length)
        unless ListEntry.inspect? many == some expected do
          throwError "three calls on {xs} did not match {repr expected}"
        let some .OutOfFuel := ListEntry.repeat? p entry (gas - 1) 2 xs
          | throwError "a repeated call on {xs} ran below the minimum depth"
