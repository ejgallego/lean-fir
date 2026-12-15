import FirBlueprint.Targets.PapPadAcceptance

/-! Executable positive and duplicate-printed-name rejection controls for padded
filtered pair programs (`resumeFilteredProgram` → `paddedModule` → `FirTalos.adapt`). -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

namespace FirBlueprint.Tests.PapPadAcceptance

run_cmd do
  let schedules : List (Bool × List (Bool × Nat)) :=
    [ (true, []),
      (false, [(true, 2), (false, 1)]),
      (true, [(true, 1), (false, 1), (true, 2)]) ]
  let goodExtrasList : List (List (Name × Bool)) :=
    [ [],
      [(`onlyHelper, true)],
      positiveExtras,
      [(`h0, true), (`h1, false), (`h2, true)] ]
  for (first, steps) in schedules do
    for extras in goodExtrasList do
      let prog := resumeFilteredProgram first steps extras
      let .ok sym := lowerSupportedWithClosureTargets prog (targets prog)
        | throwError "lowering failed for positive padded schedule {repr steps} / {extras.length}"
      let .ok () := validateModule sym
        | throwError "symbolic validation failed for positive padded schedule"
      let .ok adapted := FirTalos.adapt sym
        | throwError "adaptation failed for positive padded schedule"
      let .ok () := adapted.wasmModule.validate
        | throwError "physical validation failed for positive padded schedule"
      let .ok hosts := FirTalos.Concrete.resolveHosts sym
        | throwError "host resolution failed for positive padded schedule"
      let some mainIdx := adapted.wasmModule.findExport "main"
        | throwError "missing main export"
      unless mainIdx == sym.imports.size do
        throwError "unexpected main export index {mainIdx} vs {sym.imports.size}"
      let start := initialStore sym adapted.wasmModule rejectExternalImpl
      let a : UInt64 := 11
      let b : UInt64 := 23
      let expected := if first then a else b
      for share in [false, true] do
        let .ok (heap, xw, yw) := prepareTags start.host.runtime.heap share a b
          | throwError "tag preparation failed"
        let ax := physicalOfLane (.word32 xw)
        let bx := physicalOfLane (.word32 yw)
        let .OutOfFuel := Wasm.run 3 adapted.wasmModule mainIdx (replaceHeap start heap)
            [bx, ax, .i64 55] hosts.env
          | throwError "expected OutOfFuel at fuel 3"
        let .Success [.i32 bits, .i64 55] final :=
            Wasm.run 4 adapted.wasmModule mainIdx (replaceHeap start heap)
              [bx, ax, .i64 55] hosts.env
          | throwError "expected Success at fuel 4 preserving caller stack"
        let .ok got := readTag final.host.runtime.heap (Word32.ofUInt32 bits)
          | throwError "unreadable returned tag"
        unless got == expected && final.host.failure?.isNone do
          throwError "wrong returned tag {got} vs {expected}"
  -- Duplicate-printed-name rejection controls (distinct Lean.Name, colliding toString):
  let collidingCases : List (String × List (Name × Bool)) :=
    [ ("macro-scope dot collision", duplicatePrintedExtras),
      ("guillemet escape collision",
        [(Name.str .anonymous "0", true), (Name.str .anonymous "«0»", false)]) ]
  for (label, badExtras) in collidingCases do
    for (first, steps) in schedules do
      let prog := resumeFilteredProgram first steps badExtras
      let .ok sym := lowerSupportedWithClosureTargets prog (targets prog)
        | throwError "lowering unexpectedly failed for {label}"
      let .ok () := validateModule sym
        | throwError "symbolic validation unexpectedly failed for {label}"
      let .ok _ := FirTalos.Concrete.resolveHosts sym
        | throwError "host resolution unexpectedly failed for {label}"
      match FirTalos.adapt sym with
      | .error (.targetValidation "duplicate export name") => pure ()
      | .ok _ => throwError "{label} unexpectedly passed FirTalos.adapt"
      | .error err => throwError "{label} failed with unexpected error {repr err}"

end FirBlueprint.Tests.PapPadAcceptance
