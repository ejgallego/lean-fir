import FirBlueprint.Targets.PapScanAdmission
import FirBlueprint.Targets.ScheduledWidth
import FirBlueprint.Targets.PairScheduleReturns

/-! Separation between ordinary `lowerSupported` / `checkUnifiedCompilation`
and filtered lowering `lowerSupportedWithClosureTargets` on the `PairProgram`
family.

1. For every `q : PairProgram.Invocation`, ordinary `lowerSupported q.source`
   never produces `pairModule q` (and consequently no `checkUnifiedCompilation`
   output has `compiled.symbolic = pairModule q`), because ordinary lowering
   retains 4 extra `main`-closure dispatch imports
   (`8 + q.steps.eraseDups.length` vs `4 + q.steps.eraseDups.length`).
2. Reusing `ScheduledWidth.alternatingSchedule` at
   `n = (UInt32.size - 8) / 2 + 1` gives a balanced schedule (`rcBalance = 1`)
   for which `pairModule q` fits both the import-width bound
   `(pairModule q).imports.size ≤ UInt32.size` and the two-function bound
   `(pairModule q).imports.size + 2 ≤ UInt32.size`, while `q.symbolicModule`
   (and `checkUnifiedCompilation`) strictly exceeds `UInt32.size`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Ordinary `lowerSupported` never produces the target-filtered module
`pairModule q`, because `q.symbolicModule` always carries four more runtime
imports (`8 + q.steps.eraseDups.length` vs `4 + q.steps.eraseDups.length`). -/
theorem lowerSupported_ne_ok_pairModule (q : PairProgram.Invocation) :
    lowerSupported q.source ≠ .ok (pairModule q) := by
  intro hEq
  obtain ⟨hOrd, hOrdSize⟩ := q.lowered_schedule_exact
  have hMod : q.symbolicModule = pairModule q := Except.ok.inj (hOrd.symm.trans hEq)
  have hSize : q.symbolicModule.imports.size = (pairModule q).imports.size :=
    congrArg (fun m => m.imports.size) hMod
  rw [hOrdSize, pairModule_imports_size_eq q] at hSize
  omega

/-- Because ordinary `checkUnifiedCompilation` lowers via `lowerSupported`, no
checked compilation of `q.source` has `pairModule q` as its symbolic module. -/
theorem checkUnifiedCompilation_symbolic_ne_pairModule (q : PairProgram.Invocation)
    {compiled : UnifiedCompilation}
    (hChecked : checkUnifiedCompilation q.source = .ok compiled) :
    compiled.symbolic ≠ pairModule q := by
  intro hEq
  obtain ⟨compiled', hOk, hSize, _, _⟩ :=
    projection_schedule_returns q.first q.steps q.balanced
  have hSame : compiled = compiled' := Except.ok.inj (hChecked.symm.trans hOk)
  subst hSame
  have hImports : compiled.symbolic.imports.size = (pairModule q).imports.size :=
    congrArg (fun m => m.imports.size) hEq
  rw [hSize, pairModule_imports_size_eq q] at hImports
  omega

/-- There exists a balanced schedule ending at count `1` that fits both the
filtered import-width bound (`4 + distinct ≤ UInt32.size`) and the filtered
import-plus-defined-function bound (`4 + distinct + 2 ≤ UInt32.size`), while
strictly exceeding the unfiltered import-width bound
(`8 + distinct ≤ UInt32.size`). -/
theorem exists_balanced_schedule_separating_filtered_width :
    ∃ steps : List (Bool × Nat),
      rcBalance 1 steps = some 1 ∧
      4 + steps.eraseDups.length ≤ UInt32.size ∧
      4 + steps.eraseDups.length + 2 ≤ UInt32.size ∧
      UInt32.size < 8 + steps.eraseDups.length := by
  let n : Nat := (UInt32.size - 8) / 2 + 1
  have hSize : UInt32.size = 4294967296 := rfl
  have hFit : n + 1 < UInt32.size := by omega
  refine ⟨alternatingSchedule n, alternatingSchedule_rcBalance hFit, ?_, ?_, ?_⟩ <;>
    (rw [alternatingSchedule_eraseDups_length]; omega)

/-- Symbolic `PairProgram.Invocation` witness separating the filtered module's
import width from the ordinary lowered module's import width, without
evaluating the large schedule. -/
theorem exists_invocation_separating_filtered_import_width
    (first : Bool) (a b : UInt64) :
    ∃ (q : PairProgram.Invocation) (compiled : UnifiedCompilation),
      q.first = first ∧
      q.a = a ∧
      q.b = b ∧
      q.owners = 1 ∧
      lowerSupportedWithClosureTargets q.source (targets q.source) = .ok (pairModule q) ∧
      checkUnifiedCompilation q.source = .ok compiled ∧
      (pairModule q).imports.size ≤ UInt32.size ∧
      (pairModule q).imports.size + 2 ≤ UInt32.size ∧
      UInt32.size < q.symbolicModule.imports.size ∧
      compiled.symbolic.imports.size = q.symbolicModule.imports.size := by
  obtain ⟨steps, hBal, hFilt, hFiltFuncs, hOrdWide⟩ :=
    exists_balanced_schedule_separating_filtered_width
  let q : PairProgram.Invocation := ⟨first, steps, a, b, 1, hBal⟩
  obtain ⟨compiled, hChecked, hCompSize, _, _⟩ :=
    projection_schedule_returns first steps hBal
  have hPairSize : (pairModule q).imports.size = 4 + steps.eraseDups.length :=
    pairModule_imports_size_eq q
  have hSymSize : q.symbolicModule.imports.size = 8 + steps.eraseDups.length :=
    q.imports_size_eq
  refine ⟨q, compiled, rfl, rfl, rfl, rfl, pairModule_lowered q, hChecked, ?_, ?_, ?_, ?_⟩
  · rw [hPairSize]; exact hFilt
  · rw [hPairSize]; exact hFiltFuncs
  · rw [hSymSize]; exact hOrdWide
  · rw [hCompSize, hSymSize]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
