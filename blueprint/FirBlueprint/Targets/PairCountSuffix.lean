import FirBlueprint.Targets.CountInversion
import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredSimulation

/-!
Generic compiler and adapter inversion lemmas for `rcPrefix c pre k` under
`CodeAdapted` and `CodeAdaptedWithSuffix`.

Compilation supplies any required local lookup. Both count operations
preserve the entire continuation.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Invert production compilation across an arbitrary reference-count prefix
`rcPrefix c pre k`. -/
theorem compileCode_rcPrefix_eq
    {ctx : Fir.Wasm.Context} {pre : List (Bool × Nat)} {k : LCNF.Code .impure}
    {symbolic : List Fir.Wasm.Instruction}
    (hCompiled : compileCode ctx (rcPrefix c pre k) = .ok symbolic) :
    ∃ restCode,
      compileCode ctx k = .ok restCode ∧
        symbolic = countCode pre ++ restCode := by
  induction pre generalizing symbolic with
  | nil =>
      exact ⟨symbolic, hCompiled, by simp [countCode]⟩
  | cons step rest ih =>
      rcases step with ⟨isInc, n⟩
      cases isInc with
      | true =>
          change compileCode ctx (.inc c n true false (rcPrefix c rest k)) = .ok symbolic
            at hCompiled
          obtain ⟨_, hMidCompiled, _, _, rfl⟩ := compileCode_inc_invert hCompiled
          obtain ⟨restCode, hRestCompiled, rfl⟩ := ih hMidCompiled
          exact ⟨restCode, hRestCompiled, by simp [countCode]⟩
      | false =>
          change compileCode ctx (.dec c n true false none (rcPrefix c rest k)) = .ok symbolic
            at hCompiled
          obtain ⟨_, hMidCompiled, _, _, rfl⟩ := compileCode_dec_invert hCompiled
          obtain ⟨restCode, hRestCompiled, rfl⟩ := ih hMidCompiled
          exact ⟨restCode, hRestCompiled, by simp [countCode]⟩

/-- Invert `CodeAdapted` across `rcPrefix c pre k`, splitting the adapted
program into an adapted `countCode pre` prefix and an adapted continuation
`k`. -/
theorem codeAdapted_rcPrefix_split
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {pre : List (Bool × Nat)} {k : LCNF.Code .impure}
    {target : Wasm.Program}
    (hAdapted : CodeAdapted ctx sym fn labels (rcPrefix c pre k) target) :
    ∃ pref suffix,
      FirTalos.instructions sym fn labels (countCode pre) = .ok pref ∧
        CodeAdapted ctx sym fn labels k suffix ∧
        target = pref ++ suffix := by
  rcases hAdapted with ⟨symbolic, hCompiled, hInstrs⟩
  obtain ⟨restCode, hRestCompiled, rfl⟩ := compileCode_rcPrefix_eq hCompiled
  obtain ⟨pref, suffix, hPref, hSuffix, rfl⟩ := instructions_append_eq_ok hInstrs
  exact ⟨pref, suffix, hPref, ⟨restCode, hRestCompiled, hSuffix⟩, rfl⟩

/-- Invert `CodeAdaptedWithSuffix` across `rcPrefix c pre k`. The target tape
splits into
`pref ++ suffix` where `pref` adapts `countCode pre` and `suffix` adapts `k`
with suffix. -/
theorem codeAdaptedWithSuffix_rcPrefix_split
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {pre : List (Bool × Nat)} {k : LCNF.Code .impure}
    {tape : Wasm.Program}
    (hAdapted : CodeAdaptedWithSuffix ctx sym fn labels (rcPrefix c pre k) tape) :
    ∃ pref suffix,
      FirTalos.instructions sym fn labels (countCode pre) = .ok pref ∧
        CodeAdaptedWithSuffix ctx sym fn labels k suffix ∧
        tape = pref ++ suffix := by
  obtain ⟨core, tail, adapted, rfl⟩ := hAdapted
  obtain ⟨prefixCode, rest, first, last, rfl⟩ := codeAdapted_rcPrefix_split adapted
  exact ⟨prefixCode, rest ++ tail, first, ⟨rest, tail, last, rfl⟩, List.append_assoc ..⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
