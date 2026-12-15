import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredSimulation

/-!
Generic compiler and adapter inversion lemmas for `rcPrefix c pre k` under
`CodeAdapted` and `CodeAdaptedWithSuffix`.

Under `getLocal ctx c = .ok (.localGet c, .tobject)`, any adapted tape for
`rcPrefix c pre k` splits into an adapted prefix for `countCode pre` followed by
an adapted suffix for the continuation `k`, derived directly from
`compileCodeCore` and `instructions` inversion for non-persistent `inc` and
`dec` without simulation assumptions.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Invert production compilation of a non-persistent `inc` node. -/
theorem compileCode_inc_invert
    {ctx : Fir.Wasm.Context} {objectId : FVarId} {amount : Nat} {check : Bool}
    {objectKind : AbiKind} {k : LCNF.Code .impure}
    {symbolic : List Fir.Wasm.Instruction}
    (hLocal : getLocal ctx objectId = .ok (.localGet objectId, objectKind))
    (hCompiled : compileCode ctx (.inc objectId amount check false k) = .ok symbolic) :
    ∃ restCode,
      compileCode ctx k = .ok restCode ∧
        symbolic = [.localGet objectId, .call (.runtime (.inc amount check))] ++ restCode := by
  have hCore := Fir.Wasm.finishCompileResult_eq_ok_iff.mp hCompiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at hCore
  simp only at hCore
  cases hRest : Fir.Wasm.compileCodeCore ctx k with
  | none =>
      rw [hRest] at hCore
      cases hCore
  | some restResult =>
      cases restResult with
      | error _ =>
          rw [hRest] at hCore
          cases hCore
      | ok restCode =>
          rw [hRest, hLocal] at hCore
          change
            some (Except.ok
              ([.localGet objectId, .call (.runtime (.inc amount check))] ++ restCode)) =
              some (Except.ok symbolic) at hCore
          injection hCore with hEq
          injection hEq with hEq
          exact ⟨restCode, Fir.Wasm.finishCompileResult_eq_ok_iff.mpr hRest, hEq.symm⟩

/-- Invert production compilation of a non-persistent `dec` node. -/
theorem compileCode_dec_invert
    {ctx : Fir.Wasm.Context} {objectId : FVarId} {amount : Nat} {check : Bool}
    {objectFields? : Option Nat} {objectKind : AbiKind} {k : LCNF.Code .impure}
    {symbolic : List Fir.Wasm.Instruction}
    (hLocal : getLocal ctx objectId = .ok (.localGet objectId, objectKind))
    (hCompiled :
      compileCode ctx (.dec objectId amount check false objectFields? k) = .ok symbolic) :
    ∃ restCode,
      compileCode ctx k = .ok restCode ∧
        symbolic =
          [.localGet objectId, .call (.runtime (.dec amount check objectFields?))] ++ restCode := by
  have hCore := Fir.Wasm.finishCompileResult_eq_ok_iff.mp hCompiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at hCore
  simp only at hCore
  cases hRest : Fir.Wasm.compileCodeCore ctx k with
  | none =>
      rw [hRest] at hCore
      cases hCore
  | some restResult =>
      cases restResult with
      | error _ =>
          rw [hRest] at hCore
          cases hCore
      | ok restCode =>
          rw [hRest, hLocal] at hCore
          change
            some (Except.ok
              ([.localGet objectId, .call (.runtime (.dec amount check objectFields?))] ++ restCode)) =
              some (Except.ok symbolic) at hCore
          injection hCore with hEq
          injection hEq with hEq
          exact ⟨restCode, Fir.Wasm.finishCompileResult_eq_ok_iff.mpr hRest, hEq.symm⟩

/-- Invert production compilation across an arbitrary reference-count prefix
`rcPrefix c pre k`. -/
theorem compileCode_rcPrefix_eq
    {ctx : Fir.Wasm.Context} {pre : List (Bool × Nat)} {k : LCNF.Code .impure}
    {symbolic : List Fir.Wasm.Instruction}
    (hLocal : getLocal ctx c = .ok (.localGet c, .tobject))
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
          obtain ⟨midCode, hMidCompiled, rfl⟩ := compileCode_inc_invert hLocal hCompiled
          obtain ⟨restCode, hRestCompiled, rfl⟩ := ih hMidCompiled
          exact ⟨restCode, hRestCompiled, by simp [countCode]⟩
      | false =>
          change compileCode ctx (.dec c n true false none (rcPrefix c rest k)) = .ok symbolic
            at hCompiled
          obtain ⟨midCode, hMidCompiled, rfl⟩ := compileCode_dec_invert hLocal hCompiled
          obtain ⟨restCode, hRestCompiled, rfl⟩ := ih hMidCompiled
          exact ⟨restCode, hRestCompiled, by simp [countCode]⟩

/-- Invert `CodeAdapted` across `rcPrefix c pre k`, splitting the adapted
program into an adapted `countCode pre` prefix and an adapted continuation
`k`. -/
theorem codeAdapted_rcPrefix_split
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {pre : List (Bool × Nat)} {k : LCNF.Code .impure}
    {target : Wasm.Program}
    (hLocal : getLocal ctx c = .ok (.localGet c, .tobject))
    (hAdapted : CodeAdapted ctx sym fn labels (rcPrefix c pre k) target) :
    ∃ pref suffix,
      FirTalos.instructions sym fn labels (countCode pre) = .ok pref ∧
        CodeAdapted ctx sym fn labels k suffix ∧
        target = pref ++ suffix := by
  rcases hAdapted with ⟨symbolic, hCompiled, hInstrs⟩
  obtain ⟨restCode, hRestCompiled, rfl⟩ := compileCode_rcPrefix_eq hLocal hCompiled
  obtain ⟨pref, suffix, hPref, hSuffix, rfl⟩ := instructions_append_eq_ok hInstrs
  exact ⟨pref, suffix, hPref, ⟨restCode, hRestCompiled, hSuffix⟩, rfl⟩

/-- Invert `CodeAdaptedWithSuffix` across `rcPrefix c pre k`. Under
`getLocal ctx c = .ok (.localGet c, .tobject)`, the target tape splits into
`pref ++ suffix` where `pref` adapts `countCode pre` and `suffix` adapts `k`
with suffix. -/
theorem codeAdaptedWithSuffix_rcPrefix_split
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {pre : List (Bool × Nat)} {k : LCNF.Code .impure}
    {tape : Wasm.Program}
    (hLocal : getLocal ctx c = .ok (.localGet c, .tobject))
    (hAdapted : CodeAdaptedWithSuffix ctx sym fn labels (rcPrefix c pre k) tape) :
    ∃ pref suffix,
      FirTalos.instructions sym fn labels (countCode pre) = .ok pref ∧
        CodeAdaptedWithSuffix ctx sym fn labels k suffix ∧
        tape = pref ++ suffix := by
  obtain ⟨core, tail, adapted, rfl⟩ := hAdapted
  obtain ⟨prefixCode, rest, first, last, rfl⟩ := codeAdapted_rcPrefix_split hLocal adapted
  exact ⟨prefixCode, rest ++ tail, first, ⟨rest, tail, last, rfl⟩, List.append_assoc ..⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
