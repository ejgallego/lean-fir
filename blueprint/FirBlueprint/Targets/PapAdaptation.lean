import FirBlueprint.Targets.GeneratedUnderapplicationDispatch

open Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Invert successful adaptation of a partial-application value sequence
(`argsCode ++ [.call (.runtime op)]`) directly into the adapted argument prefix
and resolved runtime call index. -/
theorem papAdapt_invert
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {argsCode : List Fir.Wasm.Instruction} {op : RuntimeOp}
    {code : Wasm.Program}
    (adapted : instructions sm sf labels (argsCode ++ [.call (.runtime op)]) = .ok code) :
    ∃ prefixCode id,
      instructions sm sf labels argsCode = .ok prefixCode ∧
      callIndex? sm (.runtime op) = some id ∧
      code = prefixCode ++ [.call id] := by
  obtain ⟨prefixCode, tail, compiled, rest, rfl⟩ := instructions_append_eq_ok adapted
  cases h : callIndex? sm (.runtime op) with
  | none => simp [instructions, instruction, h, Bind.bind, Except.bind] at rest
  | some id =>
    refine ⟨prefixCode, id, compiled, rfl, ?_⟩
    simp [instructions, instruction, h, Bind.bind, Except.bind, pure, Except.pure] at rest
    rw [← rest]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
