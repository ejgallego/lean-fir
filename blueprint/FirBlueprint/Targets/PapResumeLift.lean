import FirTalos.Correctness.StructuredWasmMachine
import FirTalos.Correctness.WeakSimulation

/-!
# Frame-append lifting for non-halting structured Wasm paths

This module proves that any exact-length `FinitePath` of `StructuredWasmStep`
transitions whose terminal control is not `.halted _` can be lifted by appending
arbitrary outer frames `extra` to both endpoint states, with no frame-preservation
assumption on the path.
-/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open FirTalos.Correctness

/-- A halted structured Wasm configuration has no `StructuredWasmStep` successor. -/
theorem structuredWasmStep_no_successor_of_halted
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st : Wasm.Store α} {vs : List Wasm.Value}
    {fr : List StructuredWasmFrame} :
    ∀ s' : StructuredWasmState α,
      ¬ StructuredWasmStep m env ⟨st, .halted vs, fr⟩ s' := by
  intro s' hStep
  cases hStep

/-- If a `StructuredWasmStep` path ends in a non-halted control state, its
starting control state is also non-halted. -/
private theorem finitePath_start_not_halted
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {n : Nat} {s t : StructuredWasmState α}
    (path : FinitePath (StructuredWasmStep m env) n s t)
    (hNotHalted : ∀ vs, t.control ≠ .halted vs) :
    ∀ vs, s.control ≠ .halted vs := by
  intro vs hControl
  cases path with
  | refl =>
    exact hNotHalted vs hControl
  | cons head _ =>
    cases s with
    | mk st ctrl fr =>
      dsimp only at hControl
      subst hControl
      exact structuredWasmStep_no_successor_of_halted _ head

/-- Any single `StructuredWasmStep` whose target control is not `.halted _`
commutes with appending arbitrary outer frames `extra`. -/
private theorem structuredWasmStep_append_frames_of_not_halted
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {s s' : StructuredWasmState α}
    (hStep : StructuredWasmStep m env s s')
    (hNotHalted : ∀ vs, s'.control ≠ .halted vs)
    (extra : List StructuredWasmFrame) :
    StructuredWasmStep m env
      { s with frames := s.frames ++ extra }
      { s' with frames := s'.frames ++ extra } := by
  cases hStep with
  | atomic hAtomic hExec => exact .atomic hAtomic hExec
  | importedCall hImp hExec => exact .importedCall hImp hExec
  | enterCall hNotImp hFound => exact .enterCall hNotImp hFound
  | enterBlock => exact .enterBlock
  | enterLoop => exact .enterLoop
  | enterIffThen hNz => exact .enterIffThen hNz
  | enterIffElse => exact .enterIffElse
  | leaveLabel => exact .leaveLabel
  | leaveLoop => exact .leaveLoop
  | leaveCall => exact .leaveCall
  | beginBreak => exact .beginBreak
  | breakLabelZero => exact .breakLabelZero
  | breakLabelSucc => exact .breakLabelSucc
  | breakLoopZero => exact .breakLoopZero
  | breakLoopSucc => exact .breakLoopSucc
  | beginReturn => exact .beginReturn
  | returnLabel => exact .returnLabel
  | returnLoop => exact .returnLoop
  | returnCall => exact .returnCall
  | haltFallthrough => exact absurd rfl (hNotHalted _)
  | haltReturn => exact absurd rfl (hNotHalted _)

/-- Lift any exact-length `StructuredWasmStep` finite path whose terminal
control is not `.halted _` by appending arbitrary outer frames `extra` to both
endpoint states. -/
theorem finitePath_structuredWasmStep_append_frames
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {n : Nat} {s t : StructuredWasmState α}
    (path : FinitePath (StructuredWasmStep m env) n s t)
    (hNotHalted : ∀ vs, t.control ≠ .halted vs)
    (extra : List StructuredWasmFrame) :
    FinitePath (StructuredWasmStep m env) n
      { s with frames := s.frames ++ extra }
      { t with frames := t.frames ++ extra } := by
  induction path with
  | refl s =>
    exact .refl { s with frames := s.frames ++ extra }
  | cons head tail ih =>
    have hMidNotHalted := finitePath_start_not_halted tail hNotHalted
    exact .cons
      (structuredWasmStep_append_frames_of_not_halted head hMidNotHalted extra)
      (ih hNotHalted)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
