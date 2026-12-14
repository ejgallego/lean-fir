import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairEntryBudget
import FirTalos.Correctness.Semantics

/-! Exact capture-slot layout and local-frame update lemmas for `PairProgram`'s
entry function `entryRow q.steps`. The captured closure `c` (`capture.fvarId`)
occupies slot `2` (the first non-parameter local after `u` and `p`), so writing
a `word : UInt32` to slot `2` preserves parameters, operand stack, local frame
length, and reads at slots `0`, `1`, and `3`, with no assumptions on input
aliasing. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm
open FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Exact numeric slots for all four entry bindings (`u`, `p`, `c`, `r`) and
the ABI kind at capture slot `2`. -/
theorem entryRow_binding_slots (q : Invocation) :
    findFVar? (functionBindings (entryRow q.steps)) u = some 0 ∧
    findFVar? (functionBindings (entryRow q.steps)) p = some 1 ∧
    findFVar? (functionBindings (entryRow q.steps)) c = some 2 ∧
    findFVar? (functionBindings (entryRow q.steps)) r = some 3 ∧
    (functionBindings (entryRow q.steps))[2]?.map Prod.snd = some .tobject := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Any `Wasm.Locals` frame with `2` parameters and `2` locals accepts a write
at capture slot `2`, updating index `0` of `locals` and leaving `params` and
`values` untouched. -/
theorem set_capture_slot_eq
    {before : Wasm.Locals} {word : UInt32}
    (hParams : before.params.length = 2)
    (hLocals : before.locals.length = 2) :
    before.set? 2 (.i32 word) =
      some { before with locals := before.locals.set 0 (.i32 word) } := by
  simp [Wasm.Locals.set?, hParams, hLocals]

/-- Writing `.i32 word` into capture slot `2` of a `(2, 2)` frame preserves
parameters, local count, operand stack values, and reads at slots `0`, `1`,
and `3`, while storing `.i32 word` at slot `2`. -/
theorem set_capture_slot
    {before after : Wasm.Locals} {word : UInt32}
    (hParams : before.params.length = 2)
    (hLocals : before.locals.length = 2)
    (hSet : before.set? 2 (.i32 word) = some after) :
    after.params = before.params ∧
    after.locals.length = 2 ∧
    after.values = before.values ∧
    after.get 2 = some (.i32 word) ∧
    after.get 0 = before.get 0 ∧
    after.get 1 = before.get 1 ∧
    after.get 3 = before.get 3 := by
  have hEq : after = { before with locals := before.locals.set 0 (.i32 word) } :=
    Option.some.inj ((set_capture_slot_eq hParams hLocals).symm.trans hSet).symm
  have hUpd := localUpdate_of_set? hSet
  subst after
  refine ⟨rfl, by simp [hLocals], rfl, hUpd.1,
    hUpd.2 (by decide), hUpd.2 (by decide), hUpd.2 (by decide)⟩

/-- Adapting `entryRow q.steps` always produces `params = [.i32, .i32]`,
`locals = [.i32, .i32]`, and `results = [.i32]`. -/
theorem adapted_entryRow_shape
    (q : Invocation) {sym : Fir.Wasm.Module} {fn : Wasm.Function}
    (hAdapted : FirTalos.function sym (entryRow q.steps) = .ok fn) :
    fn.params = [.i32, .i32] ∧
    fn.locals = [.i32, .i32] ∧
    fn.results = [.i32] := by
  unfold FirTalos.function at hAdapted
  cases hBody : FirTalos.instructions sym (entryRow q.steps) [] (entryRow q.steps).body with
  | error err =>
      simp [hBody, Bind.bind, Except.bind] at hAdapted
  | ok body =>
      simp only [hBody, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapted
      subst fn
      exact ⟨rfl, rfl, rfl⟩

/-- Exact initial frame and capture-slot update for `fn.toLocals q.inputs.reverse`
when `fn.locals = [.i32, .i32]`, using `q.inputs` from `PairEntryBudget` with no
aliasing or payload assumptions. -/
theorem entry_toLocals_set_capture
    (q : Invocation) {fn : Wasm.Function}
    (hLocals : fn.locals = [.i32, .i32]) (word : UInt32) :
    let wa : UInt32 := UInt32.ofNat (q.a.toNat * 2 + 1)
    let wb : UInt32 := UInt32.ofNat (q.b.toNat * 2 + 1)
    let after : Wasm.Locals :=
      { params := [.i32 wa, .i32 wb], locals := [.i32 word, .i32 0], values := [] }
    fn.toLocals q.inputs.reverse =
      { params := [.i32 wa, .i32 wb], locals := [.i32 0, .i32 0], values := [] } ∧
    (fn.toLocals q.inputs.reverse).set? 2 (.i32 word) = some after ∧
    after.get 0 = some (.i32 wa) ∧
    after.get 1 = some (.i32 wb) ∧
    after.get 2 = some (.i32 word) ∧
    after.get 3 = some (.i32 0) := by
  have hInit :
      fn.toLocals q.inputs.reverse =
        { params := [.i32 (UInt32.ofNat (q.a.toNat * 2 + 1)),
                     .i32 (UInt32.ofNat (q.b.toNat * 2 + 1))],
          locals := [.i32 0, .i32 0],
          values := [] } := by
    simp [Wasm.Function.toLocals, inputs, hLocals, Wasm.ValueType.zero]
  refine ⟨hInit, ?_, rfl, rfl, rfl, rfl⟩
  rw [hInit]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
