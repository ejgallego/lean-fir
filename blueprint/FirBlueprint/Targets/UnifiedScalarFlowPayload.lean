import FirBlueprint.Targets.UnifiedScalarFlowInstances
import FirBlueprint.Targets.UnboxRoundTrip
import FirBlueprint.Targets.UnifiedNamedExecution

/-! A box keeps the entire scalar payload, including floating point
bit patterns. Increments preserve that payload and its unbox operation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

open UnboxFrame.Entry (bytes boxed prepare)

structure Payload (rt : RuntimeState) (x : BoxedScalar) (rc : Nat) (v : Value) : Prop where
  bound : BoxAt rt x.kind rc v
  read : unbox rt x.kind.semanticType v = .ok x.semanticValue

theorem Payload.fresh (rt : RuntimeState) (x : BoxedScalar) :
    Payload (boxed rt x).1 x 1 (boxed rt x).2 ∧
      scalarBoxAllocationBytes (boxed rt x).2 = bytes x := by
  refine ⟨⟨BoxAt.of_box x (prepare rt x).1, (prepare rt x).2⟩, ?_⟩
  unfold bytes boxed
  split <;> rfl

theorem Payload.inc {rt : RuntimeState} {x : BoxedScalar} {rc : Nat} {v : Value}
    (h : Payload rt x rc v) (n : Nat) :
    ∃ next, incValue rt v n true = .ok next ∧ Payload next x (rc + n) v := by
  cases h.bound with
  | tagged => exact ⟨rt, rfl, ⟨.tagged, h.read⟩⟩
  | @heap l ty cell scalar found live stored same small =>
    have get : getLiveCell rt l = .ok cell := by simp [getLiveCell, found, live]
    obtain ⟨mid, step, post, _⟩ := Fir.LeanIR.Impure.setCell_spec_of_find rt l cell
      {cell with rc := cell.rc + n} found
    by_cases pers : cell.persistent = true
    · exact ⟨rt, by simp [incValue, incLocation, get, pers, Bind.bind, Except.bind, pure, Except.pure],
        h.bound.weaken n, h.read⟩
    · have increased : incValue rt (.object (.heap l)) n true = .ok mid := by
        simpa [incValue, incLocation, get, pers, Bind.bind, Except.bind] using step
      refine ⟨mid, increased, h.bound.increase increased, ?_⟩
      have read := h.read
      simp only [unbox, get, Bind.bind, Except.bind, stored, pure, Except.pure] at read
      simpa [unbox, getLiveCell, post, live, stored, Bind.bind, Except.bind, pure, Except.pure]
        using read

end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
