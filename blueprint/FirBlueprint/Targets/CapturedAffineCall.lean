import FirBlueprint.Targets.CapturedAffineMarshal

/-! A call in a live affine instance. Keep the error channel of the
allocator as well as the raw machine outcome. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

open AffineMachine NaturalHost

variable {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
  {m : Wasm.Module} {env : Wasm.HostEnv Host} {gas a b : Nat}

def callAt (m : Wasm.Module) (idx : Nat) (env : Wasm.HostEnv Host)
    (st : Wasm.Store Host) (gas a b : Nat) : Except ConcreteError (Wasm.Result Host) := do
  let (prepared, l, r) ← marshalAt st a b
  return Wasm.run gas m idx prepared [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] env

theorem callAt_depth (layout : Layout m env) {prepared l r}
    (made : marshalAt st a b = .ok (prepared, l, r)) (gas : Nat) :
    callAt m 3 env st gas a b =
      .ok (if gas = 0 then .OutOfFuel else
        Wasm.run 1 m 3 prepared [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] env) := by
  have absent : m.imports[3]? = none := List.getElem?_eq_none (by rw [layout.importsCount])
  have fn : m.funcs[3 - m.imports.length]? = some affineFunction := by
    rw [layout.importsCount]; exact layout.function
  obtain ⟨_, lit, _⟩ := layout.literal.1
  obtain ⟨_, dec, _⟩ := layout.release.1
  obtain ⟨_, add, _⟩ := layout.add.1
  have flat : NumericBody.singleDepth m affineFunction.body = true := by
    simp [NumericBody.singleDepth, NumericBody.simple, affineFunction, affineBody, lit, dec, add]
  have one := NumericBody.singleDepth_run absent fn flat
  simp only [callAt, made, Bind.bind, Except.bind]
  cases gas with
  | zero => rw [(one _ _ _ 0).2]; rfl
  | succ k => rw [(one _ _ _ k).1]; rfl

theorem callAt_trap (layout : Layout m env) (state : Ready rt w st)
    (room : st.host.runtime.heap.heapCursor + inputBytes a b ≤ wordModulus)
    (short : wordModulus < st.host.runtime.heap.heapCursor + totalBytes a b) :
    ∃ last msg, FailedAt (st.host.runtime.heap.heapCursor + inputBytes a b) a b last
        st.host.runtime.trace.size ∧
      ∀ gas, callAt m 3 env st gas a b =
        .ok (if gas = 0 then .OutOfFuel else .Trap last msg) := by
  obtain ⟨_, _, _, _, _, _, _, made, ready, _, _, argA, argB, left, right, used, events⟩ :=
    marshalAt_ok state room
  have cost : totalBytes a b = inputBytes a b + affineBytes a b := rfl
  rw [cost, ← Nat.add_assoc] at short
  obtain ⟨last, msg, prefixRun, fault⟩ := prefix_of_short ready argA argB left right
    (by rwa [used])
  rw [used, events] at fault
  exact ⟨last, msg, fault, fun gas => by rw [callAt_depth layout made gas, prefixRun.trap layout]⟩

theorem callAt_error (state : Ready rt w st)
    (short : wordModulus < st.host.runtime.heap.heapCursor + inputBytes a b) :
    callAt m 3 env st gas a b =
      .error (inputError st.host.runtime.heap.heapCursor a b) := by
  rw [callAt, marshalAt_error state short]
  rfl

theorem callAt_zero (layout : Layout m env) (state : Ready rt w st)
    (room : st.host.runtime.heap.heapCursor + inputBytes a b ≤ wordModulus) :
    callAt m 3 env st 0 a b = .ok .OutOfFuel := by
  obtain ⟨_, _, _, _, _, _, _, made, _⟩ := marshalAt_ok state room
  rw [callAt_depth layout made]
  rfl


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
