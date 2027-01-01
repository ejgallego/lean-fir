module

public import Fir.Wasm.Emit.ResidentRelease
public import FirTalos.Correctness.Adapter
public import FirTalos.Correctness.Execution
public import FirTalos.Correctness.Function
import all Fir.Wasm.Emit.ResidentRelease

/-!
# The release that a helper emits inline

A helper that consumes an argument ends with `ResidentRelease.checkedDecrementLocal`. `Drops` says what this code does
to the store, and `wp_dropCode` that it does this.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Wasm

/-! ## The emitted release of a local variable -/

/-- What the code of `checkedDecrementLocal` does to the store. -/
def Drops (n : Wasm.Module) (self : Nat) {H : Type} (b : Store H) (w : UInt32) (b' : Store H) (env : HostEnv H := {}) : Prop :=
  ((w = 0 ∨ 1 &&& w ≠ 0) ∧ b' = b) ∨
    (w ≠ 0 ∧ 1 &&& w = 0 ∧ TerminatesWith env n self b [.i32 1, .i32 w] fun final out => final = b' ∧ out = [])

/-- The code of `checkedDecrementLocal` for the local variable `i`. -/
def dropCode (i self : Nat) : Program :=
  [.localGet i, .const 1, .and, .iff 0 0 []
    [.localGet i, .const 0, .eq, .iff 0 0 [] [.localGet i, .const 1, .call self]]]

theorem wp_dropCode {n : Wasm.Module} {self i : Nat} {H : Type} {env : HostEnv H} {b b' : Store H}
    {w : UInt32} {ps ls : List Value} {rest : Program} {Q : Assertion H} (drops : Drops n self b w b' env)
    (get : ∀ l : List Value, (⟨ps, ls, l⟩ : Locals).get i = some (.i32 w)) (then_ : wp n rest Q b' ⟨ps, ls, []⟩ env) :
    wp n (dropCode i self ++ rest) Q b ⟨ps, ls, []⟩ env := by
  unfold dropCode
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases odd : 1 &&& w = 0
  · rw [ite_eq_right (by simp [odd])]
    simp only [List.take_zero, List.drop_zero, Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases zero : w = 0
    · rcases drops with ⟨_, rfl⟩ | ⟨no, _⟩
      · rw [ite_eq_left zero, ite_eq_left (by decide)]
        simpa using then_
      · exact absurd zero no
    · rcases drops with ⟨no, _⟩ | ⟨_, _, run⟩
      · exact absurd no (by simp [zero, odd])
      · rw [ite_eq_right zero, ite_eq_right (by decide)]
        simp only [List.take_zero, List.drop_zero, Wasm.wp_localGet_cons, get, Wasm.wp_const_cons]
        apply Wasm.wp_call_tw run
        rintro _ _ ⟨rfl, rfl⟩
        simpa using then_
  · rcases drops with ⟨_, rfl⟩ | ⟨_, even, _⟩
    · rw [ite_eq_left odd]
      simpa using then_
    · exact absurd even odd

/-- For an immediate the emitted code does nothing. -/
theorem Drops.same {n : Wasm.Module} {self : Nat} {b b' : Store Unit} {w : UInt32} (drops : Drops n self b w b') (odd : 1 &&& w ≠ 0) : b' = b := by
  rcases drops with ⟨_, same⟩ | ⟨_, even, _⟩
  · exact same
  · exact absurd even odd

theorem instructions_drop {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {labels : FirTalos.LabelContext} {v : Lean.FVarId}
    {i dec : Nat} (at_ : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v = some i)
    (callee : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) = some dec) :
    FirTalos.instructions sm f labels (Fir.Wasm.Emit.ResidentRelease.checkedDecrementLocal v) = .ok (dropCode i dec) := by
  show FirTalos.instructions sm f labels [.localGet v, .i32Const .uint32 1, .i32And, .ifElse [] [.localGet v, .i32Const .tobject 0,
    .i32Eq, .ifElse [] [.localGet v, .i32Const .uint32 1, .call (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName)]]] = _
  simp only [dropCode, FirTalos.instructions, FirTalos.instruction, at_, callee, bind, Except.bind, pure, Except.pure]

end FirTalos.Linking
