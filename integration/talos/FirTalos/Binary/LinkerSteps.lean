module

public import FirTalos.Binary.LinkerCache

/-! # All steps together: the program's functions only get their calls replaced -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Instruction Function CallTarget RuntimeOp AbiKind)
open Fir.Wasm.Emit.ResidentLinker (applyPersistentPlan applyStepsPlanned applyStep
  requiresMaterializedBodies isTailCallStep helperTailCalls)

/-- `Keeps` for the first `n` functions, which come from the program. -/
def KeepsFirst (n : Nat) (c : Code) (a b : Array Function) : Prop :=
  ∀ (i : Nat) f, i < n → a[i]? = some f → f.name ≠ ResidentAllocator.rewindName → ∃ g, b[i]? = some g ∧ Kept c f g

theorem Keeps.first {c : Code} {a b : Array Function} (k : Keeps c a b) (n : Nat) : KeepsFirst n c a b :=
  fun i f _ => k i f

theorem KeepsFirst.trans {n : Nat} {c d : Code} {x y z : Array Function} (a : KeepsFirst n c x y) (b : KeepsFirst n d y z) :
    KeepsFirst n (andThen c d) x z := by
  intro i f lt at_ named
  obtain ⟨g, atG, fg⟩ := a i f lt at_ named
  obtain ⟨h, atH, gh⟩ := b i g lt atG (fg.name ▸ named)
  exact ⟨h, atH, fg.trans gh⟩

theorem helperTailCalls_keeps (n : Nat) (m : Fir.Wasm.Module) :
    KeepsFirst n keep m.functions (helperTailCalls n m).functions := by
  intro i f lt at_ _
  exact ⟨f, by simp [helperTailCalls, at_, lt], .refl f⟩

theorem step_keeps {step : ResidentLinker.Step} {m out : Fir.Wasm.Module} (other : isTailCallStep step = false)
    (materialized : requiresMaterializedBodies step = true) (ok : applyStep false step m = .ok out) :
    ∃ c, Keeps c m.functions out.functions := by
  cases step <;> first | (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
    (simp only [isTailCallStep, Bool.true_eq_false] at other; done) | skip
  unfold applyStep at ok
  exact cacheSets_keeps (Binary.CompiledAbi.transform_ok ok)

/-- The steps of the linker replace the calls in the functions of the program, by the
same code everywhere, and add locals. They change nothing else. -/
theorem steps_keep (n : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module),
      applyStepsPlanned n steps pending m = .ok out → ∃ c, KeepsFirst n c m.functions out.functions := by
  induction steps with
  | nil =>
    intro pending m out ok
    rw [applyStepsPlanned] at ok
    obtain ⟨c, k⟩ := persistentPlan_keeps ok
    exact ⟨c, k.first n⟩
  | cons step steps ih =>
    intro pending m out ok
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, ok⟩ := bind_ok ok
      obtain ⟨c, k⟩ := persistentPlan_keeps first
      obtain ⟨d, l⟩ := ih _ _ _ ok
      exact ⟨_, ((k.first n).trans (helperTailCalls_keeps n a)).trans l⟩
    · next other =>
      split at ok
      · next materialized =>
        obtain ⟨a, first, ok⟩ := bind_ok ok
        obtain ⟨b, second, ok⟩ := bind_ok ok
        obtain ⟨c, k⟩ := persistentPlan_keeps first
        obtain ⟨d, l⟩ := step_keeps (by simpa using other) materialized second
        obtain ⟨e, r⟩ := ih _ _ _ ok
        exact ⟨_, ((k.trans l).first n).trans r⟩
      · exact ih _ _ _ ok
end FirTalos.Linker
