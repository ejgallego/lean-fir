module

public import FirTalos.Binary.ExternalEmbedding

/-!
# Small runs under heap extension

Only continuing states need a successor on the witness side. At the first
undefined source operation the ownership checker supplies a shape error.
That error must be reflected in the witness. Termination and defined failure
impose no further budget obligation.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src other : ExternalOracle .bits32} {s t : St}

structure Advances (m : Spec.Module) (src other : ExternalOracle .bits32) (s t : St) : Prop where
  more : ∀ s', step m (stickyRcPolicy .bits32) src s = .inr s' →
    ∃ t', step m (stickyRcPolicy .bits32) other t = .inr t' ∧ Next s' t'
  wrong : ShapeGuard m s → ∀ tr, step m (stickyRcPolicy .bits32) src s = .inl (.goesWrong tr) →
    ∃ ts, step m (stickyRcPolicy .bits32) other t = .inl (.goesWrong ts)

theorem Pairs.length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (rel : Pairs R xs ys) : xs.length = ys.length := by
  induction rel with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem smallRun {entry : Name} {input : SourceInput}
    (accepted : Accepted m entry) (admissible : ExternalOracle.Admissible m src)
    (args : EntryArgs m entry input.args input.base)
    (own : Owned m (start m entry input.args input.rt) [] noSlots input.base)
    (initial : Next (start m entry input.args input.rt) (start m entry input.args input.rt))
    (progress : ∀ n s t,
      atTime m (stickyRcPolicy .bits32) other (start m entry input.args input.rt) n = .inr t →
        Next s t → Advances m src other s t)
    (small : SmallRun m other entry input) : SmallRun m src entry input := by
  obtain ⟨_, _, _, valid, _⟩ := wide_preservation accepted.1 args own admissible (stickyRcPolicy .bits32)
  have reach : ∀ n s, atTime m (stickyRcPolicy .bits32) src
      (start m entry input.args input.rt) n = .inr s →
      ∃ t, atTime m (stickyRcPolicy .bits32) other
        (start m entry input.args input.rt) n = .inr t ∧ Next s t := by
    intro n
    induction n with
    | zero =>
      intro s atS
      rw [atTime] at atS
      cases atS
      exact ⟨_, rfl, initial⟩
    | succ n ih =>
      intro s' atS'
      rw [atTime] at atS' ⊢
      cases prev : atTime m (stickyRcPolicy .bits32) src (start m entry input.args input.rt) n with
      | inl => rw [prev] at atS'; contradiction
      | inr s =>
        rw [prev] at atS'
        obtain ⟨t, atT, rel⟩ := ih s prev
        rw [atT]
        exact (progress n s t atT rel).more s' atS'
  constructor
  · intro n tr
    induction n with
    | zero => intro wrong; cases wrong
    | succ n ih =>
      intro bad
      rw [atTime] at bad
      cases prev : atTime m (stickyRcPolicy .bits32) src (start m entry input.args input.rt) n with
      | inl b => rw [prev] at bad; exact ih (prev.trans bad)
      | inr s =>
        rw [prev] at bad
        obtain ⟨t, atT, rel⟩ := reach n s prev
        obtain ⟨ts, error⟩ := (progress n s t atT rel).wrong (valid.guard n s prev tr bad) tr bad
        apply small.1 (n+1) ts
        rw [atTime, atT]
        exact error
  · intro n s atS
    obtain ⟨t, atT, ρ, states⟩ := reach n s atS
    obtain ⟨room, depth, report⟩ := small.2 n t atT
    rw [states.rt.trace, states.frames.length]
    exact ⟨Nat.le_trans (Nat.add_le_add_right states.rt.heap.bytes _) room, depth, report⟩

end FirTalos.Binary.ExternalEmbedding
