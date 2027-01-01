module

public import Fir.Compiler.Contract
public import Fir.Compiler.Coverage
public import Fir.Wasm.LowerInversion

/-!
# Empty initial storage after lowering and tail-call elimination

`Fir.Wasm.lower` and `lowerWithTailCalls` emit no static data segments,
no globals, and no linear memory, and their closure descriptors are
determined directly by `runtimeOperations`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.LowerStorage

open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit

theorem lower_empty_storage {program : ImpureProgram} {m : Fir.Wasm.Module}
    (ok : Fir.Wasm.lower program = .ok m) :
    m.dataSegments = #[] ∧ m.globals = #[] ∧ m.memory = none := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp ok
  exact ⟨rfl, rfl, rfl⟩

theorem lowerWithTailCalls_empty_storage {program : ImpureProgram} {m : Fir.Wasm.Module}
    (ok : lowerWithTailCalls program = .ok m) :
    m.dataSegments = #[] ∧ m.globals = #[] ∧ m.memory = none ∧
      m.closureDescriptors = collectClosureDescriptors m.runtimeOperations := by
  unfold lowerWithTailCalls at ok
  simp only [Bind.bind, Except.bind] at ok
  cases hLower : Fir.Wasm.lower program with
  | error e =>
    rw [hLower] at ok
    simp only [Except.mapError] at ok
    cases ok
  | ok raw =>
    rw [hLower] at ok
    simp only [Except.mapError] at ok
    have hRaw := lower_empty_storage hLower
    have hRawEq := Coverage.lower_success_field_equations hLower
    cases hTC : TailCall.eliminateDirectSelfCalls raw true with
    | error e => rw [hTC] at ok; cases ok
    | ok res =>
      rw [hTC] at ok
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      unfold TailCall.eliminateDirectSelfCalls at hTC
      simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hTC
      cases hV1 : Fir.Wasm.validateModule raw with
      | error e => simp [hV1, throw, throwThe, MonadExceptOf.throw] at hTC
      | ok _ =>
        simp only [hV1] at hTC
        split at hTC
        · cases hTC
          exact ⟨hRaw.1, hRaw.2.1, hRaw.2.2, hRawEq.2.2.2.2⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at hTC

end FirTalos.Binary.LowerStorage
