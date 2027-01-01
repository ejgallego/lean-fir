import FirTalos.Binary.Outside.Screen
import FirTalos.Binary.HostedClosureMatches

/-!
# Successful panic calls append an event, and failures do not exhaust

This concerns the host implementation even on arbitrary words.
Retaining the default and releasing the message touch existing
storage. The release-list version has the same errors as decrement.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Binary.Endless
open private NotExhaustedErr readLiveHeader_not_exhausted notExhaustedErr_ofMemory
  writeLiveHeader_not_exhausted decrementReferenceOnceFuel_not_exhausted
  from FirTalos.Binary.HostedClosureMatches

variable {s : MemoryState} {w : Word32} {e : ConcreteError}

private theorem increment_error (h : incrementReference s w 1 true = .error e) :
    NotExhaustedErr e := by
  unfold incrementReference at h
  split at h
  · cases h
  · cases read : s.readLiveHeader w with
    | error err =>
      simp only [read, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at h
      subst h
      exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted read)
    | ok hdr =>
      simp only [read, liftMemory, Bind.bind, Except.bind] at h
      repeat' split at h
      all_goals first | contradiction | exact writeLiveHeader_not_exhausted h
  · cases h
  · cases h
    constructor <;> (intro _ bad; cases bad)

private theorem release_error (h : releaseOnce (s, s.released) w true #[] = .error e) :
    NotExhaustedErr e := by
  have same := releaseOnce_state (s, s.released) w true #[]
  rw [h] at same
  exact decrementReferenceOnceFuel_not_exhausted same.symm

private theorem panic_error {tgt : TargetOracle} {q : ConcreteExternalRequest}
    {rt : ConcreteRuntimeState} (yes : q.isPanicCore = true)
    (err : (hostedServices.externals tgt).call q rt = .error e) : NotExhaustedErr e := by
  simp only [hostedServices, yes, ↓reduceIte] at err
  split at err
  · next defaultWord ptr _ =>
    simp only [Bind.bind, Except.bind] at err
    cases up : incrementReference rt.heap defaultWord 1 true with
    | error e' =>
      rw [up] at err
      cases err
      exact increment_error up
    | ok mid =>
      simp only [up] at err
      cases down : releaseOnce (mid, mid.released) ptr true #[] with
      | error e' =>
        rw [down] at err
        cases err
        exact release_error down
      | ok pair =>
        rw [down] at err
        cases err
  · cases err
    constructor <;> (intro _ bad; cases bad)

theorem panic_invoke {tgt : TargetOracle} {q : ConcreteExternalRequest}
    {rt : ConcreteRuntimeState} (yes : q.isPanicCore = true) :
    (∀ rt' v, (hostedServices.externals tgt).invoke q rt = .ok (rt', v) →
      ∃ e ∈ rt'.trace, e.isPanicCore = true ∧ e.name = q.name) ∧
    ∀ e, (hostedServices.externals tgt).invoke q rt = .error e →
      (∀ r, e.toTrap ≠ .target (.memory (.addressSpaceExhausted r))) ∧
      (∀ w, e.toTrap ≠ .target (.hostExhausted w)) := by
  simp only [ConcreteExternalImpl.invoke, Bind.bind, Except.bind]
  cases call : (hostedServices.externals tgt).call q rt with
  | error err =>
    exact ⟨by intros; contradiction, fun _ h => by cases h; exact panic_error yes call⟩
  | ok r =>
    refine ⟨?_, by intros; contradiction⟩
    intro rt' v h
    cases h
    exact ⟨q.event rt.heap rt.world r.value r.world, by
      simp [ConcreteRuntimeState.applyExternalResponse], yes, rfl⟩

end FirTalos.Linking.Joint
