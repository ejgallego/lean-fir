import Fir.LeanIR.PassCorrectness
import FirBlueprint.Targets.ScalarRouting.Correctness
import FirBlueprint.Targets.InputReadback

/-!
# Relational observations of a closed scalar program

A client may reason about finite observations and divergence in the same
source semantics used for pass correctness. Two forward obligations suffice
even for an arbitrary image of the entry signature. Reflection uses closure
of the source, determinism of the runner and uniqueness of scalar readback.
This argument would need revisiting for an observable external request.
-/

open Lean Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.SourceFuel
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.Scalar

variable {p : ImpureProgram} {e : Name} {xs : Array Value} {o : Observation}
    {img : Image} {host : ConcreteExternalImpl} {ks : Array AbiKind} {kind : AbiKind}

/-- The provider has no opportunity to add, suppress or change an observation. -/
theorem Entry.evaluates_iff (entry : Entry p e ks kind)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) (spec : ExternalSpec) (impl : ExternalImpl) :
    Evaluates spec p e xs o ↔ ∃ n, runProgram n impl p e xs = .done o := by
  have valid := typedValid (pool := xs.toList) entry.validated entry.fragment
  have start := NamedProgress.State.initial (allow := FromInput p xs.toList) (p := p)
    (entry.initial typed).2 {}
  constructor
  · rintro ⟨n, t, steps, done⟩
    have path := (start.steps_iff valid spec impl).mp steps
    have last := ((start.after valid path).1.done_iff valid impl).mp done
    exact ⟨n+1, done_iff.mpr ⟨n, Nat.lt_succ_self _, t, path, last⟩⟩
  rintro ⟨n, done⟩
  obtain ⟨k, t, path, last⟩ := run_done_sound _ _ n _ done
  obtain ⟨final, seen⟩ := start.after valid path
  exact ⟨k, t, seen spec, (final.done_iff valid impl).mpr last⟩

/-- Every finite prefix follows the same internal execution. -/
theorem Entry.diverges_iff (entry : Entry p e ks kind)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) (spec : ExternalSpec) (impl : ExternalImpl) :
    Diverges spec (initialState p e xs {}) ↔
      ∀ n, ∃ t, runProgram n impl p e xs = .outOfFuel t := by
  have valid := typedValid (pool := xs.toList) entry.validated entry.fragment
  have start := NamedProgress.State.initial (allow := FromInput p xs.toList) (p := p)
    (entry.initial typed).2 {}
  exact forall_congr' fun n => exists_congr fun t =>
    (start.steps_iff valid spec impl).trans exhausted_iff.symm

/-- Match every finite observation once, and every diverging run at all budgets. -/
def ForwardObservations (p : ImpureProgram) (e : Name) (img : Image) (xs : Array Value)
    (spec : ExternalSpec) (host : ConcreteExternalImpl) : Prop :=
  (∀ o, Evaluates spec p e xs o →
    ∃ gas r, img.run? host xs gas = some r ∧ Answer img xs host o r) ∧
  (Diverges spec (initialState p e xs {}) → ∀ gas, img.run? host xs gas = some .OutOfFuel)

/-- Exact observations, including every answer at small gas. The last
clause reflects divergence by exhaustion at all budgets. -/
def ObservationAgreement (p : ImpureProgram) (e : Name) (a : Image) (xs : Array Value)
    (spec : ExternalSpec) (host : ConcreteExternalImpl) : Prop :=
  (∀ o, Evaluates spec p e xs o ↔
    ∃ gas r, a.run? host xs gas = some r ∧ Answer a xs host o r) ∧
  (∀ gas r, a.run? host xs gas = some r → r ≠ .OutOfFuel →
    ∃ o, Evaluates spec p e xs o ∧ Answer a xs host o r) ∧
  (Diverges spec (initialState p e xs {}) ↔ ∀ gas, a.run? host xs gas = some .OutOfFuel)

private theorem Answer.not_exhausted {r} (pair : Answer img xs host o r) :
    r ≠ .OutOfFuel := by
  rcases pair with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, rfl⟩ <;> nofun

/-- An observed answer on the actual runner determines all its other answers. -/
private theorem Answer.settles {gas r o} (hit : img.run? host xs gas = some r)
    (pair : Answer img xs host o r) :
    Settles (img.run? host xs) (· = some .OutOfFuel) (some r) := by
  have final := pair.not_exhausted
  unfold Image.run? at hit ⊢
  cases enc : img.encode xs with
  | none => simp [enc] at hit
  | some inputs =>
    simp only [enc, Option.map_some, Option.some.injEq] at hit
    have settled := Settles.wasm (limit := gas) (fun g h =>
      (_root_.Wasm.run_fuel_mono h (fun fail => final (hit.symm.trans fail))).trans hit)
    simpa [Settles] using settled

/-- No prior compilation or correctness assumption about the image is needed. -/
theorem agreement_iff_forward (entry : Entry p e img.params img.result)
    (typed : SemanticValuesAtAbi img.params.toList xs.toList) (spec : ExternalSpec) :
    Agreement p e img xs host ↔ ForwardObservations p e img xs spec host := by
  have obs (o) := entry.evaluates_iff (o := o) typed spec rejectExternals
  have divergence := entry.diverges_iff typed spec rejectExternals
  constructor
  · intro agree
    constructor
    · intro o h
      obtain ⟨_, done⟩ := (obs o).mp h
      obtain ⟨r, pair, ⟨bound, high⟩, _⟩ := agree.preserves done
      exact ⟨bound, r, high bound le_rfl, pair⟩
    · intro div
      rcases agree with ⟨_, target⟩ | ⟨_, _, _, ⟨⟨n, answer⟩, _⟩, _⟩
      · exact target
      obtain ⟨_, pending⟩ := divergence.mp div n
      cases (answer n le_rfl).symm.trans pending
  rintro ⟨finite, loop⟩
  by_cases h : ∃ n o, runProgram n rejectExternals p e xs = .done o
  · obtain ⟨n, o, done⟩ := h
    obtain ⟨g, r, hit, pair⟩ := finite o ((obs o).mpr ⟨n, done⟩)
    exact .inr ⟨o, r, pair, Settles.source done, pair.settles hit⟩
  have exhaust : ∀ n, ∃ s, runProgram n rejectExternals p e xs = .outOfFuel s := by
    intro n
    cases eq : runProgram n rejectExternals p e xs with
    | outOfFuel s => exact ⟨s, rfl⟩
    | done o => exact (h ⟨n, o, eq⟩).elim
  exact .inl ⟨exhaust, loop (divergence.mpr exhaust)⟩

private theorem readScalar {v : Value} {abi : AbiKind} {raw : _root_.Wasm.Value}
    (scalar : abi.isScalar = true) {st : _root_.Wasm.Store Host}
    (post : RefinedReturnPost {} v abi [] st [raw]) :
    PhysicalValueRel (initialWitness #[] #[]) abi raw v := by
  obtain ⟨w, _, _, _, h, eq⟩ := post
  cases eq
  cases h <;> rename_i rel <;> cases rel <;> try contradiction
  all_goals constructor; constructor
  all_goals assumption

private theorem oneObservation (entry : Entry p e img.params img.result)
    {r : _root_.Wasm.Result Host} {o' : Observation}
    (left : Answer img xs host o r) (right : Answer img xs host o' r) : o = o' := by
  obtain ⟨_, _, found, _, _, _, typed⟩ := entry.entry
  have scalar := (entry.fragment.scalar found).1 _ typed
  rcases left with ⟨v, raw, _, _, rfl, rfl, post, _⟩ | ⟨rfl, rfl⟩ <;>
    rcases right with ⟨u, word, _, _, rfl, eq, rel, _⟩ | ⟨rfl, eq⟩ <;> cases eq
  · have same := physicalValueRel_semantic_unique (initialWitness_wellFormed _ _)
      (readScalar scalar post) (readScalar scalar rel)
    rw [same]
  · rfl

/-- The stronger client law is equivalent even without a target certificate. -/
theorem observations_iff_forward (entry : Entry p e img.params img.result)
    (typed : SemanticValuesAtAbi img.params.toList xs.toList) (spec : ExternalSpec) :
    ObservationAgreement p e img xs spec host ↔ ForwardObservations p e img xs spec host := by
  constructor
  · rintro ⟨answers, _, loop⟩
    exact ⟨fun o => (answers o).mp, loop.mp⟩
  intro law
  have agree := (agreement_iff_forward (host := host) entry typed spec).mpr law
  have reflects (g r) (hit : img.run? host xs g = some r) (ok : r ≠ .OutOfFuel) :
      ∃ o, Evaluates spec p e xs o ∧ Answer img xs host o r := by
    obtain ⟨_, o, done, pair⟩ := agree.reflects hit ok
    exact ⟨o, (entry.evaluates_iff typed spec rejectExternals).mpr ⟨_, done⟩, pair⟩
  refine ⟨fun o => ⟨law.1 o, ?_⟩, reflects, ⟨law.2, ?_⟩⟩
  · rintro ⟨gas, r, hit, pair⟩
    obtain ⟨_, seen, other⟩ := reflects gas r hit pair.not_exhausted
    exact oneObservation entry other pair ▸ seen
  · intro pending
    apply (entry.diverges_iff typed spec rejectExternals).mpr
    rcases agree with ⟨all, _⟩ | ⟨_, r, pair, _, ⟨⟨k, high⟩,_⟩⟩
    · exact all
    have eq := Option.some.inj ((high k le_rfl).symm.trans (pending k))
    exact (pair.not_exhausted eq).elim

/-- The actual compiled export satisfies the relational law for every
protocol and host. ABI rejection is independent of the runner budget. -/
theorem compile_observations {c : UnifiedCompilation}
    (shape : eligible p e = true) (built : checkUnifiedCompilation p = .ok c) :
    ∃ a : Artifact p e, compile p e = .ok a ∧ a.compiled = c ∧ ∀ xs : Array Value,
      (¬ SemanticValuesAtAbi a.params.toList xs.toList ∧
        ∀ host gas, a.run? host xs gas = none) ∨
      (SemanticValuesAtAbi a.params.toList xs.toList ∧
        ∀ spec host, ObservationAgreement p e a.toImage xs spec host) := by
  obtain ⟨a, output, compiled, all⟩ := compile_correct shape built
  refine ⟨a, output, compiled, fun xs => ?_⟩
  rcases all xs with invalid | ⟨typed, agree⟩
  · exact .inl invalid
  exact .inr ⟨typed, fun spec host =>
    (observations_iff_forward a.correct.source typed spec).mpr
      ((agreement_iff_forward a.correct.source typed spec).mp (agree host))⟩

end Fir.Scalar
