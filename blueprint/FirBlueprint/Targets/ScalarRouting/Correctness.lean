import FirBlueprint.Targets.ScalarRouting.Outcomes
import FirBlueprint.Targets.ScalarRouting.Agreement
import FirBlueprint.Targets.SourceFuel

/-!
# Compiler correctness for scalar routing

The simulation fixes the entry and signature before the arguments.
This file states the consequence directly for the two executable
runners. Each answer has a unique meaning at all budgets that give
an answer. There is no attempt to synchronize the two budgets.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.SourceFuel
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.Scalar

/-- At a scalar ABI a value fixes both the ABI kind and *all* bits.
The two sides can carry unrelated heap witnesses. -/
theorem sameScalar {a b : RefinementWitness} {k k' x x' v}
    (kind : k.isScalar = true)
    (left : PhysicalValueRel a k x v)
    (right : PhysicalValueRel b k' x' v) : k = k' ∧ x = x' := by
  cases left <;> rename_i l <;> cases l <;> try contradiction
  all_goals
    cases right <;> rename_i r <;> cases r
    exact ⟨rfl, by first | rfl | congr 2; simp_all⟩

/-- The result occurs at one and the same position in the type, argument
and physical parameter rows. Operands are popped in reverse order. -/
theorem sameArgument {w w' : RefinementWitness} {ks vs words k v x}
    (kScalar : k.isScalar = true)
    (inputs : ConstructorArgumentsRelated w ks words vs)
    (member : v ∈ vs) (output : PhysicalValueRel w' k x v) :
    ∃ i : Nat, ks[i]? = some k ∧ vs[i]? = some v ∧ words[i]? = some x := by
  induction inputs with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨rfl, rfl⟩ := sameScalar kScalar output head
      exact ⟨0, rfl, rfl, rfl⟩
    · obtain ⟨i, a, b, c⟩ := ih later
      exact ⟨i+1, a, b, c⟩

variable {p : ImpureProgram} {e : Name} {xs : Array Value} (a : Artifact p e)

/-- A completed source run fixes the observations at every larger budget. -/
theorem Settles.source {n obs}
    (done : runProgram n rejectExternals p e xs = .done obs) :
    Settles (fun n => runProgram n rejectExternals p e xs)
      (fun r => ∃ s, r = .outOfFuel s) (.done obs) := by
  refine ⟨⟨n, fun _ le => done_mono done le⟩, ?_⟩
  intro m
  dsimp only
  cases eq : runProgram m rejectExternals p e xs with
  | outOfFuel s => exact .inl ⟨s, rfl⟩
  | done other =>
    exact .inr ((done_mono eq (Nat.le_max_left m n)).symm.trans
      (done_mono done (Nat.le_max_right m n)))

/-- Once the runner has a stable answer, every smaller budget either
exhausts or gives that same answer. -/
theorem Settles.wasm {m index inputs env result limit} {st : _root_.Wasm.Store Host}
    (high : ∀ g ≥ limit, _root_.Wasm.run g m index st inputs env = result) :
    Settles (fun g => _root_.Wasm.run g m index st inputs env) (· = .OutOfFuel) result :=
  ⟨⟨limit, high⟩, fun gas => Classical.or_iff_not_imp_left.mpr fun done =>
    (_root_.Wasm.run_fuel_mono (Nat.le_max_left gas limit) done).symm.trans
      (high _ (Nat.le_max_right _ _))⟩

/-- At a fresh entry the argument relation fixes the entire physical
stack, including its order. -/
theorem Artifact.encoding {inputs} :
    a.encode xs = some inputs ↔
      ConstructorArgumentsRelated (initialWitness #[] #[]) a.params.toList inputs.reverse xs.toList := by
  obtain ⟨d, _, _, _, _, kinds, _⟩ := a.correct.source.entry
  simpa [Image.encode, freshInputs?, kinds] using
    (freshInputs?_iff #[] #[] (args := xs) (inputs := inputs) kinds)

/-- No coverage, source progress or termination premise. Exhaustion of one
budget alone determines nothing. If either runner answers, the other has a
corresponding answer and no budget can give a contradictory response. -/
theorem Artifact.agreement (host : ConcreteExternalImpl)
    (typed : SemanticValuesAtAbi a.params.toList xs.toList) : Agreement p e a.toImage xs host := by
  obtain ⟨fn, row, use⟩ := a.outcomes
  obtain ⟨inputs, encoded, cases⟩ := use xs typed
  rcases cases with ⟨safe, all⟩ | ⟨_, n, _, _, _, missing, trap⟩
  · rcases all host with ⟨n, v, returned, ⟨_, member⟩, raw, _, post, bound, answer⟩ | ⟨_, _, loop⟩
    · right
      refine ⟨_, .Success [raw] (a.initial host), .inl ?_, Settles.source returned,
        by simpa [Settles, Image.run?, encoded] using Settles.wasm answer⟩
      obtain ⟨_, _, found, _, _, _, kind⟩ := a.correct.source.entry
      have scalar := (a.correct.source.fragment.scalar found).1 _ kind
      have wire := a.encoding.mp encoded
      obtain ⟨_, _, _, _, phys, eq⟩ := (show RefinedReturnPost {} v a.result [] (a.initial host) [raw] from post)
      cases eq
      obtain ⟨i, kind, arg, val⟩ := sameArgument scalar wire member phys
      exact ⟨v, _, inputs, i, rfl, rfl, post, by simpa using kind, by simpa using arg, encoded, val⟩
    · exact .inl ⟨fun n => ⟨_, loop.source n⟩,
        fun gas => by simp [Image.run?, encoded, loop.exhausted gas]⟩
  · obtain ⟨_, _, _, _, _, bound, traps⟩ := trap host
    refine .inr ⟨_, _, .inr ⟨rfl, rfl⟩, Settles.source ((missing (n+2) _).mpr ⟨le_rfl, rfl⟩), ?_⟩
    simpa [Settles, Image.run?, encoded] using Settles.wasm traps

/-- A single source return or fault determines the target answer at
every gas budget that produces one. Larger budgets eventually suffice. -/
theorem Agreement.preserves {img : Image} {host fuel obs}
    (agree : Agreement p e img xs host)
    (done : runProgram fuel rejectExternals p e xs = .done obs) :
    ∃ r, Answer img xs host obs r ∧ Settles (img.run? host xs) (· = some .OutOfFuel) (some r) := by
  rcases agree with ⟨pending, _⟩ | ⟨_, r, pair, ⟨_, source⟩, target⟩
  · obtain ⟨_, next⟩ := pending fuel
    cases done.symm.trans next
  rcases source fuel with ⟨_, next⟩ | eq
  · cases done.symm.trans next
  cases RunResult.done.inj (done.symm.trans eq)
  exact ⟨r, pair, target⟩

/-- Reflect a response at any one target budget into a source execution.
There is no relationship required between the two budgets. -/
theorem Agreement.reflects {img : Image} {host gas result}
    (agree : Agreement p e img xs host)
    (hit : img.run? host xs gas = some result) (answered : result ≠ .OutOfFuel) :
    ∃ n obs, runProgram n rejectExternals p e xs = .done obs ∧ Answer img xs host obs result := by
  rcases agree with ⟨_, all⟩ | ⟨obs, reply, pair, ⟨⟨n, src⟩, _⟩, _, target⟩
  · exact (answered (Option.some.inj (hit.symm.trans (all gas)))).elim
  rcases target gas with out | eq
  · exact (answered (Option.some.inj (hit.symm.trans out))).elim
  cases Option.some.inj (hit.symm.trans eq)
  exact ⟨n, obs, src n le_rfl, pair⟩

/-- These two executable diagnostics correspond on this fragment.
The general runtime fault policy is independent of this result. -/
theorem Artifact.trap_iff (host : ConcreteExternalImpl)
    (typed : SemanticValuesAtAbi a.params.toList xs.toList) :
    (∃ n, runProgram n rejectExternals p e xs = .done ⟨.fault .invalidCases, [], 0, #[]⟩) ↔
    ∃ gas, a.run? host xs gas = some (.Trap (a.initial host) "unreachable") := by
  have agree := a.agreement host typed
  constructor
  · rintro ⟨fuel, done⟩
    obtain ⟨_, pair, ⟨k, tgt⟩, _⟩ := agree.preserves done
    rcases pair with ⟨_, _, _, _, eq, _⟩ | ⟨_, rfl⟩
    · cases eq
    · exact ⟨k, tgt k le_rfl⟩
  · rintro ⟨gas, hit⟩
    obtain ⟨n, _, done, pair⟩ := agree.reflects hit (by nofun)
    rcases pair with ⟨_, _, _, _, _, eq, _⟩ | ⟨rfl, _⟩
    · contradiction
    · exact ⟨n, done⟩

/-- Production success on eligible source syntax fixes a single executable
artifact. Its wrapper rejects exactly the source vectors outside the
selected ABI. On all other inputs the interpreters agree on return,
divergence in the unbounded model or the missing-case trap. -/
theorem compile_correct {c : UnifiedCompilation}
    (shape : eligible p e = true) (built : checkUnifiedCompilation p = .ok c) :
    ∃ a : Artifact p e, compile p e = .ok a ∧ a.compiled = c ∧
      ∀ xs : Array Value,
        (¬ SemanticValuesAtAbi a.params.toList xs.toList ∧
          ∀ host gas, a.run? host xs gas = none) ∨
        (SemanticValuesAtAbi a.params.toList xs.toList ∧ ∀ host, Agreement p e a.toImage xs host) := by
  obtain ⟨a, eq, built⟩ := compile_ok shape built
  refine ⟨a, eq, built, ?_⟩
  intro xs
  cases enc : a.encode xs with
  | none =>
    refine .inl ⟨?_, fun host gas => by simp [Image.run?, enc]⟩
    intro typed
    obtain ⟨_, hit⟩ := a.encodes_iff.mpr typed
    rw [enc] at hit
    contradiction
  | some inputs =>
    have typed := a.encodes_iff.mp ⟨inputs, enc⟩
    exact .inr ⟨typed, fun host => a.agreement host typed⟩

end Fir.Scalar
