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

private theorem sourceSettles {n obs}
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

private theorem stable {host : ConcreteExternalImpl} {result}
    (fixed : ∃ bound, ∀ gas ≥ bound, a.run? host xs gas = some result)
    (gas : Nat) : a.run? host xs gas = some .OutOfFuel ∨ a.run? host xs gas = some result := by
  obtain ⟨bound, eventual⟩ := fixed
  have high := eventual (max gas bound) (Nat.le_max_right _ _)
  unfold Image.run? at high ⊢
  cases wire : a.encode xs <;> rw [wire] at high
  · contradiction
  case some inputs =>
    have eq := Option.some.inj high
    by_cases out : _root_.Wasm.run gas a.compiled.target.wasmModule a.index
        (a.initial host) inputs a.compiled.hosts.env = .OutOfFuel
    · exact .inl (congrArg some out)
    · exact .inr (congrArg some ((_root_.Wasm.run_fuel_mono (Nat.le_max_left gas bound) out).symm.trans eq))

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
      have fixed : ∃ m, ∀ g ≥ m, a.run? host xs g = some (.Success [raw] (a.initial host)) :=
        ⟨bound, fun g le => by simp [Image.run?, encoded, answer g le]⟩
      refine ⟨_, _, .inl ?_, sourceSettles returned, fixed, stable a fixed⟩
      obtain ⟨d, _, found, _, _, kinds, kind⟩ := a.correct.source.entry
      have scalar := (a.correct.source.fragment.scalar found).1 _ kind
      have fresh : freshInputs? p d xs = some inputs := by
        simpa [freshInputs?, kinds, Image.encode] using encoded
      have wire := (freshInputs?_iff #[] #[] kinds).mp fresh
      obtain ⟨_, _, _, _, phys, eq⟩ := (show RefinedReturnPost {} v a.result [] (a.initial host) [raw] from post)
      cases eq
      obtain ⟨i, kind, arg, val⟩ := sameArgument scalar wire member phys
      exact ⟨v, _, inputs, i, rfl, rfl, post, by simpa using kind, by simpa using arg, encoded, val⟩
    · exact .inl ⟨fun n => ⟨_, loop.source n⟩,
        fun gas => by simp [Image.run?, encoded, loop.exhausted gas]⟩
  · obtain ⟨_, _, _, _, _, bound, traps⟩ := trap host
    have fixed : ∃ m, ∀ g ≥ m, a.run? host xs g = some (.Trap (a.initial host) "unreachable") :=
      ⟨bound, fun g le => by simp [Image.run?, encoded, traps g le]⟩
    exact .inr ⟨_, _, .inr ⟨rfl, rfl⟩, sourceSettles ((missing (n+2) _).mpr ⟨le_rfl, rfl⟩), fixed, stable a fixed⟩

/-- These two executable diagnostics correspond on this fragment.
The general runtime fault policy is independent of this result. -/
theorem Artifact.trap_iff (host : ConcreteExternalImpl)
    (typed : SemanticValuesAtAbi a.params.toList xs.toList) :
    (∃ n, runProgram n rejectExternals p e xs = .done ⟨.fault .invalidCases, [], 0, #[]⟩) ↔
    ∃ gas, a.run? host xs gas = some (.Trap (a.initial host) "unreachable") := by
  rcases a.agreement host typed with ⟨source, target⟩ | ⟨_, _, pair, ⟨⟨n, src⟩, srcAll⟩, ⟨k, tgt⟩, all⟩
  · constructor
    · rintro ⟨n, done⟩
      obtain ⟨_, next⟩ := source n
      dsimp only at next
      rw [done] at next
      contradiction
    · rintro ⟨g, trap⟩
      rw [target g] at trap
      cases trap
  · rcases pair with ⟨v, _, _, _, rfl, rfl, _⟩ | ⟨rfl, rfl⟩
    · constructor
      · rintro ⟨fuel, done⟩
        rcases srcAll fuel with ⟨_, eq⟩ | eq <;> dsimp only at eq <;> rw [done] at eq <;> cases eq
      · rintro ⟨g, hit⟩
        rcases all g with eq | eq <;> rw [hit] at eq <;> cases eq
    · exact ⟨fun _ => ⟨k, tgt k le_rfl⟩, fun _ => ⟨n, src n le_rfl⟩⟩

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
