import FirBlueprint.Targets.NatFragmentCompute
import FirBlueprint.Targets.NatAddExecutable

/-! No caller-supplied source-success premise is needed to evaluate a
represented pair or decode the returned Wasm word. -/

open FirBlueprint.Targets.UnifiedFragment

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

variable {a b : Nat} {u v : Value}

def neededFuel (program : Fir.LeanIR.ImpureProgram) (entry : Name) : Nat :=
  match program.findDecl? entry with
  | some decl => match decl.value with
    | .code code => advances code + 2
    | _ => 0
  | _ => 0

def EvaluatesFormula (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (rt : RuntimeState) (u v : Value) (a b : Nat) (final : RuntimeState) (result : Value) : Prop :=
  NatArgument final result ((formula program entryName).answer.atPair a b) ∧
  ∀ fuel,
    (runProgram fuel validationExternals program entryName #[u, v] rt =
      .done (ReturnedObservation final result) ↔ neededFuel program entryName ≤ fuel) ∧
    (measuredProgram fuel program entryName #[u, v] rt =
      some (.done (ReturnedObservation final result), (formula program entryName).bytes a b) ↔
      neededFuel program entryName ≤ fuel)

theorem EntryProfile.evaluatesFormula (p : EntryProfile program entryName)
    (below : Below rt) (left : NatArgument rt u a) (right : NatArgument rt v b) :
    ∃ final result, EvaluatesFormula program entryName rt u v a b final result := by
  obtain ⟨final, result, last, arg, path, done, measured⟩ :=
    Computes.prepend (enteredBody p rt u v) (price := 0) rfl
      (p.computesBody p.sourceCode (p.meanings below left right))
  have fuelEq : neededFuel program entryName = advances p.code + 2 := by
    simp [neededFuel, p.findEntry, p.entryCode]
  refine ⟨final, result, ?_⟩
  rw [EvaluatesFormula, p.formula_eq, fuelEq]
  refine ⟨arg, fun fuel => ?_⟩
  have raw : runProgram fuel validationExternals program entryName #[u, v] rt =
      .done (ReturnedObservation final result) ↔ advances p.code + 2 ≤ fuel :=
    (SourceFuel.result_iff path done).trans (and_iff_left rfl)
  refine ⟨raw, fun h => raw.mp (SourceMeter.run_eq h), fun enough => ?_⟩
  simpa only [measuredProgram, Nat.zero_add] using measured fuel enough

theorem decodedFormula {last values n}
    (arg : NatArgument rt v n) (post : RefinedReturnPost rt v .tobject [] last values) :
    NatAddRun.read? last values = some n := by
  apply NatAddRun.read_eq
  obtain ⟨_, _, related, _, repr, rfl⟩ := post
  cases repr with
  | word32 value => exact ⟨_, rfl, decodeNaturalLane_refines related.heap value arg⟩
  | word64 value | float32Bits value | float64Bits value => cases value

theorem EntryProfile.exportFormula (p : EntryProfile program entryName)
    {hosts : ResolvedHosts} {st : Wasm.Store Host} {w : RefinementWitness} {l r : Word32}
    (preservation : PreservesNamedExecution program entryName target hosts)
    (related : ConcreteRuntimeRel st.host.runtime w rt) (installed : st.host.externals = natAddProvider)
    (first : ValueRel w .tobject (.word32 l) u) (second : ValueRel w .tobject (.word32 r) v)
    (left : NatArgument rt u a) (right : NatArgument rt v b)
    (budget : st.host.runtime.heap.AddressSpaceBudget ((formula program entryName).bytes a b)) :
    ∃ final value, EvaluatesFormula program entryName rt u v a b final value ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString st
        [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
        (fun last results => RefinedReturnPost final value .tobject [] last results ∧
          NatAddRun.read? last results = some ((formula program entryName).answer.atPair a b)) := by
  obtain ⟨final, value, arg, exactRun⟩ := p.evaluatesFormula related.heap.locationsBeforeNext left right
  have done := (exactRun _).1.mpr (Nat.le_refl _)
  rw [p.formula_bytes] at budget
  obtain ⟨last, same, idx, found, threshold, successes⟩ :=
    preservation rt st w u v l r a b _ related installed first second left right budget
      (Nat.le_refl _) _ value (run_done_sound _ _ _ _ done) rfl
  have out := NatArgument.transportHeap (after := last) arg (congrArg Observation.heap same.symm)
  rw [same] at exactRun
  refine ⟨last, value, ⟨out, exactRun⟩, idx, found, threshold, ?_⟩
  intro fuel enough
  obtain ⟨results, store, ran, post⟩ := successes fuel enough
  exact ⟨_, _, ran, post, decodedFormula out post⟩

end FirBlueprint.Targets.NatFragment
