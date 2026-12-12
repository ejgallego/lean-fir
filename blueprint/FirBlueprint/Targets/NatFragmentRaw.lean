import FirBlueprint.Targets.NatFragmentIgnored
import FirBlueprint.Targets.NatAddImmediateEntry

/-! The export on the caller's own arguments. A physical slot that is
never inspected need not even have the same kind as a natural word. -/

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


variable {hosts : ResolvedHosts} {st : Wasm.Store Host} {w : RefinementWitness}
  {u v : Value} {x y : Wasm.Value} {a b : Nat}

def SlotRel (w : RefinementWitness) (x : Wasm.Value) (v : Value) : Prop :=
  ∃ l, x = physicalOfLane (.word32 l) ∧ ValueRel w .tobject (.word32 l) v

private theorem slot {id : FVarId}
    (used : id.name ∈ reads code → SlotRel w x v) :
    ∃ l, (id.name ∈ reads code → x = physicalOfLane (.word32 l)) ∧
      ValueRel w .tobject (.word32 l) (select code id v (.object (.tagged 0))) := by
  by_cases h : id.name ∈ reads code
  · obtain ⟨l, eq, repr⟩ := used h
    exact ⟨l, fun _ => eq, by simpa [select, h] using repr⟩
  · obtain ⟨z, _, repr, _⟩ := immediateNaturalInput MemoryState.initial {} w 0 (by decide)
    exact ⟨z, fun m => (h m).elim, by rw [select, ite_eq_right h]; exact repr⟩

def RawOutcome (f : Formula) (a b : Nat) (cursor : Nat) (final : RuntimeState) (value : Value)
    (out : Wasm.Result Host) : Prop :=
  match firstUnpaid cursor (f.demands a b) with
  | none => ∃ values last, out = .Success values last ∧
      RefinedReturnPost final value .tobject [] last values ∧
      NatAddRun.read? last values = some (f.answer.atPair a b)
  | some (stop, n) => ∃ last msg, out = .Trap last msg ∧ unpaidPost stop n last msg

theorem EntryProfile.rawExport (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (preservation : PreservesNamedExecution program entryName target hosts)
    (related : ConcreteRuntimeRel st.host.runtime w rt) (installed : st.host.externals = natAddProvider)
    (left : p.left.fvarId.name ∈ reads p.code → SlotRel w x u)
    (right : p.right.fvarId.name ∈ reads p.code → SlotRel w y v)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (got : decode? program entryName rt u v = some (a, b)) :
    ∃ final value idx, EvaluatesFormula program entryName rt u v a b final value ∧
      target.wasmModule.findExport entryName.toString = some idx ∧
      ∀ gas, RawOutcome (formula program entryName) a b st.host.runtime.heap.heapCursor final value
        (Wasm.run (gas + 1) target.wasmModule idx st [y, x] hosts.env) := by
  obtain ⟨l, lx, first⟩ := slot left
  obtain ⟨r, ry, second⟩ := slot right
  obtain ⟨ua, vb⟩ := p.decode_iff.mp got
  have same {idx} (found : target.wasmModule.findExport entryName.toString = some idx)
      (gas k : Nat) : Wasm.run (gas + 1) target.wasmModule idx st [y, x] hosts.env =
        Wasm.run (k + 1) target.wasmModule idx st
          [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] hosts.env := by
    rw [p.sameExport lower adapt found lx ry, (p.oneFuel lower adapt found st _ hosts.env gas).1,
      (p.oneFuel lower adapt found st _ hosts.env k).1]
  cases scan : firstUnpaid st.host.runtime.heap.heapCursor
      ((formula program entryName).demands a b) with
  | none =>
    have budget : st.host.runtime.heap.AddressSpaceBudget ((formula program entryName).bytes a b) :=
      ⟨valid.1, ((formula program entryName).fits a b _ valid.2).mp scan⟩
    obtain ⟨final, value, eval, idx, found, threshold, successes⟩ :=
      p.exportFormula preservation related installed first second ua vb budget
    obtain ⟨values, last, ran, post⟩ := successes (threshold + 1) (by omega)
    refine ⟨_, _, _, p.transfer eval, found, fun gas => ?_⟩
    rw [RawOutcome, scan]
    exact ⟨_, _, (same found gas threshold).trans ran, post⟩
  | some pair =>
    obtain ⟨stop, n⟩ := pair
    obtain ⟨_, _, eval⟩ := p.computeDecoded related.heap.locationsBeforeNext got
    obtain ⟨idx, found, threshold, failures⟩ :=
      p.traps lower adapt resolve related installed first second ua vb valid scan
    obtain ⟨last, msg, trapped, post⟩ := failures (threshold + 1) (by omega)
    refine ⟨_, _, _, eval, found, fun gas => ?_⟩
    rw [RawOutcome, scan]
    exact ⟨_, _, (same found gas threshold).trans trapped, post⟩

end FirBlueprint.Targets.NatFragment
