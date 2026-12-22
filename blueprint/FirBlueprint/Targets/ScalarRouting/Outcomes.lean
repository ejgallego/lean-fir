import FirBlueprint.Targets.ScalarRouting.Compiler
import FirBlueprint.Targets.ScalarRouting.Missing

/-!
# Outcomes of a checked invocation

Every ABI input either satisfies the source safety condition or
reaches a particular missing byte case. In the former case the
simulation handles return and divergence. In the latter we follow it
up to the fault, then match the failing switch in the generated code.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.SourceFuel
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.Scalar

variable {p : ImpureProgram} {e : Name} {xs : Array Value} {root : AbiKind}

/-- Absence of uncovered branch selection on actual prefixes is exact.
Static coverage need not hold for unused cases or data bytes. -/
theorem Entry.safe_iff {ks} (source : Entry p e ks root)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) :
    Safety.Safe NamedSafety.closed (Reply xs.toList root) (initialState p e xs {}) ↔
      ∀ n obs, runProgram n rejectExternals p e xs = .done obs →
        obs.outcome ≠ .fault .invalidCases := by
  constructor
  · intro safe n obs done
    have returns := safe.run (NamedSafety.serves_closed rejectExternals) n
    unfold runProgram at done
    rw [done] at returns
    obtain ⟨_, eq, _⟩ := returns
    rw [eq]
    simp
  · intro none
    rcases source.classify typed with safe | ⟨n, s, prefixRun, miss, _⟩
    · exact safe
    have done := (done_iff (impl := rejectExternals) (start := initialState p e xs {})
      (fuel := n + 2)).mpr ⟨n+1, Nat.lt_succ_self _, s, exhausted_iff.mp prefixRun,
        miss.faults rejectExternals⟩
    exact (none _ _ done rfl).elim

/-- A precise reachable prefix at an uncovered case. Every source budget
beyond that prefix has the same diagnostic with unchanged heap, world and
trace. The compiled module reaches its explicit unreachable instruction,
which the runner reports as a trap with the initial store. -/
def MissingCase (p : ImpureProgram) (e : Name) (xs : Array Value) (fn : _root_.Wasm.Function)
    (a : Image) (inputs : List _root_.Wasm.Value) : Prop :=
  (¬ Covered p xs.toList) ∧ ∃ n s,
    runProgram (n+1) rejectExternals p e xs = .outOfFuel s ∧ NamedProgress.Miss (FromInput p xs.toList) s ∧
    (∀ fuel obs, runProgram fuel rejectExternals p e xs = .done obs ↔
      n + 2 ≤ fuel ∧ obs = ⟨.fault .invalidCases, [], 0, #[]⟩) ∧
    ∀ provider, ∃ k t,
      FinitePath (StructuredWasmStep a.compiled.target.wasmModule a.compiled.hosts.env) k
        (StructuredWasmState.functionEntry fn (a.initial provider) inputs) t ∧
      LinkedAt p a.compiled.symbolic a.compiled.target a.compiled.hosts rejectExternals
        a.result (witness a.compiled) {} (a.initial provider) s t ∧
      (∃ n l rest fs, FinitePath (StructuredWasmStep a.compiled.target.wasmModule a.compiled.hosts.env)
        n t ⟨a.initial provider, .running l (.unreachable :: rest), fs⟩) ∧
      ∃ bound, ∀ gas ≥ bound, _root_.Wasm.run gas a.compiled.target.wasmModule a.index
        (a.initial provider) inputs a.compiled.hosts.env = .Trap (a.initial provider) "unreachable"

/-- One export serves the whole ABI. Each invocation either returns, runs forever,
or faults on a missing case and traps at the generated unreachable. -/
theorem Artifact.outcomes (a : Artifact p e) :
    ∃ fn, Export a.compiled e a.index fn ∧
      ∀ xs : Array Value, SemanticValuesAtAbi a.params.toList xs.toList →
      ∃ inputs, a.encode xs = some inputs ∧
        ((Safety.Safe NamedSafety.closed (Reply xs.toList a.result) (initialState p e xs {}) ∧
          ∀ provider, Behavior p e a.compiled (a.initial provider) a.index fn a.result xs inputs
            (Reply xs.toList a.result)) ∨ MissingCase p e xs fn a.toImage inputs) := by
  obtain ⟨compiled, source, fn, row, use⟩ := a.correct
  refine ⟨fn, row, ?_⟩
  intro xs typed
  obtain ⟨inputs, wire⟩ := a.encodes_iff.mpr typed
  have fwd := use xs inputs wire
  refine ⟨inputs, wire, ?_⟩
  rcases source.classify typed with safe | ⟨n, s, prefixRun, miss, runtime⟩
  · exact .inl ⟨safe, fun host => (fwd host).behavior safe⟩
  right
  refine ⟨uncovered miss, n, s, prefixRun, miss, ?_, ?_⟩
  · have fault := miss.faults rejectExternals
    simp only [observe, runtime] at fault
    intro fuel obs
    exact result_iff (impl := rejectExternals) (start := initialState p e xs {})
      (exhausted_iff.mp prefixRun) fault
  · intro provider
    obtain ⟨k, t, path, link, _⟩ := (fwd provider).cut prefixRun
    obtain ⟨cs, b, ctrl, read, none, _⟩ := miss
    obtain ⟨l, rest, fs, steps⟩ := link.unreachable ctrl read none
    rw [link.store] at steps
    exact ⟨k, t, path, link, ⟨_, l, rest, fs, steps⟩,
      (path.trans steps).run_unreachable
        (adapterAdapt_hasZeroLoopParams (compilationEquations compiled).2.2.1)
        row.internal row.selected⟩

/-- A source fault can only be an actual uncovered discriminator. The
matching target prefix still has the offending byte in the corresponding
local, even if the source just resumed a saved continuation. -/
theorem Artifact.diagnose (a : Artifact p e)
    (typed : SemanticValuesAtAbi a.params.toList xs.toList)
    {fuel obs fault} (done : runProgram fuel rejectExternals p e xs = .done obs)
    (error : obs.outcome = .fault fault) :
    fault = .invalidCases ∧ (¬Covered p xs.toList) ∧
    ∃ fn inputs n s, ∃ (cs : LCNF.Cases .impure) (b : UInt8),
      Export a.compiled e a.index fn ∧ a.encode xs = some inputs ∧
      n + 2 ≤ fuel ∧ runProgram (n+1) rejectExternals p e xs = .outOfFuel s ∧
      s.control = .code (.cases cs) ∧
      lookup s.env cs.discr = some (.scalar (.uint8 b)) ∧ chooseAlt b.toNat cs.alts.toList = none ∧
      Origin p (.cases cs) ∧ Value.scalar (.uint8 b) ∈ xs.toList ∧
      ∀ provider, ∃ k t f l body i,
        FinitePath (StructuredWasmStep a.compiled.target.wasmModule a.compiled.hosts.env) k
          (StructuredWasmState.functionEntry fn (a.initial provider) inputs) t ∧
        depth t.frames = binds s.frames ∧ t.store = a.initial provider ∧
        t.control = .running l body ∧ f ∈ a.compiled.symbolic.functions ∧
        FirTalos.findFVar? (functionBindings f) cs.discr = some i ∧
        l.get i = some (.i32 (UInt32.ofNat b.toNat)) := by
  obtain ⟨fn, exportRow, use⟩ := a.outcomes
  obtain ⟨inputs, encode, cases⟩ := use xs typed
  rcases cases with ⟨safe, _⟩ | ⟨absent, n, s, seen, ⟨cs, b, ctrl, localTag, none, origin, input⟩, source, target⟩
  · have returns := safe.run (NamedSafety.serves_closed rejectExternals) fuel
    unfold runProgram at done
    rw [done] at returns
    obtain ⟨_, eq, _⟩ := returns
    rw [eq] at error
    contradiction
  obtain ⟨enough, rfl⟩ := (source fuel obs).mp done
  cases error
  refine ⟨rfl, absent, fn, inputs, n, s, cs, b, exportRow, encode, enough, seen, ctrl, localTag, none, origin, input, ?_⟩
  intro provider
  obtain ⟨k, t, path, link, _⟩ := target provider
  obtain ⟨frames, _, ⟨l, body, f, member, active, locals⟩, _⟩ := atCode link.paired ctrl
  obtain ⟨i, lookupSlot, read⟩ := local8 locals localTag
  exact ⟨k, t, f, l, body, i, path, frames, link.store, active, member, lookupSlot, read⟩

/-- The *only* way the executable can exhaust all budgets is a genuine
infinite run. This statement also covers malformed inputs: rejection
cannot count as exhaustion. Even an arbitrary finite path from this
same entry eventually exceeds any fixed bound on call depth. -/
theorem Artifact.exhaustion (a : Artifact p e) (host : ConcreteExternalImpl)
    (never : ∀ gas, a.run? host xs gas = some .OutOfFuel) :
    ∃ fn inputs src dst,
      Export a.compiled e a.index fn ∧ a.encode xs = some inputs ∧
      Loop p e a.compiled (a.initial host) a.index fn a.result xs inputs src dst ∧
      ∀ limit, ∃ start, ∀ n ≥ start, ∀ t,
        FinitePath (StructuredWasmStep a.compiled.target.wasmModule a.compiled.hosts.env) n
          (StructuredWasmState.functionEntry fn (a.initial host) inputs) t →
          limit < depth t.frames := by
  have typed : SemanticValuesAtAbi a.params.toList xs.toList := by
    apply a.encodes_iff.mp
    cases eq : a.encode xs with
    | none => have bad := never 0; simp [Image.run?, eq] at bad
    | some inputs => exact ⟨inputs, rfl⟩
  obtain ⟨fn, row, use⟩ := a.outcomes
  obtain ⟨inputs, wire, cases⟩ := use xs typed
  rcases cases with ⟨_, all⟩ | ⟨_, _, _, _, _, _, trap⟩
  · rcases all host with ⟨_, _, _, _, _, _, _, n, hit⟩ | ⟨src, dst, loop⟩
    · have bad := never n
      simp [Image.run?, wire, hit n le_rfl] at bad
    exact ⟨fn, inputs, src, dst, row, wire, loop, loop.stack_growth⟩
  · obtain ⟨_, _, _, _, _, n, hit⟩ := trap host
    have bad := never n
    simp [Image.run?, wire, hit n le_rfl] at bad

end Fir.Scalar
