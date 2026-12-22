import FirBlueprint.Contracts.UnifiedFragment
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.NamedChecked
import FirBlueprint.Targets.InputCanonical
import FirTalos.ConcreteRootedTerminal
import FirBlueprint.Targets.ScalarRouting.Runner
import FirBlueprint.Targets.ScalarRouting.Descent
import FirBlueprint.Targets.SourceFuel

/-!
# An exported function and its execution relation

Choose the export, physical signature and initial refinement witness
before choosing any arguments. The compiler's existing named-entry
construction initializes the simulation. Subsequent cuts retain the
same witness, even with pending callers.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment

open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.SourceFuel

namespace Fir.Scalar

variable {p : ImpureProgram} {e : Name} {d : LCNF.Decl .impure}
  {body : LCNF.Code .impure} {c : UnifiedCompilation}

private theorem reject_integerRefines (provider : ConcreteExternalImpl) :
    provider.IntegerResultRefines rejectExternals := by
  intro _ _ _ _ _ _ _ _ _ _ h _; cases h

private theorem reject_naturalRefines (provider : ConcreteExternalImpl) :
    ConcreteExternalImpl.NaturalResultRefines provider rejectExternals := by
  intro _ _ _ _ _ _ _ _ _ _ h _; cases h

private theorem reject_scalarRefines (provider : ConcreteExternalImpl) :
    ConcreteExternalImpl.ScalarResultRefines provider rejectExternals := by
  intro _ _ _ _ _ _ _ _ h; cases h

def afterEntry (src : SourceRun rejectExternals) : SourceRun rejectExternals :=
  ⟨fun i => src.state (i+1), fun i => src.step_next (i+1)⟩

/-- The production initial witness is fixed by the compiler's tables.
It is identical at entry and at every finite and infinite cut. -/
def witness (c : UnifiedCompilation) : RefinementWitness :=
  initialWitness c.symbolic.closureDispatch c.symbolic.closureDescriptors

def Matched (p : ImpureProgram) (c : UnifiedCompilation) (root : AbiKind)
    (src : SourceRun rejectExternals) (dst : TargetRun c.target c.hosts) : Prop :=
  ∃ k, Tracks p c.symbolic c.target c.hosts rejectExternals root (witness c) (afterEntry src)
    dst k ∧ Descent (afterEntry src) dst k

structure Export (c : UnifiedCompilation) (e : Name)
    (index : Nat) (fn : _root_.Wasm.Function) : Prop where
  exported : c.target.wasmModule.findExport e.toString = some index
  internal : c.target.wasmModule.imports[index]? = none
  selected : c.target.wasmModule.funcs[index - c.target.wasmModule.imports.length]? = some fn

/-- One invocation. The compiler has fixed a function, exported index and
result ABI before the choice of input. The only unpaired source operation
is entering the declaration from the external invocation. -/
structure Preserves (p : ImpureProgram) (e : Name) (c : UnifiedCompilation)
    (store : _root_.Wasm.Store Host) (index : Nat) (fn : _root_.Wasm.Function)
    (root : AbiKind) (xs : Array Value) (inputs : List _root_.Wasm.Value) : Prop where
  fragment : Fragment p
  exportRow : Export c e index fn
  encoding : ∃ d, p.findDecl? e = some d ∧ freshInputs? p d xs = some inputs
  initial : Active p (initialState p e xs {})
  start : ∃ s,
    executeStep rejectExternals (initialState p e xs {}) = .next s ∧
    LinkedAt p c.symbolic c.target c.hosts rejectExternals root (witness c) {} store s
      (StructuredWasmState.functionEntry fn store inputs)
  arity : inputs.length = fn.numParams
  finite : ∀ {fuel obs v}, runProgram fuel rejectExternals p e xs = .done obs →
    obs.outcome = .returned v →
    obs = ReturnedObservation {} v ∧ Finished c.target c.hosts index
      (StructuredWasmState.functionEntry fn store inputs) store inputs {} v root []
  infinite : ∀ src : SourceRun rejectExternals, src.state 0 = initialState p e xs {} →
    ∃ dst : TargetRun c.target c.hosts,
      dst.state 0 = StructuredWasmState.functionEntry fn store inputs ∧
      Matched p c root src dst ∧
      ∀ gas, _root_.Wasm.run gas c.target.wasmModule index store inputs c.hosts.env = .OutOfFuel

/-- Shared starting point for the closed and visible-call simulations.
The initial machine step uses no provider. Index the inherited pure-operation
laws by rejection, independently of the actual installed host. -/
theorem compiledEntry
    (flow : closureFlowSafeProgram p = true) (result : effectiveDeclarationResultKind? d ≠ none)
    (checked : checkUnifiedCompilation p = .ok c)
    (found : p.findDecl? e = some d) (code : d.value = .code body) (pos : 0 < d.params.size) :
    ∃ ks ctx fn, ∃ spec : ConcreteSupportedExport p ctx body c.symbolic fn c.target c.hosts e.toString,
      declarationParameterKinds? p d = some ks ∧
      effectiveDeclarationResultKind? d = some spec.sourceResultKind ∧
      Export c e spec.targetFunctionIndex spec.targetFunction ∧
      ∀ provider xs inputs, freshInputs? p d xs = some inputs →
        ∃ env, coreStep (initialState p e xs) = .next (sourceCodeState ctx {} env body) ∧
          inputs.length = spec.targetFunction.numParams ∧
          ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p c.symbolic c.target c.hosts
            rejectExternals spec.sourceResultKind (witness c) (sourceCodeState ctx {} env body)
            (StructuredWasmState.functionEntry spec.targetFunction
              (initialStore c.symbolic c.target.wasmModule provider) inputs) := by
  obtain ⟨ks, kinds, _⟩ := declarationParameterKinds_of_checked checked found
  obtain ⟨ctx, fn, spec, _, _, result, caches, enter⟩ :=
    checked_fresh_iff flow checked found code pos result
  have exported : Export c e spec.targetFunctionIndex spec.targetFunction :=
    ⟨spec.exported, spec.notImport, spec.targetFunctionFound⟩
  refine ⟨ks, ctx, fn, spec, kinds, result, exported, ?_⟩
  intro provider xs inputs encoded
  obtain ⟨env, _, core, entry⟩ :=
    (enter xs inputs provider rejectExternals 0).mpr
      ⟨encoded, by decide, reject_integerRefines _, reject_naturalRefines _, reject_scalarRefines _⟩
  refine ⟨env, core, entry.1, ?_⟩
  simpa only [witness, StructuredWasmState.functionEntry, concreteStructuredFunctionEntry,
    ← entry.1, List.take_length] using spec.rootedPreciseCodeGlobalRoot caches entry.2

/-- No source termination or safety premise. The conclusion applies to
successful returns and infinite executions. The missing-case result uses
this same execution relation at the prefix just before the fault. -/
theorem forward (fragment : Fragment p)
    (flow : closureFlowSafeProgram p = true) (result : effectiveDeclarationResultKind? d ≠ none)
    (checked : checkUnifiedCompilation p = .ok c)
    (found : p.findDecl? e = some d) (code : d.value = .code body) (pos : 0 < d.params.size) :
    let m := c.target.wasmModule
    ∃ ks index fn root,
      declarationParameterKinds? p d = some ks ∧ effectiveDeclarationResultKind? d = some root ∧
      Export c e index fn ∧
      ∀ provider xs inputs, freshInputs? p d xs = some inputs →
        Preserves p e c (initialStore c.symbolic m provider) index fn root xs inputs := by
  intro m
  obtain ⟨ks, ctx, fn, spec, kinds, result, exported, enter⟩ :=
    compiledEntry flow result checked found code pos
  refine ⟨ks, spec.targetFunctionIndex, spec.targetFunction, spec.sourceResultKind, kinds,
    result, exported, ?_⟩
  intro provider xs inputs encoded
  obtain ⟨env, core, arity, initial⟩ := enter provider xs inputs encoded
  have step := executeStep_of_coreStep_next rejectExternals core
  have active : Active p (sourceCodeState ctx {} env body) :=
    ⟨spec.contextProgram, fragment.closed found code, by simp [sourceCodeState]⟩
  have typed := ((freshInputs?_domain kinds).mp ⟨_, encoded⟩).1
  refine ⟨fragment, exported, ⟨_, found, encoded⟩, .initial found code pos kinds typed,
    ⟨_, step, active, initial, rfl, rfl⟩, arity, ?_, ?_⟩
  · intro fuel obs v done returned
    unfold runProgram at done
    cases fuel with
    | zero => cases done
    | succ fuel =>
      rw [Fir.LeanIR.Impure.run, step] at done
      obtain ⟨same, correct⟩ :=
        finish (tail := []) fragment spec.toConcreteSupportedFunction arity active
          (by simpa only [List.append_nil] using initial)
          (run_done_sound _ _ fuel _ done) returned
      rw [List.append_nil] at correct
      exact ⟨same, correct⟩
  · intro src first
    have start : (afterEntry src).state 0 = sourceCodeState ctx {} env body := by
      have h := src.step_next 0
      change executeStep rejectExternals (src.state 0) = .next (src.state 1) at h
      rw [first] at h
      exact ExecResult.next.inj (h.symm.trans step)
    obtain ⟨dst, initial, k, run⟩ := tracks fragment active initial (afterEntry src) start
    have descent := run.descent (afterEntry src) (code := body)
      (by rw [start]; rfl) (by rw [start]; rfl)
    exact ⟨dst, initial, ⟨k, run, descent⟩, dst.run_exhausts initial
      (adapterAdapt_hasZeroLoopParams (compilationEquations checked).2.2.1)
      exported.internal exported.selected⟩

variable {st : _root_.Wasm.Store Host} {index : Nat} {fn : _root_.Wasm.Function}
    {abi : AbiKind} {args : Array Value} {inputs : List _root_.Wasm.Value}

theorem LinkedAt.resume {sym target hosts impl w rt s t x n}
    (link : LinkedAt p sym target hosts impl abi w rt st s t) (fragment : Fragment p)
    (steps : run n impl s = .outOfFuel x) :
    ∃ k y, FinitePath (StructuredWasmStep target.wasmModule hosts.env) k t y ∧
      LinkedAt p sym target hosts impl abi w rt st x y ∧
      ConcretePrefixObservationRel (sourcePrefixObservation x)
        (concretePrefixObservation y.store) := by
  let sim := simulation fragment sym target hosts impl abi w rt st
  have here : sim.relation s t := link
  exact sim.execSteps here (exhausted_iff.mp steps)

/-- A nonterminal cut exposes the actual compiler bindings of every live
local. The same theorem applies before a future return, loop, or source fault. -/
theorem Preserves.cut {s n}
    (proof : Preserves p e c st index fn abi args inputs)
    (seen : runProgram (n + 1) rejectExternals p e args = .outOfFuel s) :
    ∃ k t, FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) k
        (StructuredWasmState.functionEntry fn st inputs) t ∧
      LinkedAt p c.symbolic c.target c.hosts rejectExternals abi (witness c) {} st s t ∧
      ConcretePrefixObservationRel (sourcePrefixObservation s)
        (concretePrefixObservation t.store) := by
  obtain ⟨start, step, rel⟩ := proof.start
  unfold runProgram at seen
  rw [Fir.LeanIR.Impure.run, step] at seen
  obtain ⟨k, t, path, live, pair⟩ := rel.resume proof.fragment seen
  exact ⟨k, t, path, live, pair⟩

end Fir.Scalar
