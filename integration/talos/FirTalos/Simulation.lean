import Fir.Compiler.Simulation
import Fir.Wasm.Concrete.SpecBridge
import FirTalos.GenericTargetMachine
import FirTalos.Correctness.StructuredWasmMachine

open Fir.LeanIR Fir.Compiler Fir.Compiler.Simulation Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Correctness

/-! # Talos target paths for compiler simulation

This adapter connects the real sum-valued structured Wasm stepper to the
compiler's trace-path interface. Concrete host models provide the two
observation laws; terminal and trap outcomes remain the exact `.inl` values
computed by `GenericTargetMachine.targetStep`.
-/

namespace FirTalos.Simulation

/-- Core trace-machine view of the shared Talos structured target stepper.
`traceExtends` and `stableWorld` are the concrete store observation laws. -/
def structuredTargetTraceMachine {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → UInt32 → Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceExtends : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      TracePrefixRel Eq (trace before.store) (trace after.store))
    (stableWorld : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      (trace before.store).size = (trace after.store).size →
      world before.store = world after.store) :
    TraceMachine :=
  TraceMachine.ofStepper
    (fun n state => GenericTargetMachine.targetStep
      isAtomic trace terminal classifyTrap mod env n state)
    (fun state => trace state.store)
    (fun state => world state.store)
    traceExtends stableWorld

/-- Every actual generic Talos path is a path in the compiler simulation
interface, with the same reached states and indexed target steps. -/
def tracePathOfTargetPath {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → UInt32 → Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceExtends : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      TracePrefixRel Eq (trace before.store) (trace after.store))
    (stableWorld : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      (trace before.store).size = (trace after.store).size →
      world before.store = world after.store)
    {start : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (path : GenericTargetMachine.Path
      (fun n state => GenericTargetMachine.targetStep
        isAtomic trace terminal classifyTrap mod env n state)
      start states) :
    TracePath (structuredTargetTraceMachine isAtomic trace world terminal
      classifyTrap mod env traceExtends stableWorld) start :=
  ⟨states, path.start, path.follows⟩

/-- Path outcome relation indexed by the observable trace and world carried by
the concrete target store. It classifies a stable trace as silent divergence
and an unbounded trace as the corresponding reactive stream. -/
def observedPathOutcome {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → UInt32 → Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceExtends : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      TracePrefixRel Eq (trace before.store) (trace after.store))
    (stableWorld : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      (trace before.store).size = (trace after.store).size →
      world before.store = world after.store) :
    ∀ {start states},
      GenericTargetMachine.Path
        (fun n state => GenericTargetMachine.targetStep
          isAtomic trace terminal classifyTrap mod env n state)
        start states →
      Behavior Event Result ExhaustionWitness → Prop := by
  intro start states path behavior
  exact behavior = (tracePathOfTargetPath isAtomic trace world terminal classifyTrap
    mod env traceExtends stableWorld path).behavior

/-- Every infinite target path is an actual generic target run with its
observable trace behavior. The outcome is derived from the path, not assumed
as a separate whole-run correspondence. -/
theorem targetPath_runsWithObservedOutcome {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → UInt32 → Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceExtends : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      TracePrefixRel Eq (trace before.store) (trace after.store))
    (stableWorld : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      (trace before.store).size = (trace after.store).size →
      world before.store = world after.store)
    {start : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (path : GenericTargetMachine.Path
      (fun n state => GenericTargetMachine.targetStep
        isAtomic trace terminal classifyTrap mod env n state)
      start states) :
    GenericTargetMachine.RunsWithOutcome
      (fun n state => GenericTargetMachine.targetStep
        isAtomic trace terminal classifyTrap mod env n state)
      (observedPathOutcome isAtomic trace world terminal classifyTrap mod env
        traceExtends stableWorld)
      start
      ((tracePathOfTargetPath isAtomic trace world terminal classifyTrap mod env
        traceExtends stableWorld path).behavior) := by
  exact GenericTargetMachine.RunsWithOutcome.infinite path rfl

/-- Every finite `.inl` target behavior is also represented as a generic
maximal run, including terminal return, refusal, exhaustion, and wrongness. -/
theorem finiteTargetResult_runsWithObservedOutcome {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → UInt32 → Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceExtends : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      TracePrefixRel Eq (trace before.store) (trace after.store))
    (stableWorld : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      (trace before.store).size = (trace after.store).size →
      world before.store = world after.store)
    {start : StructuredWasmState σ} {n : Nat}
    {behavior : Behavior Event Result ExhaustionWitness}
    (finite : GenericTargetMachine.atTime
      (fun i state => GenericTargetMachine.targetStep
        isAtomic trace terminal classifyTrap mod env i state)
      start n = .inl behavior) :
    GenericTargetMachine.RunsWithOutcome
      (fun n state => GenericTargetMachine.targetStep
        isAtomic trace terminal classifyTrap mod env n state)
      (observedPathOutcome isAtomic trace world terminal classifyTrap mod env
        traceExtends stableWorld)
      start behavior :=
  GenericTargetMachine.RunsWithOutcome.finite finite

@[simp] theorem tracePathOfTargetPath_atTime {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → UInt32 → Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceExtends : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      TracePrefixRel Eq (trace before.store) (trace after.store))
    (stableWorld : ∀ {n before after},
      GenericTargetMachine.targetStep isAtomic trace terminal classifyTrap mod env n before =
        .inr after →
      (trace before.store).size = (trace after.store).size →
      world before.store = world after.store)
    {start : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (path : GenericTargetMachine.Path
      (fun n state => GenericTargetMachine.targetStep
        isAtomic trace terminal classifyTrap mod env n state)
      start states) (n : Nat) :
    GenericTargetMachine.atTime
        (fun i state => GenericTargetMachine.targetStep
          isAtomic trace terminal classifyTrap mod env i state)
        start n = .inr ((tracePathOfTargetPath isAtomic trace world terminal
          classifyTrap mod env traceExtends stableWorld path).states n) :=
  path.atTime_eq n

/-- Trace machine for the complete list-valued terminal contract of the real
structured Wasm stepper. The step law is stated against the actual structured
state, so silent and reactive completion use the same event and world
projections as the controls. -/
def structuredTargetTraceMachineWithTerminal {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value →
      Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ →
      Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceStepLaw : GenericTargetMachine.TraceStepLaw
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store)
      (fun state => world state.store)) :
    TraceMachine :=
  TraceMachine.ofStepper
    (fun n state => GenericTargetMachine.targetStepWithTerminal
      isAtomic trace terminal classifyTrap mod env n state)
    (fun state => trace state.store)
    (fun state => world state.store)
    (by
      intro n before after step
      obtain ⟨sizeLe, kept, _⟩ := traceStepLaw n before after step
      refine ⟨sizeLe, ?_⟩
      intro i hiBefore hiAfter
      have same := kept i hiBefore
      rw [Array.getElem?_eq_getElem hiBefore,
        Array.getElem?_eq_getElem hiAfter] at same
      exact (Option.some.inj same).symm)
    (by
      intro n before after step sizeEq
      exact ((traceStepLaw n before after step).2.2 sizeEq).2.symm)

/-- View an actual generic path through the list-valued structured stepper as
the trace path consumed by source simulation. -/
def tracePathOfTargetPathWithTerminal {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value →
      Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ →
      Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceStepLaw : GenericTargetMachine.TraceStepLaw
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store)
      (fun state => world state.store))
    {start : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (path : GenericTargetMachine.Path
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      start states) :
    TracePath (structuredTargetTraceMachineWithTerminal isAtomic trace world
      terminal classifyTrap mod env traceStepLaw) start :=
  ⟨states, path.start, path.follows⟩

/-- At a `ValidCut`, the list-valued executable stepper computes the behavior
from the recorded direct trap at that exact indexed state. This step equality
does not let a caller declare a terminal outcome independently. -/
theorem validCut_computes_targetStepWithTerminal {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (terminal : Wasm.Store σ → List Wasm.Value →
      Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ →
      Behavior Event Result ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    {start : StructuredWasmState σ} {stepIdx : Nat}
    (cut : GenericTargetMachine.ValidCut classifyTrap mod env start stepIdx) :
    GenericTargetMachine.targetStepWithTerminal isAtomic trace terminal
      classifyTrap mod env stepIdx cut.state =
        .inl (classifyTrap stepIdx cut.trapStore) := by
  simp [GenericTargetMachine.targetStepWithTerminal, cut.control,
    cut.imported, cut.failed]

/-- A strict imported-call cut produces its classified `.exhausted` behavior
in the actual list-valued stepper, once completeness and absence of earlier
wrongness are established. The public trace prefix and world equalities remain
local cut obligations against the real source path state. -/
theorem validCut_refines_publicSourcePath {σ Event Result : Type}
    {m : Spec.Module} {entry : Lean.Name}
    {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)}
    {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    {evidence : Tier1Evidence m entry oracle policy args base rt}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value →
      Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ →
      Behavior Event Result ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (traceStepLaw : GenericTargetMachine.TraceStepLaw
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store)
      (fun state => world state.store))
    (complete : GenericTargetMachine.CompleteWithTerminal
      isAtomic trace terminal classifyTrap mod env)
    (simulation : Tier1PublicTraceSegmentSimulation evidence
      (structuredTargetTraceMachineWithTerminal isAtomic trace world terminal
        classifyTrap mod env traceStepLaw))
    {start : StructuredWasmState σ} {stepIdx : Nat}
    (cut : GenericTargetMachine.ValidCut classifyTrap mod env start stepIdx)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    (sourceIndex : Nat)
    (noWrong : ∀ tr, GenericTargetMachine.atTime
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      start stepIdx ≠ .inl (.goesWrong tr))
    (cutTrace : Array Event) (cutWorld : Nat)
    (cutEvidence : ExhaustionWitness)
    (classified : classifyTrap stepIdx cut.trapStore =
      .exhausted cutTrace cutWorld cutEvidence)
    (resultRel : Result → Spec.ObservableValue .bits32 → Prop)
    (validCut : Array Event → Nat → ExhaustionWitness → Prop)
    (cutValid : validCut cutTrace cutWorld cutEvidence)
    (publicPrefix : TracePrefixRel simulation.publicEventRel cutTrace
      (publicObservedTrace m (states sourceIndex).rt.trace))
    (worldEq : cutWorld = (states sourceIndex).rt.world) :
    TracePrefixRel
      (RelComp simulation.publicEventRel (PublicObservedEventRel m))
      cutTrace (Spec.publicTrace m (states sourceIndex).rt.trace) ∧
    GenericTargetMachine.TraceRuns
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store) (fun state => world state.store)
      start (.exhausted cutTrace cutWorld cutEvidence) ∧
    Behavior.Refines simulation.publicEventRel resultRel validCut
      (.exhausted cutTrace cutWorld cutEvidence)
      ((specPublicTracePath Spec.step_private_world sourcePath).behavior
        (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) := by
  let silent : StructuredWasmState σ → Behavior Event Result ExhaustionWitness :=
    fun state => .silentDiverges (trace state.store) (world state.store)
  have cutRun := GenericTargetMachine.cut_is_real_with_terminal
    isAtomic trace terminal classifyTrap silent complete cut noWrong
  have exhaustedRun : GenericTargetMachine.Runs
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      silent start (.exhausted cutTrace cutWorld cutEvidence) := by
    simpa [classified] using cutRun
  have targetRun : GenericTargetMachine.TraceRuns
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store) (fun state => world state.store)
      start (.exhausted cutTrace cutWorld cutEvidence) := by
    cases exhaustedRun with
    | finite finite => exact GenericTargetMachine.TraceRuns.finite finite
    | infinite _ outcome => simp [silent] at outcome
  have rawPrefix := TracePrefixRel.trans publicPrefix
    (publicObservedTrace_rel m (states sourceIndex).rt.trace).toPrefix
  refine ⟨rawPrefix, targetRun, ?_⟩
  exact exhausted_refines_of_prefix
    (specPublicTracePath Spec.step_private_world sourcePath)
    simulation.publicEventRel resultRel validCut sourceIndex cutTrace cutWorld
    cutEvidence cutValid publicPrefix worldEq

/-- Classify an infinite real structured run with the same settled/reactive
trace outcome consumed by the control simulations. -/
theorem targetPath_runsWithTraceOutcomeWithTerminal {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value →
      Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ →
      Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceStepLaw : GenericTargetMachine.TraceStepLaw
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store)
      (fun state => world state.store))
    {start : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (path : GenericTargetMachine.Path
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      start states) :
    GenericTargetMachine.TraceRuns
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store) (fun state => world state.store) start
      ((tracePathOfTargetPathWithTerminal isAtomic trace world terminal
        classifyTrap mod env traceStepLaw path).behavior) := by
  let tracePath := tracePathOfTargetPathWithTerminal isAtomic trace world
    terminal classifyTrap mod env traceStepLaw path
  have outcome : GenericTargetMachine.TraceOutcome (R := Result)
      (fun state => trace state.store) (fun state => world state.store)
      states (tracePath.behavior (Result := Result)
        (Exhaust := ExhaustionWitness)) := by
    classical
    by_cases stable : ∃ n, ∀ k, n ≤ k →
        (trace (states n).store).size = (trace (states k).store).size
    · rw [tracePath.behavior_silent (Result := Result)
        (Exhaust := ExhaustionWitness) stable]
      let n := stable.choose
      have stableTail := stable.choose_spec
      refine ⟨n, ?_⟩
      intro k hk
      obtain ⟨traceEq, worldEq⟩ :=
        (path.extendsTrace (fun state => trace state.store)
          (fun state => world state.store) traceStepLaw hk).2.2 (stableTail k hk)
      simpa [tracePath, tracePathOfTargetPathWithTerminal,
        structuredTargetTraceMachineWithTerminal, TraceMachine.ofStepper] using
        ⟨traceEq, worldEq⟩
    · obtain ⟨events, behaviorEq, emits, unbounded⟩ :=
        tracePath.behavior_reactive (Result := Result)
          (Exhaust := ExhaustionWitness) stable
      rw [behaviorEq]
      exact ⟨emits, unbounded⟩
  exact GenericTargetMachine.RunsWithOutcome.infinite path outcome

/-- Every finite result of the actual list-valued structured stepper is a
`TraceRuns` result too. The source terminal callback, classifier, and wrong
cases are preserved exactly as computed by the stepper. -/
theorem finiteTargetResult_runsWithTraceOutcomeWithTerminal {σ Event Result : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value →
      Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ →
      Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    {start : StructuredWasmState σ} {n : Nat}
    {behavior : Behavior Event Result ExhaustionWitness}
    (finite : GenericTargetMachine.atTime
      (fun i state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env i state)
      start n = .inl behavior) :
    GenericTargetMachine.TraceRuns
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store) (fun state => world state.store)
      start behavior :=
  GenericTargetMachine.TraceRuns.finite finite

/-- Consume public source-to-target finite-segment witnesses on the real
list-valued structured machine. The flattened target chain is an actual
generic `Path`, and the returned run uses the machine's settled/reactive
trace classifier. -/
theorem publicSegmentPath_runsWithTraceOutcomeWithTerminal
    {σ Event Result : Type}
    {m : Spec.Module} {entry : Lean.Name}
    {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)}
    {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    {evidence : Tier1Evidence m entry oracle policy args base rt}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array Event)
    (world : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value →
      Behavior Event Result ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ →
      Behavior Event Result ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (traceStepLaw : GenericTargetMachine.TraceStepLaw
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      (fun state => trace state.store)
      (fun state => world state.store))
    (simulation : Tier1PublicTraceSegmentSimulation evidence
      (structuredTargetTraceMachineWithTerminal isAtomic trace world terminal
        classifyTrap mod env traceStepLaw))
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : StructuredWasmState σ}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ chain : FiniteTraceSegmentChain
        (structuredTargetTraceMachineWithTerminal isAtomic trace world terminal
          classifyTrap mod env traceStepLaw) targetStart,
      (∀ n, simulation.relation (states n)
        ((chain.toPath).states (chain.endpoints n))) ∧
      (∀ n, TraceRel
        (RelComp simulation.publicEventRel (PublicObservedEventRel m))
        (trace ((chain.toPath).states (chain.endpoints n)).store)
        (Spec.publicTrace m (states n).rt.trace)) ∧
      Spec.Runs m policy oracle (Spec.start m entry args rt)
        ((specTracePath sourcePath).behavior
          (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) ∧
      GenericTargetMachine.TraceRuns
        (fun n state => GenericTargetMachine.targetStepWithTerminal
          isAtomic trace terminal classifyTrap mod env n state)
        (fun state => trace state.store) (fun state => world state.store)
        targetStart ((chain.toPath).behavior (Result := Result)
          (Exhaust := ExhaustionWitness)) ∧
      Behavior.Refines simulation.publicEventRel (fun _ _ => True)
        (fun _ _ _ => False)
        ((chain.toPath).behavior (Result := Result)
          (Exhaust := ExhaustionWitness))
        ((specPublicTracePath Spec.step_private_world sourcePath).behavior
          (Result := Result) (Exhaust := ExhaustionWitness)) := by
  obtain ⟨chain, related, rawRelated, sourceRun, refines⟩ :=
    simulation.liftPath_public_behavior_refines sourcePath initial
  let targetPath : GenericTargetMachine.Path
      (fun n state => GenericTargetMachine.targetStepWithTerminal
        isAtomic trace terminal classifyTrap mod env n state)
      targetStart (chain.toPath).states :=
    ⟨(chain.toPath).starts, (chain.toPath).follows⟩
  have targetRun := targetPath_runsWithTraceOutcomeWithTerminal isAtomic trace
    world terminal classifyTrap mod env traceStepLaw targetPath
  have pathEq : tracePathOfTargetPathWithTerminal isAtomic trace world terminal
      classifyTrap mod env traceStepLaw targetPath = chain.toPath := by
    rfl
  refine ⟨chain, related, rawRelated, sourceRun, ?_, refines⟩
  simpa only [pathEq] using targetRun

end FirTalos.Simulation
