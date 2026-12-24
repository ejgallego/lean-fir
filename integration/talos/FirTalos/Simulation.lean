import Fir.Compiler.Simulation
import Fir.Wasm.Concrete.SpecBridge
import FirTalos.GenericTargetMachine
import FirTalos.Correctness.StructuredWasmMachine

open Fir.Compiler Fir.Compiler.Simulation Fir.Wasm Fir.Wasm.Concrete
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

end FirTalos.Simulation
