module

public import FirTalos.HostedClosureArguments
public import Fir.Compiler.HeapConstructors
public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedClosureFields
public import FirTalos.HostedClosureCreate
public import FirTalos.HostedOperands
public import FirTalos.HostedTrace

/-!
# Underapplied closure argument loads

A successful nonempty closure application compiles its new arguments with
`compileArgs` before the target-specific candidate branch. This module turns
the `ReadsLocals` evidence into word32 loads for the hosted instruction
segment.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedOperands FirTalos.HostedTrace

private theorem unwind_under_labels {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    {start : StructuredWasmState σ} {time depth : Nat}
    {store : Wasm.Store σ} {locals : Wasm.Locals} {base : List Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (values : locals.values = base)
    (atStart : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start time = .inr ⟨store, .running locals [],
        List.replicate depth (.label 0 base []) ++
          [.label 0 base rest] ++ frames⟩) :
    atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start (time + depth + 1) = .inr ⟨store, .running locals rest, frames⟩ := by
  have localsEq : {locals with values := base} = locals := by
    cases locals with
    | mk params locs vals => simp_all
  induction depth generalizing time with
  | zero =>
      rw [show time + 0 + 1 = time + 1 by omega, atTime_succ, atStart]
      simp [targetStepWithTerminal, values, localsEq]
  | succ depth ih =>
      have one :
          (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
              time ⟨store, .running locals [],
                List.replicate (depth + 1) (.label 0 base []) ++
                  [.label 0 base rest] ++ frames⟩ =
            .inr ⟨store, .running locals [],
              List.replicate depth (.label 0 base []) ++
                [.label 0 base rest] ++ frames⟩ := by
        simp [targetStepWithTerminal, values, localsEq, List.replicate_succ,
          List.append_assoc]
      have atNext : atTime
          (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
          start (time + 1) = .inr ⟨store, .running locals [],
            List.replicate depth (.label 0 base []) ++ [.label 0 base rest] ++ frames⟩ := by
        rw [atTime_succ, atStart]
        exact one
      have done := ih (time := time + 1) atNext
      simpa only [Nat.add_assoc, Nat.add_comm 1 depth, Nat.add_left_comm] using done

private theorem reload_result_local {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    {index : Nat}
    (getAtomic : isAtomic (.localGet index) = true)
    (setAtomic : isAtomic (.localSet index) = true)
    {start : StructuredWasmState σ} {time : Nat}
    {store : Wasm.Store σ} {locals : Wasm.Locals}
    {value : Wasm.Value} {tail : List Wasm.Value} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (found : locals.get index = some value)
    (values : locals.values = tail)
    (atStart : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start time = .inr ⟨store, .running locals
        (.localGet index :: .localSet index :: rest), frames⟩) :
    atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start (time + 2) = .inr ⟨store, .running locals rest, frames⟩ := by
  let pushed := {locals with values := value :: tail}
  have list_set_same {α : Type} (xs : List α) (i : Nat) (v : α)
      (found : xs[i]? = some v) : xs.set i v = xs := by
    induction xs generalizing i with
    | nil => simp at found
    | cons head xs ih =>
      cases i with
      | zero => simp at found; subst v; rfl
      | succ i =>
        have tailFound : xs[i]? = some v := by simpa using found
        rw [List.set_cons_succ, ih i tailFound]
  have getStep :
      targetStepWithTerminal isAtomic trace terminal classify mod env time
        ⟨store, .running locals (.localGet index :: .localSet index :: rest), frames⟩ =
      .inr ⟨store, .running pushed (.localSet index :: rest), frames⟩ := by
    have exec : Wasm.execOne 1 mod store locals (.localGet index) env =
        .Fallthrough store pushed := by
      simp only [Wasm.execOne.eq_def, found, values]
      rfl
    simp [targetStepWithTerminal, getAtomic, exec, pushed]
  have setStep :
      targetStepWithTerminal isAtomic trace terminal classify mod env (time + 1)
        ⟨store, .running pushed (.localSet index :: rest), frames⟩ =
      .inr ⟨store, .running locals rest, frames⟩ := by
    have baseSet : locals.set? index value = some locals := by
      unfold Wasm.Locals.set?
      by_cases h : index < locals.params.length
      · have foundParams : locals.params[index]? = some value := by
          simpa [Wasm.Locals.get, h] using found
        have paramsSame := list_set_same locals.params index value foundParams
        simp [h, paramsSame]
      · by_cases h' : index < locals.params.length + locals.locals.length
        · have foundLocals : locals.locals[index - locals.params.length]? = some value := by
            simpa [Wasm.Locals.get, h, h'] using found
          have localsSame := list_set_same locals.locals (index - locals.params.length)
            value foundLocals
          simp [h, h', localsSame]
        · simp [Wasm.Locals.get, h, h'] at found
    have stackSet :
        ({locals with values := value :: tail}.set? index value) =
          some {locals with values := value :: tail} := by
      unfold Wasm.Locals.set?
      by_cases h : index < locals.params.length
      · have foundParams : locals.params[index]? = some value := by
          simpa [Wasm.Locals.get, h] using found
        have paramsSame := list_set_same locals.params index value foundParams
        simp [h, paramsSame]
      · by_cases h' : index < locals.params.length + locals.locals.length
        · have foundLocals : locals.locals[index - locals.params.length]? = some value := by
            simpa [Wasm.Locals.get, h, h'] using found
          have localsSame := list_set_same locals.locals (index - locals.params.length)
            value foundLocals
          simp [h, h', localsSame]
        · simp [Wasm.Locals.get, h, h'] at found
    have exec : Wasm.execOne 1 mod store pushed (.localSet index) env =
        .Fallthrough store locals := by
      have executed : Wasm.execOne 1 mod store
          {locals with values := value :: tail} (.localSet index) env =
            .Fallthrough store {locals with values := tail} := by
        simp only [Wasm.execOne.eq_def, stackSet]
      have popped : {locals with values := tail} = locals := by
        cases locals with
        | mk params locs vals => simp_all
      simpa [pushed, popped] using executed
    simp [targetStepWithTerminal, setAtomic, exec]
  have afterGet : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start (time + 1) = .inr ⟨store, .running pushed (.localSet index :: rest), frames⟩ := by
    rw [atTime_succ, atStart]
    exact getStep
  have afterSet : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start ((time + 1) + 1) = .inr ⟨store, .running locals rest, frames⟩ := by
    rw [atTime_succ, afterGet]
    exact setStep
  simpa [Nat.add_assoc] using afterSet

end FirTalos.HostedSteps
