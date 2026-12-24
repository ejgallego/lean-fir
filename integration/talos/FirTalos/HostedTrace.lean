import FirTalos.ConcreteResolver
import FirTalos.GenericTargetMachine
import FirTalos.Simulation

/-! # Trace laws for the concrete hosted machine

The structured machine changes only control data outside atomic Wasm
instructions and imports. This module records the exact one-step facts needed
at those two boundaries, then derives the generic append-only trace law.
-/

namespace FirTalos.HostedTrace

open Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Simulation
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

def hostedTrace (state : StructuredWasmState Host) : Array ConcreteExternalEvent :=
  state.store.host.runtime.trace

def hostedWorld (state : StructuredWasmState Host) : Nat :=
  state.store.host.runtime.world

/-- A concrete store update is admissible when it appends events and keeps
the world fixed on a transition with no visible event. -/
def StoreObservationLaw (before after : Wasm.Store Host) : Prop :=
  TracePrefixRel Eq before.host.runtime.trace after.host.runtime.trace ∧
    ((before.host.runtime.trace).size = (after.host.runtime.trace).size →
      after.host.runtime.world = before.host.runtime.world)

theorem StoreObservationLaw.of_same
    {before after : Wasm.Store Host}
    (traceEq : after.host.runtime.trace = before.host.runtime.trace)
    (worldEq : after.host.runtime.world = before.host.runtime.world) :
    StoreObservationLaw before after := by
  constructor
  · refine ⟨by simpa [traceEq], ?_⟩
    intro i hiBefore hiAfter
    simpa [traceEq]
  · intro _
    exact worldEq

theorem StoreObservationLaw.of_push
    {before after : Wasm.Store Host} (event : ConcreteExternalEvent)
    (traceEq : after.host.runtime.trace = before.host.runtime.trace.push event) :
    StoreObservationLaw before after := by
  constructor
  · constructor
    · simpa [traceEq]
    · intro i hiBefore hiAfter
      have hiNe : i ≠ before.host.runtime.trace.size := Nat.ne_of_lt hiBefore
      have same : before.host.runtime.trace[i]? = after.host.runtime.trace[i]? := by
        simp [traceEq, Array.getElem?_push, hiBefore, hiNe]
      rw [Array.getElem?_eq_getElem hiBefore,
        Array.getElem?_eq_getElem hiAfter] at same
      exact Option.some.inj same
  · intro sameSize
    have grown := congrArg Array.size traceEq
    simp at grown
    omega

/-- Exact observation premise for one returning concrete host function. -/
def HostReturnLaw (function : Wasm.HostFn Host) : Prop :=
  ∀ {before args values after},
    function.invoke before args = .Return values after →
      StoreObservationLaw before after

/-! The generic step proof below accepts a store-observation fact for each
successful imported call. Concrete resolver lemmas later specialize that
premise to the selected host function and its actual `HostFn.invoke`. -/

/-- Atomic Wasm operations currently emitted around pure hosted calls. These
operations update only the Wasm value stack or locals. -/
def hostedAtomic : Wasm.Instruction → Bool
  | .localGet _ | .localSet _ | .const _ | .constI64 _ | .eq | .eqI64 | .unreachable => true
  | _ => false

private theorem hostedAtomic_emitted {inst : Wasm.Instruction}
    (accepted : hostedAtomic inst = true) : IsEmittedAtomicInstruction inst := by
  cases inst <;> simp [hostedAtomic] at accepted <;> trivial

private theorem emitted_ne_call {inst : Wasm.Instruction}
    (emitted : IsEmittedAtomicInstruction inst) (id : Nat) : inst ≠ .call id := by
  cases inst <;> simp [IsEmittedAtomicInstruction] at emitted ⊢

private theorem execOne_hostedAtomic_preserves_host
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {before after : Wasm.Store Host} {locals nextLocals : Wasm.Locals}
    {inst : Wasm.Instruction}
    (accepted : hostedAtomic inst = true)
    (executed : Wasm.execOne 1 mod before locals inst env =
      .Fallthrough after nextLocals) : after.host = before.host := by
  cases inst <;> try (change false = true at accepted; cases accepted)
  · rename_i idx
    unfold Wasm.execOne at executed
    cases h : locals.get idx <;> rw [h] at executed <;> cases executed <;> rfl
  · rename_i idx
    unfold Wasm.execOne at executed
    cases hv : locals.values with
    | nil => rw [hv] at executed; cases executed
    | cons v vs =>
        rw [hv] at executed
        dsimp only at executed
        cases hs : locals.set? idx v <;> rw [hs] at executed <;> cases executed <;> rfl
  · unfold Wasm.execOne at executed; cases executed; rfl
  · unfold Wasm.execOne at executed; cases executed; rfl
  · unfold Wasm.execOne at executed
    cases hv : locals.values with
    | nil => rw [hv] at executed; cases executed
    | cons v1 rest1 =>
        rw [hv] at executed
        cases v1 <;> try cases executed
        cases rest1 with
        | nil => cases executed
        | cons v2 rest2 => cases v2 <;> cases executed <;> rfl
  · unfold Wasm.execOne at executed
    cases hv : locals.values with
    | nil => rw [hv] at executed; cases executed
    | cons v1 rest1 =>
        rw [hv] at executed
        cases v1 <;> try cases executed
        cases rest1 with
        | nil => cases executed
        | cons v2 rest2 => cases v2 <;> cases executed <;> rfl
  · unfold Wasm.execOne at executed; cases executed

theorem hostedAtomic_observation
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {before after : Wasm.Store Host} {locals nextLocals : Wasm.Locals}
    {inst : Wasm.Instruction}
    (accepted : hostedAtomic inst = true)
    (executed : Wasm.execOne 1 mod before locals inst env =
      .Fallthrough after nextLocals) : StoreObservationLaw before after := by
  apply StoreObservationLaw.of_same
  · simpa using congrArg (fun host : Host => host.runtime.trace)
      (execOne_hostedAtomic_preserves_host accepted executed)
  · simpa using congrArg (fun host : Host => host.runtime.world)
      (execOne_hostedAtomic_preserves_host accepted executed)

/-- The imported-call boundary states only the concrete successful one-step
property used by the target machine. The exact module and resolved host env
are parameters, so the premise cannot silently refer to a model host. -/
def ImportedCallObservationLaw (mod : Wasm.Module) (env : Wasm.HostEnv Host) : Prop :=
  ∀ {fuel id : Nat} {imp : Wasm.ImportDecl} {before after : Wasm.Store Host}
    {locals nextLocals : Wasm.Locals},
    mod.imports[id]? = some imp →
    Wasm.execOne fuel mod before locals (.call id) env =
      .Fallthrough after nextLocals →
    StoreObservationLaw before after


/-- For the actual shared machine, all control/frame and direct-call steps
preserve the store. Successful ordinary steps are restricted to the explicit
atomic subset, whose host invariance is proved above. Imported calls use the
actual resolved environment's one-step observation premise. -/
theorem targetStepWithTerminal_observes
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env)
    {n : Nat} {before after : StructuredWasmState Host}
    (step : targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      terminal classifyTrap mod env n before = .inr after) :
    StoreObservationLaw before.store after.store := by
  rcases before with ⟨store, control, frames⟩
  cases control with
  | halted values => cases frames <;> simp [targetStepWithTerminal] at step
  | breaking level locals =>
      cases frames with
      | nil => cases level <;> simp [targetStepWithTerminal] at step
      | cons frame rest =>
          cases frame with
          | label r below body =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
          | loop p r below body restProgram =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
          | call _ _ _ _ => cases level <;> simp [targetStepWithTerminal] at step
  | returning values =>
      cases frames with
      | nil =>
          simp only [targetStepWithTerminal, Sum.inr.injEq] at step
          subst step; exact StoreObservationLaw.of_same rfl rfl
      | cons frame rest =>
          cases frame with
          | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
          | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
          | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
  | running locals program =>
      cases program with
      | nil =>
          cases frames with
          | nil => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
          | cons frame rest =>
              cases frame with
              | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
              | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
              | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
      | cons inst rest =>
          cases inst with
          | block p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | loop p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | iff p r thenBody elseBody pt rt =>
              cases pt with
              | cons _ _ => simp [targetStepWithTerminal] at step
              | nil =>
                  cases rt with
                  | cons _ _ => simp [targetStepWithTerminal] at step
                  | nil =>
                      rcases locals with ⟨ps, ls, values⟩
                      cases values with
                      | nil => simp [targetStepWithTerminal] at step
                      | cons value values =>
                          cases value with
                          | i32 c =>
                              by_cases hc : c = 0
                              · subst hc
                                simp only [targetStepWithTerminal, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step; exact StoreObservationLaw.of_same rfl rfl
                              · simp only [targetStepWithTerminal, hc, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step; exact StoreObservationLaw.of_same rfl rfl
                          | _ => simp [targetStepWithTerminal] at step
          | br level =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | ret =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | call id =>
              simp only [targetStepWithTerminal] at step
              cases found : mod.imports[id]? with
              | some imp =>
                  rw [found] at step
                  cases executed : Wasm.execOne 1 mod store locals (.call id) env with
                  | Fallthrough nextStore nextLocals =>
                      rw [executed] at step
                      cases step
                      exact imported found executed
                  | _ => rw [executed] at step; cases step
              | none =>
                  rw [found] at step
                  cases foundFunction : mod.funcs[id - mod.imports.length]? with
                  | none => rw [foundFunction] at step; cases step
                  | some function =>
                      rw [foundFunction] at step
                      simp only [Sum.inr.injEq] at step
                      subst step
                      exact StoreObservationLaw.of_same rfl rfl
          | _ =>
              simp only [targetStepWithTerminal] at step
              split at step
              · rename_i accepted
                cases executed : Wasm.execOne 1 mod store locals _ env with
                | Fallthrough nextStore nextLocals =>
                    rw [executed] at step
                    cases step
                    exact hostedAtomic_observation accepted executed
                | _ => rw [executed] at step; cases step
              · cases step

/-- The actual structured machine step law needed by Tier 1. It is derived
from a real successful step and an observation law for the exact imported
call; no terminal or whole-run behavior is assumed. -/
theorem targetTraceStepLaw
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env) :
    TraceStepLaw
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld := by
  intro n before after executed
  obtain ⟨prefixRel, stable⟩ := targetStepWithTerminal_observes imported executed
  obtain ⟨sizeLe, entries⟩ := prefixRel
  refine ⟨sizeLe, ?_, ?_⟩
  · intro i hi
    change after.store.host.runtime.trace[i]? = before.store.host.runtime.trace[i]?
    change i < before.store.host.runtime.trace.size at hi
    have hAfter : i < after.store.host.runtime.trace.size :=
      Nat.lt_of_lt_of_le hi sizeLe
    have point := entries i hi hAfter
    calc
      after.store.host.runtime.trace[i]? = some after.store.host.runtime.trace[i] :=
        Array.getElem?_eq_getElem hAfter
      _ = some before.store.host.runtime.trace[i] := congrArg some point.symm
      _ = before.store.host.runtime.trace[i]? :=
        (Array.getElem?_eq_getElem hi).symm
  · intro sameSize
    have sameTrace : hostedTrace after = hostedTrace before := by
      apply Array.ext
      · omega
      · intro i hiAfter hiBefore
        exact (entries i hiBefore hiAfter).symm
    exact ⟨sameTrace, stable sameSize⟩

/-- The step law feeds the generic total-run consumer for the concrete hosted
machine, including its finite terminal, trap, and wrong outcomes. -/
theorem hostedTraceRuns_total
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env)
    (start : StructuredWasmState Host) :
    ∃ b, TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld start b :=
  TraceRuns.total start (targetTraceStepLaw imported)

/-- The same concrete step law makes the observable behavior unique. -/
theorem hostedTraceRuns_unique
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env)
    {start : StructuredWasmState Host} {left right}
    (x : TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld start left)
    (y : TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld start right) : left = right :=
  TraceRuns.unique (targetTraceStepLaw imported) x y

/-- A successful target step is a genuine structured step for the actual
module and environment. Only the seven explicit atomic instructions and
actual imported/direct calls can advance execution. -/
theorem targetStepWithTerminal_sound
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {n : Nat} {before after : StructuredWasmState Host}
    (step : targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      terminal classifyTrap mod env n before = .inr after) :
    StructuredWasmStep mod env before after := by
  rcases before with ⟨store, control, frames⟩
  cases control with
  | halted values => cases frames <;>
      simp [targetStepWithTerminal] at step
  | breaking level locals =>
      cases frames with
      | nil => cases level <;> simp [targetStepWithTerminal] at step
      | cons frame rest =>
          cases frame with
          | label r below body =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLabelZero
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLabelSucc
          | loop p r below body restProgram =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLoopZero
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLoopSucc
          | call _ _ _ _ => cases level <;> simp [targetStepWithTerminal] at step
  | returning values =>
      cases frames with
      | nil =>
          simp only [targetStepWithTerminal, Sum.inr.injEq] at step
          subst step; exact .haltReturn
      | cons frame rest =>
          cases frame with
          | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .returnLabel
          | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .returnLoop
          | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .returnCall
  | running locals program =>
      cases program with
      | nil =>
          cases frames with
          | nil => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .haltFallthrough
          | cons frame rest =>
              cases frame with
              | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .leaveLabel
              | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .leaveLoop
              | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .leaveCall
      | cons inst rest =>
          cases inst with
          | block p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact .enterBlock
          | loop p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact .enterLoop
          | iff p r thenBody elseBody pt rt =>
              cases pt with
              | cons _ _ => simp [targetStepWithTerminal] at step
              | nil =>
                  cases rt with
                  | cons _ _ => simp [targetStepWithTerminal] at step
                  | nil =>
                      rcases locals with ⟨ps, ls, values⟩
                      cases values with
                      | nil => simp [targetStepWithTerminal] at step
                      | cons value values =>
                          cases value with
                          | i32 c =>
                              by_cases hc : c = 0
                              · subst hc
                                simp only [targetStepWithTerminal, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step
                                exact StructuredWasmStep.enterIffElse
                                  (locals := { params := ps, locals := ls, values := values })
                              · simp only [targetStepWithTerminal, hc, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step
                                exact StructuredWasmStep.enterIffThen
                                  (locals := { params := ps, locals := ls, values := values }) hc
                          | _ => simp [targetStepWithTerminal] at step
          | br level =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact .beginBreak
          | ret =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact .beginReturn
          | call id =>
              simp only [targetStepWithTerminal] at step
              cases found : mod.imports[id]? with
              | some imp =>
                  rw [found] at step
                  cases executed : Wasm.execOne 1 mod store locals (.call id) env <;>
                    rw [executed] at step <;> try cases step
                  exact .importedCall found executed
              | none =>
                  rw [found] at step
                  cases foundFunction : mod.funcs[id - mod.imports.length]? with
                  | none => rw [foundFunction] at step; cases step
                  | some function =>
                      rw [foundFunction] at step
                      simp only [Sum.inr.injEq] at step
                      subst step
                      exact .enterCall found foundFunction
          | _ =>
              simp only [targetStepWithTerminal] at step
              split at step
              · rename_i accepted
                cases executed : Wasm.execOne 1 mod store locals _ env <;>
                  rw [executed] at step <;> try cases step
                exact .atomic (hostedAtomic_emitted accepted) executed
              · cases step

end FirTalos.HostedTrace
