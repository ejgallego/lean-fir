import FirBlueprint.Targets.RcBalance
import FirBlueprint.Targets.RcIncEffect
import FirBlueprint.Targets.RcDecEffect
import FirBlueprint.Targets.RcIncCell
import FirBlueprint.Targets.RcDecCell
import FirBlueprint.Targets.RcFlowTail

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


/-- Execute an arbitrary sequence of counted changes to a live, ordinary
cell. The numeric check is independent of the two runtimes. The proof
recovers every import and residual instruction sequence from adaptation. -/
theorem rcPrefix_simulates
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {x : FVarId} {kind : AbiKind} {env : Env}
    {steps : List (Bool × Nat)} {k : LCNF.Code .impure} {code : Wasm.Program}
    {provider : ConcreteExternalImpl} {rt : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {w : RefinementWitness}
    {reserve final : Nat} {l : Location} {c : HeapCell}
    (operand : getLocal context x = .ok (.localGet x, kind))
    (kindOk : kind.refines .tobject = true)
    (lookupObject : lookupValue env x = .ok (.object (.heap l)))
    (envRel : EnvLocalsRelated w (functionBindings sf) env locals)
    (adapted : CodeAdapted context sm sf labels (rcPrefix x steps k) code)
    (found : findCell? rt.heap l = some c)
    (live : c.live = true) (ordinary : c.persistent = false)
    (balance : rcBalance c.rc steps = some final)
    (state : ExecutionState provider rt initial w reserve) :
    ∃ (after : RuntimeState) (next : Wasm.Store Host) (rest : Wasm.Program),
      findCell? after.heap l = some { c with rc := final } ∧
      after.nextLocation = rt.nextLocation ∧
      (∀ y, y ≠ l → findCell? after.heap y = findCell? rt.heap y) ∧
      ExecutionState provider after next w reserve ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap w ∧
      CodeAdapted context sm sf labels k rest ∧
      (∀ externals, ExecSteps externals steps.length
        { program := context.program, control := .code (rcPrefix x steps k), env, runtime := rt }
        { program := context.program, control := .code k, env, runtime := after }) ∧
      ∀ tail Q,
        FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
          after env k rest next locals w tail Q →
        FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
          rt env (rcPrefix x steps k) code initial locals w tail Q := by
  induction steps generalizing rt initial code c with
  | nil =>
    cases Option.some.inj balance
    exact ⟨rt, initial, code, found, rfl, fun _ _ => rfl, state, HeaderCapacityTransport.refl _ _,
      adapted, fun _ => .refl _, fun _ _ wp => wp⟩
  | cons step steps ih =>
    suffices one : ∃ (m : Nat) (mid : RuntimeState) (store : Wasm.Store Host) (suffix : Wasm.Program),
        findCell? mid.heap l = some { c with rc := m } ∧
        mid.nextLocation = rt.nextLocation ∧
        (∀ y, y ≠ l → findCell? mid.heap y = findCell? rt.heap y) ∧
        ExecutionState provider mid store w reserve ∧
        HeaderCapacityTransport initial.host.runtime.heap store.host.runtime.heap w ∧
        FirTalos.Concrete.EffectStepSimulates context sm sf labels module.wasmModule hosts.env rt mid env
          (rcPrefix x (step :: steps) k) (rcPrefix x steps k) code suffix initial store locals w w ∧
        CodeAdapted context sm sf labels (rcPrefix x steps k) suffix ∧
        rcBalance m steps = some final by
      obtain ⟨m, mid, store, suffix, atMid, cursor, same, midState, frame, eff, tailOk, fits⟩ := one
      obtain ⟨after, next, rest, last, lastCursor, others, post, cap, target, source, wp⟩ :=
        ih tailOk atMid live ordinary fits midState
      refine ⟨after, next, rest, last, lastCursor.trans cursor,
        fun y h => (others y h).trans (same y h), post,
        MappedHeaderCapacityTransport.trans frame cap, target, ?_, ?_⟩
      · intro externals
        exact .step (eff.1 externals) (source externals)
      · intro tail Q cont
        exact FirTalos.Concrete.codeWP_effect eff (wp tail Q cont)
    obtain ⟨inc, amount⟩ := step
    cases inc with
    | true =>
      rw [rcBalance] at balance
      split at balance
      · rename_i room
        obtain ⟨mid, changed, atMid, cursor, same⟩ := rcInc_cell found live ordinary amount
        obtain ⟨store, suffix, midState, frame, effect, tailOk⟩ :=
          rcInc_effect spec state envRel lookupObject changed operand kindOk
            (k := rcPrefix x steps k) adapted (rcInc_fits found room)
        exact ⟨_, mid, store, suffix, atMid, cursor, same, midState, frame, effect, tailOk, balance⟩
      · contradiction
    | false =>
      rw [rcBalance] at balance
      split at balance
      · rename_i remains
        obtain ⟨mid, changed, atMid, cursor, same⟩ := rcDec_cell found live ordinary remains
        obtain ⟨store, suffix, midState, frame, effect, tailOk⟩ :=
          rcDec_effect spec state envRel lookupObject changed operand kindOk
            (fields := none) (k := rcPrefix x steps k) adapted
        exact ⟨_, mid, store, suffix, atMid, cursor, same, midState, frame, effect, tailOk, balance⟩
      · contradiction


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
