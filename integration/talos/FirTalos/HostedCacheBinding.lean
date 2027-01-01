module

public import FirTalos.HostedCacheGuard
public import FirTalos.HostedCacheCall

/-!
# Resuming the code image after a cache load

The value slot may change on a miss, so the new store need not be a
heap-only update. Preserve the heap, world and trace separately and prove
the destination local is written by the adapted instruction.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {event : ConcreteExternalEvent → Observed → Prop}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module}
  {env : Wasm.HostEnv Host} {time slot cost : Nat} {name evaluator : Name} {kind : AbiKind}
  {rt next : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ScalarType}
  {saved : List (Spec.Frame .bits32)} {s : Spec.ScalarValue .bits32}
  {c : ConcreteValue} {store out : Wasm.Store Host} {m : AddrMap}

/-- Contract of the guard alone, up to the local assignment or export
return. Its instantiations resolve the imported call on the miss branch. -/
def CacheLoad (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (wm : Wasm.Module) (env : Wasm.HostEnv Host) (source : Fir.Wasm.Module)
    (name evaluator : Name) (slot : Nat) (kind : AbiKind) (store out : Wasm.Store Host)
    (c : ConcreteValue) (cost : Nat) : Prop :=
  ∀ {evalId setId : Nat}, callIndex? source (.declaration evaluator) = some evalId →
    callIndex? source (.runtime (.cacheSet name kind)) = some setId →
    ∀ {start time ls rest frames},
      atTime (returnMachine cache trap wm env) start time =
        .inr ⟨store, .running ls (cacheGuardProgram slot evalId setId ++ rest), frames⟩ →
      atTime (returnMachine cache trap wm env) start (time + cost) =
        .inr ⟨out, .running {ls with values := physicalOfLane c.toLaneValue :: ls.values}
          rest, frames⟩

theorem scalarCacheLane (val : SpecValueRel m c (.scalar s)) :
    (scalarKind s.type).abiKind.valueType = c.toLaneValue.valueType ∧
    (scalarKind s.type).abiKind.isScalar = true := by
  cases val <;> exact ⟨rfl,rfl⟩

end FirTalos.HostedSteps
