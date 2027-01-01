module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.HeapClosureCall
public import FirTalos.HostedReturn
import all FirTalos.HostedContinuation

/-!
# Capture loads in a hosted closure branch

The matcher has already consumed the closure. The projection instructions
use the saved application even if the header is no longer live. The stack
contains the capture words in reverse order below the new arguments.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation

variable {m : AddrMap} {ks params : Array AbiKind} {xs : Array (Spec.Value .bits32)}
  {lanes : Array LaneValue} {a : Word32} {arity : Nat} {decl : Spec.Decl}
  {x : FVarId} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {ls : Wasm.Locals} {store : Wasm.Store Host}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time index : Nat} {frames : List StructuredWasmFrame}
  {program rest : Wasm.Program}

/-- The stored capture descriptor must refine the kind used by the generated
projection. A represented parameter always uses a load and an import. -/
def ProjectionKinds (ks params : Array AbiKind) : Prop :=
  ∀ (i : Nat) (k : AbiKind), ks[i]? = some k → ∃ p : AbiKind, params[i]? = some p ∧ p ≠ .erased ∧
    k.refines (closureProjectionKind p) = true

theorem ProjectionKinds.kept (fit : ProjectionKinds ks params) {i : Nat} {k : AbiKind} (atKind : ks[i]? = some k) :
    k ≠ .erased := by
  rintro rfl
  obtain ⟨p, _, kept, refines⟩ := fit i _ atKind
  cases p <;> first | exact kept rfl | cases refines

theorem captureWords (caps : Captures m ks xs lanes) (kept : ∀ (i : Nat) k, ks[i]? = some k → k ≠ .erased) :
    ∃ fields : List Word32, lanes = (fields.map LaneValue.word32).toArray ∧
      TraceRel (SpecValueRel m) (fields.map ConcreteValue.word32).toArray xs := by
  let read : LaneValue → Word32 := fun v => match v with
    | .word32 w => w
    | _ => .zero
  let fields := lanes.toList.map read
  have point : ∀ i (hi : i < lanes.size) (hx : i < xs.size),
      lanes[i] = .word32 (read lanes[i]) ∧
      SpecValueRel m (.word32 (read lanes[i])) xs[i] := by
    intro i hi hx
    obtain ⟨_, w, atLane, rel⟩ := caps.slot i _ _
      (Array.getElem?_eq_getElem (by rw [caps.count]; exact hx))
      (Array.getElem?_eq_getElem hx)
    rw [Array.getElem?_eq_getElem hi] at atLane
    rw [Option.some.inj atLane]
    exact ⟨rfl, (rel.kept (kept i _ (Array.getElem?_eq_getElem (by rw [caps.count]; exact hx)))).toValueRel⟩
  refine ⟨fields, Array.ext (by simp [fields]) ?_, by simp [fields, caps.size], ?_⟩
  · intro i hi _
    simpa [fields] using (point i hi (caps.size ▸ hi)).1
  · intro i _ hx
    simpa [fields] using (point i (by rw [caps.size]; exact hx) hx).2

end FirTalos.HostedSteps
