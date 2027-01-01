module

public import FirTalos.HostedClosureExhaustion
public import Fir.Compiler.HeapClosureCall
import all Fir.Compiler.HeapClosureCall

/-!
# Partial applications from arbitrary related heaps

The heap relation does not bound the caller's initial cursor by the source
allocation charge. Split on actual available space. Use the charge only to
exclude an observed failure when the caller supplies headroom.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open FirTalos.Concrete (representedKind)
open private count_cases from Fir.Compiler.HeapClosureCall

variable {m : AddrMap} {h : Spec.Heap .bits32} {f : Name} {arity fixed : Nat}
  {ks : Array AbiKind} {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue}
  {source : Fir.Wasm.Module} {target : AdaptedModule} {spell : Name → String}
  {hosts : FirTalos.Concrete.ResolvedHosts} {store : Wasm.Store Host}
  {args : List Wasm.Value} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome}
  {ls : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
  {start : StructuredWasmState Host} {callId n : Nat} {kind : AbiKind}

end FirTalos.HostedSteps
