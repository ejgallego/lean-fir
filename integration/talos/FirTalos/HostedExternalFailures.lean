module

public import FirTalos.HostedExternalSource
public import FirTalos.HostedExternalReplies

/-!
# External refusal and panic at a compiled call

The source call is reached by the compiler's actual `.fap` suspension. The
target call is an arbitrary reached import call selected by the real resolver.
`OracleRel` connects their replies; target trap classification remains under
the explicit service law.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open scoped Fir.LeanIR.Spec.RC

variable {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
  {sourceOracle : Spec.ExternalOracle .bits32} {oracle : TargetOracle}
  {HeapRel : HeapRelation} {state : Spec.State .bits32}
  {scope : Spec.Scope .bits32} {decl : LCNF.LetDecl .impure}
  {tail : Spec.Code} {ty : ImpureType} {function : Name}
  {rawArgs : Array (LCNF.Arg .impure)} {values : Array (Spec.Value .bits32)}
  {q : Spec.Request .bits32}
  {am : AddrMap} {store : Wasm.Store Host}
  {target : AdaptedModule} {source : Fir.Wasm.Module}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {sourceImport : Fir.Wasm.Import} {declaration : Name} {types : ExternalTypes}
  {resultKind : AbiKind} {index : Nat}
  {locals : Wasm.Locals} {physicalArgs below : List Wasm.Value}
  {concreteArgs : List LaneValue} {rest : Wasm.Program}
  {targetFrames : List StructuredWasmFrame}
  {start : StructuredWasmState Host} {time : Nat}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}

end FirTalos.HostedSteps
