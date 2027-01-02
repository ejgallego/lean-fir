module

public import FirTalos.HostedPanicCall
public import FirTalos.HostedExternalAdvance

/-!
# A returning hosted panicCore call

The reporter operates on the borrowed default and the consumed message.
Its law concerns a particular request and runtime. A raw event carries
addresses, so the same event in two heaps need not denote the same string.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open scoped Fir.LeanIR.Spec.RC

/-- At this invocation the concrete service returns argument 1, reports
the pre-release string at argument 2 and implements the source heap effect.
The returned heap is constrained by the source retain and release below. -/
structure PanicCoreServiceLaw (services : HostServices) (oracle : TargetOracle)
    (request : ConcreteExternalRequest) (rt : ConcreteRuntimeState)
    (tables : ClosureTables) (am : AddrMap) (defaultArg : ConcreteValue)
    (message : String) (sourceHeap : Spec.Heap .bits32) : Prop where
  args : ∃ ptr, request.args = #[.word32 Word32.zero,defaultArg.toLaneValue,.word32 ptr] ∧
    readStringPayload rt.heap ptr = .ok (stringUtf8Bytes message)
  reply : ∃ mem am',
    (services.externals oracle).call request rt =
      .ok {value := defaultArg.toLaneValue,heap := mem,world := rt.world} ∧
    am.Extends am' ∧ HeapRel tables sourceHeap mem am' ∧ WithinCharge mem sourceHeap
  report : services.observe oracle (request.event rt.heap rt.world defaultArg.toLaneValue rt.world) =
    some (.report message)

variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {outer : Wasm.Program} {frames : List StructuredWasmFrame}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {time n : Nat} {entry : Name}
  {sc : Spec.Scope .bits32} {tail : Spec.Code} {d : LCNF.LetDecl .impure}
  {args : Array Spec.Arg} {st : Spec.State .bits32}
  {sourceImport : Fir.Wasm.Import} {types : ExternalTypes} {kind : AbiKind}
  {input : SourceInput} {src : Spec.ExternalOracle .bits32} {oracle : TargetOracle}
  {services : HostServices} {spell : Name → String}

  {decl : Spec.Decl} {attr : ExternAttrData} {env : Spec.Env .bits32}
  {v msg : Spec.Value .bits32} {ty : ImpureType} {message : String}
  {first inst text : Spec.Param} {loc : Spec.Location} {cell : Spec.HeapCell .bits32}
  {retained h : Spec.Heap .bits32} {c : ConcreteValue}
  {xs : Array (Spec.ObservableValue .bits32)} {r : Spec.ObservableValue .bits32}

end FirTalos.HostedSteps
