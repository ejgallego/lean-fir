module

public import FirTalos.HostedClosureFields
public import FirTalos.HostedOperands
public import Fir.Compiler.HeapClosureCall
import all FirTalos.HostedContinuation

/-!
# From an indirect let to its generated closure dispatch

The source suspends the let before consuming the closure. The physical
caller still holds its old locals and operand stack at this point. Invert
the actual compiler and adapter to identify the candidate chain, the two
instructions which bind its result, and the arbitrary continuation.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open private split_program from FirTalos.HostedContinuation

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}

/-- All indices are recovered from the caller. The prefix is a source
suspension. No target instruction has been spent at this boundary. -/
structure ClosureSite (table : ClosureTables) (seed : AddrMap)
    (ctx : Fir.Wasm.Context) (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels : LabelContext) (stack : List Wasm.Value) (outer : Wasm.Program)
    (frames : List StructuredWasmFrame) (sc : Spec.Scope .bits32)
    (d : LCNF.LetDecl .impure) (tail : Spec.Code) (x : FVarId) (raw : Array Spec.Arg)
    (rt : Spec.Runtime .bits32) (saved : List (Spec.Frame .bits32))
    (pending : Spec.State .bits32) (before : StructuredWasmState Host) where
  ty : ImpureType
  loc : Spec.Location
  args : Array (Spec.Value .bits32)
  argCode : List Fir.Wasm.Instruction
  argKinds : Array AbiKind
  resultKind : AbiKind
  candidates : List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction)
  chain : Wasm.Program
  rest : List Fir.Wasm.Instruction
  last : Wasm.Program
  index : Nat
  dest : Nat
  ls : Wasm.Locals
  am : AddrMap
  ptr : Word32
  image : LocalImage am sc (fun _ => True) fn ls
  typed : ImpureType.ofExpr? d.type = some ty
  read : sc.get x = .ok (.object (.heap loc))
  mapped : raw.mapM sc.arg = .ok args
  suspended : pending = ⟨.apply (.object (.heap loc)) args,.bind sc d.fvarId ty tail :: saved,rt⟩
  lowered : letValueKind d = .ok resultKind
  compiled : compileArgs ctx raw = .ok (argCode,argKinds)
  dispatch : compileClosureDispatch ctx d.fvarId x resultKind argCode argKinds =
    compileClosureCandidateChainFrom
      (compileClosureFallback ctx d.fvarId x resultKind argCode argKinds) candidates ++
        [.localGet d.fvarId]
  emitted : instructions source fn labels (compileClosureCandidateChainFrom
    (compileClosureFallback ctx d.fvarId x resultKind argCode argKinds) candidates) = .ok chain
  resultSlot : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest
  continuation : compileCode ctx tail = .ok rest
  adapted : instructions source fn labels rest = .ok last
  control : before.control = .running ls
    (chain ++ .localGet dest :: .localSet dest :: (last ++ outer))
  stackEq : ls.values = stack
  framesEq : before.frames = frames
  extendsSeed : seed.Extends am
  heap : HeapRel table rt.heap before.store.host.runtime.heap am
  budget : WithinCharge before.store.host.runtime.heap rt.heap
  pointer : SpecValueRel am (.word32 ptr) (.object (.heap loc))
  located : findFVar? (fn.params.toList ++ fn.locals.toList) x = some index
  physical : ls.get index = some (.i32 (UInt32.ofNat ptr.value))

variable (site : ClosureSite table seed ctx source fn labels stack outer frames
  sc d tail x raw rt saved pending before)

end FirTalos.HostedSteps
