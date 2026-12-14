import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.ApplyEntryCells

/-! The source invariant names the actual environments, the saved frame and
one heap cell. At a count operation the remaining list accounts for the live
reference count. No part of the predicate requires a future machine step. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

structure Invocation where
  /-- Select the captured argument when true and the supplied argument otherwise. -/
  first : Bool
  /-- Count operations between creation and application, in execution order. -/
  steps : List (Bool × Nat)
  /-- Tagged payload captured by the closure. -/
  a : UInt64
  /-- Tagged payload supplied at the call. -/
  b : UInt64
  /-- Reference count immediately before transfer. -/
  owners : Nat
  /-- Every intermediate count stays positive and fits the heap header. -/
  balanced : rcBalance 1 steps = some owners

namespace Invocation

variable (q : Invocation)

def source := program q.first q.steps
def callerContext : Fir.Wasm.Context :=
  { program := q.source
    localKinds := (entryRow q.steps).params.toList ++ (entryRow q.steps).locals.toList
    cachedDeclarations := #[] }

def left : Value := .object (.tagged q.a)
def right : Value := .object (.tagged q.b)
def answer : Value := if q.first then q.left else q.right
def args : Array Value := #[q.left, q.right]
def start : MachineState := initialState q.source `main q.args

def parameters : Env := bind (bind [] u q.left) p q.right
def callerEnv : Env := bind q.parameters c (.object (.heap 0))
def calleeEnv : Env := bind (bind [] x q.left) y q.right
def saved : Frame := .bind r (.return r) q.callerEnv []

def liveHeap (n : Nat) : RuntimeState :=
  { heap := [(0, { semanticClosureCell `project 2 #[q.left] with rc := n })]
    nextLocation := 1 }

def consumed : RuntimeState :=
  { heap := [(0, { semanticClosureCell `project 2 #[q.left] with
      rc := q.owners - 1, live := decide (1 < q.owners) })]
    nextLocation := 1 }

def initialBody : MachineState :=
  { program := q.source, control := .code (body q.steps), env := q.parameters }

def counted (n : Nat) (rest : List (Bool × Nat)) : MachineState :=
  { program := q.source, env := q.callerEnv, runtime := q.liveHeap n
    control := .code (rcPrefix c rest (.let applyPair (.return r))) }

def pending : MachineState :=
  { program := q.source, env := q.callerEnv, runtime := q.liveHeap q.owners
    control := .invokeValue (.object (.heap 0)) #[q.right], frames := [q.saved] }

def inside : MachineState :=
  { program := q.source, env := q.calleeEnv, runtime := q.consumed
    control := .code (.return (if q.first then x else y)), frames := [q.saved] }

def yielded : MachineState := { q.inside with control := .yielded q.answer }

def resumed : MachineState :=
  { program := q.source, env := bind q.callerEnv r q.answer, runtime := q.consumed
    control := .code (.return r) }

def finished : MachineState := { q.resumed with control := .yielded q.answer }

/-- States after allocating the closure, including the complete caller
continuation during transfer and the terminal yield. -/
inductive Residual : MachineState → Prop where
  /-- The remaining count operations still produce the agreed final count. -/
  | counts (n : Nat) (rest : List (Bool × Nat))
      (positive : 0 < n) (fits : n < UInt32.size)
      (remaining : rcBalance n rest = some q.owners) : Residual (q.counted n rest)
  /-- The caller has saved its continuation and requested application. -/
  | pending : Residual q.pending
  /-- The callee owns the arguments after transfer. -/
  | inside : Residual q.inside
  /-- The callee has produced the selected argument. -/
  | yielded : Residual q.yielded
  /-- The caller has bound the result and will return it. -/
  | resumed : Residual q.resumed
  /-- The caller has yielded the final answer. -/
  | finished : Residual q.finished

end Invocation
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
