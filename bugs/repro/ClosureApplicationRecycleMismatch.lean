import FirTalos.ConcreteResolver
import Fir.Wasm.Emit.ResidentRuntime

/-!
Regression check for `bugs/FIR-BUG-wasm-none-closure-application-recycle-mismatch.md`. The emitted code gives the
block of an applied exclusive closure to `fir_heap_recycle` when the allocator is present. The reusing host must list
the same block. Before the fix `FirTalos.Concrete.reuseStep?` was `none` for `.closureMatches` and `.closureProj`.
-/

open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit FirTalos.Concrete

namespace ClosureApplicationRecycleMismatch

private def callsName (target : Lean.Name) : List Fir.Wasm.Instruction → Bool
  | [] => false
  | .call (.declaration n) :: rest => (n == target) || callsName target rest
  | .block _ body :: rest => callsName target body || callsName target rest
  | .loop _ body :: rest => callsName target body || callsName target rest
  | .ifElse t e :: rest => callsName target t || callsName target e || callsName target rest
  | _ :: rest => callsName target rest

theorem reuseStep_closureMatches (f : Lean.Name) (arity fixed : Nat) :
    reuseStep? (.closureMatches f arity fixed) = some (closureMatchesReuse f arity fixed) := rfl

theorem reuseStep_closureProj (f : Lean.Name) (arity fixed idx : Nat) (k : AbiKind) :
    reuseStep? (.closureProj f arity fixed idx k) = some (closureProjReuse f arity fixed idx k) := rfl

/-- Apply a fresh closure `f` with one capture on the reusing host. The result says after the match, and again after
the projection if there is one, whether the block of the closure is released. -/
private def released (kind : AbiKind) : Except ConcreteError (List Bool) := do
  let dispatch : ClosureDispatchTable := #[`f]
  let descriptors : ClosureDescriptorTable := #[#[kind]]
  let (heap, closure) ← allocateClosure MemoryState.initial dispatch descriptors `f 2 #[kind] #[.word32 Word32.zero]
  let host : Host := { closureDispatch := dispatch, closureDescriptors := descriptors }
  let store : Wasm.Store Host :=
    { ({ funcs := [] } : Wasm.Module).initialStore (α := Host) with host := { host with runtime := { host.runtime with heap } } }
  let listed (store : Wasm.Store Host) : Bool := store.host.runtime.heap.released.any (·.address == closure)
  match closureMatchesReuse `f 2 1 store [objectArg closure] with
  | .Return [.i32 1] store =>
    if store.host.closureRemaining = 0 then return [listed store]
    match closureProjReuse `f 2 1 0 .tobject store [objectArg closure] with
    | .Return _ last => return [listed store, listed last]
    | _ => return []
  | _ => return []

-- With a projection to come the block is released after it, and with an erased capture only at the match.
#guard match released .tobject with | .ok [false, true] => true | _ => false
#guard match released .erased with | .ok [true] => true | _ => false

private def recyclerStub : Fir.Wasm.Function := {
  name := ResidentAllocator.recycleName
  params := #[(⟨`p⟩, .uint32)]
  results := #[]
  locals := #[]
  body := [.ret] }

private def sampleModule : Fir.Wasm.Module :=
  let op : RuntimeOp := .closureProj `f 2 1 0 .tobject
  { functions := #[recyclerStub]
    imports := #[{ moduleName := "fir_runtime", itemName := "proj", key := .runtime op,
                   signature := { params := #[.object], results := #[.tobject] } }]
    exports := #[]
    initializers := #[]
    runtimeOperations := #[op] }

#guard match ResidentRuntime.internalizeClosureProjections sampleModule false with
  | .ok linked => linked.functions.any fun fn => callsName ResidentAllocator.recycleName fn.body
  | .error _ => false

end ClosureApplicationRecycleMismatch
