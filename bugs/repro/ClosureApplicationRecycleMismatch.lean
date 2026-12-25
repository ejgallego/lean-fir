import FirTalos.ConcreteResolver
import Fir.Wasm.Emit.ResidentRuntime

/-!
Reproduces `bugs/FIR-BUG-wasm-none-closure-application-recycle-mismatch.md`:
`FirTalos.Concrete.reuseStep?` returns `none` for `.closureMatches` and
`.closureProj`, whereas `ResidentRuntime.internalizeClosureProjections` emits
calls to `fir_heap_recycle` when the allocator is present.
-/

open Fir.Wasm Fir.Wasm.Emit FirTalos.Concrete

namespace ClosureApplicationRecycleMismatch

private def callsName (target : Lean.Name) : List Fir.Wasm.Instruction → Bool
  | [] => false
  | .call (.declaration n) :: rest => (n == target) || callsName target rest
  | .block _ body :: rest => callsName target body || callsName target rest
  | .loop _ body :: rest => callsName target body || callsName target rest
  | .ifElse t e :: rest => callsName target t || callsName target e || callsName target rest
  | _ :: rest => callsName target rest

theorem reuseStep_closureMatches_none (f : Lean.Name) (arity fixed : Nat) :
    reuseStep? (.closureMatches f arity fixed) = none := rfl

theorem reuseStep_closureProj_none (f : Lean.Name) (arity fixed idx : Nat) (k : AbiKind) :
    reuseStep? (.closureProj f arity fixed idx k) = none := rfl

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
