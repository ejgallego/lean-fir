import Fir.Wasm.Emit.ResidentReferenceCount
import Fir.Wasm.Emit.Binary

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime

def op : RuntimeOp := .closureMatches `f 2 1

def fixture (kind : AbiKind) : Fir.Wasm.Module :=
  let p : Lean.FVarId := ⟨`p⟩
  let f : Function := {
    name := `matchClosure
    params := #[(p, .tobject)]
    locals := #[]
    results := #[.uint32]
    body := [.localGet p, .call (.runtime op), .ret] }
  { imports := #[op].mapIdx runtimeImport
    functions := #[f]
    exports := #[f.name]
    initializers := #[]
    runtimeOperations := #[op]
    closureDispatch := #[`f]
    closureDescriptors := #[#[kind]]
    globals := #[{ kind := .tobject, init := .i32 0 }, { kind := .uint32, init := .i32 0 }] }

def inventoryResult (kind : AbiKind) : Bool :=
  let m := fixture kind
  match validateModule m, internalizeClosureMatches m with
  | .ok (), .error (.invalidOutput .runtimeOperationOrder) =>
    match internalizeClosureMatches m false with
    | .ok r =>
        r.runtimeOperations.isEmpty && collectRuntimeOps r.functions == #[.inc 1 true]
    | .error _ => false
  | _, _ => false

#guard inventoryResult .object
#guard !inventoryResult .erased
#guard !inventoryResult .uint32
