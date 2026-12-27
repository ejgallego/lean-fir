import Fir.Wasm.Emit.ResidentReferenceCount
import Fir.Wasm.Emit.Binary

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime

namespace ClosureTakeInventory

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

/-- Execute the two consecutive standalone steps with validation enabled.
No intervening pass may be needed to repair the import list. -/
def linked (kind : AbiKind) : Except String Fir.Wasm.Module := do
  let m := fixture kind
  let r ← (internalizeClosureMatches m).mapError fun e => reprStr e
  if r.runtimeOperations != collectRuntimeOps r.functions then
    throw "runtime operations disagree with helper code"
  let out ← (ResidentReferenceCount.internalizeIncrements r).mapError fun e => reprStr e
  unless out.imports.isEmpty do throw "unresolved function import"
  return out

def inventoryResult (kind : AbiKind) (expected : Array RuntimeOp) : Bool :=
  match internalizeClosureMatches (fixture kind), linked kind with
  | .ok r, .ok _ => r.runtimeOperations == expected
  | _, _ => false

#guard inventoryResult .object #[.inc 1 true]
#guard inventoryResult .erased #[.inc 1 true]
#guard inventoryResult .uint32 #[]

end ClosureTakeInventory

def main : IO Unit := do
  IO.FS.createDirAll ".deps/closure-take"
  for (kind, name) in [(AbiKind.object, "object"), (.erased, "erased"), (.uint32, "scalar")] do
    let m ← IO.ofExcept (ClosureTakeInventory.linked kind)
    let bytes ← IO.ofExcept ((Fir.Wasm.Emit.encode m).mapError fun e => reprStr e)
    IO.FS.writeBinFile s!".deps/closure-take/{name}.wasm" bytes
