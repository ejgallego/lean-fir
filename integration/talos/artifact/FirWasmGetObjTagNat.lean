import Lean
import Fir.Wasm.Emit.ResidentLinker

open Lean Lean.Elab.Command
open Fir.Wasm.Emit

inductive TagInput where
  | zero
  | heapOne (value : Nat)
  | immediateTwo
  | heapThree (value : Nat)

@[noinline] unsafe def readObjectTag {α : Type} (value : @& α) : Nat :=
  getObjTagNat value

@[noinline] def readConstructorIndex (value : @& TagInput) : Nat :=
  value.ctorIdx

private def entries : Array Name := #[``readObjectTag, ``readConstructorIndex]

private def link (module : Fir.Wasm.Module) : Except Source.CompileError Fir.Wasm.Module := do
  let signatures := module.imports.filterMap fun imported =>
    if imported.declaration? == some `getObjTagNat then some imported.signature else none
  unless signatures == #[
      { params := #[.erased, .tobject], results := #[.tagged] }] do
    let kinds := signatures.map fun signature => (signature.params, signature.results)
    throw (.manifest s!"getObjTagNat import signature drifted: {repr kinds}")
  let policy := ResidentLinker.closedApplicationAvailablePolicy module entries
  let linked ← ResidentLinker.linkModule policy module
  let checked ← ResidentLinker.linkModule { policy with validateEachStep := true } module
  unless linked == checked do
    throw (.manifest "getObjTagNat linking modes disagreed")
  return linked

run_cmd do
  let source ← liftCoreM <| Source.compileEntriesFinalCapturedInternalized entries
    ResidentLinker.closedApplicationRetainedExternalNames
  let artifact ← match ← liftCoreM <|
      Source.compileModuleArtifactWithExports source entries link with
    | .ok artifact => pure artifact
    | .error error => throwError "could not close the getObjTagNat module: {repr error}"
  let path ← liftIO <| IO.getEnv "FIR_GET_OBJ_TAG_NAT_WASM"
  let some path := path | throwError "set FIR_GET_OBJ_TAG_NAT_WASM to a Wasm output path"
  liftIO <| IO.FS.writeBinFile path artifact.bytes

unsafe def main : IO Unit := do
  let constructors : Array TagInput := #[.zero, .heapOne 37, .immediateTwo, .heapThree 37]
  IO.println <| (Json.mkObj [
    ("constructors", toJson (constructors.map fun value => readObjectTag value)),
    ("indices", toJson (constructors.map fun value => readConstructorIndex value)),
    ("largestImmediateNat", toJson (readObjectTag (2147483647 : Nat))),
    ("boxedUInt64", toJson (readObjectTag (37 : UInt64))),
    ("array", toJson (readObjectTag (#[37] : Array Nat))),
    ("string", toJson (readObjectTag "tag")),
    ("bigNat", toJson (readObjectTag ((2 : Nat) ^ 80))),
    ("bigInt", toJson (readObjectTag (-((2 : Int) ^ 80))))]).compress
