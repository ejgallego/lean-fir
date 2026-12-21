import Fir.Wasm.Emit.Examples
open Lean.Compiler Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples Fir.Wasm

/-!
Two independent checks of `isShared` at a source and Wasm boundary.
These are hand-built supported programs. Each source run releases the whole
local heap. The Wasm comparison observes the return value only.
-/

private def objectOrTag := LCNF.ImpureType.tobject
private def inspectBody : LCNF.Code .impure :=
  .let (letDecl r u8Type (.isShared x)) <|
  .dec x 1 true false none <|
  .let (letDecl z objectOrTag (.box u8Type r)) <| .return z

-- The competing declaration makes the two dispatch tables different.
private def ownership (shared : Bool) : Fir.LeanIR.ImpureProgram :=
  let finish : LCNF.Code .impure := .let (letDecl s u8Type (.unbox r)) <| .return s
  let call : LCNF.Code .impure := .let (letDecl r objectOrTag (.fvar c #[.erased])) <|
    if shared then .dec c 1 false false none finish else finish
  let body : LCNF.Code .impure := .let (letDecl p objectOrTag (.box u64Type u)) <|
    .let (letDecl c objType (.pap `inspectFlag #[.fvar p])) <|
    if shared then .inc c 1 false false call else call
  ⟨#[decl `other #[param x objectOrTag, param y LCNF.ImpureType.erased] objectOrTag (.code (.return x)),
      decl `inspectFlag #[param x objectOrTag, param y LCNF.ImpureType.erased] objectOrTag (.code inspectBody),
      decl `main #[param u u64Type] u8Type (.code body)]⟩

set_option maxHeartbeats 2000000 in
example (shared : Bool) : WasmSupported (ownership shared) := by
  cases shared <;> unfold WasmSupported <;> cbv

private def wasBoxed (kind : Lean.Expr) : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[param s kind] u8Type (.code <|
      .let (letDecl p objectOrTag (.box kind s)) <|
      .let (letDecl r u8Type (.isShared p)) <|
      .dec p 1 true false none (.return r))] }

example : WasmSupported (wasBoxed usizeType) := by unfold WasmSupported; cbv
example : WasmSupported (wasBoxed u64Type) := by unfold WasmSupported; cbv

private def check (name : String) (prog : Fir.LeanIR.ImpureProgram) (input : Value)
    (expected : UInt8) (dest : System.FilePath) : IO Unit := do
  let args := #[input]
  let .done obs := runProgram 48 rejectExternals prog `main args | throw (IO.userError "timeout")
  unless obs.outcome == .returned (.scalar (.uint8 expected)) do throw (IO.userError "source answer")
  unless obs.heap.all (fun (_,cell) => !cell.live && cell.rc == 0) do throw (IO.userError "leaked")
  for filtered in [false, true] do
    let id := name ++ if filtered then "-filtered" else "-all"
    let roots := if name == "direct" || name == "retained" then #[`inspectFlag] else #[]
    let .ok sm := if filtered then lowerSupportedWithClosureTargets prog roots else lowerSupported prog
      | throw (IO.userError "lowering")
    let .ok bytes := Emit.encode sm | throw (IO.userError "encoding")
    let .ok desc := Emit.Manifest.artifactJson id `main `main sm args | throw (IO.userError "manifest")
    IO.FS.writeBinFile (dest / (id ++ ".wasm")) bytes
    IO.FS.writeFile (dest / (id ++ ".json")) desc.compress
    IO.FS.writeFile (dest / (id ++ ".expected")) (toString expected)

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected a directory for the generated cases")
  let o := System.FilePath.mk out
  IO.FS.createDirAll o
  check "direct" (ownership false) (.scalar (.uint64 41)) 0 o
  check "retained" (ownership true) (.scalar (.uint64 41)) 1 o
  check "uint64" (wasBoxed u64Type) (.scalar (.uint64 41)) 0 o
  check "usize" (wasBoxed usizeType) (.usize 41) 0 o
