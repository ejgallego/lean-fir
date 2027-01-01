import Fir.Compiler.Contract
import Fir.LeanIR.Spec

/-!
Regression test for the fixed bug that freed 32-byte (0-payload) blocks were not reused by the
resident Wasm allocator (`Fir.Wasm.Emit.ResidentAllocator.recycleFunction`).

Emits a closed `.wasm` module to `.deps/tmp/freed-32-byte-block-leak.wasm`
containing five tail-recursive loop entries:
- `arrayEmptyGrowDrop`: allocates `Array.emptyWithCapacity 0` (32 bytes), grows
  it via `Array.push` (40 bytes; retires the 32-byte block via
  `retireTransferredArray` -> `fir_heap_recycle`), and drops the 40-byte array.
- `arrayEmptyDropOnly`: allocates `Array.emptyWithCapacity 0` (32 bytes) and
  immediately drops it via `fir_dec_once` -> `fir_heap_recycle`.
- `stringEmptyGrowDrop`: allocates literal `""` (32 bytes), grows it via
  `String.push` (40 bytes; drops the 32-byte block via `fir_dec_once` ->
  `fir_heap_recycle`), and drops the 40-byte string.
- `byteArrayEmptyGrowDrop`: allocates `ByteArray.emptyWithCapacity 0` (32 bytes),
  grows it via `ByteArray.push` (40 bytes; retires the 32-byte block via
  `fir_heap_recycle`), and drops the 40-byte byte array.
- `arrayCap1PushDrop` (control): allocates `Array.emptyWithCapacity 1` (40 bytes),
  pushes in place (stays 40 bytes), and drops the 40-byte block (reused every
  round).

Usage:
  export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
  LEAN_NUM_THREADS=2 lake env lean --run bugs/repro/Freed32ByteBlockLeak.lean
  node bugs/repro/freed-32-byte-block-leak.mjs
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Compiler.Contract
open Lean.Compiler.LCNF.ImpureType (erased object tobject uint8 uint32)

namespace Freed32ByteBlockLeak

private def v (n : Name) : FVarId := ⟨n⟩
private def par (n : Name) (t : Expr) (borrow := false) : LCNF.Param .impure :=
  ⟨v n, n, t, borrow⟩
private def ld (n : Name) (t : Expr) (e : LCNF.LetValue .impure) : LCNF.LetDecl .impure :=
  ⟨v n, n, t, e⟩
private def externDecl (n : Name) (ps : Array (LCNF.Param .impure)) (t : Expr) :
    LCNF.Decl .impure :=
  { name := n, levelParams := [], type := t, params := ps,
    inlineAttr? := none, value := .extern ⟨[]⟩ }
private def fnDecl (n : Name) (ps : Array (LCNF.Param .impure)) (t : Expr)
    (k : LCNF.Code .impure) : LCNF.Decl .impure :=
  { name := n, levelParams := [], type := t, params := ps,
    inlineAttr? := none, value := .code k }

private def boolFalse : LCNF.CtorInfo := ⟨`Bool.false, 0, 0, 0, 0⟩
private def boolTrue : LCNF.CtorInfo := ⟨`Bool.true, 1, 0, 0, 0⟩

private def externDecls : Array (LCNF.Decl .impure) := #[
  externDecl `UInt32.decLt #[par `a uint32, par `b uint32] uint8,
  externDecl `UInt32.sub #[par `a uint32, par `b uint32] uint32,
  externDecl `Array.emptyWithCapacity #[par `α erased, par `c tobject true] object,
  externDecl `Array.push #[par `α erased, par `xs object, par `x tobject] object,
  externDecl `String.push #[par `s object, par `c uint32] object,
  externDecl `ByteArray.emptyWithCapacity #[par `c tobject true] object,
  externDecl `ByteArray.push #[par `b object, par `x uint8] object]

/-- Wrap a single-round body into a self-tail-recursive countdown loop
`fn (n : uint32) : uint32`. -/
private def countdownLoop (name : Name) (roundBody : LCNF.Code .impure → LCNF.Code .impure) :
    LCNF.Decl .impure :=
  let step : LCNF.Code .impure :=
    .let (ld `one uint32 (.lit (.uint32 1))) <|
    .let (ld `next uint32 (.fap `UInt32.sub #[.fvar (v `n), .fvar (v `one)])) <|
    .let (ld `res uint32 (.fap name #[.fvar (v `next)])) <|
    .return (v `res)
  let body : LCNF.Code .impure :=
    .let (ld `zero32 uint32 (.lit (.uint32 0))) <|
    .let (ld `more uint8 (.fap `UInt32.decLt #[.fvar (v `zero32), .fvar (v `n)])) <|
    .cases ⟨`Bool, uint32, v `more, #[
      .ctorAlt boolFalse (.return (v `zero32)),
      .ctorAlt boolTrue (roundBody step)]⟩
  fnDecl name #[par `n uint32] uint32 body

/-- Allocates a 32-byte empty Array, grows it via `Array.push` (retiring the
32-byte block and allocating a 40-byte block), and drops the 40-byte block. -/
private def arrayEmptyGrowDropDecl : LCNF.Decl .impure :=
  countdownLoop `arrayEmptyGrowDrop fun cont =>
    .let (ld `cap0 tobject (.lit (.nat 0))) <|
    .let (ld `elem tobject (.lit (.nat 42))) <|
    .let (ld `empty object (.fap `Array.emptyWithCapacity #[.erased, .fvar (v `cap0)])) <|
    .let (ld `grown object (.fap `Array.push #[.erased, .fvar (v `empty), .fvar (v `elem)])) <|
    .dec (v `grown) 1 false false none cont

/-- Allocates a 32-byte empty Array and immediately drops it via `fir_dec_once`. -/
private def arrayEmptyDropOnlyDecl : LCNF.Decl .impure :=
  countdownLoop `arrayEmptyDropOnly fun cont =>
    .let (ld `cap0 tobject (.lit (.nat 0))) <|
    .let (ld `empty object (.fap `Array.emptyWithCapacity #[.erased, .fvar (v `cap0)])) <|
    .dec (v `empty) 1 false false none cont

/-- Allocates a 32-byte empty String (`""`), grows it via `String.push`
(releasing the 32-byte block and allocating a 40-byte block), and drops the
40-byte block. -/
private def stringEmptyGrowDropDecl : LCNF.Decl .impure :=
  countdownLoop `stringEmptyGrowDrop fun cont =>
    .let (ld `empty object (.lit (.str ""))) <|
    .let (ld `ch uint32 (.lit (.uint32 97))) <|
    .let (ld `grown object (.fap `String.push #[.fvar (v `empty), .fvar (v `ch)])) <|
    .dec (v `grown) 1 false false none cont

/-- Allocates a 32-byte empty ByteArray, grows it via `ByteArray.push` (retiring
the 32-byte block and allocating a 40-byte block), and drops the 40-byte block. -/
private def byteArrayEmptyGrowDropDecl : LCNF.Decl .impure :=
  countdownLoop `byteArrayEmptyGrowDrop fun cont =>
    .let (ld `cap0 tobject (.lit (.nat 0))) <|
    .let (ld `byteVal uint8 (.lit (.uint8 42))) <|
    .let (ld `empty object (.fap `ByteArray.emptyWithCapacity #[.fvar (v `cap0)])) <|
    .let (ld `grown object (.fap `ByteArray.push #[.fvar (v `empty), .fvar (v `byteVal)])) <|
    .dec (v `grown) 1 false false none cont

/-- Control: allocates a 40-byte Array (`capacity = 1`), pushes in place (stays
40 bytes), and drops the 40-byte block, which is reused on every subsequent round. -/
private def arrayCap1PushDropDecl : LCNF.Decl .impure :=
  countdownLoop `arrayCap1PushDrop fun cont =>
    .let (ld `cap1 tobject (.lit (.nat 1))) <|
    .let (ld `elem tobject (.lit (.nat 42))) <|
    .let (ld `arr object (.fap `Array.emptyWithCapacity #[.erased, .fvar (v `cap1)])) <|
    .let (ld `grown object (.fap `Array.push #[.erased, .fvar (v `arr), .fvar (v `elem)])) <|
    .dec (v `grown) 1 false false none cont

def entries : Array Name := #[
  `arrayEmptyGrowDrop,
  `arrayEmptyDropOnly,
  `stringEmptyGrowDrop,
  `byteArrayEmptyGrowDrop,
  `arrayCap1PushDrop]

def program : ImpureProgram :=
  ⟨externDecls ++ #[
    arrayEmptyGrowDropDecl,
    arrayEmptyDropOnlyDecl,
    stringEmptyGrowDropDecl,
    byteArrayEmptyGrowDropDecl,
    arrayCap1PushDropDecl]⟩

def specModule : Spec.Module :=
  Spec.Module.ofProgram program fun _ => { publicIO := false }

def run : IO Unit := do
  for entry in entries do
    match Spec.checkTier1Ownership .bits32 specModule entry with
    | .ok _ => pure ()
    | .error err =>
        throw (IO.userError s!"ownership check failed for {entry}: {repr err}")
  unless supportedProgram program do
    throw (IO.userError "program rejected by supportedProgram")
  let art ← match compileBinaryArtifact program entries with
    | .ok art => pure art
    | .error err => throw (IO.userError s!"compileBinaryArtifact failed: {err}")
  unless art.linked.imports.isEmpty && art.linked.runtimeOperations.isEmpty &&
      (validateModule art.linked).isOk do
    throw (IO.userError "compiled binary artifact failed closed module validation")
  IO.FS.createDirAll ".deps/tmp"
  let outPath : System.FilePath := ".deps/tmp/freed-32-byte-block-leak.wasm"
  IO.FS.writeBinFile outPath art.bytes
  IO.println s!"Wrote {outPath} ({art.bytes.size} bytes), entries={entries.toList}"

end Freed32ByteBlockLeak

def main : IO Unit := Freed32ByteBlockLeak.run
