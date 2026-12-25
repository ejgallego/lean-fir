import FirTalos.Binary.BinaryModel

/-!
Regression for `bugs/FIR-BUG-wasm-none-post-oom-rewind-invariants.md`.
Check the memory bound and recovery after publishing an immediate cache hit.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Lean.Compiler.LCNF

namespace PostOomRewindInvariants

private def par (n : Name) (t : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := borrow }

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

private def arrayMkEmptyDecl : Spec.Decl :=
  { name := `Array.mkEmpty, levelParams := [], type := ImpureType.object
    params := #[par `a ImpureType.erased, par `cap ImpureType.tobject true]
    value := .extern { entries := [.standard `all "lean_mk_empty_array_with_capacity"] }
    inlineAttr? := none }

private def idObjDecl : Spec.Decl :=
  { name := `idObj, levelParams := [], type := ImpureType.tobject
    params := #[par `x ImpureType.tobject]
    value := .code (.return ⟨`x⟩)
    inlineAttr? := none }

private def triggerOomDecl : Spec.Decl :=
  { name := `triggerOom, levelParams := [], type := ImpureType.object
    params := #[par `unused ImpureType.uint32]
    value := .code (
      .let (ld `cap ImpureType.tobject (.lit (.nat (2 ^ 32)))) <|
      .let (ld `arr ImpureType.object (.fap `Array.mkEmpty #[.erased, .fvar ⟨`cap⟩])) <|
      .return ⟨`arr⟩)
    inlineAttr? := none }

private def coldZeroDecl : Spec.Decl :=
  { name := `coldZero, levelParams := [], type := ImpureType.tobject, params := #[]
    value := .code (
      .let (ld `z ImpureType.tobject (.lit (.nat 42))) <|
      .let (ld `r ImpureType.tobject (.fap `idObj #[.fvar ⟨`z⟩])) <|
      .return ⟨`r⟩)
    inlineAttr? := none }

private def readColdZeroDecl : Spec.Decl :=
  { name := `readColdZero, levelParams := [], type := ImpureType.tobject
    params := #[par `u ImpureType.uint32]
    value := .code (
      .let (ld `r ImpureType.tobject (.fap `coldZero #[])) <|
      .return ⟨`r⟩)
    inlineAttr? := none }

def program : ImpureProgram :=
  { decls := #[arrayMkEmptyDecl, idObjDecl, triggerOomDecl, coldZeroDecl, readColdZeroDecl] }

def report : IO Unit := do
  match compileBinaryArtifact program #[`triggerOom, `readColdZero] with
  | .error e => IO.println s!"compile error: {e}"
  | .ok art =>
    match decodeWasmModule art.bytes with
    | .error e => IO.println s!"decode error: {e}"
    | .ok d =>
      let some oomIdx := d.findExport "triggerOom" | IO.println "no triggerOom"; return
      let some coldIdx := d.findExport "readColdZero" | IO.println "no readColdZero"; return
      let some rewindIdx := d.findExport "fir_heap_rewind" | IO.println "no fir_heap_rewind"; return
      let st0 := d.initialStore
      let checkpoint := readFrontier d st0 0
      -- Trigger OOM
      match Wasm.run 50000 d oomIdx st0 [.i32 0] {} with
      | .Trap stOom _ =>
        let memBytes := stOom.mem.pages * wasmPageBytes
        let oobAddr := memBytes + wasmPageBytes
        match Wasm.run 50000 d rewindIdx stOom [.i32 (UInt32.ofNat oobAddr)] {} with
        | .Trap stRejected _ =>
          IO.println s!"oob rejected, mark retained: {readFrontier d stRejected 0 == exhaustedFrontier}"
        | _ => IO.println "unexpected oob rewind result"
        match Wasm.run 50000 d coldIdx stOom [.i32 0] {} with
        | .Success vs stCold =>
          IO.println s!"cold result: {repr vs}, mark retained: {readFrontier d stCold 0 == exhaustedFrontier}"
          match Wasm.run 50000 d rewindIdx stCold [.i32 (UInt32.ofNat checkpoint)] {} with
          | .Success [] stRestored =>
            IO.println s!"checkpoint restored: {readFrontier d stRestored 0 == checkpoint}"
            match Wasm.run 50000 d coldIdx stRestored [.i32 0] {} with
            | .Success vs' stWarm =>
              IO.println s!"warm result: {repr vs'}, frontier unchanged: {readFrontier d stWarm 0 == checkpoint}"
            | _ => IO.println "unexpected warm result"
          | _ => IO.println "unexpected rewind result"
        | _ => IO.println "unexpected cold result"
      | _ => IO.println "unexpected non-trap on triggerOom"

/-- info: oob rejected, mark retained: true
cold result: [Wasm.Value.i32 85], mark retained: true
checkpoint restored: true
warm result: [Wasm.Value.i32 85], frontier unchanged: true -/
#guard_msgs in
#eval report

end PostOomRewindInvariants
