import FirTalos.Binary.BinaryModel

/-!
Regression test for `bugs/FIR-BUG-wasm-none-bytearray-copyslice-overlap-and-indices.md`:
1. `b.copySlice 0 b 1 3 true` on `#[1,2,3,4]` (cap 8) returns `[1,1,2,3]`.
2. `ByteArray.copySlice empty (2^32) empty 0 0 false` returns empty `ByteArray`
   cleanly without trapping (and releases the owned heap `Nat` offset).
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Lean.Compiler.LCNF

namespace ByteArrayCopySliceOverlapAndIndices

private def par (n : Name) (t : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := borrow }

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

private def baEmptyDecl : Spec.Decl :=
  { name := `ByteArray.emptyWithCapacity, levelParams := [], type := ImpureType.object
    params := #[par `c ImpureType.tobject true]
    value := .extern { entries := [.standard `all "lean_mk_empty_byte_array"] }
    inlineAttr? := none }

private def baPushDecl : Spec.Decl :=
  { name := `ByteArray.push, levelParams := [], type := ImpureType.object
    params := #[par `b ImpureType.object, par `v ImpureType.uint8]
    value := .extern { entries := [.standard `all "lean_byte_array_push"] }
    inlineAttr? := none }

private def baGetDecl : Spec.Decl :=
  { name := `ByteArray.get, levelParams := [], type := ImpureType.uint8
    params := #[par `b ImpureType.object true, par `i ImpureType.tobject true, par `h ImpureType.erased]
    value := .extern { entries := [.standard `all "lean_byte_array_get"] }
    inlineAttr? := none }

private def baCopySliceDecl : Spec.Decl :=
  { name := `ByteArray.copySlice, levelParams := [], type := ImpureType.object
    params := #[par `src ImpureType.object true, par `srcOff ImpureType.tobject,
                par `dst ImpureType.object, par `dstOff ImpureType.tobject,
                par `len ImpureType.tobject, par `exact ImpureType.uint8]
    value := .extern { entries := [.standard `all "lean_byte_array_copy_slice"] }
    inlineAttr? := none }

def overlapProgram : ImpureProgram := { decls := #[baEmptyDecl, baPushDecl, baGetDecl, baCopySliceDecl,
  { name := `entry, levelParams := [], type := ImpureType.uint8, params := #[par `idx ImpureType.tobject true]
    value := .code (
      .let (ld `cap ImpureType.tobject (.lit (.nat 8))) <|
      .let (ld `b0 ImpureType.object (.fap `ByteArray.emptyWithCapacity #[.fvar ⟨`cap⟩])) <|
      .let (ld `v1 ImpureType.uint8 (.lit (.uint8 1))) <|
      .let (ld `v2 ImpureType.uint8 (.lit (.uint8 2))) <|
      .let (ld `v3 ImpureType.uint8 (.lit (.uint8 3))) <|
      .let (ld `v4 ImpureType.uint8 (.lit (.uint8 4))) <|
      .let (ld `b1 ImpureType.object (.fap `ByteArray.push #[.fvar ⟨`b0⟩, .fvar ⟨`v1⟩])) <|
      .let (ld `b2 ImpureType.object (.fap `ByteArray.push #[.fvar ⟨`b1⟩, .fvar ⟨`v2⟩])) <|
      .let (ld `b3 ImpureType.object (.fap `ByteArray.push #[.fvar ⟨`b2⟩, .fvar ⟨`v3⟩])) <|
      .let (ld `b4 ImpureType.object (.fap `ByteArray.push #[.fvar ⟨`b3⟩, .fvar ⟨`v4⟩])) <|
      .let (ld `n0 ImpureType.tobject (.lit (.nat 0))) <|
      .let (ld `n1 ImpureType.tobject (.lit (.nat 1))) <|
      .let (ld `n3 ImpureType.tobject (.lit (.nat 3))) <|
      .let (ld `ex ImpureType.uint8 (.lit (.uint8 1))) <|
      .let (ld `r ImpureType.object (.fap `ByteArray.copySlice
        #[.fvar ⟨`b4⟩, .fvar ⟨`n0⟩, .fvar ⟨`b4⟩, .fvar ⟨`n1⟩, .fvar ⟨`n3⟩, .fvar ⟨`ex⟩])) <|
      .let (ld `out ImpureType.uint8 (.fap `ByteArray.get #[.fvar ⟨`r⟩, .fvar ⟨`idx⟩, .erased])) <|
      .dec ⟨`r⟩ 1 true false none <|
      .return ⟨`out⟩)
    inlineAttr? := none }] }

def wideProgram : ImpureProgram := { decls := #[baEmptyDecl, baCopySliceDecl,
  { name := `entry, levelParams := [], type := ImpureType.object, params := #[par `u ImpureType.uint32]
    value := .code (
      .let (ld `z ImpureType.tobject (.lit (.nat 0))) <|
      .let (ld `b1 ImpureType.object (.fap `ByteArray.emptyWithCapacity #[.fvar ⟨`z⟩])) <|
      .let (ld `b2 ImpureType.object (.fap `ByteArray.emptyWithCapacity #[.fvar ⟨`z⟩])) <|
      .let (ld `off ImpureType.tobject (.lit (.nat (2 ^ 32)))) <|
      .let (ld `ex ImpureType.uint8 (.lit (.uint8 0))) <|
      .let (ld `r ImpureType.object (.fap `ByteArray.copySlice
        #[.fvar ⟨`b1⟩, .fvar ⟨`off⟩, .fvar ⟨`b2⟩, .fvar ⟨`z⟩, .fvar ⟨`z⟩, .fvar ⟨`ex⟩])) <|
      .dec ⟨`b1⟩ 1 true false none <|
      .return ⟨`r⟩)
    inlineAttr? := none }] }

def report : IO Unit := do
  let leanArr :=
    let b := (ByteArray.emptyWithCapacity 8).push 1 |>.push 2 |>.push 3 |>.push 4
    (b.copySlice 0 b 1 3 true).data.toList.map UInt8.toNat
  -- 1. Self-aliasing overlap
  match typedBinaryBackend.compile overlapProgram #[`entry] with
  | .error _ => IO.println "overlap compile error"
  | .ok art =>
    match typedBinaryBackend.lookupExport art `entry, decodeWasmModule art.bytes with
    | some (exp, _), .ok d =>
      let base := linkedReportFinish art.linked
      let mut got : List Nat := []
      for i in [0, 1, 2, 3] do
        let init : TargetInit := {
          args := #[.word32 (Word32.ofUInt32 (UInt32.ofNat (2 * i + 1)))]
          hostAddrs := []
          state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches := [] }
          world := 0
        }
        match Wasm.run 100000 d exp (binaryInitialStore d (binarySlots art) init) (binaryEntryArgs init) {} with
        | .Success [.i32 v] _ => got := got ++ [v.toNat]
        | _ => got := got ++ [999]
      IO.println s!"overlap: lean={leanArr} wasm={got}"
    | _, _ => IO.println "overlap decode/export failed"
  -- 2. Wide offset 2^32
  let wideMod := Spec.Module.ofProgram wideProgram fun _ => {}
  IO.println s!"wide tier1 accepted: {(Spec.checkTier1Ownership .bits32 wideMod `entry).isOk}"
  match typedBinaryBackend.compile wideProgram #[`entry] with
  | .error _ => IO.println "wide compile error"
  | .ok art =>
    match typedBinaryBackend.lookupExport art `entry, decodeWasmModule art.bytes with
    | some (exp, _), .ok d =>
      let base := linkedReportFinish art.linked
      let init : TargetInit := {
        args := #[.word32 (Word32.ofUInt32 0)]
        hostAddrs := []
        state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches := [] }
        world := 0
      }
      match Wasm.run 100000 d exp (binaryInitialStore d (binarySlots art) init) (binaryEntryArgs init) {} with
      | .Success [.i32 _] _ =>
        IO.println "wide: ok=true"
      | .Trap last msg =>
        let beh := match trappedBehavior d init 1 last with
          | .goesWrong _ => "goesWrong"
          | .exhausted .. => "exhausted"
          | _ => "other"
        IO.println s!"wide: trap={msg}, marked={readFrontier d last 0 == exhaustedFrontier}, read={beh}"
      | other => IO.println s!"wide: unexpected {repr other}"
    | _, _ => IO.println "wide decode/export failed"

/-- info: overlap: lean=[1, 1, 2, 3] wasm=[1, 1, 2, 3]
wide tier1 accepted: true
wide: ok=true -/
#guard_msgs in
#eval report

end ByteArrayCopySliceOverlapAndIndices
