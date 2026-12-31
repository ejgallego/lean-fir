import Fir.Compiler.Contract
import Fir.Compiler.OwnedArguments

/-! See bugs/FIR-BUG-impure-none-string-decodechar-spec-typed.md. This file runs
the source and writes the binary, `DecodeCharPosition.mjs` runs the binary. -/

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Contract.Primitives
open Lean.Compiler.LCNF.ImpureType (object tobject erased uint32)

namespace DecodeCharPosition

def s : FVarId := ⟨`s⟩
def i : FVarId := ⟨`i⟩
def r : FVarId := ⟨`r⟩

def ps : Array (LCNF.Param .impure) := #[⟨s, `s, object, true⟩, ⟨i, `i, tobject, true⟩]

def program : ImpureProgram := ⟨#[
  { name := ``String.decodeChar, levelParams := [], type := uint32, inlineAttr? := none
    params := ps.push ⟨⟨`h⟩, `h, erased, false⟩
    value := .extern { entries := [.standard `all "lean_string_utf8_get_fast"] } },
  { name := `decode, levelParams := [], type := uint32, inlineAttr? := none, params := ps
    value := .code (.let ⟨r, `r, uint32, .fap ``String.decodeChar #[.fvar s, .fvar i, .erased]⟩
      (.return r)) }]⟩

/-- The primitive is private: the call has the type condition. -/
def m : Spec.Module := Spec.Module.ofProgram program fun _ => { publicIO := false }

def source (str : String) (idx : Nat) (small : idx ≤ WordSize.bits32.maxTaggedPayload) : String := Id.run do
  let rt : Spec.Runtime .bits32 := { heap := #[{ object := .string str }], globals := [], world := 0, trace := #[] }
  let mut st := Spec.start m `decode
    #[.object (.heap 0), .object (.tagged idx small)] rt
  for _ in [:10] do
    match Spec.step m (Spec.stickyRcPolicy .bits32) callPrimitives.meaning st with
    | .inr next => st := next
    | .inl (.terminates _ _ (.scalar (.uint32 v))) => return s!"returns {v}"
    | .inl (.goesWrong _) => return "goes wrong"
    | .inl (.definedFail ..) => return "refused by the host"
    | .inl _ => return "other"
  return "running"

/--
info: accepted by checkModule: true
"a" at 0: returns 97
"é" at 0: returns 233
"a" at 1: goes wrong
"" at 0: goes wrong
"é" at 1: goes wrong
-/
#guard_msgs in
#eval do
  IO.println s!"accepted by checkModule: {Spec.checkModule .bits32 m}"
  for (str, idx) in ([("a", 0), ("é", 0), ("a", 1), ("", 0), ("é", 1)] : List (String × Nat)) do
    if small : idx ≤ WordSize.bits32.maxTaggedPayload then
      IO.println s!"{repr str} at {idx}: {source str idx small}"

#eval do
  IO.FS.createDirAll ".deps/decode-char"
  match Contract.compileBinaryArtifact program #[`decode] with
  | .error e => throw (IO.userError e)
  | .ok art => IO.FS.writeBinFile ".deps/decode-char/decode.wasm" art.bytes

end DecodeCharPosition
