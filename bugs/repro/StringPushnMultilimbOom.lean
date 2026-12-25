import FirTalos.Binary.BinaryModel

/-!
Reproduces `bugs/FIR-BUG-wasm-none-string-pushn-multilimb-oom.md`:
`String.Internal.pushn "" 'a' (2 ^ 64)` traps unmarked inside
`ResidentNumeric.validateNaturalName`, so `BinaryModel.trappedBehavior`
classifies the OOM as `.goesWrong`.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Lean.Compiler.LCNF

namespace StringPushnMultilimbOom

private def par (n : Name) (t : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := borrow }

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

private def pushnDecl : Spec.Decl :=
  { name := `String.Internal.pushn, levelParams := [], type := ImpureType.object
    params := #[par `s ImpureType.object, par `c ImpureType.uint32, par `n ImpureType.tobject]
    value := .extern { entries := [.standard `all "lean_string_pushn"] }
    inlineAttr? := none }

private def entryDecl : Spec.Decl :=
  { name := `runPushn, levelParams := [], type := ImpureType.object
    params := #[par `unused ImpureType.uint32]
    value := .code (
      .let (ld `s ImpureType.object (.lit (.str ""))) <|
      .let (ld `c ImpureType.uint32 (.lit (.uint32 97))) <|
      .let (ld `n ImpureType.tobject (.lit (.nat (2 ^ 64)))) <|
      .let (ld `r ImpureType.object (.fap `String.Internal.pushn #[.fvar ⟨`s⟩, .fvar ⟨`c⟩, .fvar ⟨`n⟩])) <|
      .return ⟨`r⟩)
    inlineAttr? := none }

def program : ImpureProgram := { decls := #[pushnDecl, entryDecl] }
def mod : Spec.Module := Spec.Module.ofProgram program fun _ => {}

def report : IO Unit := do
  IO.println s!"tier1 accepted: {(Spec.checkTier1Ownership .bits32 mod `runPushn).isOk}"
  match typedBinaryBackend.compile program #[`runPushn] with
  | .error _ => IO.println "compile error"
  | .ok art =>
    match typedBinaryBackend.lookupExport art `runPushn, decodeWasmModule art.bytes with
    | some (exp, _), .ok d =>
      let base := linkedReportFinish art.linked
      let init : TargetInit := {
        args := #[.word32 (Word32.ofUInt32 0)]
        hostAddrs := []
        state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches := [] }
        world := 0
      }
      match Wasm.run 50000 d exp (binaryInitialStore d init) (binaryEntryArgs init) {} with
      | .Trap last msg =>
        let frontier := readFrontier d last 0
        let beh := match trappedBehavior d init 1 last with
          | .goesWrong _ => "goesWrong"
          | .exhausted .. => "exhausted"
          | _ => "other"
        IO.println s!"trap={msg}, marked={frontier == exhaustedFrontier}, read as: {beh}"
      | _ => IO.println "unexpected non-trap"
    | _, _ => IO.println "decode/export failed"

/-- info: tier1 accepted: true
trap=unreachable, marked=false, read as: goesWrong -/
#guard_msgs in
#eval report

end StringPushnMultilimbOom
