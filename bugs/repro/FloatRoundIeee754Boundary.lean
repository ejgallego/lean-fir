import FirTalos.Binary.BinaryModel

/-!
Regression test for `bugs/FIR-BUG-wasm-none-float-round-ieee754-boundary.md`:
`ResidentFloat.roundFunction` matches Lean's `Float.round` bit-for-bit on
`±0.49999999999999994` and `2^52 + 1`.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Lean.Compiler.LCNF

namespace FloatRoundIeee754Boundary

private def par (n : Name) (t : Expr) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := false }

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

private def floatRoundDecl : Spec.Decl :=
  { name := `Float.round, levelParams := [], type := ImpureType.float
    params := #[par `x ImpureType.float]
    value := .extern { entries := [.standard `all "round"] }
    inlineAttr? := none }

def program : ImpureProgram := { decls := #[floatRoundDecl,
  { name := `entry, levelParams := [], type := ImpureType.float, params := #[par `x ImpureType.float]
    value := .code (.let (ld `r ImpureType.float (.fap `Float.round #[.fvar ⟨`x⟩])) (.return ⟨`r⟩))
    inlineAttr? := none }] }

def report : IO Unit := do
  match typedBinaryBackend.compile program #[`entry] with
  | .error _ => IO.println "compile error"
  | .ok art =>
    match typedBinaryBackend.lookupExport art `entry, decodeWasmModule art.bytes with
    | some (exp, _), .ok d =>
      let base := linkedReportFinish art.linked
      let cases : List (String × UInt64) := [
        ("0.5 - ulp", 0x3fdfffffffffffff),
        ("-0.5 + ulp", 0xbfdfffffffffffff),
        ("2^52 + 1", 0x4330000000000001)
      ]
      for (label, bits) in cases do
        let leanBits := (Float.ofBits bits).round.toBits
        let init : TargetInit := {
          args := #[.float64 bits]
          hostAddrs := []
          state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches := [] }
          world := 0
        }
        match Wasm.run 10000 d exp (binaryInitialStore d (binarySlots art) init) (binaryEntryArgs init) {} with
        | .Success [.f64 got] _ =>
          IO.println s!"{label}: lean={leanBits} wasm={got} match={leanBits == got}"
        | other => IO.println s!"{label}: unexpected {repr other}"
    | _, _ => IO.println "decode/export failed"

/-- info: 0.5 - ulp: lean=0 wasm=0 match=true
-0.5 + ulp: lean=9223372036854775808 wasm=9223372036854775808 match=true
2^52 + 1: lean=4841369599423283201 wasm=4841369599423283201 match=true -/
#guard_msgs in
#eval report

end FloatRoundIeee754Boundary
