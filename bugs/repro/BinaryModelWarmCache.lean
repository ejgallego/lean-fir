import FirTalos.Binary.BinaryModel

/-!
Regression for `bugs/FIR-BUG-wasm-none-binary-model-warm-cache.md`.
`binaryInitialStore` installs the filled caches of the start state in the globals of
their slots, and `returnedBehavior` reads the filled slots back. A warm start takes the
cache hit and reports no panic. A cold start evaluates the constant once, and a second
call from the returned state takes the hit.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Lean.Compiler.LCNF

namespace BinaryModelWarmCache

private def par (n : Name) (t : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := borrow }

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

private def arrayMkEmptyDecl : Spec.Decl :=
  { name := `Array.mkEmpty, levelParams := [], type := ImpureType.object
    params := #[par `a ImpureType.erased, par `cap ImpureType.tobject true]
    value := .extern { entries := [.standard `all "lean_mk_empty_array_with_capacity"] }
    inlineAttr? := none }

private def arrayGetBangDecl : Spec.Decl :=
  { name := `Array.get!Internal, levelParams := [], type := ImpureType.tobject
    params := #[par `a ImpureType.erased, par `d ImpureType.tobject true,
                par `xs ImpureType.object true, par `i ImpureType.tobject true]
    value := .extern { entries := [.standard `all "lean_array_get"] }
    inlineAttr? := none }

private def lazyOobDecl : Spec.Decl :=
  { name := `lazyOob, levelParams := [], type := ImpureType.tobject, params := #[]
    value := .code (
      .let (ld `z ImpureType.tobject (.lit (.nat 0))) <|
      .let (ld `arr ImpureType.object (.fap `Array.mkEmpty #[.erased, .fvar ⟨`z⟩])) <|
      .let (ld `d ImpureType.tobject (.lit (.nat 42))) <|
      .let (ld `idx ImpureType.tobject (.lit (.nat 5))) <|
      .let (ld `r ImpureType.tobject (.fap `Array.get!Internal #[.erased, .fvar ⟨`d⟩, .fvar ⟨`arr⟩, .fvar ⟨`idx⟩])) <|
      .dec ⟨`arr⟩ 1 true false none <|
      .return ⟨`r⟩)
    inlineAttr? := none }

private def entryDecl : Spec.Decl :=
  { name := `entry, levelParams := [], type := ImpureType.tobject
    params := #[par `u ImpureType.uint32]
    value := .code (
      .let (ld `r ImpureType.tobject (.fap `lazyOob #[])) <|
      .return ⟨`r⟩)
    inlineAttr? := none }

def program : ImpureProgram := { decls := #[arrayMkEmptyDecl, arrayGetBangDecl, lazyOobDecl, entryDecl] }
def mod : Spec.Module := Spec.Module.ofProgram program fun n =>
  if n == `lazyOob then { initClass := .closedLazy } else { initClass := .regular }

private def showRun (what : String) (art : BinaryArtifact) (d : Wasm.Module) (exp : Nat)
    (init : TargetInit) : IO (Option InstanceState) := do
  let slots := binarySlots art
  match Wasm.run 50000 d exp (binaryInitialStore d slots init) (binaryEntryArgs init) {} with
  | .Success vs last =>
    match returnedBehavior d slots init last vs with
    | .terminates reps _ r =>
      IO.println s!"{what}: terminates, {reps.size} reports, values={repr vs}, caches={repr (r.final.caches.map (·.1))}"
      return some r.final
    | _ => IO.println s!"{what}: other behavior"; return none
  | _ => IO.println s!"{what}: did not succeed"; return none

def report : IO Unit := do
  IO.println s!"tier1 accepted: {(Spec.checkTier1Ownership .bits32 mod `entry).isOk}"
  match typedBinaryBackend.compile program #[`entry] with
  | .error _ => IO.println "compile error"
  | .ok art =>
    IO.println s!"binarySlots: {repr (binarySlots art)}"
    match typedBinaryBackend.lookupExport art `entry, decodeWasmModule art.bytes with
    | some (exp, _), .ok d =>
      let base := linkedReportFinish art.linked
      let coldInit : TargetInit := {
        args := #[.word32 (Word32.ofUInt32 0)]
        hostAddrs := []
        state := { mem := { memory := Array.replicate base 0, heapCursor := base } }
        world := 0
      }
      let warmInit : TargetInit :=
        { coldInit with state := { coldInit.state with caches := [(`lazyOob, .word32 (Word32.ofUInt32 85))] } }
      let _ ← showRun "warm start" art d exp warmInit
      match ← showRun "cold start" art d exp coldInit with
      | some final => let _ ← showRun "second call" art d exp { coldInit with state := final }
      | none => pure ()
    | _, _ => IO.println "decode/export failed"

/-- info: tier1 accepted: true
binarySlots: [`lazyOob]
warm start: terminates, 0 reports, values=[Wasm.Value.i32 85], caches=[`lazyOob]
cold start: terminates, 1 reports, values=[Wasm.Value.i32 85], caches=[`lazyOob]
second call: terminates, 0 reports, values=[Wasm.Value.i32 85], caches=[`lazyOob] -/
#guard_msgs in
#eval report

end BinaryModelWarmCache
