import FirTalos.Binary.ExternalLiveGuard
import FirTalos.Binary.ExternalOperations
import Fir.Compiler.ArrayHost
import Lean.Elab.Command

set_option autoImplicit false
set_option maxHeartbeats 5000000

/-!
Blueprint tags: `program-instance`, `retain-control`.

This closed final-LCNF example stores a string in a borrowed array parameter
slot and calls `Array.size`. It has no caller input and makes no claim about
programs produced by the typed compiler pipeline.
-/
namespace FirTalos.Binary.ShapeTest

open Lean Lean.Compiler Lean.Compiler.LCNF
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Fir.Wasm.Emit Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.HostedSteps

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

def size : Spec.Decl := {
  name := `Array.size, levelParams := [], type := LCNF.ImpureType.tagged,
  params := #[⟨⟨`α⟩, `α, LCNF.ImpureType.erased, false⟩,
              ⟨⟨`xs⟩, `xs, LCNF.ImpureType.object, true⟩],
  value := .extern ⟨[]⟩, inlineAttr? := none }

def entry : Spec.Decl := {
  name := `testSize, levelParams := [], type := LCNF.ImpureType.tagged, params := #[],
  value := .code <|
    .let (ld `s LCNF.ImpureType.object (.lit (.str "abc"))) <|
    .let (ld `n LCNF.ImpureType.tagged (.fap `Array.size #[.erased, .fvar ⟨`s⟩])) <|
    .dec ⟨`s⟩ 1 false false none (.return ⟨`n⟩)
  inlineAttr? := none }

def program : ImpureProgram := ⟨#[entry, size]⟩
def m := Spec.Module.ofProgram program fun n =>
  { initClass := if n == `testSize then .simpleGround else .regular, publicIO := false }

def initial (art : BinaryArtifact) : TargetInit :=
  let base := linkedReportFinish art.linked
  { args := #[], hostAddrs := [], world := 0, state := {
      mem := { memory := Array.replicate base 0, heapCursor := base }, caches := [] } }

def returns (art : BinaryArtifact) (idx : Nat) : Bool :=
  match decodeWasmModule art.bytes with
  | .error _ => false
  | .ok d =>
    let init := initial art
    d.funcs.all (fun f => FirTalos.ExecSteps.fits 0 f.body) &&
    match Wasm.run 50000 d idx (binaryInitialStore d (binarySlots art) init)
        (binaryEntryArgs init) {} with
    | .Success [.i32 r] out =>
      r == 7 && match readPanicReports out.mem (reportDescriptor d) with
        | .ok (_,false) => true
        | _ => false
    | _ => false

def abiMatches (abi : Wasm.FuncType) : Bool :=
  decide (sourceEntryAbi? program `testSize = some abi)

def sourceAt (n : Nat) :=
  Spec.atTime m (Spec.stickyRcPolicy .bits32) arrayPrimitives.meaning
    (Spec.start m `testSize #[] {}) n

-- The checker accepts the program. Execution reaches this specific call
-- and stops before any host reply can contribute a trace event.
#guard (Spec.checkTier1Ownership .bits32 m `testSize).isOk
#guard match sourceAt 4, sourceAt 5 with
  | .inr ⟨.call f #[.erased, .object (.heap _)], _, _⟩, .inl (.goesWrong tr) =>
    f == `Array.size && tr.isEmpty
  | _, _ => false

/-- Diagnostic only. After an invalid source call the contract does not
require a particular target value. -/
def targetObservation : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile program #[`testSize] | return false
  let some (idx, abi) := typedBinaryBackend.lookupExport art `testSize | return false
  return abiMatches abi && returns art idx

#eval targetObservation

end FirTalos.Binary.ShapeTest
