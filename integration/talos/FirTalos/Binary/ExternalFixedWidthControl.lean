import FirTalos.Binary.ExternalWidthAdmission
import Fir.Validation.LCNF
import Lean.Elab.Command

/-!
# An entry from the installed Lean compiler

This `program-instance` regression is a `retain-control` test. The proof
carried by the result covers every legal input. The runs below exercise
a few concrete inputs on the decoded bytes and compare with Lean.
-/
set_option autoImplicit false
namespace FirTalos.Binary.CapturedWidth
open Lean Elab Command
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open FirTalos.Linking FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalWords
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode

@[noinline] def combine (x : UInt8) (y : UInt16) (z : UInt32) : UInt32 :=
  ((x &&& 127).toUInt32 + (y ^^^ 387).toUInt32) * z

private def agrees {m : Spec.Module} {entries : Array Name} {entry : Name}
    (a : CheckedWidth m entries entry) (x : UInt8) (y : UInt16) (z : UInt32) : Bool := Id.run do
  let art := a.val.artifact
  let .ok d := decodeWasmModule art.bytes | return false
  let base := linkedReportFinish art.linked
  let init : TargetInit := {
    args := #[x.toUInt32, y.toUInt32, z].map (fun u => .word32 (Word32.ofUInt32 u))
    hostAddrs := [], world := 0
    state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches := [] } }
  let .Success [.i32 r] _ := Wasm.run 50000 d a.val.exportSymbol
      (binaryInitialStore d (binarySlots art) init) (binaryEntryArgs init) {} | return false
  return r == combine x y z

run_cmd do
  let art ← liftCoreM <| withoutModifyingEnv <| Fir.Validation.Lcnf.compileEntry ``combine
  let m := Spec.Module.ofProgram art.program fun _ => { initClass := .regular, publicIO := false }
  let some a := compileWidth m #[``combine] ``combine
    | throwError "checked compilation failed on {art.externalNames}"
  let inputs : List (UInt8 × UInt16 × UInt32) :=
    [(0,0,0), (1,387,42), (255,65535,1), (128,0,4294967295), (255,65535,4294967295)]
  for (x,y,z) in inputs do
    unless agrees a x y z do throwError "compiled result disagrees on {x}, {y}, {z}"
  let exposed := Spec.Module.ofProgram art.program fun n =>
    { initClass := .regular, publicIO := n == ``UInt16.xor }
  unless (compileWidth exposed #[``combine] ``combine).isNone do
    throwError "admitted public primitive"
  unless (compileWidth m #[] ``combine).isNone do
    throwError "admitted unresolved entry"
  logInfo m!"checked {a.val.artifact.bytes.size} bytes and {inputs.length} runs for {art.externalNames}"

end FirTalos.Binary.CapturedWidth
