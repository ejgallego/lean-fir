import FirTalos.HostedBackend
import FirTalos.Binary.BinaryModel
import Fir.Wasm.Emit.Source
import Fir.Compiler.PrimitiveTable

/-! A partially applied polymorphic function gets a proof as its last argument.
Lean erases the argument, but the parameter is an object word. Lean returns 10.
`ctrlN` passes a number instead of the proof.
See `bugs/FIR-BUG-wasm-none-erased-argument-dispatch.md`. -/

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel Fir.Compiler.Primitives FirTalos.Binary.WasmBinaryDecoder Fir.Wasm.Concrete
universe u
@[noinline] def sink {β : Sort u} (n : Nat) (x : β) (g : β → Nat) : Nat := n + g x
@[noinline] def poly {β : Sort u} (n : Nat) (g : β → Nat) (x : β) : Nat := sink n x g
@[noinline] def callP (h : True → Nat) : Nat := h True.intro
@[noinline] def callN (h : Nat → Nat) : Nat := h 5
def candP (n : Nat) : Nat := callP (poly n (fun _ => 7))
def ctrlN (n : Nat) : Nat := callN (poly n (fun _ => 7))
#guard candP 3 == 10 && ctrlN 3 == 10
def go (e : Name) : CoreM Unit := do
  let a ← Fir.Wasm.Emit.Source.compileEntryInternalized e
  let env ← getEnv
  let m := Spec.Module.ofProgram a.program fun n => match a.program.findDecl? n with
    | some d => { initClass := if d.params.isEmpty then (if LCNF.isSimpleGroundDecl env n then .simpleGround else .closedLazy) else .regular }
    | none => {}
  IO.println s!"{e}:"
  let src := match Spec.atTime m (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning (Spec.start m a.entry #[.object (.tagged 3 (by decide))]) 400 with
    | .inl (.goesWrong ..) => "goesWrong" | .inl (.terminates ..) => "terminates" | .inl (.definedFail ..) => "definedFail" | .inl _ => "other" | .inr _ => "running"
  IO.println s!"  source: {src}"
  match typedBinaryBackend.compile a.program #[a.entry] with
  | .error er => IO.println s!"  compile error: {(show String from er)}"
  | .ok art => match typedBinaryBackend.lookupExport art a.entry, decodeWasmModule art.bytes with
    | some (exp,_), .ok d =>
      let base := linkedReportFinish art.linked
      let init : TargetInit := { args := #[.word32 (Word32.ofUInt32 7)], hostAddrs := [], state := { mem := { memory := Array.replicate base 0, heapCursor := base } }, world := 0 }
      match Wasm.run 50000 d exp (binaryInitialStore d (binarySlots art) init) (binaryEntryArgs init) {} with
      | .Success [.i32 r] _ => IO.println s!"  binary: returns word {r} (Nat {r/2})"
      | .Success _ _ => IO.println "  binary: other values"
      | .Trap .. => IO.println "  binary: TRAP"
      | _ => IO.println "  binary: other"
    | _,_ => IO.println "  decode/export failed"

/--
info: ctrlN:
  source: terminates
  binary: returns word 21 (Nat 10)
-/
#guard_msgs in
#eval go `ctrlN

/--
info: candP:
  source: terminates
  binary: returns word 21 (Nat 10)
-/
#guard_msgs in
#eval go `candP
