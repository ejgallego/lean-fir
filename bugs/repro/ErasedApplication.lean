import FirTalos.HostedBackend
import FirTalos.Binary.BinaryModel
import Fir.Wasm.Emit.Source
import Fir.Compiler.PrimitiveTable

/-! A function into a proposition is erased, and a polymorphic callee still
applies it. Lean returns 7. `ctrlProg` applies an ordinary function in the same
place. See `bugs/FIR-BUG-impure-none-erased-value-applied.md`. -/

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel Fir.Compiler.Primitives FirTalos.Binary.WasmBinaryDecoder Fir.Wasm.Concrete
universe u v
@[noinline] def through {α : Sort u} {β : Sort v} (f : α → β) (g : β → Nat) (x : α) : Nat := g (f x)
def candidate (n : Nat) : Nat := through (fun (_ : Nat) => True.intro) (fun _ => 7) n
def ctrlProg (n : Nat) : Nat := through (fun (m : Nat) => m) (fun _ => 7) n
#guard candidate 3 == 7 && ctrlProg 3 == 7
def go (e : Name) : CoreM Unit := do
  let a ← Fir.Wasm.Emit.Source.compileEntryInternalized e
  let env ← getEnv
  let m := Spec.Module.ofProgram a.program fun n => match a.program.findDecl? n with
    | some d => { initClass := if d.params.isEmpty then (if LCNF.isSimpleGroundDecl env n then .simpleGround else .closedLazy) else .regular }
    | none => {}
  IO.println s!"{e}: decls {a.program.decls.map (·.name)}"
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
info: ctrlProg: decls #[ctrlProg, ctrlProg._closed_0, ctrlProg._lam_0._boxed, ctrlProg._lam_0, ctrlProg._closed_1, ctrlProg._lam_1._boxed, ctrlProg._lam_1, through._redArg]
  source: terminates
  binary: returns word 15 (Nat 7)
-/
#guard_msgs in
#eval go `ctrlProg

/--
info: candidate: decls #[candidate, candidate._closed_0, candidate._lam_0, through._redArg]
  source: goesWrong
  compile error: Fir.Wasm.CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI"
-/
#guard_msgs in
#eval go `candidate
