import Fir.Compiler.Contract
import Fir.Compiler.Unrefined

/-! See bugs/FIR-BUG-contract-erased-object-projection.md. -/

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Lean.Compiler.LCNF.ImpureType (tagged object erased)

namespace ErasedProjection

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩

def program (ty : Expr) : Spec.Module :=
  let decl : Spec.Decl := {
    name := `project
    params := #[⟨x, `x, tagged, false⟩]
    levelParams := []
    type := ty
    inlineAttr? := none
    value := .code (.let ⟨y, `y, object, .ctor ⟨`C, 0, 1, 0, 0⟩ #[.fvar x]⟩
      (.let ⟨z, `z, ty, .oproj 0 y⟩ (.return z))) }
  Spec.Module.ofProgram ⟨#[decl]⟩

def sourceWord (m : Spec.Module) : Option Nat := Id.run do
  let mut st := Spec.start m `project #[.object (.tagged 4 (by decide))] (a := .bits32)
  for _ in [:10] do
    match Spec.step m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unexpected") st with
    | .inr next => st := next
    | .inl (.terminates _ _ .erased) => return some 0
    | .inl (.terminates _ _ (.tagged n)) => return some (2 * n + 1)
    | _ => return none
  return none

#eval do
  IO.FS.createDirAll ".deps/erased-projection"
  for (label, ty) in [("tagged", tagged), ("erased", erased)] do
    let m := program ty
    unless Spec.checkModule .bits32 m && m.initOrder.isEmpty && Unrefined.unrefined m `project do
      throw (IO.userError "format check failed")
    let some word := sourceWord m | throw (IO.userError "unexpected source outcome")
    IO.println s!"{label} source word {word}"
    match Contract.compileBinaryArtifact m.program #[`project] with
    | .error msg => throw (IO.userError msg)
    | .ok art => IO.FS.writeBinFile s!".deps/erased-projection/{label}.wasm" art.bytes

end ErasedProjection
