import Fir.Compiler.Contract
import Fir.Compiler.Unrefined

/-! See bugs/FIR-BUG-contract-erased-object-projection.md. The same disagreement
with a boxed small number instead of a projection. -/

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Lean.Compiler.LCNF.ImpureType (tagged tobject object erased uint8)

namespace ErasedBox

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def w : FVarId := ⟨`w⟩
def z : FVarId := ⟨`z⟩

/-- Box a small number at type `ty`, store it in a constructor and read it back. -/
def program (ty : Expr) : Spec.Module :=
  let decl : Spec.Decl := {
    name := `boxed
    params := #[⟨x, `x, uint8, false⟩]
    levelParams := []
    type := tobject
    inlineAttr? := none
    value := .code (.let ⟨z, `z, ty, .box uint8 x⟩
      (.let ⟨y, `y, object, .ctor ⟨`C, 0, 1, 0, 0⟩ #[.fvar z]⟩
        (.let ⟨w, `w, tobject, .oproj 0 y⟩ (.return w)))) }
  Spec.Module.ofProgram ⟨#[decl]⟩

def sourceWord (m : Spec.Module) : Option Nat := Id.run do
  let mut st := Spec.start m `boxed #[.scalar (.uint8 4)] (a := .bits32)
  for _ in [:10] do
    match Spec.step m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unexpected") st with
    | .inr next => st := next
    | .inl (.terminates _ _ .erased) => return some 0
    | .inl (.terminates _ _ (.tagged n)) => return some (2 * n + 1)
    | _ => return none
  return none

/-- The tagged control compiles. The check refuses the erased result. -/
def report (label : String) (m : Spec.Module) : IO Unit := do
  let accepted := Spec.checkModule .bits32 m && Unrefined.unrefined m `boxed
  let binary ← match Contract.compileBinaryArtifact m.program #[`boxed] with
    | .error _ => pure "refused"
    | .ok art => do
      IO.FS.createDirAll ".deps/erased-box"
      IO.FS.writeBinFile s!".deps/erased-box/{label}.wasm" art.bytes
      pure "compiled"
  IO.println s!"{label}: accepted {accepted}, source word {sourceWord m}, {binary}"

/--
info: tagged: accepted true, source word (some 9), compiled
erased: accepted false, source word (some 0), compiled
-/
#guard_msgs in
#eval do
  report "tagged" (program tagged)
  report "erased" (program erased)

end ErasedBox
