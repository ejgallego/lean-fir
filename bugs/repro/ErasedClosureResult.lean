import Fir.Compiler.Contract
import Fir.Compiler.Unrefined

/-! See bugs/FIR-BUG-contract-erased-closure-result.md. -/

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Lean.Compiler.LCNF.ImpureType (tagged object erased)

namespace ErasedClosureResult

def p : FVarId := ⟨`p⟩
def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩

def program (ty : Expr) : Spec.Module :=
  let idfn : Spec.Decl := {
    name := `echo
    params := #[⟨p, `p, tagged, false⟩]
    levelParams := []
    type := tagged
    inlineAttr? := none
    value := .code (.return p) }
  let decl : Spec.Decl := {
    name := `applyEcho
    params := #[⟨x, `x, tagged, false⟩]
    levelParams := []
    type := ty
    inlineAttr? := none
    value := .code (.let ⟨y, `y, object, .pap `echo #[]⟩
      (.let ⟨z, `z, ty, .fvar y #[.fvar x]⟩ (.return z))) }
  Spec.Module.ofProgram ⟨#[decl, idfn]⟩

def sourceWord (m : Spec.Module) : Option Nat := Id.run do
  let mut st := Spec.start m `applyEcho #[.object (.tagged 4 (by decide))] (a := .bits32)
  for _ in [:20] do
    match Spec.step m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unexpected") st with
    | .inr next => st := next
    | .inl (.terminates _ _ .erased) => return some 0
    | .inl (.terminates _ _ (.tagged n)) => return some (2 * n + 1)
    | _ => return none
  return none

/-- The tagged control compiles. The check refuses the erased result. -/
def report (label : String) (m : Spec.Module) : IO Unit := do
  let accepted := Spec.checkModule .bits32 m && Unrefined.unrefined m `applyEcho
  let binary ← match Contract.compileBinaryArtifact m.program #[`applyEcho] with
    | .error _ => pure "refused"
    | .ok art => do
      IO.FS.createDirAll ".deps/erased-closure"
      IO.FS.writeBinFile s!".deps/erased-closure/{label}.wasm" art.bytes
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

end ErasedClosureResult
