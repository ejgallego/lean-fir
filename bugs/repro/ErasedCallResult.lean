import Fir.Compiler.Contract
import Fir.Compiler.Unrefined

/-! See bugs/FIR-BUG-wasm-none-erased-call-result-returned.md. -/

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Lean.Compiler.LCNF.ImpureType (tagged tobject erased)
namespace ErasedCall
def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def mk (n : Name) (ty : Expr) (c : LCNF.Code .impure) : Spec.Decl :=
  { name := n, params := #[⟨x, `x, tagged, false⟩], levelParams := [], type := ty, inlineAttr? := none, value := .code c }
/-- `inner` returns an erased value or, in the control, its argument. -/
def program (inTy outTy : Expr) (control : Bool) : Spec.Module :=
  Spec.Module.ofProgram ⟨#[
    mk `inner inTy (if control then .return x else .let ⟨y, `y, erased, .erased⟩ (.return y)),
    mk `outer outTy (.let ⟨y, `y, inTy, .fap `inner #[.fvar x]⟩ (.return y))]⟩
def source (m : Spec.Module) : String := Id.run do
  let mut st := Spec.start m `outer #[.object (.tagged 4 (by decide))] (a := .bits32)
  for _ in [:20] do
    match Spec.step m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unexpected") st with
    | .inr next => st := next
    | .inl (.terminates _ _ .erased) => return "erased (word 0)"
    | .inl (.terminates _ _ (.tagged n)) => return s!"tagged (word {2 * n + 1})"
    | .inl (.goesWrong _) => return "goesWrong"
    | .inl _ => return "other"
  return "running"
def report (label : String) (m : Spec.Module) : IO Unit := do
  let accepted := Spec.checkModule .bits32 m && Unrefined.unrefined m `outer &&
    (Spec.checkTier1Wide .bits32 m `outer matches .ok _)
  let binary := match Contract.compileBinaryArtifact m.program #[`outer] with
    | .error _ => "refused"
    | .ok _ => "compiled"
  IO.println s!"{label}: accepted {accepted}, source {source m}, {binary}"

/--
info: control: accepted true, source tagged (word 9), compiled
erased: accepted true, source erased (word 0), refused
-/
#guard_msgs in
#eval do
  report "control" (program tagged tobject true)
  report "erased" (program erased tobject false)

end ErasedCall
