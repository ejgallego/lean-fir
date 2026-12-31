import Fir.LeanIR.Spec.Check
import Fir.LeanIR.Spec.Step

/-! Lean runs an `@[init]` function of type `IO Unit` at startup, and the program
can call it again: `InitEffectTwiceNative.lean` prints "setup ran 2 times". FIR's
machine used to accept the call only during initialization. `SpecLcnf.moduleOf`
gives such a function the class `initEffect`, as here.
See bugs/FIR-BUG-impure-none-init-effect-called-again.md. -/

open Lean Lean.Compiler Fir.LeanIR
open Lean.Compiler.LCNF.ImpureType (tagged object void)

namespace InitEffectTwice

private def v (n : Name) : FVarId := ⟨n⟩
private def bind (n : Name) (ty : Expr) (e : LCNF.LetValue .impure) (k : Spec.Code) : Spec.Code :=
  .let ⟨v n, n, ty, e⟩ k
private def decl (name : Name) (body : Spec.Code) : Spec.Decl :=
  { name, params := #[⟨v `w, `w, void, false⟩], levelParams := [], type := object
    inlineAttr? := none, value := .code body }

/-- Returns `EStateM.Result.ok ()`. -/
def setup : Spec.Decl := decl `setup <|
  bind `u tagged (.lit (.nat 0)) <|
  bind `r object (.ctor ⟨``EStateM.Result.ok, 0, 1, 0, 0⟩ #[.fvar (v `u)]) (.return (v `r))

def entry (again : Bool) : Spec.Decl := decl `entry <|
  if again then bind `r object (.fap `setup #[.fvar (v `w)]) (.return (v `r))
  else bind `u tagged (.lit (.nat 0)) <|
    bind `r object (.ctor ⟨``EStateM.Result.ok, 0, 1, 0, 0⟩ #[.fvar (v `u)]) (.return (v `r))

def m (again : Bool) : Spec.Module :=
  .ofProgram ⟨#[entry again, setup]⟩
    (fun n => if n == `setup then { initClass := .initEffect } else {}) [`setup]

#eval show IO Unit from do
  for again in [false, true] do
    let m := m again
    IO.println s!"calls setup again: {again}, checkModule: {Spec.checkModule .bits64 m}"
    let mut st := Spec.start m `entry #[.erased] (a := .bits64)
    for _ in [:60] do
      match Spec.step m (Spec.stickyRcPolicy .bits64) (fun _ _ _ => .refuse "unexpected") st with
      | .inr next => st := next
      | .inl (.terminates ..) => IO.println "  terminates"; break
      | .inl (.goesWrong _) => IO.println "  goes wrong"; break
      | .inl _ => IO.println "  other"; break

end InitEffectTwice
