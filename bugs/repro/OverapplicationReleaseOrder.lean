import Fir.LeanIR.Spec.Check
import Fir.LeanIR.Spec.Step

/-! `f f 1 0` applies a closure of three parameters, with `x` captured, to one
argument too many. During the first call the callee applies its own `f` and then
asks whether `x` is shared. `overapplication-release-order.c` is the same program
on Lean's runtime. See bugs/FIR-BUG-impure-none-overapplication-release-order.md. -/

open Lean Lean.Compiler Fir.LeanIR
open Lean.Compiler.LCNF.ImpureType (tagged object tobject uint8)

namespace OverapplicationReleaseOrder

private def v (n : Name) : FVarId := ⟨n⟩
private def param (n : Name) (ty : Expr) : LCNF.Param .impure := ⟨v n, n, ty, false⟩
private def decl (name : Name) (params : Array (LCNF.Param .impure)) (body : Spec.Code) :
    Spec.Decl :=
  { name, params, levelParams := [], type := tobject, inlineAttr? := none, value := .code body }
private def bind (n : Name) (ty : Expr) (e : LCNF.LetValue .impure) (k : Spec.Code) : Spec.Code :=
  .let ⟨v n, n, ty, e⟩ k
private def dec (n : Name) (k : Spec.Code) : Spec.Code := .dec (v n) 1 true false none k

/-- `last flag b = flag` -/
def last : Spec.Decl := decl `last #[param `flag tobject, param `b tobject] <|
  dec `b (.return (v `flag))

/-- With `n = 0`, test `x`. Otherwise drop `x` and apply `g`. -/
def inner : Spec.Decl := decl `inner #[param `x tobject, param `g tobject, param `n tobject] <|
  .cases (.mk ``Nat tobject (v `n) #[
    .ctorAlt ⟨`zero, 0, 0, 0, 0⟩ <|
      bind `y tobject (.oproj 0 (v `x)) <| bind `s uint8 (.isShared (v `x)) <| dec `x <| dec `g <|
      bind `flag tagged (.box uint8 (v `s)) <|
      bind `r object (.pap `last #[.fvar (v `flag)]) (.return (v `r)),
    .default <|
      dec `x <| bind `o tagged (.lit (.nat 0)) <|
      bind `s2 tobject (.fvar (v `g) #[.fvar (v `o), .fvar (v `o)]) (.return (v `s2))])

def entry : Spec.Decl := decl `entry #[param `seven tobject] <|
  bind `x object (.ctor ⟨`node, 0, 1, 0, 0⟩ #[.fvar (v `seven)]) <|
  bind `f object (.pap `inner #[.fvar (v `x)]) <|
  .inc (v `f) 1 true false <|
  bind `one tagged (.lit (.nat 1)) <|
  bind `r tobject (.fvar (v `f) #[.fvar (v `f), .fvar (v `one), .fvar (v `one)])
    (.return (v `r))

def m : Spec.Module := .ofProgram ⟨#[entry, inner, last]⟩

#eval show IO Unit from do
  unless Spec.checkModule .bits64 m do throw (IO.userError "checkModule rejects the program")
  let mut st := Spec.start m `entry #[.object (.tagged 7 (by decide))] (a := .bits64)
  for _ in [:60] do
    match Spec.step m (Spec.stickyRcPolicy .bits64) (fun _ _ _ => .refuse "unexpected") st with
    | .inr next => st := next
    | .inl (.terminates _ _ (.tagged n)) =>
      IO.println s!"over-application: isShared x = {n}"; return
    | .inl _ => throw (IO.userError "the run did not return a number")
  throw (IO.userError "out of fuel")

end OverapplicationReleaseOrder
