import Fir.LeanIR.Spec.OwnershipCheck
import Fir.Wasm.Lower

/-! Which ownership checks accept a program that forwards an object parameter only
to an erased parameter. See
`bugs/FIR-BUG-wasm-none-refined-erased-parameter-reference.md`. -/

open Lean Lean.Compiler Fir.LeanIR
open Lean.Compiler.LCNF.ImpureType (object tobject erased tagged)
def v (n : Name) : FVarId := ⟨n⟩
def param (n : Name) (t : Expr) : Spec.Param := ⟨v n, n, t, false⟩
def decl (n : Name) (ps : Array Spec.Param) (t : Expr) (body : Spec.Code) : Spec.Decl :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code body }
def lit (n : Name) : LCNF.LetDecl .impure := ⟨v n, n, tobject, .lit (.nat 7)⟩
def sink := decl `sink #[param `e erased] tobject (.let (lit `r) (.return (v `r)))
/- x is only forwarded to the erased parameter; y is released -/
def bridge := decl `bridge #[param `x tobject, param `y tobject] tobject
  (.dec (v `y) 1 true false none (.let ⟨v `r, `r, tobject, .fap `sink #[.fvar (v `x)]⟩ (.return (v `r))))
def entry := decl `entry #[param `p tobject] tobject
  (.let ⟨v `c, `c, object, .pap `bridge #[.fvar (v `p)]⟩ (.dec (v `c) 1 true false none (.let (lit `r) (.return (v `r)))))
def direct := decl `entry #[param `p tobject] tobject (.let ⟨v `r, `r, tobject, .fap `sink #[.fvar (v `p)]⟩ (.return (v `r)))
def accepted (check : WordSize → Spec.Module → Name → Except String Unit) (ds : Array Spec.Decl) : Bool :=
  (check .bits32 (Spec.Module.ofProgram ⟨ds⟩) `entry).isOk

#guard Fir.Wasm.erasedOnlyParameter ⟨#[sink, bridge, entry]⟩ bridge bridge.params[0]!
#guard !accepted Spec.checkTier1Wide #[sink, bridge, entry]
#guard accepted Spec.checkTier1Erased #[sink, bridge, entry]
#guard !accepted Spec.checkTier1Wide #[sink, direct]
#guard accepted Spec.checkTier1Erased #[sink, direct]
