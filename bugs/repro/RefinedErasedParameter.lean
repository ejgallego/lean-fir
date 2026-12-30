import Fir.LeanIR.Spec.Ownership.Check
import Fir.Wasm.Lower
import Fir.Compiler.Unrefined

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

/-! The certificates check the body of a join point where a jump enters it. A join
point that is never entered can therefore pass an object at an erased parameter. -/

def neverEntered (x : Name) (k : Spec.Code) : Spec.Code :=
  .jp ⟨v `j, `j, #[], tobject, .let ⟨v `t, `t, tobject, .fap `sink #[.fvar (v x)]⟩ (.return (v `t))⟩ k
def borrowed (n : Name) : Spec.Param := {param n tobject with borrow := true}
/- A: a direct call -/
def second := decl `second #[param `y tobject, borrowed `x] tobject (neverEntered `x (.return (v `y)))
def callSecond := decl `entry #[param `p tobject, borrowed `q] tobject
  (.let ⟨v `r, `r, tobject, .fap `second #[.fvar (v `p), .fvar (v `q)]⟩ (.return (v `r)))
/- B: an application stores q in a new closure, which is released -/
def loop := decl `loop #[param `z tobject] tobject
  (.let ⟨v `u, `u, tobject, .fap `loop #[.fvar (v `z)]⟩ (.return (v `u)))
def stored := decl `stored #[param `y tobject, param `x tobject, param `z tobject] tobject
  (neverEntered `x (.let ⟨v `w, `w, tobject, .fap `loop #[.fvar (v `y)]⟩ (.unreach tobject)))
def applyStored := decl `entry #[param `p tobject, param `q tobject] tobject
  (.let ⟨v `c, `c, object, .pap `stored #[.fvar (v `p)]⟩
    (.let ⟨v `r, `r, tobject, .fvar (v `c) #[.fvar (v `q)]⟩
      (.dec (v `r) 1 true false none (.let (lit `n) (.return (v `n))))))

#guard Fir.Wasm.erasedOnlyParameter ⟨#[sink, second, callSecond]⟩ second second.params[1]!
#guard accepted Spec.checkTier1Ownership #[sink, second, callSecond]
#guard accepted Spec.checkTier1Wide #[sink, second, callSecond]
#guard Fir.Wasm.erasedOnlyParameter ⟨#[sink, loop, stored, applyStored]⟩ stored stored.params[1]!
#guard accepted Spec.checkTier1Wide #[sink, loop, stored, applyStored]
#guard (Fir.Wasm.lower ⟨#[sink, loop, stored, applyStored]⟩).isOk

/-! The contract excludes both, and an entry whose own parameter is refined. -/
def unrefined (ds : Array Spec.Decl) : Bool := Fir.Compiler.Unrefined.unrefined (Spec.Module.ofProgram ⟨ds⟩) `entry
#guard !unrefined #[sink, second, callSecond]
#guard !unrefined #[sink, loop, stored, applyStored]
#guard !unrefined #[sink, direct]
