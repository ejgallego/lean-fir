import Fir.LeanIR.Spec.Ownership.Check
import Fir.Wasm.Lower
import Fir.Compiler.Unrefined

/-! A closure whose function returns an erased value gets too many arguments. See
`bugs/FIR-BUG-wasm-none-erased-result-excess-arguments.md`. -/

open Lean Lean.Compiler Fir.LeanIR
open Lean.Compiler.LCNF.ImpureType (object tobject erased)
def v (n : Name) : FVarId := ⟨n⟩
def param (n : Name) : Spec.Param := ⟨v n, n, tobject, false⟩
def decl (n : Name) (ps : Array Spec.Param) (t : Expr) (body : Spec.Code) : Spec.Decl :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code body }
def lit (n : Name) : LCNF.LetDecl .impure := ⟨v n, n, tobject, .lit (.nat 7)⟩
/- never returns -/
def spin (t : Expr) := decl `spin #[param `y, param `z] t
  (.let ⟨v `u, `u, t, .fap `spin #[.fvar (v `y), .fvar (v `z)]⟩ (.return (v `u)))
def entry := decl `entry #[param `m] tobject
  (.dec (v `m) 1 true false none (.let (lit `p) (.let (lit `q) (.let (lit `s)
    (.let ⟨v `c, `c, object, .pap `spin #[.fvar (v `p)]⟩
    (.let ⟨v `r, `r, tobject, .fvar (v `c) #[.fvar (v `q), .fvar (v `s)]⟩
      (.dec (v `r) 1 true false none (.let (lit `n) (.return (v `n))))))))))
def program (t : Expr) : ImpureProgram := ⟨#[spin t, entry]⟩
def module_ (t : Expr) := Spec.Module.ofProgram (program t)
def running (t : Expr) (n : Nat) : Bool :=
  (Spec.atTime (module_ t) (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "")
    (Spec.start (module_ t) `entry #[.object (.tagged 7 (by decide))] {}) n).isRight
/- `apply_2` has a row for the closure that the entry builds. It calls `spin`. -/
def row (t : Expr) : Bool := (Fir.Wasm.applyCandidateAt 2 (spin t) #[.tobject, .tobject] 1).any fun r =>
  r.2.any fun | .call (.declaration f) => f == `spin | _ => false

#guard (Spec.checkTier1Wide .bits32 (module_ erased) `entry).isOk
#guard Fir.Compiler.Unrefined.unrefined (module_ erased) `entry
#guard running erased 2000
/- Before the repair there was no row, and `apply_2` ended in `unreachable`. -/
#guard (Fir.Wasm.lower (program erased)).isOk
#guard row erased
#guard row tobject
/- The row with an argument left over is the ordinary row and then the second application. So everything that
`spin` does comes before the trap. -/
def callFirst (t : Expr) : Bool :=
  let at_ n := Fir.Wasm.applyCandidateAt n (spin t) #[.tobject, .tobject] 1
  (at_ 1).isSome && at_ 2 == (at_ 1).map fun (matcher, body) => (matcher, body ++ Fir.Wasm.applyExcess 2 1)
#guard callFirst erased
#guard callFirst tobject
