import Fir.Compiler.Contract

/-!
A function that calls itself in tail position and reads a lazy constant.
See `bugs/FIR-BUG-wasm-none-cache-set-in-loop.md`.
-/

open Lean Fir.LeanIR Fir.Wasm Fir.Compiler.Contract
abbrev Ty := Lean.Compiler.LCNF.ImpureType.object
def par (n : Name) (t : Expr) : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := false }
def ld (n : Name) (t : Expr) (v : Lean.Compiler.LCNF.LetValue .impure) : Lean.Compiler.LCNF.LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }
def fn (n : Name) (t : Expr) (ps : Array (Lean.Compiler.LCNF.Param .impure)) (c : Lean.Compiler.LCNF.Code .impure) :
    Lean.Compiler.LCNF.Decl .impure :=
  { name := n, levelParams := [], type := t, params := ps, value := .code c, inlineAttr? := none }
def info : Lean.Compiler.LCNF.CtorInfo := { name := `Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }
def big : Lean.Compiler.LCNF.Decl .impure := fn `big Ty #[]
  (.let (ld `n Lean.Compiler.LCNF.ImpureType.tagged (.lit (.nat 3)))
    (.let (ld `p Ty (.ctor info #[.fvar ⟨`n⟩, .fvar ⟨`n⟩])) (.return ⟨`p⟩)))
/-- `self` says whether the function calls itself in tail position. -/
def reader (self : Bool) : ImpureProgram := { decls := #[big,
  fn `loop Ty #[par `x Ty] <|
    .let (ld `c Ty (.fap `big #[])) <|
      .dec ⟨`x⟩ 1 true false none <|
      if self then .let (ld `r Ty (.fap `loop #[.fvar ⟨`c⟩])) (.return ⟨`r⟩) else .return ⟨`c⟩] }
/--
info: self call false: accepted, lowers, compiles
self call true: accepted, lowers, resident linker left 1 function import(s)
-/
#guard_msgs in
#eval show IO Unit from do
  for self in [false, true] do
    let p := reader self
    let m := Fir.LeanIR.Spec.Module.ofProgram p fun n => if n == `big then { initClass := .closedLazy } else {}
    let ok := match Spec.checkTier1Ownership .bits32 m `loop with | .ok _ => "accepted" | .error e => s!"refused {repr e}"
    let hosted := match lowerWithTailCalls p with | .ok _ => "lowers" | .error e => s!"does not lower {e}"
    match compileBinaryArtifact p #[`loop] with
    | .ok _ => IO.println s!"self call {self}: {ok}, {hosted}, compiles"
    | .error e => IO.println s!"self call {self}: {ok}, {hosted}, {(e.splitOn "\"")[1]?.getD e}"
