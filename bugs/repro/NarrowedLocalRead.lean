import Fir.Compiler.Contract

/-!
The linker narrows a local to `tagged`, and then refuses its own module.
See `bugs/FIR-BUG-wasm-none-narrowed-local-read.md`.
-/

open Lean Fir.LeanIR Fir.Wasm Fir.Compiler.Contract
abbrev Ty := Lean.Compiler.LCNF.ImpureType.tobject
abbrev Bit := Lean.Compiler.LCNF.ImpureType.uint8
def par (n : Name) (t : Expr) (b : Bool) : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := b }
def ld (n : Name) (t : Expr) (v : Lean.Compiler.LCNF.LetValue .impure) : Lean.Compiler.LCNF.LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }
def no : Lean.Compiler.LCNF.CtorInfo := { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
def natSub : Lean.Compiler.LCNF.Decl .impure :=
  { name := `Nat.sub, params := #[par `a Ty true, par `c Ty true], levelParams := [], type := Ty
    inlineAttr? := none, value := .extern ⟨[.standard `all "lean_nat_sub"]⟩ }
/-- `f x := let s := 9 - x`, and then a jump with `s` to `jp j p g := (if g is false then dec p; return 7)`.
The literal has the type `t`. -/
def program (t : Expr) : ImpureProgram := { decls := #[natSub,
  { name := `f, levelParams := [], type := Bit, params := #[par `x Ty true], inlineAttr? := none
    value := .code <|
    .jp ⟨⟨`j⟩, `j, #[par `p Ty false, par `g Bit false], Bit,
        .cases ⟨`Bool, Bit, ⟨`g⟩, #[.ctorAlt no (.dec ⟨`p⟩ 1 true false none
          (.let (ld `r Bit (.lit (.uint8 7))) (.return ⟨`r⟩)))]⟩⟩ <|
      .let (ld `l t (.lit (.nat 9))) <| .let (ld `s Ty (.fap `Nat.sub #[.fvar ⟨`l⟩, .fvar ⟨`x⟩])) <|
      .let (ld `b Bit (.lit (.uint8 0))) (.jmp ⟨`j⟩ #[.fvar ⟨`s⟩, .fvar ⟨`b⟩]) }] }
/--
info: literal of type tagged: accepted, supported true, invalidLocalRefinement true
literal of type tobject: accepted, supported true, compiles
-/
#guard_msgs in
#eval show IO Unit from do
  for (name, t) in [("tagged", Lean.Compiler.LCNF.ImpureType.tagged), ("tobject", Ty)] do
    let p := program t
    let m := Fir.LeanIR.Spec.Module.ofProgram p fun _ => {}
    let ok := match Spec.checkTier1Ownership .bits32 m `f with | .ok _ => "accepted" | .error e => s!"refused {repr e}"
    let end_ := match compileBinaryArtifact p #[`f] with
      | .ok _ => "compiles" | .error e => s!"invalidLocalRefinement {(e.splitOn "invalidLocalRefinement").length == 2}"
    IO.println s!"literal of type {name}: {ok}, supported {supportedProgram p}, {end_}"
