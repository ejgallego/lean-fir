import Fir.Compiler.Contract

/-!
The linker replaced calls of functions that the program defines itself.
See `bugs/FIR-BUG-wasm-none-defined-helper-name.md`.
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
/-- The program defines `n x y := 7`, and `f x := let s := x - x; let r := n s x; dec s; return r`. -/
def program (n : Name) : ImpureProgram := { decls := #[natSub,
  { name := n, params := #[par `a Ty true, par `c Ty true], levelParams := [], type := Bit, inlineAttr? := none
    value := .code <| .let (ld `z Bit (.lit (.uint8 7))) (.return ⟨`z⟩) },
  { name := `f, levelParams := [], type := Bit, params := #[par `x Ty true], inlineAttr? := none
    value := .code <| .let (ld `s Ty (.fap `Nat.sub #[.fvar ⟨`x⟩, .fvar ⟨`x⟩])) <|
      .let (ld `r Bit (.fap n #[.fvar ⟨`s⟩, .fvar ⟨`x⟩])) <| .dec ⟨`s⟩ 1 true false none <| .return ⟨`r⟩ }] }
partial def calls (is : List Fir.Wasm.Instruction) : List Name := is.flatMap fun
  | .call (.declaration n) => [n]
  | .block _ b | .loop _ b => calls b
  | .ifElse a b => calls a ++ calls b
  | _ => []
/--
info: mine: accepted, supported true, f calls [fir_big_ext_Nat_sub, mine, fir_release_0]
Int.decEq: accepted, supported true, f calls [fir_big_ext_Nat_sub, Int.decEq, fir_release_0]
Nat.decEq: accepted, supported true, f calls [fir_big_ext_Nat_sub, Nat.decEq, fir_release_0]
Nat.decLt: accepted, supported true, f calls [fir_big_ext_Nat_sub, Nat.decLt, fir_release_0]
UInt32.decEq: accepted, supported true, f calls [fir_big_ext_Nat_sub, UInt32.decEq, fir_release_0]
UInt8.ofNat: accepted, supported true, f calls [fir_big_ext_Nat_sub, UInt8.ofNat, fir_release_0]
-/
#guard_msgs in
#eval show IO Unit from do
  for n in [`mine, `Int.decEq, `Nat.decEq, `Nat.decLt, `UInt32.decEq, `UInt8.ofNat] do
    let p := program n
    let m := Fir.LeanIR.Spec.Module.ofProgram p fun _ => {}
    let ok := match Spec.checkTier1Ownership .bits32 m `f with | .ok _ => "accepted" | .error e => s!"refused {repr e}"
    let result := match compileBinaryArtifact p #[`f] with
      | .ok a => match a.linked.functions.find? fun (g : Fir.Wasm.Function) => g.name == `f with
          | some f => s!"f calls {calls f.body}"
          | none => "no f"
      | .error _ => "refused"
    IO.println s!"{n}: {ok}, supported {supportedProgram p}, {result}"
