import NatPrivateWorkspace

/-! A program-instance retained as a retain-control for mixed private operations.
Two borrowed inputs survive two remainder calls interleaved with two powers.
Each power publishes and releases one two-limb result. -/

set_option autoImplicit false

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit
open Lean.Compiler.LCNF.ImpureType (tobject)

namespace NatHeadroom.MixedReplay

private def xId : FVarId := ⟨.num `x 0⟩
private def dId : FVarId := ⟨.num `x 1⟩
private def threeId : FVarId := ⟨`three⟩
private def fortyOneId : FVarId := ⟨`fortyone⟩
private def r1Id : FVarId := ⟨`r1⟩
private def p1Id : FVarId := ⟨`p1⟩
private def r2Id : FVarId := ⟨`r2⟩
private def p2Id : FVarId := ⟨`p2⟩

private def mixedCode : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨threeId, `three, tobject, .lit (.nat 3)⟩ <|
  .let ⟨fortyOneId, `fortyone, tobject, .lit (.nat 41)⟩ <|
  .let ⟨r1Id, `r1, tobject, .fap ``Nat.mod #[.fvar xId, .fvar dId]⟩ <|
  .let ⟨p1Id, `p1, tobject, .fap ``Nat.pow #[.fvar threeId, .fvar fortyOneId]⟩ <|
  .dec p1Id 1 true false none <|
  .dec r1Id 1 true false none <|
  .let ⟨r2Id, `r2, tobject, .fap ``Nat.mod #[.fvar xId, .fvar dId]⟩ <|
  .let ⟨p2Id, `p2, tobject, .fap ``Nat.pow #[.fvar threeId, .fvar fortyOneId]⟩ <|
  .dec p2Id 1 true false none <|
  .return r2Id

private def xParam : Spec.Param := ⟨xId, `x, tobject, true⟩
private def dParam : Spec.Param := ⟨dId, `x, tobject, true⟩
private def threeParam : Spec.Param := ⟨⟨.num `a 0⟩, `a, tobject, false⟩
private def fortyOneParam : Spec.Param := ⟨⟨.num `b 1⟩, `b, tobject, false⟩

private def entryDecl : Spec.Decl :=
  { constDecl with params := #[xParam, dParam], value := .code mixedCode }

private def modDecl : Spec.Decl :=
  { constDecl with name := ``Nat.mod, params := #[xParam, dParam], value := .extern ⟨[]⟩ }

private def powDecl : Spec.Decl :=
  { constDecl with name := ``Nat.pow, params := #[threeParam, fortyOneParam], value := .extern ⟨[]⟩ }

private def module : Spec.Module :=
  Spec.Module.ofProgram ⟨#[entryDecl, modDecl, powDecl]⟩ (fun _ => { publicIO := false })

def emit : IO Unit := do
  let (wasm, descriptor) ← IO.ofExcept (NatHeadroom.Experiment.trial module)
  let bytes ← IO.ofExcept ((Fir.Wasm.Emit.encode wasm).mapError reprStr)
  let directory : System.FilePath := ".deps/nat-headroom/banks"
  IO.FS.createDirAll directory
  IO.FS.writeBinFile (directory / "mixed-banks.wasm") bytes
  IO.FS.writeFile (directory / "layout.tsv")
    s!"{Fir.Compiler.NatBanks.selector}\t{Fir.Compiler.NatBanks.first}\t{Fir.Compiler.NatBanks.second}\t{descriptor.start}\t{descriptor.finish}\n"
  IO.println s!"mixed Nat.mod/Nat.pow module: {bytes.size} bytes, report [{descriptor.start}, {descriptor.finish})"

#eval emit

end NatHeadroom.MixedReplay
