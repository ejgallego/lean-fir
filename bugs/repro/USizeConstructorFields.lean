import Fir.Compiler.LinkCoverage

/-! Emit closed fixtures for the engine checks in usize-constructor-fields.mjs. -/
set_option autoImplicit false
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open Lean.Compiler.LCNF.ImpureType (object tobject usize uint32)
open Fir.Compiler.LinkCoverage

namespace USizeFields

private def p : FVarId := ⟨`p⟩
private def o : FVarId := ⟨`o⟩
private def u : FVarId := ⟨`u⟩
private def s : FVarId := ⟨`s⟩
private def r : FVarId := ⟨`r⟩
private def param (v : FVarId) (t : Expr) (borrow := false) : LCNF.Param .impure := ⟨v, v.name, t, borrow⟩
private def entry (n : Name) (ps : Array (LCNF.Param .impure)) (t : Expr) (k : LCNF.Code .impure) : LCNF.Decl .impure :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code k }
private def reader (n : Name) (t : Expr) (v : LCNF.LetValue .impure) :=
  entry n #[param p object true] t <| .let ⟨r, `r, t, v⟩ <| .return r
private def mixed : ImpureProgram := ⟨#[
  entry `make #[param o tobject, param u usize, param s uint32] object <|
    .let ⟨p, `p, object, .ctor ⟨`Mixed.mk, 0, 1, 1, 4⟩ #[.fvar o]⟩ <|
    .uset p 1 u <| .sset p 2 0 s uint32 <| .return p,
  reader `readU usize (.uproj 1 p),
  reader `readS uint32 (.sproj 2 0 p),
  entry `readO #[param p object true] tobject <|
    .let ⟨r, `r, tobject, .oproj 0 p⟩ <| .inc r 1 true false <| .return r]⟩

-- These indices probe representability only. The engine executes in-bounds accesses.
private def reads (i : Nat) : ImpureProgram :=
  ⟨#[reader `readU usize (.uproj i p)]⟩

private def writes (i : Nat) : ImpureProgram :=
  ⟨#[entry `writeU #[param u usize] object <|
    .let ⟨p, `p, object, .ctor ⟨`BoxU.mk, 0, 0, 1, 0⟩ #[]⟩ <|
      .uset p i u <| .return p]⟩

#guard ConstructorField.slotOffset 1073741815 == 4294967292
#guard ConstructorField.slotOffset 1073741816 == 4294967296
#guard [reads, writes].all fun probe =>
  supportedProgram (probe 1073741815) && !supportedProgram (probe 1073741816)

private def emit (label : String) (m : Spec.Module) : IO Unit := do
  let entries := m.program.decls.map (·.name)
  for n in entries do
    unless (Spec.checkTier1Ownership .bits32 m n).isOk do
      throw (IO.userError s!"{label} failed ownership checking at {n}")
  unless supportedProgram m.program do throw (IO.userError s!"{label} failed the fragment check")
  let .ok art := compileBinaryArtifact m.program entries
    | throw (IO.userError s!"{label} failed compilation")
  unless art.linked.imports.isEmpty && art.linked.runtimeOperations.isEmpty &&
      (validateModule art.linked).isOk do
    throw (IO.userError s!"{label} failed closed module validation")
  IO.FS.writeBinFile (".deps/field-probes/" ++ label ++ ".wasm") art.bytes

def run : IO Unit := do
  IO.FS.createDirAll ".deps/field-probes"
  emit "uproj" uprojCounterexampleModule
  emit "uset" usetCounterexampleModule
  emit "reserved" reservedLocalCounterexampleModule
  emit "mixed" (Spec.Module.ofProgram mixed)

end USizeFields

def main : IO Unit := USizeFields.run
