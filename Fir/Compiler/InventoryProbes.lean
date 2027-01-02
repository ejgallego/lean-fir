module

public import Fir.Compiler.Contract
public import Fir.Compiler.LCNF
public import Lean.Elab.Command
meta import Fir.Compiler.Contract
meta import Fir.Compiler.LCNF
meta import Lean.Elab.Command

/-!
# Every resident primitive compiles on its own

The binary backend supports the declarations that the resident linker
implements. For each of them this module takes the signature from Lean's own
pipeline, compares it with the linker's, and compiles a program with a single
call to it. A helper that relies
on another helper family is thus tested without a program that installs that
family by accident.
-/

@[expose] public section

namespace Fir.Compiler.InventoryProbes

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit

/-- Declarations of client libraries. Core Lean gives them no signature. -/
def clientDeclarations : Array Name := #[
  `UInt32.log2Clz, `UInt64.ctzFast, `ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE,
  `ByteArray.ugetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.ugetUInt32LE]

/-- All primitive names in the resident linker's typed inventory. -/
def inventory : Array Name := ResidentLinker.residentSignatures.map (·.1)

def callee (sig : LCNF.Signature .impure) : LCNF.Decl .impure := {
  name := sig.name
  levelParams := sig.levelParams
  type := sig.type
  params := sig.params
  safe := sig.safe
  value := .extern ⟨[]⟩
  inlineAttr? := none }

/-- A function that passes its parameters to `sig` and returns the result. -/
def singleCall (sig : LCNF.Signature .impure) : ImpureProgram :=
  let callee := callee sig
  let result : FVarId := ⟨`result⟩
  let call := .fap sig.name (sig.params.map fun p => .fvar p.fvarId)
  let body := .let ⟨result,`result,sig.type,call⟩ (.return result)
  ⟨#[{ callee with name := `caller, value := .code body }, callee]⟩

run_cmd Elab.Command.liftCoreM do
  let mut unknown := #[]
  let mut different := #[]
  for (name, expected) in ResidentLinker.residentSignatures do
    let some sig ← LCNF.getImpureSignature? name | unknown := unknown.push name
    let .ok import_ := externalImport (callee sig) | throwError "{name}: no lowered signature"
    unless import_.signature == expected do
      different := different.push s!"{name}: Lean {repr import_.signature.params} → {repr import_.signature.results}, linker {repr expected.params} → {repr expected.results}"
    let program := singleCall sig
    unless supportedProgram program do throwError "{name}: caller is not supported"
    unless residentExtern (callee sig) do throwError "{name}: outside the binary domain"
    if let .error error := compileBinary program #[`caller] then
      throwError "{name}: {error}"
  unless different.isEmpty do throwError "{different}"
  unless unknown == clientDeclarations do
    throwError "primitives without a Lean signature: {unknown}"

def hashOf (s : String) : UInt64 := s.hash
def sameName (a b : Lean.Name) : Bool := a.beq b

-- The same through the whole pipeline. Neither program uses a String operation.
run_cmd Elab.Command.liftCoreM do
  for entry in [``hashOf,``sameName] do
    let artifact ← withoutModifyingEnv <| Lcnf.compileEntry entry
    if let .error error := compileBinary artifact.program #[entry] then
      throwError "{entry}: {error}"

end Fir.Compiler.InventoryProbes
