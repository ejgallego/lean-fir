import Fir.Compiler.Contract
import Fir.Compiler.LCNF
import Lean.Elab.Command

/-!
# Every resident primitive compiles on its own

The binary backend supports the declarations that the resident linker
implements. For each of them this module takes the signature from Lean's own
pipeline and compiles a program with a single call to it. A helper that relies
on another helper family is thus tested without a program that installs that
family by accident.
-/

namespace Fir.Compiler.InventoryProbes

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit

/-- Declarations of client libraries. Core Lean gives them no signature. -/
def clientDeclarations : Array Name := #[
  `UInt32.log2Clz, `UInt64.ctzFast, `ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE,
  `ByteArray.ugetUInt64LE, `ByteArray.pushUInt64LE, `ByteArray.ugetUInt32LE]

def inventory : Array Name :=
  ResidentLinker.closedApplicationExternalDeclarations.filter
    (!ExternalRuntime.mathDeclarations.contains ·)

/-- A function that passes its parameters to `sig` and returns the result. -/
def singleCall (sig : LCNF.Signature .impure) : ImpureProgram :=
  let callee : LCNF.Decl .impure := {
    name := sig.name
    levelParams := sig.levelParams
    type := sig.type
    params := sig.params
    safe := sig.safe
    value := .extern ⟨[]⟩
    inlineAttr? := none }
  let result : FVarId := ⟨`result⟩
  let call := .fap sig.name (sig.params.map fun p => .fvar p.fvarId)
  let body := .let ⟨result,`result,sig.type,call⟩ (.return result)
  ⟨#[{ callee with name := `caller, value := .code body }, callee]⟩

run_cmd Elab.Command.liftCoreM do
  let mut unknown := #[]
  for name in inventory do
    let some sig ← LCNF.getImpureSignature? name | unknown := unknown.push name
    let program := singleCall sig
    unless supportedProgram program do throwError "{name}: caller is not supported"
    if let .error error := compileBinary program #[`caller] then
      throwError "{name}: {error}"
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
