import Fir.LeanIR.Spec.OwnershipArgs
import Fir.Wasm.ValidateLaws

/-!
# Checked source signatures for private primitives

The ownership checker reads the ordered type and borrow pairs. The linker
sees only the ABI projection. Keep both views of each declaration together.
The registry describes Lean's actual signatures. Membership does not
establish that a helper handles the corresponding ownership or value range.
-/

set_option autoImplicit false
namespace Fir.Compiler.PrimitiveSignatures
open Lean Fir.LeanIR Fir.Wasm

structure Row where
  name : Name
  params : List (ImpureType × Bool)
  result : ImpureType

private def sizeOfBorrowed (name : Name) : Row :=
  ⟨name, [(.object, true)], .tagged⟩

def stringBytes := sizeOfBorrowed `String.utf8ByteSize
def stringLength := sizeOfBorrowed `String.length
def arrayBytes := sizeOfBorrowed `ByteArray.size
def stringByte : Row :=
  ⟨`String.getUTF8Byte, [(.object, true), (.tobject, false), (.erased, false)], .scalar .uint8⟩
def negSucc : Row := ⟨`Int.negSucc, [(.tobject, false)], .tobject⟩

def rows := [stringBytes, stringLength, arrayBytes, stringByte, negSucc]

theorem unique : (rows.map Row.name).Nodup := by decide +kernel

def Row.expected (r : Row) : List Spec.RC.Expected :=
  r.params.map fun (t, borrowed) => (some t, borrowed)

/-- The same declaration check for proof consumers and executable probes. -/
def Row.Matches (r : Row) (d : Spec.Decl) : Prop :=
  d.name = r.name ∧ Spec.RC.signature d.params.toList = r.expected ∧
    ImpureType.ofExpr? d.type = some r.result

instance (r : Row) (d : Spec.Decl) : Decidable (r.Matches d) := by
  unfold Row.Matches
  infer_instance

def Declared (m : Spec.Module) (r : Row) : Prop :=
  ∃ d attr, m.program.findDecl? r.name = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore r.name attr = false ∧ r.Matches d

/-- Return evidence for the actual external declaration, including ownership.
The check uses the proposition itself, so no Boolean mirror can drift. -/
def declared? (m : Spec.Module) (r : Row) : Option (PLift (Declared m r)) := do
  match found : m.program.findDecl? r.name with
  | none => none
  | some d =>
    match ext : d.value with
    | .code _ => none
    | .extern attr =>
      if h : r.Matches d ∧ Spec.isPanicCore r.name attr = false then
        return ⟨⟨d, attr, found, ext, h.2, h.1⟩⟩
      else none

/-- Only the lowering forgets the borrow flag. A void parameter has an
erased lane, while a void return has no lane, as in ExternalTypes.signature. -/
def Row.abi (r : Row) : Signature :=
  { params := (r.params.map fun p => (impureTypeToAbiKind? p.1).getD .erased).toArray
    results := (impureTypeToAbiKind? r.result).toList.toArray }

end Fir.Compiler.PrimitiveSignatures
