import Fir.Compiler.InventoryProbes
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointCheck
import FirTalos.Binary.JointStringSize
import FirTalos.Binary.JointIntArith
import FirTalos.Binary.JointByteArraySize
import FirTalos.Binary.JointByteArraySizeAndReads

/-!
# Coverage at Lean's actual signatures

The table covers the size functions as Lean declares them. The other theorems are
gaps: each incompatibility is quantified over all modules with that declaration.
Replace a gap by a coverage proof when the helper and the ownership argument are ready.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.SignatureGaps
open Fir.LeanIR Fir.Compiler.PrimitiveSignatures

variable {m : Spec.Module}

private theorem sizeShape {r : Row} (decl : Declared m r) (shape : r.params = [(.object, true)])
    (result : r.result = .tagged) :
    ∃ d attr p, m.program.findDecl? r.name = some d ∧ d.value = .extern attr ∧
      Spec.isPanicCore r.name attr = false ∧ d.params = #[p] ∧ p.borrow = true ∧
      ImpureType.ofExpr? d.type = some .tagged := by
  obtain ⟨d, attr, found, ext, quiet, _, params, typ⟩ := decl
  rw [result] at typ
  cases ps : d.params.toList with
  | nil => simp [Row.expected, shape, Spec.RC.signature, ps] at params
  | cons p rest =>
    simp only [Row.expected, shape, Spec.RC.signature, ps, List.map_cons, List.map_nil,
      List.cons.injEq, Prod.mk.injEq, List.map_eq_nil_iff] at params
    obtain ⟨⟨_, borrowed⟩, rfl⟩ := params
    exact ⟨d, attr, p, found, ext, quiet, Array.toList_inj.mp ps, borrowed, typ⟩

theorem utf8ByteSize (decl : Declared m stringBytes) :
    StringSize.StringSizeTyped m stringBytes.name := ⟨.inl rfl, sizeShape decl rfl rfl⟩

theorem length (decl : Declared m stringLength) :
    StringSize.StringSizeTyped m stringLength.name := ⟨.inr rfl, sizeShape decl rfl rfl⟩

theorem byteArraySize (decl : Declared m arrayBytes) :
    ByteArraySize.ByteArraySizeTyped m arrayBytes.name := ⟨rfl, sizeShape decl rfl rfl⟩

theorem getUTF8Byte (decl : Declared m stringByte) :
    ¬ ByteArraySizeAndReads.StringGetUTF8ByteTyped m stringByte.name := by
  rintro ⟨_, d, _, p, q, z, found, _, _, ps, _, borrowed, _⟩
  have mismatch := (decl.import_and_borrows found).2
  simp [ps, stringByte, borrowed] at mismatch

theorem intNegSucc (decl : Declared m negSucc) :
    ¬ IntArith.OneObject m negSucc.name := by
  rintro ⟨d, _, found, _, _, _, borrowed, _⟩
  have mismatch := congrArg (fun flags => List.all flags id) ((decl.import_and_borrows found).2)
  simp [List.all_map, negSucc, borrowed] at mismatch

/-! ## The same through Lean's pipeline

Each function calls one declaration. The check answers with the contract of the
joint table for the compiled function, or refuses its external declarations. -/

namespace Pipeline

def bytes (s : String) : Nat := s.utf8ByteSize
def chars (s : String) : Nat := s.length
def size (b : ByteArray) : Nat := b.size
def byteAt (s : String) (p : String.Pos.Raw) (h : p < s.rawEndPos) : UInt8 := s.getUTF8Byte p h
def negate (n : Nat) : Int := .negSucc n

open Lean in
run_cmd Elab.Command.liftCoreM do
  for (entry, covered) in [(``bytes, true), (``chars, true), (``size, true), (``byteAt, false), (``negate, false)] do
    let artifact ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry
    let mod := Spec.Module.ofProgram artifact.program (fun _ => { publicIO := false })
    match Check.tableContract? mod #[entry] entry with
    | .ok _ => unless covered do throwError "{entry}: covered, so replace its gap by a coverage proof"
    | .error e => if covered || e != "externals" then throwError "{entry}: refused at {e}"

end Pipeline

end FirTalos.Linking.Joint.SignatureGaps
