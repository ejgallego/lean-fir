import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointStringSize
import FirTalos.Binary.JointIntArith
import FirTalos.Binary.JointByteArraySize
import FirTalos.Binary.JointByteArraySizeAndReads

/-!
# Coverage gaps at Lean's actual signatures

Each incompatibility is quantified over all modules with that declaration.
Replace each negative control by a coverage proof when the corresponding
helper and ownership or size argument are ready.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.SignatureGaps
open Fir.LeanIR Fir.Compiler.PrimitiveSignatures

variable {m : Spec.Module}

private theorem declaredShape {r : Row} (decl : Declared m r) {d : Spec.Decl}
    (found : m.program.findDecl? r.name = some d) : r.Matches d := by
  obtain ⟨_, _, known, _, _, ok⟩ := decl
  cases Option.some.inj (found.symm.trans known)
  exact ok

private theorem stringResult {r : Row} (decl : Declared m r) (result : r.result = .tagged) :
    ¬ StringSize.StringSizeTyped m r.name := by
  rintro ⟨_, d, _, _, found, _, _, _, _, typ⟩
  have mismatch := (declaredShape decl found).2.2
  rw [typ, result] at mismatch
  contradiction

theorem utf8ByteSize (decl : Declared m stringBytes) :
    ¬ StringSize.StringSizeTyped m stringBytes.name := stringResult decl rfl

theorem length (decl : Declared m stringLength) :
    ¬ StringSize.StringSizeTyped m stringLength.name := stringResult decl rfl

theorem byteArraySize (decl : Declared m arrayBytes) :
    ¬ ByteArraySize.ByteArraySizeTyped m arrayBytes.name := by
  rintro ⟨_, d, _, _, found, _, _, _, _, typ⟩
  have mismatch := (declaredShape decl found).2.2
  rw [typ] at mismatch
  contradiction

private theorem borrows {r : Row} (decl : Declared m r) {d : Spec.Decl}
    (found : m.program.findDecl? r.name = some d) :
    d.params.toList.map (·.borrow) = r.params.map Prod.snd := by
  have eq := congrArg (List.map Prod.snd) (declaredShape decl found).2.1
  simpa [Spec.RC.signature, Row.expected, Function.comp_def] using eq

theorem getUTF8Byte (decl : Declared m stringByte) :
    ¬ ByteArraySizeAndReads.StringGetUTF8ByteTyped m stringByte.name := by
  rintro ⟨_, d, _, p, q, z, found, _, _, ps, _, borrowed, _⟩
  have mismatch := borrows decl found
  simp [ps, stringByte, borrowed] at mismatch

theorem intNegSucc (decl : Declared m negSucc) :
    ¬ IntArith.OneObject m negSucc.name := by
  rintro ⟨d, _, found, _, _, _, borrowed, _⟩
  have mismatch := congrArg (fun flags => List.all flags id) (borrows decl found)
  simp [List.all_map, negSucc, borrowed] at mismatch

end FirTalos.Linking.Joint.SignatureGaps
