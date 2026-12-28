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

private theorem stringResult {r : Row} (decl : Declared m r) (result : r.result = .tagged) :
    ¬ StringSize.StringSizeTyped m r.name := by
  rintro ⟨_, d, _, _, found, _, _, _, _, typ⟩
  have mismatch := (decl.shape found).2.2
  rw [typ, result] at mismatch
  contradiction

theorem utf8ByteSize (decl : Declared m stringBytes) :
    ¬ StringSize.StringSizeTyped m stringBytes.name := stringResult decl rfl

theorem length (decl : Declared m stringLength) :
    ¬ StringSize.StringSizeTyped m stringLength.name := stringResult decl rfl

theorem byteArraySize (decl : Declared m arrayBytes) :
    ¬ ByteArraySize.ByteArraySizeTyped m arrayBytes.name := by
  rintro ⟨_, d, _, _, found, _, _, _, _, typ⟩
  have mismatch := (decl.shape found).2.2
  rw [typ] at mismatch
  contradiction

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

end FirTalos.Linking.Joint.SignatureGaps
