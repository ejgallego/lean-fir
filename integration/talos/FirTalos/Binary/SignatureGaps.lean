import Fir.Compiler.InventoryProbes
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointCheck
import FirTalos.Binary.JointStringSize
import FirTalos.Binary.JointIntArith
import FirTalos.Binary.JointByteArraySize
import FirTalos.Binary.JointByteArraySizeAndReads
import FirTalos.Binary.JointOfBitVec

/-!
# Coverage at Lean's actual signatures

The table covers each function below as Lean declares it, in every module with that declaration.
`String.getUTF8Byte`, `Int.negSucc`, and `UInt{8,32,64}.ofBitVec` own an argument, and their helpers release it.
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

theorem getUTF8Byte (decl : Declared m stringByte) : All.entry.covers m (.declaration stringByte.name) :=
  .inr (.inl (.inr ⟨_, rfl, rfl, decl⟩))

theorem arrayAlloc {n : Lean.Name} (typed : ArrayAlloc.ArrayAllocTyped m n) :
    All.entry.covers m (.declaration n) :=
  .inr (.inr (.inr (.inl (.inl ⟨_, rfl, typed⟩))))

theorem arrayPush {n : Lean.Name} (typed : ArrayWrite.ArrayPushTyped m n) :
    All.entry.covers m (.declaration n) :=
  .inr (.inr (.inr (.inl (.inr ⟨_, rfl, typed⟩))))

theorem byteArrayEmpty (decl : Declared m ByteArrayEmpty.byteArrayEmptyRow) :
    All.entry.covers m (.declaration ByteArrayEmpty.byteArrayEmptyRow.name) :=
  .inr (.inr (.inr (.inr (.inl (.inl ⟨_, rfl, rfl, decl⟩)))))

theorem byteArrayPush (decl : Declared m ByteArrayPush.byteArrayPushRow) :
    All.entry.covers m (.declaration ByteArrayPush.byteArrayPushRow.name) :=
  .inr (.inr (.inr (.inr (.inl (.inr ⟨_, rfl, rfl, decl⟩)))))

theorem byteArrayCopySlice (decl : Declared m ByteArrayCopySlice.byteArrayCopySliceRow) :
    All.entry.covers m (.declaration ByteArrayCopySlice.byteArrayCopySliceRow.name) :=
  .inr (.inr (.inr (.inr (.inr ⟨_, rfl, rfl, decl⟩))))

theorem intNegSucc (decl : Declared m negSucc) : All.entry.covers m (.declaration negSucc.name) :=
  .inr (.inl (.inl ⟨_, rfl, rfl, decl⟩))

theorem uint8OfBitVec (decl : Declared m OfBitVec.Op.uint8.row) :
    All.entry.covers m (.declaration OfBitVec.Op.uint8.declName) :=
  .inr (.inr (.inl (.inr ⟨_, rfl, .uint8, rfl, decl⟩)))

theorem uint32OfBitVec (decl : Declared m OfBitVec.Op.uint32.row) :
    All.entry.covers m (.declaration OfBitVec.Op.uint32.declName) :=
  .inr (.inr (.inl (.inr ⟨_, rfl, .uint32, rfl, decl⟩)))

theorem uint64OfBitVec (decl : Declared m OfBitVec.Op.uint64.row) :
    All.entry.covers m (.declaration OfBitVec.Op.uint64.declName) :=
  .inr (.inr (.inl (.inr ⟨_, rfl, .uint64, rfl, decl⟩)))

/-! ## The same through Lean's pipeline

Each function calls one declaration. The check answers with the contract of the
joint table for the compiled function. -/

namespace Pipeline

def bytes (s : String) : Nat := s.utf8ByteSize
def chars (s : String) : Nat := s.length
def size (b : ByteArray) : Nat := b.size
def byteAt (s : String) (p : String.Pos.Raw) (h : p < s.rawEndPos) : UInt8 := s.getUTF8Byte p h
def negate (n : Nat) : Int := .negSucc n
def capacity (n : Nat) : Array Nat := Array.emptyWithCapacity n
def create (n : Nat) : Array Nat := Array.mkEmpty n
def push (xs : Array Nat) (v : Nat) := xs.push v
def bv8 (x : BitVec 8) : UInt8 := UInt8.ofBitVec x
def bv32 (x : BitVec 32) : UInt32 := UInt32.ofBitVec x
def bv64 (x : BitVec 64) : UInt64 := UInt64.ofBitVec x
def emptyBytes (n : Nat) : ByteArray := ByteArray.emptyWithCapacity n
def pushByte (b : ByteArray) (v : UInt8) : ByteArray := b.push v
def copyBytes (src : ByteArray) (srcOff : Nat) (dest : ByteArray) (destOff len : Nat) (exact : Bool) : ByteArray :=
  ByteArray.copySlice src srcOff dest destOff len exact

open Lean in
run_cmd Elab.Command.liftCoreM do
  for (entry, covered) in [(``bytes, true), (``chars, true), (``size, true), (``byteAt, true),
      (``negate, true), (``capacity, true), (``create, true), (``push, true),
      (``bv8, true), (``bv32, true), (``bv64, true),
      (``emptyBytes, true), (``pushByte, true), (``copyBytes, true)] do
    let artifact ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry
    let mod := Spec.Module.ofProgram artifact.program (fun _ => { publicIO := false })
    match Check.tableContract? mod #[entry] entry with
    | .ok _ => unless covered do throwError "{entry}: covered, so replace its gap by a coverage proof"
    | .error e => if covered || e != "externals" then throwError "{entry}: refused at {e}"

end Pipeline

end FirTalos.Linking.Joint.SignatureGaps
