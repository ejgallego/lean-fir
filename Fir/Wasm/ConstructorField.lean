module

public import Fir.Wasm.Concrete.Layout

/-! Constructor coordinates shared by the source fragment and resident helpers.
A USize slot has an absolute index after the object prefix. A packed scalar
starts at a byte offset after the full fixed-width prefix. -/

@[expose] public section
set_option autoImplicit false

namespace Fir.Wasm

inductive ConstructorField where
  | object (index : Nat) (kind : AbiKind)
  | usize (index : Nat)
  | scalar (width byteOffset : Nat) (kind : AbiKind)

namespace ConstructorField

/-- Both the object and USize prefixes use four-byte slots on Wasm32. -/
abbrev slotOffset (index : Nat) : Nat :=
  Concrete.headerBytes + Concrete.objectSlotBytes * index

abbrev scalarOffset (width byteOffset : Nat) : Nat :=
  slotOffset width + byteOffset

def offset : ConstructorField → Nat
  | .object index _ | .usize index => slotOffset index
  | .scalar width byteOffset _ => scalarOffset width byteOffset

def read : ConstructorField → RuntimeOp
  | .object i k => .objectProj i k
  | .usize i => .usizeProj i
  | .scalar width off k => .scalarProj width off k

def write : ConstructorField → RuntimeOp
  | .object i k => .objectSet i k
  | .usize i => .usizeSet i
  | .scalar width off k => .scalarSet width off k

end ConstructorField

inductive ConstructorAccess where
  | read (field : ConstructorField)
  | write (field : ConstructorField)
  | other

/-- Every new runtime operation needs a decision here. Both resident passes
use this classification for selection and code generation. -/
@[simp] def RuntimeOp.constructorAccess : RuntimeOp → ConstructorAccess
  | .objectProj i k => .read (.object i k)
  | .usizeProj i => .read (.usize i)
  | .scalarProj width off k => .read (.scalar width off k)
  | .objectSet i k => .write (.object i k)
  | .usizeSet i => .write (.usize i)
  | .scalarSet width off k => .write (.scalar width off k)
  | .literal .. | .allocCtor .. | .cacheSet .. | .partialApply ..
  | .closureApply .. | .closureMatches .. | .closureProj ..
  | .reset .. | .reuse .. | .box .. | .unbox .. | .isShared
  | .setTag .. | .inc .. | .dec .. | .delete | .getTag => .other

@[simp] theorem ConstructorField.read_access (field : ConstructorField) :
    field.read.constructorAccess = .read field := by cases field <;> rfl

@[simp] theorem ConstructorField.write_access (field : ConstructorField) :
    field.write.constructorAccess = .write field := by cases field <;> rfl

end Fir.Wasm
