module

public import Fir.Wasm.Concrete.Layout
public import Fir.Wasm.Lower

/-!
# Width checks for the binary linker

These checks use the lowered module and the concrete layout. Keeping them
independent of the compiler contract lets the compiler and its coverage
proofs share the same executable check.
-/

@[expose] public section

namespace Fir.Compiler.LinkCoverageGeneral.Metadata

open Fir.Wasm

/-- The first capture count which would occupy 2^32 bytes, header included. -/
def captureLimit : Nat := (UInt32.size - Concrete.headerBytes) / Concrete.captureSlotBytes

/-- Bit length of the largest natural whose aligned heap block fits. -/
def naturalBits : Nat :=
  ((UInt32.size - Concrete.headerBytes) / Concrete.naturalLimbBytes - 1) * 64

def operationFits : RuntimeOp → Bool
  | .literal (.str s) _ => s.utf8ByteSize ≤ Concrete.maxImmediatePayload
  | .literal (.nat n) _ => n.log2 < naturalBits
  | .closureMatches _ arity _ => arity < UInt32.size
  | .closureProj _ _ _ index _ => index < captureLimit
  | .partialApply _ arity _ fields _ => arity < UInt32.size && fields.size < captureLimit
  | _ => true

/-- Table cardinalities, followed by one traversal of the operation metadata. -/
def fits (m : Fir.Wasm.Module) : Bool :=
  m.closureDispatch.size < UInt32.size && m.closureDescriptors.size < UInt32.size &&
    m.runtimeOperations.all operationFits

end Fir.Compiler.LinkCoverageGeneral.Metadata
