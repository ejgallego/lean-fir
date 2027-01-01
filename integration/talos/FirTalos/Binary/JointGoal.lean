import FirTalos.Binary.JointCorrect
import FirTalos.Binary.MainTheorem

/-!
# The final goal, with coverage proved

`goal_of_gaps` leaves two conditions open. `covers_typedBinaryBackend` proves one of them,
so only the gaps of the joint table are left.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary FirTalos.Binary.BinaryModel

/-- **The final goal of FIR, from what is open.** If no accepted program has a gap, then the
compiler to WebAssembly bytes is verified. The other parts of the goal are proved. -/
theorem goal_of_gaps_covered
    (closed : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      PublicImported m (binaryImports art.artifact) → Gaps art) : CompilerV2Goal binaryModel callPrimitives :=
  goal_of_gaps closed MainTheorem.covers_typedBinaryBackend

end FirTalos.Linking.Joint
