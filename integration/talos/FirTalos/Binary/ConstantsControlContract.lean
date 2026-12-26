import FirTalos.Binary.ConstantsControl
import FirTalos.Binary.ExternalWarmContract

set_option autoImplicit false

namespace FirTalos.Binary.ConstantsControl

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel

theorem meetsContract_of_check {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (checked : premisesHold = true) {e : Name} (request : e ∈ entries)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries e)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries e) :
    MeetsContract binaryModel artifact src tgt :=
  have ⟨accepted, ops, unchanged, noGround, notGround⟩ := premises_of_check checked request artifact
  FirTalos.Linking.binaryMeetsContract_constants_compiled artifact h accepted request ops unchanged noGround notGround

end FirTalos.Binary.ConstantsControl
