import FirTalos.Binary.ExternalArgumentBounds
import FirTalos.Binary.BinaryModel

/-!
# Transport across a source-valid argument guard

On requests related to a well-formed source request, a valid argument guard
cannot change the target oracle. This transports host laws and the binary
contract, including the host witnesses carried by binary headroom.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ExternalOracleBridge

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel

variable {m : Spec.Module} {check : ArgumentGuard}
  {HeapRel : HeapRelation} {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- A well-formed source request and related arguments always pass the guard. -/
theorem ValidGuard.oracleRel (valid : ValidGuard m check) :
    OracleRel m HeapRel src tgt ↔ OracleRel m HeapRel src (guardedTarget check tgt) := by
  constructor
  · intro rel req h mem am args world wf typed live heapRel trace
    have passes := valid req am args wf trace
    simpa [guardedTarget, passes] using rel req h mem am args world wf typed live heapRel trace
  · intro rel req h mem am args world wf typed live heapRel trace
    have passes := valid req am args wf trace
    simpa [guardedTarget, passes] using rel req h mem am args world wf typed live heapRel trace

/-- A valid guard leaves the frugality bounds unchanged on related requests. -/
theorem ValidGuard.frugal (valid : ValidGuard m check) :
    Frugal m HeapRel src tgt ↔ Frugal m HeapRel src (guardedTarget check tgt) := by
  constructor
  · intro frugal req h mem am args world wf typed live heapRel trace
    have passes := valid req am args wf trace
    simpa [guardedTarget, passes] using frugal req h mem am args world wf typed live heapRel trace
  · intro frugal req h mem am args world wf typed live heapRel trace
    have passes := valid req am args wf trace
    simpa [guardedTarget, passes] using frugal req h mem am args world wf typed live heapRel trace

/-- Admissibility and source interpretation stay fixed. Only the oracle
relation component needs transport. -/
theorem ValidGuard.hosts {prims : Primitives} (valid : ValidGuard m check) :
    Hosts m prims HeapRel src tgt ↔ Hosts m prims HeapRel src (guardedTarget check tgt) := by
  constructor
  · rintro ⟨admissible, interprets, related⟩
    exact ⟨admissible, interprets, (valid.oracleRel).mp related⟩
  · rintro ⟨admissible, interprets, related⟩
    exact ⟨admissible, interprets, (valid.oracleRel).mpr related⟩

variable {entries : Array Name} {entry : Name}

/-- `MeetsContract` is invariant under a valid guard for every typed binary
artifact. Binary execution ignores the oracle. The only oracle-dependent
clause is headroom, whose hosted and frugal witnesses transport by the laws
above. -/
theorem ValidGuard.binary_iff
    {check : ArgumentGuard} (valid : ValidGuard m check)
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt ↔
      MeetsContract binaryModel art src (guardedTarget check tgt) := by
  have headroom_iff (input : SourceInput) (init : TargetInit) :
      binaryHeadroom art.artifact tgt m entry input init ↔
        binaryHeadroom art.artifact (guardedTarget check tgt) m entry input init := by
    unfold binaryHeadroom
    constructor
    · rintro ⟨bound, prims, source, hosts, frugal, small⟩
      exact ⟨bound, prims, source, (valid.hosts (HeapRel := binaryHeapRel art.artifact)).mp hosts,
        (valid.frugal (HeapRel := binaryHeapRel art.artifact)).mp frugal, small⟩
    · rintro ⟨bound, prims, source, hosts, frugal, small⟩
      exact ⟨bound, prims, source, (valid.hosts (HeapRel := binaryHeapRel art.artifact)).mpr hosts,
        (valid.frugal (HeapRel := binaryHeapRel art.artifact)).mpr frugal, small⟩
  have fits_eq : binaryModel.FitsHeadroom art.artifact tgt m entry =
      binaryModel.FitsHeadroom art.artifact (guardedTarget check tgt) m entry := by
    funext input init
    exact propext (headroom_iff input init)
  have behaves_eq : binaryModel.Behaves tgt =
      binaryModel.Behaves (guardedTarget check tgt) := by
    rfl
  have cut_eq : binaryModel.ValidCut tgt art.artifact art.exportSymbol =
      binaryModel.ValidCut (guardedTarget check tgt) art.artifact art.exportSymbol := by
    funext init trace world witness
    rfl
  unfold MeetsContract
  simp only [fits_eq, behaves_eq, cut_eq]

end FirTalos.Binary.ExternalOracleBridge
