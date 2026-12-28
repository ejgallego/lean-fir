import FirTalos.Binary.JointFailure
import FirTalos.Binary.SourceQuiet
import FirTalos.Binary.ExternalWarmRefines
import FirTalos.HostedSimpleGround

/-!
# The refinement clause of the joint contract

`jointRefines_of` derives `JointRefines` from `JointPlacedObserving`. This is `JointPlaced` for the run that
observes instead of the run within the headroom bound. The older contracts get both from one run of the
linker (`warm_word_placement`).

The source run has no bound here. So it can call a primitive on a heap that no memory represents, and there
the primitive may refuse or report (`Served.total` says nothing about such a heap). The hosted instance is
exhausted before that point (`hosted_exhausts`), and so is the binary.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (FloorLinked)
open FirTalos.HostedValidate
open Fir.Wasm.Emit.BinaryNames (prepare)
open Headroom SourceFailure

variable (prims : Primitives) (host : Spec.Module → TargetOracle)

/-- **Not proved.** `JointPlaced` for the run that observes: every operation of the linked code agrees with
the guarded host, and the code may exhaust memory. It has no source host and no run. -/
def JointPlacedObserving (E : HelperEntry prims host) (K : ClosureEntry host) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry),
    Accepted mod entry →
    PrivateScalarImports mod →
    CoversExternals (fun m n => E.covers m (.declaration n)) mod →
    ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod artifact.artifact.source →
    WarmUnchanged artifact.artifact entries →
    ∃ R c ρ d, MixedParts artifact h R ∧ Linker.Layout R artifact.artifact.linked c ρ ∧
      FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked d c ρ ∧
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded → ∀ init,
      PinnedInstanceOperationsAt R artifact.artifact h.artifact c ρ rows hosts
        (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host mod)) init
        (binarySlots artifact.artifact)

variable {prims host}

/-- The guarded host also serves the strict source host, because a primitive of the table answers every
related request without a report. -/
theorem Served.strict {covers : Spec.Module → Name → Prop} (served : Served prims host covers)
    {m : Spec.Module} {entry : Name} (all : CoversExternals covers m) (prog : ProgramFacts m entry)
    {src : Spec.ExternalOracle .bits32} (admissible : Spec.ExternalOracle.Admissible m src)
    (agrees : Interprets m prims src) (tables : ClosureTables) (reason : String) :
    Followed m tables (strict reason src) (typedTarget m tables (host m)) False := by
  refine ⟨strict_admissible admissible, ?_, False.elim⟩
  intro q h s am args w wf typed live mem vals
  have same := served.oracleRel all prog agrees q h s am args w wf typed live mem vals
  obtain ⟨v, h', _, ok⟩ := served.source all prog agrees w wf typed live mem
  rw [ok] at same
  rw [strict_ok.mpr ⟨ok, rfl⟩]
  exact same

/-- **The clause on refinement** follows from one run of the linker. -/
theorem jointRefines_of {E : HelperEntry prims host} {K : ClosureEntry host}
    (placed : JointPlacedObserving prims host E K) : JointRefines prims host E K := by
  intro mod entries entry src artifact accepted priv admissible agrees covers imports unchanged
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨R, c, ρ, d, parts, layout, linked, operations⟩ :=
    placed artifact h accepted priv covers imports unchanged
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  let tables := ClosureTables.ofModule h.artifact.symbolic
  have related : OracleRel mod (MemRel true tables) src (typedTarget mod tables (host mod)) :=
    E.served.oracleRel covers prog agrees
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src (typedTarget mod tables (host mod)) :=
    compiled_meetsContract_hosted h src _ accepted request admissible related
  have calls : PrivateCalls mod :=
    ⟨priv, fun n decl attr found ext => E.ordinary (covers n ⟨decl, found, attr, ext⟩) found ext⟩
  have empty := (accepted_start accepted).2
  refine binaryArtifactRefines_constants_transferable (tgt := typedTarget mod tables (host mod)) artifact h
    accepted parts layout linked
    (fun hosts resolved rows decoded dec _ init _ _ => operations hosts resolved rows decoded dec init)
    ?_ hosted.1
  intro input initial _ legal start b runs u behavior
  rcases outcome_or_strict_fails calls empty "a" behavior with quiet | ⟨n, tr, w, why, failed⟩
  · exact quiet.imp_right .inl
  · obtain ⟨other, ne, failed'⟩ := strict_fails_twice empty (r := "a") (s := "b") (by decide) failed
    exact .inr (.inr ⟨hosted_exhausts h accepted request legal start
      (E.served.strict covers prog admissible agrees tables "a")
      (E.served.strict covers prog admissible agrees tables "b") failed failed' ne runs,
      outcome_world calls empty behavior⟩)

/-- **What is left of the joint contract**: the run of the linker, for the run that observes and for the run
within the headroom bound. -/
theorem jointContract_of_placed {E : HelperEntry prims host} {K : ClosureEntry host}
    (observing : JointPlacedObserving prims host E K) (bounded : JointPlaced prims host E K) :
    JointContract prims host E K :=
  jointContract_of (jointRefines_of observing) bounded (jointNoFailure E)

end FirTalos.Linking.Joint
