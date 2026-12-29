import FirTalos.Binary.JointFailure
import FirTalos.Binary.SourceQuiet
import FirTalos.Binary.ExternalWarmRefines
import FirTalos.HostedSimpleGround

/-!
# The refinement clause of the joint contract

`jointRefines_of` derives `JointRefines` from `JointPlaced`. It uses the operations of the run that observes.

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

variable {prims : Primitives} {host : Spec.Module → TargetOracle}

/-- The guarded host also serves the strict source host, because a primitive of the table answers every
related request without a report. -/
theorem Served.strict {covers : Spec.Module → Name → Prop} (served : Served prims host covers)
    (quiet : NoPanicCore covers) {m : Spec.Module} {entry : Name} (all : CoversExternals covers m) (prog : ProgramFacts m entry)
    {src : Spec.ExternalOracle .bits32} (admissible : Spec.ExternalOracle.Admissible m src)
    (agrees : Interprets m prims src) (tables : ClosureTables) (reason : String) :
    Followed m tables (strict reason src) (typedTarget m tables (host m)) False := by
  refine ⟨strict_admissible admissible, ?_, False.elim⟩
  intro q h s am args w wf typed live mem vals
  have same := served.oracleRel quiet all prog agrees q h s am args w wf typed live mem vals
  obtain ⟨v, h', _, ok⟩ := served.source quiet all prog agrees w wf typed live mem
  rw [ok] at same
  rw [strict_ok.mpr ⟨ok, rfl⟩]
  exact same

/-- Every source outcome that belongs to a hosted run of the table can be compared with the binary. -/
theorem transferable_of_table {calls : CallGuard} {E : HelperEntry prims host} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    [FirTalos.ClosureShapes.Serves mod.program (.lists calls)] {src : Spec.ExternalOracle .bits32} (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries) (priv : PrivatePrimitives mod)
    (covers : CoversExternals (fun m n => E.covers m (.declaration n)) mod)
    (admissible : Spec.ExternalOracle.Admissible mod src) (agrees : Interprets mod prims src)
    {input : SourceInput} {initial : TargetInit}
    (legal : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial)
    {b : RawTargetBehavior} (runs : instanceRunsIn (.lists calls) hostedServices
      (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host mod)) h.artifact h.exportSymbol initial b)
    {u : SourceBehavior} (behavior : SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input u) :
    Transferable input.rt.world b u := by
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  let tables := ClosureTables.ofModule h.artifact.symbolic
  have calls : PrivateCalls mod :=
    have ordinary n decl attr found ext := E.ordinary (covers n ⟨decl, found, attr, ext⟩) found ext
    ⟨fun n decl found attr ext => priv n decl found attr ext (ordinary n decl attr found ext), ordinary⟩
  have empty := (accepted_start accepted).2
  rcases outcome_or_strict_fails calls empty "a" behavior with quiet | ⟨n, tr, w, why, failed⟩
  · exact quiet.imp_right .inl
  · obtain ⟨other, ne, failed'⟩ := strict_fails_twice empty (r := "a") (s := "b") (by decide) failed
    exact .inr (.inr ⟨hosted_exhausts h accepted request legal start
      (E.served.strict E.quiet covers prog admissible agrees tables "a")
      (E.served.strict E.quiet covers prog admissible agrees tables "b") failed failed' ne runs,
      outcome_world calls empty behavior⟩)

/-- **The clause on refinement** follows from one run of the linker, for programs without closures. -/
theorem jointRefines_of {E : HelperEntry prims host}
    (placed : JointPlaced prims host E (.none host)) : JointRefines prims host E (.none host) := by
  intro mod entries entry src artifact accepted priv admissible agrees covers imports unchanged
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨R, c, ρ, d, parts, layout, linked, operations⟩ :=
    placed.plain artifact h accepted priv covers imports unchanged fun _ _ => id
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  let tables := ClosureTables.ofModule h.artifact.symbolic
  have related : OracleRel mod (MemRel true tables) src (typedTarget mod tables (host mod)) :=
    E.served.oracleRel E.quiet covers prog agrees
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src (typedTarget mod tables (host mod)) :=
    compiled_meetsContract_hosted h src _ accepted (closuresReady_of_compile h) request admissible related
  refine binaryArtifactRefines_constants_transferable (tgt := typedTarget mod tables (host mod)) artifact h
    accepted parts layout linked
    (fun hosts resolved rows decoded dec _ init _ _ => (operations hosts resolved rows decoded dec init).1)
    ?_ hosted.1
  exact fun _ _ _ legal start _ runs _ behavior =>
    transferable_of_table (E := E) h accepted request priv covers admissible agrees legal start runs behavior

/-- **The joint contract from one statement** about one run of the linker, for programs without closures. -/
theorem jointContract_of_placed {E : HelperEntry prims host}
    (placed : JointPlaced prims host E (.none host)) : JointContract prims host E (.none host) :=
  jointContract_of (jointRefines_of placed) placed (jointNoFailure E)

end FirTalos.Linking.Joint
