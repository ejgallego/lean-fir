module

public import FirTalos.Binary.JointFailure
public import FirTalos.Binary.SourceQuiet
public import FirTalos.Binary.ExternalWarmRefines
public import FirTalos.HostedSimpleGround

/-!
# The refinement clause of the joint contract

`jointRefines_of` derives `JointRefines` from `JointPlaced`. It uses the operations of the run that observes.

The source run has no bound here. So it can call a primitive on a heap that no memory represents, and there
the primitive may refuse or report (`Served.total` says nothing about such a heap). The hosted instance is
exhausted before that point (`hosted_exhausts`), and so is the binary.
-/

@[expose] public section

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

variable {prims : Primitives} {host : TableHost}

/-- **The clause on refinement** follows from one run of the linker, for programs without closures. -/
theorem jointRefines_of {E : HelperEntry prims host}
    (placed : JointPlaced prims host E (.none host)) : JointRefines prims host E (.none host) := by
  intro mod entries entry src D artifact accepted priv from_ shut calls imports unchanged
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨R, c, ρ, d, parts, layout, linked, operations⟩ :=
    placed.plain artifact h accepted priv calls imports unchanged fun _ _ => id
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  let tables := ClosureTables.ofModule h.artifact.symbolic
  have related : PaidOracleRel mod (MemRel true tables) src (typedTarget mod tables (host tables.descriptors mod)) :=
    E.served.oracleRel E.quiet (shut _) prog from_
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src (typedTarget mod tables (host tables.descriptors mod)) :=
    compiled_meetsContract_hosted_paid h src _ accepted (closuresReady_of_compile h) request from_.admissible related
  refine binaryArtifactRefines_constants_transferable (tgt := typedTarget mod tables (host tables.descriptors mod)) artifact h
    accepted parts layout linked
    (fun hosts resolved rows decoded dec _ init _ _ => (operations hosts resolved rows decoded dec init).1)
    ?_ hosted.1
  exact fun _ _ _ legal start _ runs _ behavior =>
    transferable_of_table E.served E.quiet shut h prog request from_ calls.calls.listed legal start runs behavior

/-- **The joint contract from one statement** about one run of the linker, for programs without closures. -/
theorem jointScoped_of_placed {E : HelperEntry prims host}
    (placed : JointPlaced prims host E (.none host)) : JointScoped prims host E (.none host) :=
  jointScoped_of (jointRefines_of placed) placed (jointNoFailure E)

end FirTalos.Linking.Joint
