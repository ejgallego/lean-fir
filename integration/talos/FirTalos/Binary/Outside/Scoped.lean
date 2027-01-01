import FirTalos.Binary.Outside.ScreenApplication
import FirTalos.Binary.Outside.QuietEntry
import FirTalos.Binary.Outside.SafeReplay

/-!
# Linking from reachability of source declarations

The strict oracle agrees with the scoped oracle on every representable,
paid request. It witnesses that the screened environment preserves the
hosted execution. The ordinary hosted refinement still supplies the
original result relation, including the final caches.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentAllocator FirTalos.Resident.Reuse
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryPureBridge
open FirTalos.Binary.HelperStays (FloorLinked ClosureOps)
open Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.HostedValidate
open Headroom
open SourceFailure

variable {prims : Primitives} {host : TableHost}

theorem scoped_of_reaches (E : HelperEntry prims host)
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {D : ClosureDescriptorTable}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (priv : PrivatePrimitives mod)
    (from_ : ScopedHost (E.scope mod) mod prims src)
    (shut : ∀ D, Declines (E.scope mod) (host D mod))
    (calls : InScope (E.scope mod) mod entry artifact.artifact.source) :
    MeetsContract binaryModel artifact src (host D mod) := by
  let K := ClosureEntry.pair host
  have every : AllClosures K := fun op one => ⟨op, rfl, one⟩
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨R, c, ρ, dsc, parts, layout, linked, placed⟩ :=
    ProbeFlow.screened E artifact h accepted priv calls (shut _)
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  let tables := ClosureTables.ofModule h.artifact.symbolic
  let tgt := typedTarget mod tables (host tables.descriptors mod)
  have operations {hosts rows decoded} (resolved : resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts)
      (d : Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded) (init : TargetInit) (g : Nat)
      (heap : Linker.HeapStart artifact.artifact.linked g) :
      ∃ cells, AppCells K artifact.artifact.linked (translated artifact.artifact.linked rows) ρ
          artifact.artifact.source.cacheGlobalCount g cells ∧
        ScreenOperations K R artifact.artifact h.artifact c ρ rows hosts tgt init (binarySlots artifact.artifact) g
          cells := by
    obtain ⟨cells, _, fit, all⟩ := placed hosts resolved rows decoded d g heap
    exact ⟨cells, fit, all init⟩
  have checked := (accepted_start accepted).1
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  obtain ⟨hosts', guarded⟩ := resolveHosts_reuse (reuse := .lists (fitGuard mod)) resolve
  have oracle : PaidOracleRel mod (MemRel true tables) src tgt :=
    E.served.oracleRel E.quiet (shut _) prog from_
  have strictRel : PaidOracleRel mod (MemRel true tables) (strict "unselected" src) tgt := by
    intro q heap s am args w wf typed live paid mem vals
    have same := E.served.wrapped (f := strict "unselected" src) E.quiet prog from_
      (fun ok => strict_ok.mpr ⟨ok, rfl⟩) w wf typed live paid mem
    have eq : strict "unselected" src q heap w = src q heap w := by
      by_cases active : E.scope mod q.name
      · simpa only [restrict, active, ↓reduceIte] using same
      · simp only [strict, from_.declines q heap w active]
    rw [eq]
    exact oracle q heap s am args w wf typed live paid mem vals
  have privateCalls (oracle : Spec.ExternalOracle .bits32) (input : SourceInput)
      (sel : Selected (E.scope mod) mod (Spec.stickyRcPolicy .bits32) oracle entry input) :
      PrivateRun mod (Spec.stickyRcPolicy .bits32) oracle entry input :=
    privateRun_of_selected E.quiet priv sel
  refine ⟨?_, ?_, binaryModel_validCutIsReal artifact src (host D mod)⟩
  · have hosted := compiled_meetsContract_hosted_paid (reuse := .lists (fitGuard mod))
      h src tgt accepted (closuresReady_of_compile h) request from_.admissible oracle
    refine binaryArtifactRefines_screened (calls := fitGuard mod) (tgt := tgt) artifact h accepted
      calls.calls.listed privateCalls parts ?_ ?_
    · intro rows decoded d input init ok safe blocks start args raw out run can exec
      have hostedStart := parts.start d start
      have hostedLegal := parts.legal accepted ok hostedStart
      have quiet := (strict_quiet (src := src) calls.calls.listed (accepted_start accepted).2
        (fun oracle => privateCalls oracle input) ok.trace).1
      obtain ⟨_, _, state, _⟩ := start
      exact screened_binaryRuns compiled d parts.link artifact.exported layout linked parts.same parts.bare
        parts.constants state.heap resolved (strictIn_tighter _) guarded args (operations resolved d init)
        (fun row => idleRun_of_start (art := artifact.artifact) every h checked guarded row _)
        (fun row _ => entry_noReports h accepted request hostedLegal hostedStart
          (strict_admissible from_.admissible) strictRel guarded row quiet safe) run can exec
    · intro input initial _ ok start b run
      obtain ⟨u, behavior, result⟩ := hosted.1.allRelatedRefine input initial ok start
        (keepHost initial b) ⟨b, run, rfl⟩
      exact ⟨u, behavior, transferable_of_table E.served E.quiet shut h prog request from_
        calls.calls.listed ok start run behavior, result⟩
  · rintro input init legal start ⟨base, small⟩ trace world why
    have noFail := jointNoFailure E artifact accepted priv from_ shut calls legal start base small
    obtain ⟨related, frugal⟩ := E.served.laws (tables := tables) E.quiet (shut _) prog from_
    refine start_excludes_of_bounded (calls := fitGuard mod) (host D mod) artifact h accepted request parts
      (supported_external compiled accepted)
      from_.admissible (typedTarget_related related) (typedTarget_frugal frugal)
      (externals_cursorGrow (Ext := FirTalos.Binary.ExternalSlots.ExternalDecl mod) (tgt := tgt)
        fun ok => E.served.cursorGrow (shut _) prog ok) legal start base small noFail ?_
    intro _ rows decoded blocks f out guarded d start _ _ ready localFn row realRow args bound run
    have hostedStart := parts.start d start
    have hostedLegal := parts.legal accepted legal hostedStart
    obtain ⟨quiet, faults⟩ := strict_quiet (src := src) calls.calls.listed (accepted_start accepted).2
      (fun oracle => privateCalls oracle input) legal.trace
    have clean := entry_noReports h accepted request hostedLegal hostedStart
      (strict_admissible from_.admissible) strictRel guarded row quiet
      (fun i t eq => small.1 i t (faults i t eq).1)
    have state := start
    obtain ⟨_, _, state, _⟩ := state
    obtain ⟨kept, target, _⟩ := requested_instance (code := c) (ρ := ρ) compiled d request parts.link artifact.exported
    exact screened_excludes compiled d parts.link.rows layout linked parts.same parts.bare parts.constants state.heap
      resolved (strictIn_tighter _) guarded localFn realRow args (operations resolved d init) kept ready
      (idleRun_of_start (art := artifact.artifact) every h checked guarded row _ _) clean bound
      (target.symm ▸ run)

end FirTalos.Linking.Joint
