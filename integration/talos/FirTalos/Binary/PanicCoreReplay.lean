import FirTalos.Binary.PanicCoreOperation
import FirTalos.Binary.JointApplication

/-!
# Replay of reports before an explicit trap

A report needs source justification only at a reached reporting call.
Every other step uses the original host. In particular neither the final
trap nor an unexecuted branch carries a report premise.
-/

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Linking FirTalos.Linking.Joint
open private idle_with_cells from FirTalos.Binary.JointApplication

/-- The extra check is local to the next imported reporting call. -/
def Justified (mod : Spec.Module) (sm : Fir.Wasm.Module) (m : Wasm.Module)
    (s : StructuredWasmState Host) : Prop :=
  ∀ {ls l rest imp}, s.control = .running ls (.call l :: rest) → m.imports[l]? = some imp →
    reportSlot sm l → ReportArgs mod (ClosureTables.ofModule sm) s.store
      (ls.values.take imp.params.length).reverse

theorem step_report {mod : Spec.Module} {sm : Fir.Wasm.Module} {m : Wasm.Module}
    {env : HostEnv Host} {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
    {i : Nat} {s : StructuredWasmState Host} (ok : Justified mod sm m s) :
    returnMachine cache fallback m (reportEnv mod sm env) i s =
      returnMachine cache fallback m env i s := by
  apply step_of_import_call
  intro ls l rest imp call imported fuel
  cases fuel with
  | zero => simp [execOne.eq_def]
  | succ fuel =>
    rw [execOne_call_eq, execOne_call_eq]
    cases at_ : env.funcs[l]? with
    | none =>
      have missing : (reportEnv mod sm env).funcs[l]? = none := by simp [reportEnv, at_]
      simp only [Wasm.run, imported, missing, at_]
    | some f =>
      by_cases own : reportSlot sm l
      · simp only [Wasm.run, imported, at_, reportEnv_at at_ own, reportFn, ok call imported own, ↓reduceIte]
      · simp only [Wasm.run, imported, at_, reportEnv_other at_ own]

/-- A guard that may only refuse cannot introduce a new successful step
or a new safe result when fallback outcomes are unsafe. -/
theorem laws_of_refuses {m : Wasm.Module} {env checked : HostEnv Host}
    {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
    (refuses : Refuses m checked env) (unsafe_ : UnsafeTrapFallback fallback)
    (laws : (hostedIdeal cache fallback).Laws m env) :
    (hostedIdeal cache fallback).Laws m checked where
  emitted := laws.emitted
  grows i s t step := by
    refine laws.grows i s t ((step_guard refuses ?_).trans step)
    intro a eq
    cases eq.symm.trans step
  ends {i s c} step safe := by
    refine laws.ends ((step_guard refuses ?_).trans step) safe
    intro a eq
    cases eq.symm.trans step
    exact unsafe_ _ _ safe

/-- Replay an explicit trap on the actual binary. The ordinary rows use the
original host. The report rows are proved here from source justification on
the prefix. The observed trace is preserved up to a valid exhaustion cut. -/
theorem binary_unreachable_of_reports
    {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (layout : FirTalos.Linker.Layout before art.linked c ρ)
    (source : FirTalos.Linker.Rows before hosted.adapted.wasmModule)
    {host : Spec.Module → TargetOracle} (K : ClosureEntry host) (cells : Option (Nat × Nat))
    {tight : CallGuard} {hosts' : FirTalos.Concrete.ResolvedHosts}
    (tighter : Tighter tight .strict)
    (guarded : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    {init : TargetInit} {tgt : TargetOracle} {exp : Nat} {raw : RawTargetBehavior}
    {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
    {start u : StructuredWasmState Host} {k : Nat} {locals : Locals} {rest : Program}
    (unsafe_ : UnsafeTrapFallback fallback)
    (idle : IdleRun hosted.adapted.wasmModule hosts'.env (Ordinary K art hosted) cache fallback start)
    (enough : ∀ i < k, ∀ x, atTime (returnMachine cache fallback hosted.adapted.wasmModule hosts'.env)
      start i = .inr x → Supplied hosted.adapted.wasmModule x)
    (reports : ∀ i < k, ∀ x, atTime (returnMachine cache fallback hosted.adapted.wasmModule hosts'.env)
      start i = .inr x → Justified mod hosted.symbolic hosted.adapted.wasmModule x)
    (reached : atTime (returnMachine cache fallback hosted.adapted.wasmModule hosts'.env)
      start k = .inr u)
    (fault : u.control = .running locals (.unreachable :: rest))
    (binary : binaryRuns tgt art exp init raw) {count count' : Nat} :
    let n := translated art.linked rows
    let T := FirTalos.Linker.table before art.linked c ρ
    let R := Sized (HostedStoreRel n T (linkedReportFinish art.linked) g init.world
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors
      (ReportImage n (hostedServices.observe tgt))) count count'
    let S := fun a b => Pinned (hostedServices.externals tgt) R a b ∧ JointAppState K art.linked T g cells a b
    (∀ j l imp code, T.code j l code → hosted.adapted.wasmModule.imports[l]? = some imp →
      ¬ reportSlot hosted.symbolic l →
      Operation hosted.adapted.wasmModule n (appEnv (Ordinary K art hosted) hosts.env cells) S
        (shows (observer n (binarySlots art) init)) (ReadableMarked n g) HostedExhausted (T.shape j) l code) →
    (∀ {a b}, S a b → ObserverView n (binarySlots art) init (hostedServices.observe tgt)
      cache (linkedReportFinish art.linked) g a b) →
    Related T hosted.adapted.wasmModule S start
      (Observer.start exp (binaryInitialStore n (binarySlots art) init) (binaryEntryArgs init)) →
    Behavior.MatchesWrongPrefix Eq (binaryValidCut tgt art exp init) raw
      (u.store.host.runtime.trace.filterMap (hostedServices.observe tgt)) := by
  intro n T R S other views initial
  have ops := observing_operations site K cells other
  have link := linked_observing site.bytes layout source ops
  have same := guarded_before_via (checked := reportEnv mod hosted.symbolic hosts.env)
    (resolved_refuses tighter guarded site.resolved) (idle_with_cells cells idle) reached
    (fun i lt x at_ => step_report (reports i lt x at_))
  have laws := laws_of_refuses (reportEnv_refuses (mod := mod) (hosted := hosted) site.resolved) unsafe_
    (hostedArtifact_ideal_laws hosted cache site.resolved unsafe_.safe)
  exact Linked.binary_unreachable site.bytes link (idle_laws unsafe_.safe laws) views
    (FrontierExport.compiled site.compiled site.bytes site.frontier) unsafe_ initial
    (fun i lt x at_ => enough i lt x ((same i (Nat.le_of_lt lt)).symm.trans at_))
    ((same k le_rfl).trans reached) fault binary

end FirTalos.Binary.PanicCoreService
