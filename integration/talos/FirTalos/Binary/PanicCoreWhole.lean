import FirTalos.Binary.PanicCoreCall
import FirTalos.Binary.PanicCoreReplay

/-! # Justification on the complete hosted run

The ordinary simulation hypotheses suffice for each live reporting call
before an explicit trap or along a bounded execution. The bounded proof
transports the result from the tighter hosted resolver to the strict one.
No assumption mentions a particular call, argument vector or trace. -/

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.Linking.Headroom
open FirTalos.Linking FirTalos.Linking.Joint Fir.Compiler.Simulation
open FirTalos.Binary.Endless FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledTransport

/-- The selected hosted entry and the source and target inputs to its simulation. -/
structure EntryRun (mod : Spec.Module) (entries : Array Name) (entry : Name)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) (input : SourceInput)
    (init : TargetInit) (f : Wasm.Function) : Prop where
  request : entry ∈ entries
  legal : LegalInput mod entry (instanceSlots h.artifact) src
    (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input
  start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input init
  admissible : Spec.ExternalOracle.Admissible mod src
  related : PaidOracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt
  localFn : h.artifact.adapted.wasmModule.imports[h.exportSymbol.functionIndex]? = none
  offset : h.exportSymbol.functionIndex - h.artifact.adapted.wasmModule.imports.length = h.exportSymbol.sourceIndex
  row : h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some f
  args : init.args.size = f.numParams

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle} {input : SourceInput}
  {init : TargetInit} {f : Wasm.Function}
  {tight : FirTalos.Concrete.CallGuard} {chosen : FirTalos.Concrete.ResolvedHosts}
  [FirTalos.ClosureShapes.Serves mod.program (.lists tight)]

abbrev callStart (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (tgt : TargetOracle) (init : TargetInit) :=
  hostedCall h.exportSymbol.functionIndex (initializeInstance h.artifact init (hostedServices.externals tgt)) init

theorem EntryRun.covered (run : EntryRun mod entries entry h src tgt input init f)
    (accepted : Accepted mod entry)
    (resolved : resolveHostsIn (.lists tight) h.artifact.symbolic = .ok chosen)
    (safe : SafeOrUnreach mod entry src input)
    {limited : Prop} (small : limited → SmallRun mod src entry input)
    (present : HasReporter mod) :
    ∀ i x, atTime (returnMachine (readInstance h.artifact init) (hostedServices.trap tgt)
      h.artifact.adapted.wasmModule chosen.env) (callStart (mod := mod) h tgt init) i = .inr x →
      Covered mod (ClosureTables.ofModule h.artifact.symbolic) tight tgt limited (hostedTrace x) :=
  Covered.outer (init := init) run.localFn (run.offset.symm ▸ run.row) run.args
    (covered_entry h accepted run.request run.legal run.start run.admissible run.related resolved run.row
      present safe small)

/-- Before any reached state, all earlier calls have a live successor.
This also covers prefixes of safe executions with no size bound. -/
theorem justified_prefix {art before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art h.artifact before p s d c ρ g₀ g rows decoded hosts)
    (run : EntryRun mod entries entry h src tgt input init f)
    (resolved : resolveHostsIn (.lists tight) h.artifact.symbolic = .ok chosen)
    (safe : SafeOrUnreach mod entry src input)
    {fallback : Nat → Wasm.Store Host → HostedOutcome} {k : Nat} {u : StructuredWasmState Host}
    (reached : atTime (returnMachine (readInstance h.artifact init) fallback
      h.artifact.adapted.wasmModule chosen.env) (callStart (mod := mod) h tgt init) k = .inr u) :
    ∀ i < k, ∀ x, atTime (returnMachine (readInstance h.artifact init) fallback
      h.artifact.adapted.wasmModule chosen.env) (callStart (mod := mod) h tgt init) i = .inr x →
      Justified mod h.artifact.symbolic h.artifact.adapted.wasmModule x := by
  intro i lt x live
  refine justified_of_covered site resolved
    (run.covered site.program.accepted resolved safe (limited := False) False.elim)
    (.inl rfl) (atTime_fallback live) (.inr ?_)
  cases next : atTime (returnMachine (readInstance h.artifact init) (hostedServices.trap tgt)
      h.artifact.adapted.wasmModule chosen.env) (callStart (mod := mod) h tgt init) (i+1) with
  | inr y => exact ⟨y, rfl⟩
  | inl out =>
    cases (stopped next lt).symm.trans (atTime_fallback reached)

/-- Every reached reporting slot on the strict run has source arguments
and fits the report buffer, including on an infinite bounded run. -/
theorem justified_bounded {art before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art h.artifact before p s d c ρ g₀ g rows decoded hosts)
    (run : EntryRun mod entries entry h src tgt input init f)
    (tighter : Tighter tight .strict)
    (resolved : resolveHostsIn (.lists tight) h.artifact.symbolic = .ok chosen)
    (small : SmallRun mod src entry input)
    (bound : ∀ i, Bounded (atTime (returnMachine (readInstance h.artifact init) (hostedServices.trap tgt)
      h.artifact.adapted.wasmModule chosen.env) (callStart (mod := mod) h tgt init) i)) :
    ∀ i x, atTime (returnMachine (readInstance h.artifact init) (hostedServices.trap tgt)
      h.artifact.adapted.wasmModule hosts.env) (callStart (mod := mod) h tgt init) i = .inr x →
      Justified mod h.artifact.symbolic h.artifact.adapted.wasmModule x (withinRoom mod) := by
  intro i x live
  rw [atTime_guard (resolved_refuses tighter resolved site.resolved) (.of_bounded bound) i] at live
  exact justified_of_covered site resolved
    (run.covered site.program.accepted resolved (.inl small.1) (limited := True) (fun _ => small))
    (.inr ⟨trivial, rfl⟩) live (.inl (bound (i+1)))

open Wasm FirTalos.Binary.CompiledDecode FirTalos.ExecSteps
open private time_under underCall underCall_store from FirTalos.Binary.HostedEntryRuns

set_option maxHeartbeats 600000 in
/-- Replay the source unreach using only the ordinary rows and the entry
simulation. Every reporting row is discharged on the reached prefix. -/
theorem binary_unreachable_of_run {art before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art h.artifact before p s d c ρ g₀ g rows decoded hosts)
    (layout : FirTalos.Linker.Layout before art.linked c ρ)
    (source : FirTalos.Linker.Rows before h.artifact.adapted.wasmModule)
    {host : Spec.Module → TargetOracle} (K : ClosureEntry host) (cells : Option (Nat × Nat))
    (tighter : Tighter tight .strict)
    (guarded : resolveHostsIn (.lists tight) h.artifact.symbolic = .ok chosen)
    {exp : Nat} {raw : RawTargetBehavior} {blocks : ReleasedBlockIndex}
    {u : StructuredWasmState Host} {k : Nat} {locals : Locals} {rest : Program}
    (fault : u.control = .running locals (.unreachable :: rest))
    (binary : binaryRuns tgt art exp init raw) {count count' : Nat}
    (safe : SafeOrUnreach mod entry src input) :
    let hosted := h.artifact
    let actual := binaryHostedInit art rows blocks init
    let cache := readInstance hosted actual
    let a := initializeInstance hosted actual (hostedServices.externals tgt)
    let start := hostedCall h.exportSymbol.functionIndex a actual
    EntryRun mod entries entry h src tgt input actual f →
    (∀ fallback, IdleRun hosted.adapted.wasmModule chosen.env (Ordinary K art hosted)
      cache fallback (entryFrame a f actual)) →
    atTime (returnMachine cache (hostedServices.trap tgt) hosted.adapted.wasmModule chosen.env)
      (entryFrame a f actual) k = .inr u →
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
  intro hosted actual cache a start run idle reached n T R S other views initial
  let fallback : Nat → Store Host → HostedOutcome := fun _ st => .goesWrong st.host.runtime.trace
  have row := run.offset.symm ▸ run.row
  have outer := time_under (init := actual) run.localFn row run.args (atTime_fallback (fallback' := fallback) reached)
  have last : (underCall f.results.length actual u).control = .running locals (.unreachable :: rest) := by
    unfold underCall
    rw [fault]
  have result := binary_unreachable_of_reports site layout source K cells tighter guarded
    unsafeTrapFallback_goesWrong
    (IdleRun.outer (init := actual) run.localFn row run.args (idle fallback))
    (fun i _ => supplied_of_hosted_topCall_run (store := a) (args := binaryEntryArgs actual)
      (art := hosted) guarded run.localFn row (by simp [binaryEntryArgs, run.args]) i)
    (justified_prefix site run guarded safe outer) outer last binary other views initial
  rw [underCall_store] at result
  exact result

set_option maxHeartbeats 600000 in
/-- With the usual hosted bound and a small source execution there is no
binary exhaustion. Only non-reporting operations remain as row hypotheses. -/
theorem binary_no_exhaust_of_run {art before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art h.artifact before p s d c ρ g₀ g rows decoded hosts)
    (layout : FirTalos.Linker.Layout before art.linked c ρ)
    (source : FirTalos.Linker.Rows before h.artifact.adapted.wasmModule)
    {host : Spec.Module → TargetOracle} (K : ClosureEntry host) (cells : Option (Nat × Nat))
    (tighter : Tighter tight .strict)
    (guarded : resolveHostsIn (.lists tight) h.artifact.symbolic = .ok chosen)
    {exp : Nat} {raw : RawTargetBehavior} {blocks : ReleasedBlockIndex}
    (binary : binaryRuns tgt art exp init raw) {count count' : Nat}
    (small : SmallRun mod src entry input) :
    let hosted := h.artifact
    let actual := binaryHostedInit art rows blocks init
    let cache := readInstance hosted actual
    let a := initializeInstance hosted actual (hostedServices.externals tgt)
    let start := hostedCall h.exportSymbol.functionIndex a actual
    EntryRun mod entries entry h src tgt input actual f →
    IdleRun hosted.adapted.wasmModule chosen.env (Ordinary K art hosted) cache
      (hostedServices.trap tgt) (entryFrame a f actual) →
    (∀ i, Bounded (atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule chosen.env) start i)) →
    let n := translated art.linked rows
    let T := FirTalos.Linker.table before art.linked c ρ
    let R := Sized (RoomStore n T (linkedReportFinish art.linked) g init.world
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors) count count'
    let S := fun a b => Pinned (hostedServices.externals tgt) R a b ∧ JointAppState K art.linked T g cells a b
    (∀ j l imp code, T.code j l code → hosted.adapted.wasmModule.imports[l]? = some imp →
      ¬ reportSlot hosted.symbolic l →
      Operation hosted.adapted.wasmModule n (appEnv (Ordinary K art hosted) (boundedEnv hosts.env) cells)
        S (shows (observer n (binarySlots art) init)) (fun _ => False) (fun _ => False) (T.shape j) l code) →
    Related T hosted.adapted.wasmModule S start
      (Observer.start exp (binaryInitialStore n (binarySlots art) init) (binaryEntryArgs init)) →
    ∀ tr w e, raw ≠ .exhausted tr w e := by
  intro hosted actual cache a start run idle bound n T R S other initial
  have row := run.offset.symm ▸ run.row
  have refuses := resolved_refuses tighter guarded site.resolved
  have unused := Unrefused.of_bounded bound
  exact binary_no_exhaust_of_reports site layout source K cells
    ((IdleRun.outer (init := actual) run.localFn row run.args idle).guard refuses unused)
    (supplied_of_hosted_topCall_run (store := a) (args := binaryEntryArgs actual) (art := hosted)
      site.resolved run.localFn row (by simp [binaryEntryArgs, run.args]))
    (justified_bounded site run tighter guarded small bound)
    (fun i => atTime_guard refuses unused i ▸ bound i)
    binary other initial

end FirTalos.Binary.PanicCoreService
