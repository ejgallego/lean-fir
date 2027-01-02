module

public import FirTalos.Binary.PanicCoreEntry
public import FirTalos.Binary.ExternalArraySize
public import FirTalos.Binary.JointIdle
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.HostedEntryRuns
import all FirTalos.Binary.JointIdle
import all FirTalos.Binary.PanicCoreRoom
import all FirTalos.HostedGeneralExternalCall

/-! Any successful invocation of the reporting slot on a covered run
supplies the exact arguments and byte charge required by the link proof. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.Linking.Headroom
open FirTalos.Linking FirTalos.Linking.Joint FirTalos.Binary.ExternalWords
open FirTalos.Binary.Endless FirTalos.ExecSteps
open private resolvedExternalImportAt_in from FirTalos.HostedGeneralExternalCall
open private payloadBytes_push from FirTalos.Binary.PanicCoreRoom
open private underCall underCall_store enter_call step_under from FirTalos.Binary.HostedEntryRuns
open private under_end from FirTalos.Binary.JointIdle

variable {mod : Spec.Module} {tables : ClosureTables} {calls : FirTalos.Concrete.CallGuard}
  {tgt : TargetOracle} {limited : Prop} {budget : ReportBudget}

theorem Covered.outer {m : Wasm.Module} {env : Wasm.HostEnv Host} {cache : CacheProjection}
    {fallback : Nat → Wasm.Store Host → HostedOutcome} {a : Wasm.Store Host}
    {k : Nat} {f : Wasm.Function} {init : TargetInit}
    (localFn : m.imports[k]? = none) (row : m.funcs[k - m.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (covered : ∀ i x, atTime (returnMachine cache fallback m env) (entryFrame a f init) i = .inr x →
      Covered mod tables calls tgt limited (hostedTrace x)) :
    ∀ i x, atTime (returnMachine cache fallback m env) (hostedCall k a init) i = .inr x →
      Covered mod tables calls tgt limited (hostedTrace x) := by
  let step := returnMachine cache fallback m env
  have shape : ∀ i x, atTime step (hostedCall k a init) i = .inr x →
      Covered mod tables calls tgt limited (hostedTrace x) ∧
      (x = hostedCall k a init ∧ i = 0 ∨
       (∃ j s, i = j + 1 ∧ atTime step (entryFrame a f init) j = .inr s ∧
         x = underCall f.results.length init s) ∨ ∃ st vs, x = ⟨st, .halted vs, []⟩) := by
    intro i
    induction i with
    | zero => intro x at_; cases at_; exact ⟨covered 0 (entryFrame a f init) rfl, .inl ⟨rfl, rfl⟩⟩
    | succ i ih =>
      intro x at_
      rw [atTime_succ] at at_
      cases prev : atTime step (hostedCall k a init) i with
      | inl => rw [prev] at at_; cases at_
      | inr y =>
        rw [prev] at at_
        change returnMachine cache fallback m env i y = .inr x at at_
        obtain ⟨ok, form⟩ := ih y prev
        rcases form with ⟨rfl, rfl⟩ | ⟨j, s, rfl, here, rfl⟩ | ⟨_, _, rfl⟩
        · rw [enter_call (cache := cache) localFn row args] at at_
          cases at_
          exact ⟨ok, .inr (.inl ⟨0, _, rfl, rfl, rfl⟩)⟩
        · cases next : returnMachine cache fallback m env j s with
          | inr t =>
            rw [step_under _ _ next] at at_
            cases at_
            have live : atTime step (entryFrame a f init) (j + 1) = .inr t := by
              rw [atTime_succ, here]; exact next
            refine ⟨?_, .inr (.inl ⟨j + 1, t, rfl, live, rfl⟩)⟩
            unfold hostedTrace
            rw [underCall_store]
            exact covered _ _ live
          | inl c =>
            rcases under_end (arity := f.results.length) (init := init) next with ⟨_, stop⟩ | ⟨st, ls, eq⟩
            · rw [stop] at at_; cases at_
            · rw [eq] at at_ ok
              cases at_
              exact ⟨ok, .inr (.inr ⟨_, _, rfl⟩)⟩
        · cases at_
  exact fun i x live => (shape i x live).1

theorem reporter_at_slot {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l : Nat} (slot : reportSlot hosted.symbolic l)
    {chosen : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn (.lists calls) hosted.symbolic = .ok chosen) :
    HasReporter mod ∧ ∃ op : ExternalOperation,
      op.name = panicFunction.name ∧ op.isPanicCore = true ∧
      chosen.env.funcs[l]? = some (externalFn op .tobject) := by
  obtain ⟨row, at_, key⟩ := slot
  have mem : row ∈ art.source.imports := by
    rw [← site.imports.same]
    exact Array.mem_of_getElem? at_
  obtain ⟨decl, attr, found, ext, imported⟩ :=
    sourceExternal_of_key site.program.accepted site.compiled mem key
  obtain ⟨named, metadata, _⟩ := externalImport_metadata imported
  rw [ext, ImportKey.external.inj (named.symm.trans key)] at metadata
  have results : row.signature.results = #[.tobject] := by
    rw [signature_of_compiled site.compiled mem key]; rfl
  have selected := resolvedExternalImportAt_in hosted.adaptedFromSource resolved at_ key metadata results
  have core : Spec.isPanicCore Fir.Wasm.Emit.ResidentPanicReport.panicFunction.name attr = true := by
    simp [Spec.isPanicCore, Fir.Wasm.Emit.ResidentPanicReport.panicFunction,
      Fir.Wasm.Emit.ResidentPanicReport.panicFunctionFor]
  exact ⟨⟨decl, attr, found, ext, core⟩, _, rfl, core, selected.2⟩

private theorem report_args_of_event {a : Wasm.Store Host} {vs : List Wasm.Value} {e : ConcreteExternalEvent}
    (named : e.name = panicFunction.name) (panic : e.isPanicCore = true)
    (heap : e.heapBefore = a.host.runtime.heap)
    (physical : (e.args.map ConcreteValue.ofLaneValue).toList.map
      (fun v => physicalOfLane v.toLaneValue) = vs)
    (ok : Covered mod tables calls tgt limited (a.host.runtime.trace.push e))
    (kind : budget = unbounded ∨ limited ∧ budget = withinRoom mod) :
    ReportArgs mod tables a vs budget := by
  obtain ⟨xs, q, src, rt, rt', v, am, args, sent, run, rel, related, values, ev, msg,
      added, visible, obs, seen⟩ := ok.matched e (by simp) panic
  rw [named] at sent
  rw [heap] at rel
  rw [values] at physical
  simp [Function.comp_def] at physical
  refine ⟨xs, q, src, rt, rt', v, calls, am, args, sent, run, rel, related, physical.symm, ?_⟩
  rcases kind with rfl | ⟨on, rfl⟩
  · trivial
  have fits := ok.fits on
  rw [Array.filterMap_push (by simp), panicObservation_eq (tgt := tgt) panic, seen] at fits
  have pub : Spec.publicTrace mod rt'.trace = (Spec.publicTrace mod rt.trace).push ev := by
    simp [Spec.publicTrace, added, visible]
  unfold withinRoom
  rw [← payloadBytes_public mod rt'.trace, pub, Array.map_push, obs, payloadBytes_push,
    payloadBytes_public]
  change payloadBytes ((a.host.runtime.trace.filterMap panicObservation).push (.report msg)) ≤ _ at fits
  rw [payloadBytes_push] at fits
  omega

private theorem report_args_of_return {a a' : Wasm.Store Host} {vs res : List Wasm.Value}
    {op : ExternalOperation} (named : op.name = panicFunction.name) (panic : op.isPanicCore = true)
    (ran : (externalFn op .tobject).invoke a vs = .Return res a')
    (ok : Covered mod tables calls tgt limited a'.host.runtime.trace)
    (kind : budget = unbounded ∨ limited ∧ budget = withinRoom mod) :
    ReportArgs mod tables a vs budget := by
  change externalStep op .tobject a vs = .Return res a' at ran
  unfold externalStep at ran
  cases dec : decodePhysicalLanes 0 op.signature.params.toList vs with
  | error failure => simp [dec, trap] at ran
  | ok lanes =>
    let req := concreteExternalRequest op .tobject lanes.toArray
    cases called : a.host.externals.call req a.host.runtime with
    | error failure => simp [dec, req, ConcreteExternalImpl.invoke, called, trap] at ran
    | ok resp =>
      by_cases good : resp.value.valueType == AbiKind.tobject.valueType
      · have result : [physicalOfLane resp.value] = res ∧
            replaceRuntime a (a.host.runtime.applyExternalResponse req resp) = a' := by
          simpa [dec, req, ConcreteExternalImpl.invoke, called, good] using ran
        obtain ⟨_, rfl⟩ := result
        exact report_args_of_event
          (e := req.event a.host.runtime.heap a.host.runtime.world resp.value resp.world)
          named panic rfl (physical_args_of_decode dec) ok kind
      · simp [dec, req, ConcreteExternalImpl.invoke, called, good, trap] at ran

private theorem trap_unbounded (i : Nat) (a : Wasm.Store Host) :
    ¬ Bounded (.inl (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt) i a)) := by
  rcases classifyHeapTrap_cases (viewEvents id) (hostedServices.trap tgt) a with same | ⟨_, full⟩
  · rw [same i]
    simp only [hostedServices]
    split <;> exact id
  · rw [full i]
    exact id

theorem justified_of_covered {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {chosen : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn (.lists calls) hosted.symbolic = .ok chosen)
    {cache : CacheProjection} {start x : StructuredWasmState Host} {i : Nat}
    (covered : HasReporter mod → ∀ j y, atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule chosen.env) start j = .inr y →
      Covered mod (ClosureTables.ofModule hosted.symbolic) calls tgt limited (hostedTrace y))
    (kind : budget = unbounded ∨ limited ∧ budget = withinRoom mod)
    (live : atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule chosen.env) start i = .inr x)
    (next : let step := atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule chosen.env) start (i+1)
      Bounded step ∨ ∃ y, step = .inr y) :
    Justified mod hosted.symbolic hosted.adapted.wasmModule x budget := by
  intro ls l rest imp control imported slot
  obtain ⟨present, op, named, panic, selected⟩ := reporter_at_slot site slot resolved
  obtain ⟨a, ctrl, frames⟩ := x
  cases control
  dsimp only at next
  rw [atTime_succ, live] at next
  cases ran : (externalFn op .tobject).invoke a (ls.values.take imp.params.length).reverse with
  | Throw =>
    simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run,
      selected, ran] at next
    rcases next with bad | ⟨_, eq⟩
    · exact bad.elim
    · cases eq
  | Trap b msg =>
    simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run,
      selected, ran] at next
    rcases next with bad | ⟨_, eq⟩
    · exact (trap_unbounded (tgt := tgt) i b bad).elim
    · cases eq
  | Return values b =>
    refine report_args_of_return (tables := ClosureTables.ofModule hosted.symbolic)
      (tgt := tgt) (calls := calls) (limited := limited) named panic ran ?_ kind
    have post : ∃ y, atTime (returnMachine cache (hostedServices.trap tgt)
        hosted.adapted.wasmModule chosen.env) start (i+1) = .inr y ∧ y.store = b := by
      rw [atTime_succ, live]
      simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run,
        selected, ran]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨y, later, rfl⟩ := post
    exact covered present _ y later

end FirTalos.Binary.PanicCoreService
