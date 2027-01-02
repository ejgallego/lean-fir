module

public import FirTalos.Binary.PanicCoreSimulation
public import FirTalos.Binary.HostedFailure
import all FirTalos.Binary.HostedFailure
import all FirTalos.HostedProtocolCold
import all FirTalos.HostedProtocolWarm

/-! Transport report coverage to the actual compiled entry, including
the early return from a populated cache slot. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.Linking.Headroom
open Fir.Compiler.Simulation FirTalos.Simulation Fir.Wasm.Emit.CachedExport
open FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement FirTalos.Binary.Endless
open private entry_simulation stops_after_tail StopsPreserved HasSimulation
  from FirTalos.Binary.HostedFailure
open private routed_artN_facts from FirTalos.HostedProtocolCold
open private warm_row warm_stop from FirTalos.HostedProtocolWarm

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {input : SourceInput} {init : TargetInit} {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {calls : FirTalos.Concrete.CallGuard} [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]
  {limited : Prop} {hosts : FirTalos.Concrete.ResolvedHosts}

theorem covered_entry {postFn : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) src
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) art input init)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (related : PaidOracleRel mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (resolved : resolveHostsIn (.lists calls) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (present : HasReporter mod)
    (safe : SafeOrUnreach mod entry src input)
    (small : limited → SmallRun mod src entry input) :
    ∀ i s, atTime (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
      art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i =
        .inr s → Covered mod (ClosureTables.ofModule art.artifact.symbolic) calls tgt limited (hostedTrace s) := by
  let P := fun st : Wasm.Store Host =>
    Covered mod (ClosureTables.ofModule art.artifact.symbolic) calls tgt limited st.host.runtime.trace
  rcases entry_simulation (calls := calls) art accepted request legal start tgt False with
    ⟨slotted, ⟨v, hit⟩, _⟩ | ⟨machine, initial, simulate, keep⟩
  case inr =>
    refine keep.1 P ?_ resolved row
    obtain ⟨before, h, am, frame, res, same, rfl, ⟨st⟩, steps⟩ :=
      simulate src ⟨admissible, related, False.elim⟩ (watch mod calls)
    intro k s live
    unfold P
    rw [← same]
    exact covered_simulation present res safe small steps live st
  have count := legal_arity art legal start
  have startAll := start
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ := adapt_routed_of_compiled art (accepted_start accepted).1 m n
    order.lowered order.routed
  have resolvedN : resolveHostsIn (.lists calls) n = .ok hosts := by
    rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolved
  obtain ⟨slot, kind, f, atSlot, lookup, reads⟩ := warm_row art request order.lowered layout slotted
  obtain ⟨_, _, _, _, _, _, _, _, dispatch⟩ :=
    routed_artN_facts (reuse := .lists calls) art order layout adapted init
      (hostedServices.externals tgt)
  obtain ⟨_, am, rel, _⟩ := start
  obtain ⟨_, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  obtain ⟨c, _, published⟩ := image.slot_hit atSlot hit
  have selected : mid.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f :=
    (dispatch.lookup _).trans lookup
  let store := initializeInstance art.artifact init (hostedServices.externals tgt)
  let machine := returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
    mid.wasmModule hosts.env
  have same : machine = protocolMachine (plan m entries) pre.wasmModule hosts.env
      (readInstance art.artifact init) (hostedServices.trap tgt) :=
    dispatch.steps hosts.env (fun s : Wasm.Store Host => s.host.runtime.trace)
      (readReturn (readInstance art.artifact init))
      (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
  have stop : atTime machine (entryFrame store f init) 7 =
      .inl (readReturn (readInstance art.artifact init) store [physicalOfLane c.toLaneValue]) := by
    rw [same]
    exact warm_stop (plan m entries) pre.wasmModule hosts.env
      (readInstance art.artifact init) (hostedServices.trap tgt) init reads
      published.flag published.value
  have keep := stops_after_tail (tgt := tgt) art accepted order adapted resolved resolvedN selected
    legal startAll count
  refine keep.1 P ?_ resolved row
  intro i s live
  have empty : Covered mod (ClosureTables.ofModule art.artifact.symbolic) calls tgt limited #[] :=
    ⟨by simp, fun _ => Nat.zero_le _⟩
  exact Covered.before_stop (art := ⟨n, mid, adapted⟩) resolvedN live stop
    (by
        simp only [readReturn, returnedLane_physical, Behavior.finiteTrace?]
        exact congrArg some (initializeInstance_trace art.artifact init (hostedServices.externals tgt))) empty

end FirTalos.Binary.PanicCoreService
