module

public import FirTalos.Binary.PanicCoreTrace
import all FirTalos.HostedGeneralSimulation

/-! Any live state before a simulated checkpoint inherits its trace facts.
A terminal checkpoint is also usable, including exhaustion and defined failure. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.Linking.Headroom
open private returnMachine_stop_extends_trace from FirTalos.HostedGeneralSimulation

variable {mod : Spec.Module} {tables : ClosureTables} {calls : FirTalos.Concrete.CallGuard}
  {tgt : TargetOracle} {limited : Prop}
  {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {start : StructuredWasmState Host}

private def traceOf : Sum HostedOutcome (StructuredWasmState Host) → Option (Array ConcreteExternalEvent)
  | .inl out => out.finiteTrace?
  | .inr st => some (hostedTrace st)

private theorem before (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    {i j : Nat} {s : StructuredWasmState Host} {tr : Array ConcreteExternalEvent}
    (live : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start i = .inr s)
    (le : i ≤ j)
    (later : traceOf (atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule
      hosts.env) start j) = some tr)
    (ok : Covered mod tables calls tgt limited tr) :
    Covered mod tables calls tgt limited (hostedTrace s) := by
  induction le generalizing tr with
  | refl =>
    rw [live] at later
    cases Option.some.inj later
    exact ok
  | @step k _ ih =>
    rw [atTime_succ] at later
    cases prev : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule
        hosts.env) start k with
    | inl out =>
      rw [prev] at later
      exact ih (by rw [prev]; exact later) ok
    | inr st =>
      rw [prev] at later
      apply ih (tr := hostedTrace st) (by rw [prev]; rfl)
      change traceOf (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env k st) =
        some tr at later
      cases acted : returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env k st with
      | inr next =>
        rw [acted] at later
        cases Option.some.inj later
        have law : TraceStepLaw (returnMachine cache (hostedServices.trap tgt)
            art.adapted.wasmModule hosts.env) hostedTrace hostedWorld :=
          HostedRuntimeLaws.resolvedTargetTraceStepLaw art.adaptedFromSource resolved
        obtain ⟨len, prior, _⟩ := law k st next acted
        exact ok.prefix len prior
      | inl out =>
        rw [acted] at later
        change out.finiteTrace? = some tr at later
        have ext := returnMachine_stop_extends_trace art.adaptedFromSource resolved
          (hostedServices_trapPreservesTrace tgt) acted
        rw [later] at ext
        exact ok.prefix ext.1 ext.2

theorem Covered.before_stop (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    {i j : Nat} {s : StructuredWasmState Host} {out : HostedOutcome} {tr : Array ConcreteExternalEvent}
    (live : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start i = .inr s)
    (last : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start j = .inl out)
    (eq : out.finiteTrace? = some tr) (ok : Covered mod tables calls tgt limited tr) :
    Covered mod tables calls tgt limited (hostedTrace s) := by
  rcases le_total i j with le | le
  · exact before resolved live le (by rw [last]; exact eq) ok
  · cases live.symm.trans (stopped last le)

theorem Covered.before_live (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    {i j : Nat} {s t : StructuredWasmState Host}
    (live : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start i = .inr s)
    (le : i ≤ j)
    (next : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start j = .inr t)
    (ok : Covered mod tables calls tgt limited (hostedTrace t)) :
    Covered mod tables calls tgt limited (hostedTrace s) :=
  before resolved live le (by rw [next]; rfl) ok

variable {entry : Name} {src : Spec.ExternalOracle .bits32} {input : SourceInput}

theorem failure_budget (small : SmallRun mod src entry input)
    {k w : Nat} {t : Array (Spec.Event .bits32)} {why : DefinedFailure}
    (last : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src (Spec.start mod entry input.args input.rt) k =
      .inl (.definedFail t w why)) : reportBytes mod t ≤ floorReportBytes := by
  induction k with
  | zero => cases last
  | succ k ih =>
    rw [Spec.atTime] at last
    cases live : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) k with
    | inl out => rw [live] at last; cases last; exact ih live
    | inr st =>
      rw [live] at last
      change Spec.step _ _ _ st = _ at last
      have fits := (small.2 k st live).2.2
      unfold Spec.step at last
      cases h : Spec.advance mod (Spec.stickyRcPolicy .bits32) src st with
      | error err =>
        rw [h] at last
        cases err <;> cases last
        exact fits
      | ok result =>
        rw [h] at last
        cases last
        simp only [Spec.advance, Bind.bind, Except.bind, pure, Except.pure] at h
        split at h <;> repeat' split at h
        all_goals cases h

end FirTalos.Binary.PanicCoreService
