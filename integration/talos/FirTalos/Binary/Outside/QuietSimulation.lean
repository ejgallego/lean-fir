import FirTalos.Binary.Outside.QuietRun

/-!
# No concrete panic event between simulated steps

Every earlier trace is a prefix of a live or terminal checkpoint.
The watched simulation supplies such checkpoints arbitrarily far along
a run whose source never goes wrong.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps
open Fir.Compiler.Simulation FirTalos.Simulation
open private returnMachine_stop_extends_trace from FirTalos.HostedGeneralSimulation

section
variable {calls : FirTalos.Concrete.CallGuard} {tgt : TargetOracle}
  {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {start : StructuredWasmState Host}

private def prefixTrace : Sum HostedOutcome (StructuredWasmState Host) → Option (Array ConcreteExternalEvent)
  | .inl out => out.finiteTrace?
  | .inr st => some (hostedTrace st)

private theorem prefix_of (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    {i j : Nat} {s : StructuredWasmState Host} {tr : Array ConcreteExternalEvent}
    (live : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start i = .inr s)
    (le : i ≤ j)
    (later : prefixTrace (atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule
      hosts.env) start j) = some tr)
    (ok : NoReports tr) :
    NoReports (hostedTrace s) := by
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
      change prefixTrace (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env k st) =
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

theorem NoReports.before_stop (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    {i j : Nat} {s : StructuredWasmState Host} {out : HostedOutcome} {tr : Array ConcreteExternalEvent}
    (live : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start i = .inr s)
    (last : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start j = .inl out)
    (eq : out.finiteTrace? = some tr) (ok : NoReports tr) :
    NoReports (hostedTrace s) := by
  rcases le_total i j with le | le
  · exact prefix_of resolved live le (by rw [last]; exact eq) ok
  · cases live.symm.trans (stopped last le)

theorem NoReports.before_live (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    {i j : Nat} {s t : StructuredWasmState Host}
    (live : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start i = .inr s)
    (le : i ≤ j)
    (next : atTime (returnMachine cache (hostedServices.trap tgt) art.adapted.wasmModule hosts.env)
      start j = .inr t)
    (ok : NoReports (hostedTrace t)) :
    NoReports (hostedTrace s) :=
  prefix_of resolved live le (by rw [next]; rfl) ok
end

variable {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
  {initial : StructuredWasmState FirTalos.Concrete.Host} {art : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts} {am0 : AddrMap} {tables : ClosureTables}
  {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap →
    Fir.Wasm.AbiKind → Prop} {guard : Prop} {calls : FirTalos.Concrete.CallGuard}

theorem quiet_simulation
    (quiet : QuietRun mod entry oracle input)
    (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    (safe : ∀ i t, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) i ≠ .inl (.goesWrong t))
    (steps : ∀ (st : SimStateRel mod entry art tables hosts (watchPanic mod calls tables).watched oracle tgt
        caches closureCands CustomFrame guard input init am0 initial (.lists calls)),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)))
    {k s} (live : atTime (returnMachine (readInstance art init) (hostedServices.trap tgt)
      art.adapted.wasmModule hosts.env) initial k = .inr s)
    (st : SimStateRel mod entry art tables hosts (watchPanic mod calls tables).watched oracle tgt
      caches closureCands CustomFrame guard input init am0 initial (.lists calls)) :
    NoReports (hostedTrace s) := by
  have now : NoReports st.store.host.runtime.trace :=
    NoReports.of_watch (calls := calls) (tables := tables) (quiet.live st.sourceAt) st.traceRel
  by_cases done : k ≤ st.time
  · exact NoReports.before_live resolved live done st.targetAt now
  obtain ⟨out⟩ := steps st
  cases out with
  | inl out =>
    cases out with
    | topReturn _ _ _ _ _ _ _ source tr _ _ _ _ _ _ _ last =>
      exact NoReports.before_stop resolved live last rfl
        (NoReports.of_watch (calls := calls) (tables := tables) (quiet.live source) tr)
    | definedFail _ _ _ _ _ _ source tr last =>
      exact NoReports.before_stop resolved live last rfl
        (NoReports.of_watch (calls := calls) (tables := tables) (quiet.failed source) tr)
    | exhaustion _ _ _ _ _ _ _ last =>
      exact NoReports.before_stop resolved live last rfl now
    | sourceFault _ _ bad _ _ | sourceFaultAfter _ _ bad _ _ _ _ _ =>
      exact (safe _ _ bad).elim
    | next st' _ later progress =>
      exact quiet_simulation quiet resolved safe steps live st'
  | inr out =>
    exact NoReports.before_stop resolved live out.hTerm rfl
      (NoReports.of_watch (calls := calls) (tables := tables) (quiet.live out.hSrc) out.hTr)
termination_by (k - st.time, sizeOf st.body)
decreasing_by
  rcases progress with inc | sub
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases strict : st.time < st'.time
    · exact Prod.Lex.left _ _ (by omega)
    · rw [show st'.time = st.time by omega]
      exact Prod.Lex.right _ sub

end FirTalos.Linking.Joint
