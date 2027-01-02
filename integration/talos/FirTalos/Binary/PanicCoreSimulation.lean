module

public import FirTalos.Binary.PanicCorePrefix
import all FirTalos.Binary.SourceUnreachable

/-! Every live trace in the original (pre-tail) machine is covered by
a simulated trace. A source fault can end this argument only at an
explicit unreach, where the target cannot make another live step. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.Linking.Headroom
open Fir.Compiler.Simulation FirTalos.Simulation
open private body_of_fault from FirTalos.Binary.SourceUnreachable

def SafeOrUnreach (mod : Spec.Module) (entry : Name) (oracle : Spec.ExternalOracle .bits32)
    (input : SourceInput) : Prop :=
  (∀ n t, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
    (Spec.start mod entry input.args input.rt) n ≠ .inl (.goesWrong t)) ∨
  StopsAtUnreach mod oracle (Spec.start mod entry input.args input.rt)

variable {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
  {initial : StructuredWasmState FirTalos.Concrete.Host} {art : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts} {am0 : AddrMap} {tables : ClosureTables}
  {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap →
    Fir.Wasm.AbiKind → Prop} {guard limited : Prop} {calls : FirTalos.Concrete.CallGuard}

private theorem no_later_live {services : HostServices}
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame guard input init am0 initial (.lists calls))
    (safe : SafeOrUnreach mod entry oracle input)
    {n k t s} (bad : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inl (.goesWrong t))
    (origin : FaultOrigin mod oracle (Spec.start mod entry input.args input.rt) st.n n)
    (later : ¬ k ≤ st.time)
    (live : atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial k = .inr s) : False := by
  rcases safe with ok | ⟨_, _, _, _, _, reached⟩
  · exact ok n t bad
  have body := body_of_fault reached st.sourceAt bad origin
  have compiled := st.compiled
  rw [body, compileCode_unreach] at compiled
  have emitted := st.emitted
  rw [← Except.ok.inj compiled] at emitted
  have prog : st.prog = [.unreachable] := by
    simpa [FirTalos.instructions, FirTalos.instruction, pure, Except.pure, Bind.bind, Except.bind] using emitted.symm
  have last : ∃ b, atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial (st.time + 1) = .inl b := by
    rw [atTime_succ, st.targetAt, prog]
    simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def]
  obtain ⟨_, last⟩ := last
  cases live.symm.trans (stopped last (by omega))

theorem covered_simulation
    (present : HasReporter mod)
    (resolved : resolveHostsIn (.lists calls) art.symbolic = .ok hosts)
    (safe : SafeOrUnreach mod entry oracle input)
    (small : limited → SmallRun mod oracle entry input)
    (steps : ∀ (st : SimStateRel mod entry art tables hosts (watch mod calls tables).watched oracle tgt
        caches closureCands CustomFrame guard input init am0 initial (.lists calls)),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)))
    {k s} (live : atTime (returnMachine (readInstance art init) (hostedServices.trap tgt)
      art.adapted.wasmModule hosts.env) initial k = .inr s)
    (st : SimStateRel mod entry art tables hosts (watch mod calls tables).watched oracle tgt
      caches closureCands CustomFrame guard input init am0 initial (.lists calls)) :
    Covered mod tables calls tgt limited (hostedTrace s) := by
  have now : Covered mod tables calls tgt limited st.store.host.runtime.trace :=
    Covered.of_simulation present st.traceRel fun on => ((small on).2 _ _ st.sourceAt).2.2
  by_cases done : k ≤ st.time
  · exact Covered.before_live resolved live done st.targetAt now
  obtain ⟨out⟩ := steps st
  cases out with
  | inl out =>
    cases out with
    | topReturn _ _ _ _ _ _ _ source tr _ _ _ _ _ _ _ last =>
      exact Covered.before_stop resolved live last rfl
        (Covered.of_simulation present tr fun on => ((small on).2 _ _ source).2.2)
    | definedFail _ _ _ _ _ _ source tr last =>
      exact Covered.before_stop resolved live last rfl
        (Covered.of_simulation present tr fun on => failure_budget (small on) source)
    | exhaustion _ _ _ _ _ _ _ last =>
      exact Covered.before_stop resolved live last rfl now
    | sourceFault _ _ bad _ origin | sourceFaultAfter _ _ bad _ _ _ _ origin =>
      exact (no_later_live st safe bad origin done live).elim
    | next st' _ later progress =>
      exact covered_simulation present resolved safe small steps live st'
  | inr out =>
    exact Covered.before_stop resolved live out.hTerm rfl
      (Covered.of_simulation present out.hTr fun on => ((small on).2 _ _ out.hSrc).2.2)
termination_by (k - st.time, sizeOf st.body)
decreasing_by
  rcases progress with inc | sub
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases strict : st.time < st'.time
    · exact Prod.Lex.left _ _ (by omega)
    · rw [show st'.time = st.time by omega]
      exact Prod.Lex.right _ sub

end FirTalos.Binary.PanicCoreService
