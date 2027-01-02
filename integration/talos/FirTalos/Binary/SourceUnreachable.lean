module

public import FirTalos.Binary.TailUnreachable
public import FirTalos.HostedGeneralSimulation
import all FirTalos.HostedBalancedRC

/-! A source unreach is matched at the same simulated code point. A target
cut may come first. Other source shape guards do not satisfy the premise. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.HostedSteps
open private spec_stopped from FirTalos.HostedBalancedRC

section Source
variable {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {start : Spec.State .bits32} {n : Nat} {sc : Spec.Scope .bits32} {ty : Expr}
    {fr : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}

/-- Evidence from the source run, without any requirement on target execution. -/
def StopsAtUnreach (mod : Spec.Module) (oracle : Spec.ExternalOracle .bits32)
    (start : Spec.State .bits32) : Prop :=
  ∃ n sc ty fr rt, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n =
    .inr ⟨.code sc (.unreach ty), fr, rt⟩

private theorem unreach_ends
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n =
      .inr ⟨.code sc (.unreach ty), fr, rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) =
      .inl (.goesWrong rt.trace) := by
  rw [Spec.atTime, at_]
  simp [Spec.step, Spec.advance, Spec.runCode, throw, throwThe, MonadExceptOf.throw]

/-- The state just before a terminal step is unique, even though its outcome
is repeated at every later time. -/
private theorem before_unreach {k : Nat} {s : Spec.State .bits32} {b : Spec.Outcome .bits32}
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n =
      .inr ⟨.code sc (.unreach ty), fr, rt⟩)
    (live : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start k = .inr s)
    (stop : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (k + 1) = .inl b) :
    s = ⟨.code sc (.unreach ty), fr, rt⟩ := by
  rcases Nat.lt_trichotomy n k with lt | rfl | lt
  · rw [spec_stopped (unreach_ends at_) lt] at live
    cases live
  · exact Sum.inr.inj (live.symm.trans at_)
  · rw [spec_stopped stop lt] at at_
    cases at_

theorem StopsAtUnreach.not_return (reached : StopsAtUnreach mod oracle start)
    {k : Nat} {v : Spec.Value .bits32} {mode : Spec.ResultMode} {out : Spec.Runtime .bits32}
    (ret : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start k = .inr ⟨.ret v mode, [], out⟩) :
    False := by
  obtain ⟨_, _, _, _, _, at_⟩ := reached
  have stop : ∃ b, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (k + 1) = .inl b := by
    rw [Spec.atTime, ret]
    cases whole : Spec.deepLive out.heap.size out.heap v with
    | false => simp [Spec.step, Spec.advance, Spec.ensure, whole, Bind.bind, Except.bind]
    | true =>
    cases obs : Spec.observe out.heap v with
    | ok => simp [Spec.step, Spec.advance, Spec.ensure, whole, obs, Bind.bind, Except.bind, pure, Except.pure]
    | error err => cases err <;> simp [Spec.step, Spec.advance, Spec.ensure, whole, obs, Bind.bind, Except.bind]
  obtain ⟨_, end_⟩ := stop
  cases before_unreach at_ ret end_

private theorem body_of_fault {i k : Nat} {s : Spec.Scope .bits32} {body : Spec.Code}
    {frames : List (Spec.Frame .bits32)} {r : Spec.Runtime .bits32} {trace : Array (Spec.Event .bits32)}
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n =
      .inr ⟨.code sc (.unreach ty), fr, rt⟩)
    (live : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start i = .inr ⟨.code s body, frames, r⟩)
    (end_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start k = .inl (.goesWrong trace))
    (origin : FaultOrigin mod oracle start i k) : body = .unreach ty := by
  cases origin with
  | here => cases before_unreach at_ live end_; rfl
  | other prior different =>
    cases before_unreach at_ prior end_
    exact False.elim different

end Source

section Simulation
variable {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
  {initial : StructuredWasmState FirTalos.Concrete.Host} {art : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts} {am0 : AddrMap} {tables : ClosureTables}
  {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap →
    Fir.Wasm.AbiKind → Prop} {guard : Prop} {reuse : FirTalos.Concrete.Hosting} {services : HostServices}

private theorem matched_unreach
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame guard input init am0 initial reuse)
    {ty : Expr} (body : st.body = .unreach ty) :
    ReachesTrapInstruction (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial := by
  have compiled := st.compiled
  rw [body, compileCode_unreach] at compiled
  have emitted := st.emitted
  rw [← Except.ok.inj compiled] at emitted
  have prog : st.prog = [.unreachable] := by
    simpa [FirTalos.instructions, FirTalos.instruction, pure, Except.pure, Bind.bind, Except.bind] using emitted.symm
  refine ⟨_, _, st.ls, st.outer, st.targetAt, ?_⟩
  rw [prog]
  rfl

/-- Follow every step up to an explicit unreach. This also handles a report
in a callee, a cache hit, or an unslotted constant. -/
theorem unreach_reaches_target
    (stepFn : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        caches closureCands CustomFrame guard input init am0 initial reuse),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)))
    {n : Nat} {sc : Spec.Scope .bits32} {ty : Expr}
    {fr : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.unreach ty), fr, rt⟩)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame guard input init am0 initial reuse) :
    ReachesTrapInstruction (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial ∨
    ∃ time trace final witness, GenericTargetMachine.atTime (returnMachine (readInstance art init)
      (services.trap tgt) art.adapted.wasmModule hosts.env) initial time =
      .inl (.exhausted trace final witness) := by
  have reached : StopsAtUnreach mod oracle (Spec.start mod entry input.args input.rt) :=
    ⟨_, _, _, _, _, at_⟩
  have stop := unreach_ends at_
  obtain ⟨out⟩ := stepFn st
  cases out with
  | inl out =>
    cases out with
    | topReturn _ _ _ _ _ _ _ source => exact (reached.not_return source).elim
    | definedFail k _ _ _ _ _ source =>
      cases (spec_stopped stop (Nat.le_max_left (n+1) k)).symm.trans (spec_stopped source (Nat.le_max_right _ _))
    | exhaustion _ _ _ _ _ _ _ last => exact .inr ⟨_, _, _, _, last⟩
    | sourceFault _ _ bad _ origin | sourceFaultAfter _ _ bad _ _ _ _ origin =>
      exact .inl (matched_unreach st (body_of_fault at_ st.sourceAt bad origin))
    | next st' later _ _ =>
      have bound : st'.n ≤ n := by
        by_contra excess
        cases (spec_stopped stop (show n + 1 ≤ st'.n by omega)).symm.trans st'.sourceAt
      exact unreach_reaches_target stepFn at_ st'
  | inr last => exact (reached.not_return last.hSrc).elim
termination_by n - st.n

end Simulation
end FirTalos.Linking.Headroom
