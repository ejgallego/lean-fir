module

public import FirTalos.Binary.RuntimeHeadroomBound
public import FirTalos.Binary.ExternalGrowth

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.HostedSteps
open FirTalos.Concrete FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Correctness
open FirTalos.Binary.Endless

variable {m : Wasm.Module} {env : Wasm.HostEnv FirTalos.Concrete.Host}
  {cache : CacheProjection} {tgt : TargetOracle}
  {initial : StructuredWasmState FirTalos.Concrete.Host} {calls : CallGuard}

private theorem bounded_before_at {i : Nat} {s : StructuredWasmState FirTalos.Concrete.Host}
    {externals : ConcreteExternalImpl}
    (grow : GrowingAt m env externals)
    (current : atTime (returnMachine cache (hostedServices.trap tgt) m env) initial i = .inr s)
    (externalState : ∀ {j a},
      atTime (returnMachine cache (hostedServices.trap tgt) m env) initial j = .inr a →
      a.store.host.externals = externals)
    (bounded : Bounded (returnMachine cache (hostedServices.trap tgt) m env i s)) :
    s.store.host.runtime.heap.heapCursor < wordModulus := by
  cases action : returnMachine cache (hostedServices.trap tgt) m env i s with
  | inr t =>
    rw [action] at bounded
    exact lt_of_le_of_lt (grow (externalState current) action) bounded
  | inl c =>
    rw [action] at bounded
    cases c <;> try exact bounded.elim
    case terminates tr w r =>
      rw [← hostedIdeal_step_eq] at action
      rcases Ideal.step_end action (by trivial) with ⟨vs, _, ret⟩ |
        ⟨_, _, _, st, _, _, _, _, trap⟩
      · change Behavior.terminates tr w r = readReturn cache s.store vs at ret
        unfold readReturn at ret
        repeat' split at ret
        all_goals cases ret
        exact bounded
      · change Behavior.terminates tr w r =
          classifyHeapTrap (viewEvents id) (hostedServices.trap tgt) i st at trap
        rcases classifyHeapTrap_cases (viewEvents id) (hostedServices.trap tgt) st with e | ⟨_, e⟩
        · rw [e i] at trap
          simp only [hostedServices] at trap
          split at trap <;> cases trap
        · rw [e i] at trap
          cases trap

theorem bounded_earlier_of_growingAt {i j : Nat} {externals : ConcreteExternalImpl}
    (grow : GrowingAt m env externals)
    (externalState : ∀ {k a},
      atTime (returnMachine cache (hostedServices.trap tgt) m env) initial k = .inr a →
      a.store.host.externals = externals)
    (le : i ≤ j)
    (later : Bounded (GenericTargetMachine.atTime
      (returnMachine cache (hostedServices.trap tgt) m env) initial j)) :
    Bounded (GenericTargetMachine.atTime
      (returnMachine cache (hostedServices.trap tgt) m env) initial i) := by
  induction le with
  | refl => exact later
  | @step j _ ih =>
    apply ih
    rw [atTime_succ] at later
    cases eq : GenericTargetMachine.atTime
        (returnMachine cache (hostedServices.trap tgt) m env) initial j with
    | inl c => rw [eq] at later; exact later
    | inr s =>
      rw [eq] at later
      exact bounded_before_at (m := m) (env := env) (cache := cache) (tgt := tgt)
        (initial := initial) grow eq externalState later

/-- Every reachable cursor fits if each simulation step preserves the reserve.
The final cursor is preserved at both regular and unslotted returns. -/
theorem cursor_bound_external
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
    {initial : StructuredWasmState FirTalos.Concrete.Host} {art : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {am0 : AddrMap} {tables : ClosureTables}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap →
      Fir.Wasm.AbiKind → Prop}
    {extra : Nat} {externals : ConcreteExternalImpl}
    (stepFn : ∀ (st : SimStateRel mod entry art tables hosts hostedServices oracle tgt
        caches closureCands CustomFrame True input init am0 initial (.lists calls)),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)))
    (grow : GrowingAt art.adapted.wasmModule hosts.env externals)
    (externalState : ∀ {i s},
      atTime (returnMachine (readInstance art init) (hostedServices.trap tgt)
        art.adapted.wasmModule hosts.env)
        initial i = .inr s → s.store.host.externals = externals)
    (budget : WithinReserve extra init.state.mem input.rt)
    (room : heapBase + floorBytes + extra < wordModulus)
    (small : SmallRun mod oracle entry input)
    (noDefinedFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n ≠
          .inl (.definedFail tr world why))
    (k : Nat)
    (st : SimStateRel mod entry art tables hosts hostedServices oracle tgt
      caches closureCands CustomFrame True input init am0 initial (.lists calls)) :
    Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art init) (hostedServices.trap tgt)
        art.adapted.wasmModule hosts.env) initial k) := by
  have fits : st.store.host.runtime.heap.heapCursor < wordModulus := by
    have h := st.chargeKeep trivial budget
    have bound : heapBytes st.rt.heap + traceBytes st.rt.trace ≤ floorBytes :=
      (small.2 _ _ st.sourceAt).1
    unfold WithinReserve at h
    omega
  by_cases done : k ≤ st.time
  · exact bounded_earlier_of_growingAt (m := art.adapted.wasmModule) (env := hosts.env)
      (cache := readInstance art init) (tgt := tgt) (initial := initial)
      grow externalState done (by rw [st.targetAt]; exact fits)
  obtain ⟨out⟩ := stepFn st
  cases out with
  | inl out =>
    cases out with
    | topReturn _ j _ _ _ _ _ _ _ _ _ _ _ _ _ cursor last =>
      rcases le_total k j with le | le
      · exact bounded_earlier_of_growingAt (m := art.adapted.wasmModule) (env := hosts.env)
          (cache := readInstance art init) (tgt := tgt) (initial := initial)
          grow externalState le (by rw [last]; exact lt_of_eq_of_lt cursor fits)
      · rw [stopped last le]
        exact lt_of_eq_of_lt cursor fits
    | definedFail _ _ _ _ _ _ source _ _ => exact (noDefinedFail _ _ _ _ source).elim
    | exhaustion _ _ _ noRoom _ _ _ _ =>
      exact (noRoom trivial budget room (fun n s at_ => (small.2 n s at_).1)).elim
    | sourceFault _ _ fault _ _ => exact (small.1 _ _ fault).elim
    | sourceFaultAfter _ _ fault _ _ _ _ => exact (small.1 _ _ fault).elim
    | next st' _ _ progress =>
      exact cursor_bound_external stepFn grow
        externalState budget room small noDefinedFail k st'
  | inr groundReturn =>
    rcases le_total k groundReturn.finalTime with le | le
    · exact bounded_earlier_of_growingAt (m := art.adapted.wasmModule) (env := hosts.env)
        (cache := readInstance art init) (tgt := tgt) (initial := initial)
        grow externalState le (by
          rw [groundReturn.hTerm]
          exact lt_of_eq_of_lt groundReturn.hCursor fits)
    · rw [stopped groundReturn.hTerm le]
      exact lt_of_eq_of_lt groundReturn.hCursor fits
termination_by (k - st.time, sizeOf st.body)
decreasing_by
  rcases progress with inc | sub
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases strict : st.time < st'.time
    · exact Prod.Lex.left _ _ (by omega)
    · rw [show st'.time = st.time by omega]
      exact Prod.Lex.right _ sub

end FirTalos.Linking.Headroom
