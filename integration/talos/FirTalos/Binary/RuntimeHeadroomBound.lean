module

public import FirTalos.Binary.ClosedSource
import all FirTalos.Binary.ClosedSource

/-!
# The hosted cursor between source steps

The binary headroom contract supplies an arbitrary initial reservation. The
simulation propagates that reservation, and the small source run bounds every
checkpoint. A monotone cursor also bounds each intervening machine step.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.HostedSteps
open FirTalos.Concrete FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Correctness

variable {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
  {initial : StructuredWasmState Host} {art : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts} {cache : CacheProjection}
  {m : Wasm.Module} {env : Wasm.HostEnv Host}

def Growing (m : Wasm.Module) (env : Wasm.HostEnv Host) : Prop :=
  ∀ {c : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome} {i s t},
    returnMachine c trap m env i s = .inr t →
    s.store.host.runtime.heap.heapCursor ≤ t.store.host.runtime.heap.heapCursor

/-- A bound at a return also controls the last store. Other finite outcomes
are excluded on a small, closed source execution. -/
def Bounded : Sum HostedOutcome (StructuredWasmState Host) → Prop
  | .inr s => s.store.host.runtime.heap.heapCursor < wordModulus
  | .inl (.terminates _ _ r) => r.final.mem.heapCursor < wordModulus
  | .inl _ => False

private theorem bounded_before {i : Nat} {s : StructuredWasmState Host}
    (grow : Growing m env)
    (bounded : Bounded (returnMachine cache (hostedServices.trap tgt) m env i s)) :
    s.store.host.runtime.heap.heapCursor < wordModulus := by
  cases action : returnMachine cache (hostedServices.trap tgt) m env i s with
  | inr t =>
    rw [action] at bounded
    exact lt_of_le_of_lt (grow action) bounded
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

theorem bounded_earlier {i j : Nat}
    (grow : Growing m env) (le : i ≤ j)
    (later : Bounded (GenericTargetMachine.atTime
      (returnMachine cache (hostedServices.trap tgt) m env) initial j)) :
    Bounded (GenericTargetMachine.atTime
      (returnMachine cache (hostedServices.trap tgt) m env) initial i) := by
  induction le with
  | refl => exact later
  | @step j _ ih =>
    apply ih
    rw [atTime_succ] at later
    cases eq : GenericTargetMachine.atTime (returnMachine cache (hostedServices.trap tgt) m env)
        initial j with
    | inl c => rw [eq] at later; exact later
    | inr s => rw [eq] at later; exact bounded_before grow later

open private ClosedSource.Quiet ClosedSource.Quiet.mk ClosedSource.atTime from FirTalos.Binary.ClosedSource

/-- Every intermediate cursor fits in a word. The source bound is used at
simulation checkpoints. Between them, monotonicity allows us to use the next
checkpoint, even when the target is in the middle of a helper sequence. -/
theorem cursor_bound
    {am0 : AddrMap} {tables : ClosureTables}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap →
      Fir.Wasm.AbiKind → Prop}
    {reuse : Hosting} {extra : Nat}
    (decls : InternalDecls mod)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : resolveHostsIn reuse art.symbolic = .ok hosts)
    (trace : input.rt.trace = #[])
    (args : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (steps : OpenStepObligations mod entry art tables hosts hostedServices oracle tgt
      caches closureCands CustomFrame True input init am0 initial reuse)
    (grow : Growing art.adapted.wasmModule hosts.env)
    (budget : WithinReserve extra init.state.mem input.rt)
    (room : heapBase + floorBytes + extra < wordModulus)
    (small : SmallRun mod oracle entry input)
    (k : Nat)
    (st : SimStateRel mod entry art tables hosts hostedServices oracle tgt
      caches closureCands CustomFrame True input init am0 initial reuse) :
    Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art init) (hostedServices.trap tgt) art.adapted.wasmModule
        hosts.env) initial k) := by
  have fits : st.store.host.runtime.heap.heapCursor < wordModulus := by
    have h := st.chargeKeep trivial budget
    have bound : heapBytes st.rt.heap + traceBytes st.rt.trace ≤ floorBytes :=
      (small.2 _ _ st.sourceAt).1
    unfold WithinReserve at h
    omega
  by_cases done : k ≤ st.time
  · apply bounded_earlier grow done
    rw [st.targetAt]
    exact fits
  obtain ⟨out⟩ := general_step art accepted admissible resolved args owned steps st
  cases out with
  | topReturn _ j _ _ _ _ _ _ _ _ _ _ _ _ _ cursor last =>
    rcases le_total k j with le | le
    · apply bounded_earlier grow le
      rw [last]
      exact lt_of_eq_of_lt cursor fits
    · rw [stopped last le]
      exact lt_of_eq_of_lt cursor fits
  | definedFail n _ _ _ _ _ source _ _ =>
    have quiet : ClosedSource.Quiet input.rt.world (Spec.start mod entry input.args input.rt) :=
      ClosedSource.Quiet.mk trace rfl trivial (accepted_start accepted).2
    have h := ClosedSource.atTime (π := Spec.stickyRcPolicy .bits32) (oracle := oracle) decls quiet n
    rw [source] at h
    exact False.elim h
  | exhaustion _ _ _ noRoom _ _ _ _ =>
    exact (noRoom trivial budget room (fun n s at_ => (small.2 n s at_).1)).elim
  | sourceFault _ _ fault _ _ | sourceFaultAfter _ _ fault _ _ _ _ _ =>
    exact (small.1 _ _ fault).elim
  | next st' _ later progress =>
    exact cursor_bound decls accepted admissible resolved trace args owned steps grow budget room small k st'
termination_by (k - st.time, sizeOf st.body)
decreasing_by
  rcases progress with inc | sub
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases strict : st.time < st'.time
    · exact Prod.Lex.left _ _ (by omega)
    · rw [show st'.time = st.time by omega]
      exact Prod.Lex.right _ sub

end FirTalos.Linking.Headroom
