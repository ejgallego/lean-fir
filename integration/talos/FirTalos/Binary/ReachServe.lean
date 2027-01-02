module

public import FirTalos.Binary.ReachNames
public import FirTalos.Binary.JointTable

/-!
# External calls selected by the helper table

Both hosts decline the names that the table does not cover (`ScopedHost`, `Declines`). A run that stays in the scope
of the table never asks for one. `transferable_of_table` gives the comparison of outcomes for such a run.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open Headroom SourceFailure

/-- Two distinct strict oracles can share a target only if every
representable request they must relate succeeds without a report. -/
theorem strictPair_total {mod : Spec.Module} {src : Spec.ExternalOracle .bits32}
    {tgt : TargetOracle} {rel : HeapRelation} {r s : String}
    (different : s ≠ r) (first : OracleRel mod rel (strict r src) tgt)
    (second : OracleRel mod rel (strict s src) tgt)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {mem : MemoryState}
    {am : AddrMap} {args : Array ConcreteValue} {w : Nat}
    (wf : q.wellFormed mod) (typed : q.typed h = true) (live : LiveArgs h q.args)
    (memory : rel h mem am) (related : TraceRel (SpecValueRel am) args q.args) :
    ∃ v h' w', src q h w = .ok v h' w' none := by
  have one := first q h mem am args w wf typed live memory related
  have two := second q h mem am args w wf typed live memory related
  have conflict (a : tgt q.name args mem w = .refuse r) (b : tgt q.name args mem w = .refuse s) :
      False := by
    have eq := b.symm.trans a
    cases eq
    exact different rfl
  unfold strict at one two
  cases reply : src q h w with
  | ok v h' w' report =>
    cases report with
    | none => exact ⟨v, h', w', rfl⟩
    | some msg =>
      rw [reply] at one two
      exact False.elim (conflict one two)
  | refuse reason | panic reason =>
    rw [reply] at one two
    exact False.elim (conflict one two)

variable {prims : Primitives} {host : TableHost}
    {covers : Spec.Module → Name → Prop} {mod : Spec.Module} {entry : Name}
    {src : Spec.ExternalOracle .bits32}

/-- **A host that keeps the successful answers of `src` is `src` on every request that can occur**, once it declines the
names outside the scope. The primitives of the table refuse nothing, so only the declined names are left. -/
theorem Served.wrapped (served : Served prims host covers) (quiet : NoPanicCore covers)
    (prog : ProgramFacts mod entry) (from_ : ScopedHost (covers mod) mod prims src) {f : Spec.ExternalOracle .bits32}
    (keeps : ∀ {q h w v h' w'}, src q h w = .ok v h' w' none → f q h w = .ok v h' w' none)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat) (wf : q.wellFormed mod)
    (typed : q.typed h = true) (live : LiveArgs h q.args) (paid : SharesPaid h q)
    {s : MemoryState} {am : AddrMap} (mem : MemRel true tables h s am) :
    restrict (covers mod) f q h w = src q h w := by
  by_cases sel : covers mod q.name
  · obtain ⟨_, v, h', _, same⟩ := served.source quiet prog from_ w sel wf typed live paid mem
    simp only [restrict, sel, ↓reduceIte, same, keeps same]
  · simp only [restrict, sel, ↓reduceIte, from_.declines q h w sel]

/-- All ordinary reached requests are private. Public reports have their own
source transition and need no approval from the primitive table. -/
theorem private_or_report (priv : PrivatePrimitives mod)
    {π : Spec.ExclusivityPolicy .bits32} {input : SourceInput} :
    AtDispatch mod π src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q) := by
  intro time f xs fr now q at_ sent
  obtain ⟨name, d, found, external, _, _, pub, _⟩ := sent
  subst f
  cases h : Spec.isPanicCore q.name q.attr with
  | true => exact .inl rfl
  | false => exact .inr ⟨h, pub.symm.trans (priv _ d found q.attr external h)⟩

/-- Selection by a table of ordinary calls rules out a reached report. -/
theorem privateRun_of_selected (quiet : NoPanicCore covers) (priv : PrivatePrimitives mod)
    {π : Spec.ExclusivityPolicy .bits32} {input : SourceInput}
    (selected : Selected (covers mod) mod π src entry input) :
    PrivateRun mod π src entry input := by
  intro time f xs fr now q at_ sent
  rcases private_or_report priv at_ sent with report | ordinary
  · have covered := selected at_ sent
    obtain ⟨name, d, found, external, _⟩ := sent
    subst f
    exact (Bool.false_ne_true ((quiet covered found external).symm.trans report)).elim
  · exact ordinary

/-- Ordinary requests use the served table. A public fault after panicCore is
kept separate from the outcomes with a complete binary transfer. -/
theorem transferable_of_table_with_reports
    (served : Served prims host covers) (quiet : NoPanicCore covers) (shut : ∀ D, Declines (covers mod) (host D mod))
    {entries : Array Name} {calls : CallGuard}
    [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (prog : ProgramFacts mod entry) (request : entry ∈ entries) (from_ : ScopedHost (covers mod) mod prims src)
    {input : SourceInput} {initial : TargetInit}
    (selected : SelectedOrReports (covers mod) mod (Spec.stickyRcPolicy .bits32) src entry input)
    (legal : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial)
    {b : RawTargetBehavior} (runs : instanceRunsIn (.lists calls) hostedServices
      (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host (ClosureTables.ofModule h.artifact.symbolic).descriptors mod)) h.artifact h.exportSymbol initial b)
    {u : SourceBehavior} (behavior : SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input u) :
    Transferable input.rt.world b u ∨
      PublicFault mod (Spec.stickyRcPolicy .bits32) src entry input u ∧ HostFault b := by
  refine transferable_selected_with_reports h prog.accepted request from_.admissible legal start
    selected (private_or_report prog.priv) (fun reason => ?_) runs behavior
  intro q heap s am args w wf typed live paid mem vals
  rw [served.wrapped quiet prog from_ (fun ok => strict_ok.mpr ⟨ok, rfl⟩) w wf typed live paid mem]
  exact served.oracleRel quiet (shut _) prog from_ q heap s am args w wf typed live paid mem vals

/-- The private table has no exceptional public prefix. -/
theorem transferable_of_table
    (served : Served prims host covers) (quiet : NoPanicCore covers) (shut : ∀ D, Declines (covers mod) (host D mod))
    {entries : Array Name} {calls : CallGuard}
    [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (prog : ProgramFacts mod entry) (request : entry ∈ entries) (from_ : ScopedHost (covers mod) mod prims src)
    (listed : Listed (covers mod) mod entry) {input : SourceInput} {initial : TargetInit}
    (legal : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial)
    {b : RawTargetBehavior} (runs : instanceRunsIn (.lists calls) hostedServices
      (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host (ClosureTables.ofModule h.artifact.symbolic).descriptors mod)) h.artifact h.exportSymbol initial b)
    {u : SourceBehavior} (behavior : SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input u) :
    Transferable input.rt.world b u := by
  have selected : Selected (covers mod) mod (Spec.stickyRcPolicy .bits32) src entry input :=
    listed.selected (accepted_start prog.accepted).2 src input
  rcases transferable_of_table_with_reports served quiet shut h prog request from_
      (fun at_ sent => .inr (selected at_ sent)) legal start runs behavior with ok | fault
  · exact ok
  · exact (fault.1.not_private (privateRun_of_selected quiet prog.priv selected)).elim

end FirTalos.Linking.Joint
