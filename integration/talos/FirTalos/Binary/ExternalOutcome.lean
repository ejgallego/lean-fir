module

public import FirTalos.Binary.ClosedSource
public import FirTalos.Binary.HostedInstanceRuns
public import FirTalos.Binary.ExternalOracleBridge
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedResetReuseExec
import all FirTalos.HostedGeneralSimulation

/-!
# Closed source outcomes with private scalar externals

Only external calls made by the execution orbit need a success premise. Their
arguments may include live objects (for example `Nat` and `Int`). A call must
return a correctly typed scalar and preserve heap, world, and public trace.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.ClosedSource

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.ExternalOracleBridge

open private NoFail noFail_pure noFail_bind noFail_need noFail_ensure noFail_live
  noFail_checkedValue noFail_scopeArg noFail_arrayMapM noFail_releaseAt noFail_ctorAt
  noFail_tag noFail_scalarRead noFail_unbox from FirTalos.HostedBalancedRC
open private noFail_modifyCtor noFail_ctorWrite noFail_bindParams from FirTalos.HostedResetReuseExec
open private noFail_discriminator_gen from FirTalos.HostedGeneralSimulation
open private noFail_observe from FirTalos.HostedGeneralExternalCall

variable {m : Spec.Module} {w : Nat} {st : Spec.State .bits32}
  {π : Spec.ExclusivityPolicy .bits32} {src : Spec.ExternalOracle .bits32}

def Plain : List (Spec.Frame .bits32) → Prop
  | [] => True
  | .init .. :: _ => False
  | _ :: fs => Plain fs

/-- A particular invocation of a private external scalar function is invalid or
returns quietly. This permits object-valued arguments. The premise is
only imposed at call states in the execution orbit below. -/
def PrivatePureScalarInvoke (m : Spec.Module) (src : Spec.ExternalOracle .bits32)
    (st : Spec.State .bits32) (f : Name) (args : Array (Spec.Value .bits32)) : Prop :=
  ∀ d attr, m.program.findDecl? f = some d → d.value = .extern attr →
    (m.metaOf f).publicIO = false →
    Spec.invoke m src st f args = .error .invalid ∨
      ∃ next, Spec.invoke m src st f args = .ok next ∧
        (∃ v mode, next.control = .ret v mode) ∧
        next.rt.world = st.rt.world ∧
        Spec.publicTrace m next.rt.trace = Spec.publicTrace m st.rt.trace ∧
        next.frames = st.frames

/-- The successful-private-call hypothesis for the actual finite execution
orbit, including every state considered by `atTime`. -/
def PrivatePureScalarCallsFrom (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput) : Prop :=
  ∀ n st, Spec.atTime m π src (Spec.start m entry input.args input.rt) n = .inr st →
    ∀ f args, st.control = .call f args →
      PrivatePureScalarInvoke m src st f args

structure PublicQuiet (m : Spec.Module) (w : Nat) (s : Spec.State .bits32) : Prop where
  trace : Spec.publicTrace m s.rt.trace = #[]
  world : s.rt.world = w
  frames : Plain s.frames
  control : match s.control with
    | .initialize rest .. => rest = []
    | _ => True

private def Keeps {α : Type} (P : α → Prop) : Spec.Exec α → Prop
  | .ok v => P v
  | .error .invalid => True
  | .error (.failure _) => False

private theorem bind {α β : Type} {x : Spec.Exec α} {k : α → Spec.Exec β} {P : β → Prop}
    (ok : NoFail x) (next : ∀ y, Keeps P (k y)) : Keeps P (x >>= k) := by
  cases x with
  | ok v => exact next v
  | error e => cases e with
    | invalid => trivial
    | failure f => exact (ok f rfl).elim

private theorem pureOk {α : Type} {P : α → Prop} {v : α}
    (ok : P v) : Keeps P (pure v) := ok

private theorem invalid {α : Type} {P : α → Prop} : Keeps P (throw Spec.Fault.invalid) := by trivial

private theorem fold {α β : Type} {f : α → β → Spec.Exec α}
    (ok : ∀ acc v, NoFail (f acc v)) (xs : Array β) (acc : α) :
    NoFail (xs.foldlM f acc) := by
  rw [← Array.foldlM_toList]
  induction xs.toList generalizing acc with
  | nil => exact noFail_pure _
  | cons x _ ih => rw [List.foldlM_cons]; exact noFail_bind (ok acc x) ih

private theorem persist (depth : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.persistAt depth h v) := by
  induction depth generalizing h v with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | exact noFail_pure _ | (intro _ e; cases e)
    | _ => exact noFail_pure _
  | succ n ih =>
    cases v with
    | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_pure _
      | heap l =>
        unfold Spec.persistAt
        refine noFail_bind (noFail_live _ _) fun c => ?_
        split
        · exact noFail_pure _
        · exact fold ih _ _
    | _ => exact noFail_pure _

private theorem retain (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (n : Nat) (c : Bool) :
    NoFail (Spec.retains h v n c) := by
  unfold Spec.retains
  refine noFail_bind (noFail_ensure _ _) fun _ => ?_
  split
  · intro _ e; cases e
  · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
  · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
  · exact noFail_bind (noFail_live _ _) fun _ => noFail_pure _

private theorem release (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (c : Bool)
    (count : Option Nat) : NoFail (Spec.release h v c count) := by
  unfold Spec.release
  repeat' first
    | exact noFail_releaseAt _ _ _
    | exact noFail_ensure _ _
    | exact noFail_need _
    | exact noFail_live _ _
    | refine noFail_bind ?_ (fun _ => ?_)
    | split
    | (intro _ e; cases e)

private theorem literal (h : Spec.Heap .bits32) (l : Lean.Compiler.LCNF.LitValue) :
    NoFail (Spec.literal h l) := by
  cases l <;> simp only [Spec.literal]
  all_goals first | exact noFail_pure _ | split
  · exact noFail_bind (noFail_tag _) fun _ => noFail_pure _
  · exact noFail_pure _

private theorem continueLet (h : PublicQuiet m w st) (s : Spec.Scope .bits32) (x : FVarId)
    (t : ImpureType) (k : Spec.Code) (v : Spec.Value .bits32) :
    Keeps (PublicQuiet m w) (Spec.continueLet st s x t k v) := by
  unfold Spec.continueLet
  exact bind (noFail_checkedValue _ _) fun _ => pureOk ⟨h.trace, h.world, h.frames, trivial⟩

local macro "quiet_steps " h:ident : tactic => `(tactic|
  repeat' first
    | exact invalid
    | exact pureOk ⟨($h).trace, ($h).world, ($h).frames, trivial⟩
    | exact continueLet ⟨($h).trace, ($h).world, ($h).frames, ($h).control⟩ _ _ _ _ _
    | exact noFail_pure _
    | exact noFail_need _
    | exact noFail_ensure _ _
    | exact noFail_live _ _
    | exact noFail_ctorAt _ _
    | exact noFail_scalarRead _ _ _ _
    | exact noFail_unbox _ _ _
    | exact noFail_tag _
    | exact noFail_arrayMapM (noFail_scopeArg _) _
    | exact noFail_scopeArg _ _
    | exact noFail_bindParams
    | exact noFail_checkedValue _ _
    | exact noFail_discriminator_gen _ _
    | exact noFail_ctorWrite
    | exact literal _ _
    | exact retain _ _ _ _
    | exact release _ _ _ _
    | refine noFail_modifyCtor (fun _ => ?_)
    | refine bind ?_ (fun _ => ?_)
    | refine noFail_bind ?_ (fun _ => ?_)
    | split
    | (intro _ e; cases e))

set_option maxHeartbeats 1000000 in
private theorem evalLet (h : PublicQuiet m w st) (s : Spec.Scope .bits32)
    (d : Lean.Compiler.LCNF.LetDecl .impure) (k : Spec.Code) :
    Keeps (PublicQuiet m w) (Spec.evalLet m π st s d k) := by
  simp only [Spec.evalLet, Spec.Scope.get, Spec.Constructor.usizeIndex]
  quiet_steps h

set_option maxHeartbeats 1000000 in
private theorem runCode (h : PublicQuiet m w st) (s : Spec.Scope .bits32) (k : Spec.Code) :
    Keeps (PublicQuiet m w) (Spec.runCode m π st s k) := by
  cases k <;> simp only [Spec.runCode, Spec.Scope.get, Spec.Constructor.usizeIndex]
  all_goals first | exact evalLet h _ _ _ | quiet_steps h

private theorem applyClosure (h : PublicQuiet m w st) (v : Spec.Value .bits32)
    (args : Array (Spec.Value .bits32)) :
    Keeps (PublicQuiet m w) (Spec.applyClosure m st v args) := by
  unfold Spec.applyClosure
  repeat' first
    | exact fold (fun x y => retain x y 1 true) _ _
    | exact invalid
    | exact pureOk ⟨h.trace, h.world, h.frames, trivial⟩
    | exact noFail_need _
    | exact noFail_ensure _ _
    | exact noFail_live _ _
    | exact noFail_bindParams
    | exact release _ _ _ _
    | refine bind ?_ (fun _ => ?_)
    | split

private theorem invoke (h : PublicQuiet m w st) (f : Name) (args : Array (Spec.Value .bits32))
    (privateImports : PrivateScalarImports m)
    (external : PrivatePureScalarInvoke m src st f args) :
    Keeps (PublicQuiet m w) (Spec.invoke m src st f args) := by
  cases found : m.program.findDecl? f with
  | none =>
    unfold Spec.invoke
    rw [found]
    trivial
  | some d =>
    cases value : d.value with
    | extern a =>
      have privateDecl : (m.metaOf f).publicIO = false := privateImports f d found a value
      rcases external d a found value privateDecl with invalid | ⟨nextSt, result, control, world, trace, frames⟩
      · rw [invalid]
        trivial
      · rw [result]
        exact ⟨trace.trans h.trace, world.trans h.world,
          frames ▸ h.frames, by rcases control with ⟨v, mode, control⟩; simp [control]⟩
    | code body =>
      unfold Spec.invoke
      have get (k : Spec.Decl → Spec.Exec (Spec.State .bits32)) :
          (Spec.need (some d) >>= k) = k d := rfl
      simp only [found, get, value]
      quiet_steps h

def Stopped (m : Spec.Module) (w : Nat) : Spec.Outcome .bits32 → Prop
  | .terminates tr u _ => Spec.publicTrace m tr = #[] ∧ u = w
  | .goesWrong tr => Spec.publicTrace m tr = #[]
  | _ => False

def Step (m : Spec.Module) (w : Nat) : Spec.Transition .bits32 → Prop
  | .inr next => PublicQuiet m w next
  | .inl out => Stopped m w out

private theorem next {x : Spec.Exec (Spec.State .bits32)} (h : Keeps (PublicQuiet m w) x) :
    Keeps (Step m w) (do return .inr (← x)) := by
  cases x with
  | ok => exact h
  | error e => cases e <;> exact h

private theorem advance (h : PublicQuiet m w st) (privateImports : PrivateScalarImports m)
    (atOrbit : ∀ f args, st.control = .call f args →
      PrivatePureScalarInvoke m src st f args) :
    Keeps (Step m w) (Spec.advance m π src st) := by
  unfold Spec.advance
  have ctrl := h.control
  cases eq : st.control with
  | «initialize» ns e xs =>
    rw [eq] at ctrl
    have : ns = [] := ctrl
    subst ns
    exact next (x := Spec.initNext m st [] e xs) (show PublicQuiet m w { st with control := .call e xs } from
      ⟨h.trace, h.world, h.frames, trivial⟩)
  | call f args => exact next (invoke (src := src) h f args privateImports (atOrbit f args eq))
  | apply v args => exact next (applyClosure h v args)
  | code sc k => exact next (runCode h sc k)
  | ret v mode =>
    have fs := h.frames
    cases stack : st.frames with
    | nil =>
      exact bind (noFail_ensure _ _) fun _ => bind (noFail_observe _ _) fun _ => pureOk ⟨h.trace, h.world⟩
    | cons frame rest =>
      rw [stack] at fs
      cases frame with
      | init => exact False.elim fs
      | apply => exact pureOk ⟨h.trace, h.world, fs, trivial⟩
      | bind s x t k =>
        exact next (continueLet (st := {st with frames := rest})
          ⟨h.trace, h.world, fs, ctrl⟩ s x t k v)
      | cache f =>
        simp only [Spec.cache, bind_assoc, pure_bind]
        refine bind (noFail_ensure _ _) fun _ => bind (persist _ _ _) fun _ => ?_
        exact pureOk ⟨h.trace, h.world, fs, trivial⟩

private theorem step (h : PublicQuiet m w st) (privateImports : PrivateScalarImports m)
    (atOrbit : ∀ f args, st.control = .call f args →
      PrivatePureScalarInvoke m src st f args) :
    Step m w (Spec.step m π src st) := by
  have ok := advance (π := π) (src := src) h privateImports atOrbit
  unfold Spec.step
  cases eq : Spec.advance m π src st with
  | ok => rw [eq] at ok; exact ok
  | error e =>
    cases e with
    | invalid => exact h.trace
    | failure => rw [eq] at ok; exact False.elim ok

/-- Each finite prefix is either still running quietly, has terminated after
only private events at the original world, or has gone wrong after only
private events. In particular a finite prefix cannot `definedFail`. -/
theorem atTime (entry : Name) (input : SourceInput)
    (empty : m.initOrder = [])
    (traceEmpty : input.rt.trace = #[])
    (privateImports : PrivateScalarImports m)
    (calls : PrivatePureScalarCallsFrom m π src entry input) (n : Nat) :
    Step m input.rt.world (Spec.atTime m π src (Spec.start m entry input.args input.rt) n) := by
  induction n with
  | zero =>
    have publicTraceEmpty : Spec.publicTrace m
        (Spec.start m entry input.args input.rt).rt.trace = #[] := by
      simp [Spec.start, Spec.publicTrace, traceEmpty]
    have controlEmpty : match (Spec.start m entry input.args input.rt).control with
        | .initialize rest .. => rest = [] | _ => True := by
      simp [Spec.start, empty]
    exact ⟨publicTraceEmpty, rfl, trivial, controlEmpty⟩
  | succ n ih =>
    rw [Spec.atTime]
    cases hstep : Spec.atTime m π src (Spec.start m entry input.args input.rt) n with
    | inl => rw [hstep] at ih; exact ih
    | inr state =>
      rw [hstep] at ih
      exact step (src := src) ih privateImports (fun f args shape =>
        calls n state hstep f args shape)

/-- The outcome of a run without public events, without defined failures and in the world of the caller. -/
theorem outcome_of_atTime {entry : Name} {input : SourceInput} {u : SourceBehavior}
    (all : ∀ n, match Spec.atTime m π src (Spec.start m entry input.args input.rt) n with
      | .inr s => Spec.publicTrace m s.rt.trace = #[] ∧ s.rt.world = input.rt.world
      | .inl (.terminates tr w _) => Spec.publicTrace m tr = #[] ∧ w = input.rt.world
      | .inl (.goesWrong tr) => Spec.publicTrace m tr = #[]
      | .inl _ => False)
    (behavior : SourceBehaves m π src entry input u) :
    ClosedOutcome input.rt.world u ∨ u = .goesWrong #[] := by
  obtain ⟨_, raw, run, matchRun⟩ := behavior
  cases run with
  | @finite n _ ended =>
    have ok := all n
    rw [ended] at ok
    cases raw with
    | terminates tr w obs =>
      rcases ok with ⟨publicEmpty, worldEq⟩
      dsimp only at matchRun
      simp only [publicEmpty, Array.map_empty] at matchRun
      rcases matchRun with ⟨_, _, _, _, _, _, resultEq⟩
      rw [resultEq]
      simp [ClosedOutcome, worldEq]
    | goesWrong tr =>
      have publicEmpty := ok
      dsimp only at matchRun
      rw [publicEmpty] at matchRun
      rw [Array.map_empty] at matchRun
      change u = .goesWrong #[] at matchRun
      exact Or.inr matchRun
    | _ => exact False.elim ok
  | @silent states tr world path settles =>
    obtain ⟨cut, quietTail⟩ := settles
    have q := all cut
    rw [path.atTime_eq cut] at q
    obtain ⟨traceEq, worldEq⟩ := quietTail cut le_rfl
    have publicEmpty : Spec.publicTrace m tr = #[] := by simpa [traceEq] using q.1
    dsimp only at matchRun
    rw [publicEmpty] at matchRun
    rw [Array.map_empty] at matchRun
    change u = .silentDiverges #[] world at matchRun
    rw [matchRun]
    exact Or.inl (by simp [ClosedOutcome, worldEq.symm.trans q.2])
  | @reactive states events path emits =>
    have privateTail : Spec.PrivateTail m events 0 := by
      intro i _
      obtain ⟨n, hlt⟩ := emits.2 i
      have q := all n
      rw [path.atTime_eq n] at q
      have get := emits.1 n i hlt
      have member : events i ∈ (states n).rt.trace := Array.mem_of_getElem? get
      cases isPublic : Spec.isPublic m (events i) with
      | false => rfl
      | true =>
        have eventMem : events i ∈ Spec.publicTrace m (states n).rt.trace :=
          Array.mem_filter.mpr ⟨member, isPublic⟩
        rw [q.1] at eventMem
        simp at eventMem
    have fin : ¬ Spec.InfinitelyPublic m events := by
      intro infinite
      obtain ⟨i, _, pub⟩ := infinite 0
      have clash : false = true := (privateTail i (by omega)).symm.trans pub
      cases clash
    obtain ⟨cut, _, cutLe, projected⟩ :=
      Spec.publicBehavior_silent (m := m) (R := SourceResult) (X := Empty)
        input.rt.world fin
    have cutZero : cut = 0 := by
      have leZero := cutLe 0 privateTail
      omega
    have projected' : Spec.publicBehavior (R := SourceResult) (X := Empty)
        m input.rt.world (.reacts events) =
        .silentDiverges #[] input.rt.world := by
      rw [projected, cutZero]
      rfl
    dsimp only at matchRun
    rw [projected'] at matchRun
    cases u <;> simp [mapEvents, ClosedOutcome] at matchRun ⊢
    exact matchRun.2

/-- Source calls to private pure scalar externals preserve the caller world,
produce no public events, and cannot fail. This conclusion is for the exact
execution orbit, so it includes object-argument scalar operations. -/
theorem outcome_privateScalar {entry : Name} {input : SourceInput} {u : SourceBehavior}
    (empty : m.initOrder = [])
    (privateImports : PrivateScalarImports m)
    (calls : PrivatePureScalarCallsFrom m π src entry input)
    (behavior : SourceBehaves m π src entry input u) :
    ClosedOutcome input.rt.world u ∨ u = .goesWrong #[] := by
  refine outcome_of_atTime (fun n => ?_) behavior
  have ok := atTime (m := m) (π := π) (src := src) entry input empty behavior.1 privateImports calls n
  cases at_ : Spec.atTime m π src (Spec.start m entry input.args input.rt) n with
  | inr => rw [at_] at ok; exact ⟨ok.trace, ok.world⟩
  | inl o => rw [at_] at ok; cases o <;> first | exact ok | exact False.elim ok

/-- Any finite source prefix along a run is free of defined failures. This is
enough for transfer since finite runs stop only by return or `goesWrong`. -/
theorem noDefinedFailAtTime {entry : Name} {input : SourceInput}
    (empty : m.initOrder = [])
    (traceEmpty : input.rt.trace = #[])
    (privateImports : PrivateScalarImports m)
    (calls : PrivatePureScalarCallsFrom m π src entry input) (n : Nat) :
    ∀ tr w err,
      Spec.atTime m π src (Spec.start m entry input.args input.rt) n ≠
        .inl (.definedFail tr w err) := by
  intro tr w err eq
  have hAt := atTime (m := m) (π := π) (src := src) entry input empty traceEmpty privateImports calls n
  rw [eq] at hAt
  change Stopped m input.rt.world (.definedFail tr w err) at hAt
  exact hAt

end FirTalos.Linking.ClosedSource
