module

public import FirTalos.Binary.ReachFailure
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedResetReuseExec
import all FirTalos.Binary.ExternalOutcome
import all FirTalos.HostedGeneralSimulation

/-!
# The host causes every defined failure

`Follows` compares two source hosts that differ only in their failures. The run of an accepted program is
the same under both hosts up to the first failure. The induction in `follows_reached` carries a property of the trace
and the world. The proof uses preservation at the bound requests of the current run. The older
`follows_atTime` applies when the property holds for every declaration.

`renamed` is one use. This host gives each refusal and each panic of a host another reason, so a failure
of the run then has another reason (`renamed_atTime`). A machine that follows both runs cannot meet a
failure.

All of this needs an empty schedule of initializers. A failed initializer is the only defined failure that
does not come from the host.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

open private NoFail noFail_pure noFail_bind noFail_need noFail_ensure noFail_live
  noFail_checkedValue noFail_scopeArg noFail_arrayMapM noFail_releaseAt noFail_ctorAt
  noFail_tag noFail_scalarRead noFail_unbox from FirTalos.HostedBalancedRC
open private noFail_modifyCtor noFail_ctorWrite noFail_bindParams from FirTalos.HostedResetReuseExec
open private noFail_discriminator_gen from FirTalos.HostedGeneralSimulation
open private noFail_observe from FirTalos.HostedGeneralExternalCall
open private fold persist retain release literal from FirTalos.Binary.ExternalOutcome

/-! ## 1. Two hosts -/

variable {m : Spec.Module} {src a b : Spec.ExternalOracle .bits32}

/-- Where `b` answers, `a` gives the same answer. Where `b` fails, `a` may do anything (`loose`) or
fails for another reason. -/
def Follows (loose : Prop) (a b : Spec.ExternalOracle .bits32) : Prop := ∀ q h w,
  match b q h w with
  | .ok v h' w' r => a q h w = .ok v h' w' r
  | .refuse r => loose ∨ ∃ s, s ≠ r ∧ a q h w = .refuse s
  | .panic r => loose ∨ ∃ s, s ≠ r ∧ a q h w = .panic s

/-- What every external call of the module keeps true of the trace and the world. -/
def Kept (m : Spec.Module) (I : Array (Spec.Event .bits32) → Nat → Prop)
    (b : Spec.ExternalOracle .bits32) : Prop :=
  ∀ q, PreservesAt m I b q

/-! ## 2. One step -/

/-- No initializer is under way. -/
private def Plain : List (Spec.Frame .bits32) → Prop
  | [] => True
  | .init .. :: _ => False
  | _ :: fs => Plain fs

/-- No initializer runs or waits, so no step can end with the failure of an initializer. -/
private structure Late (I : Array (Spec.Event .bits32) → Nat → Prop) (s : Spec.State .bits32) : Prop where
  frames : Plain s.frames
  kept : I s.rt.trace s.rt.world
  control : match s.control with
    | .initialize rest .. => rest = []
    | _ => True

variable {loose : Prop} {I : Array (Spec.Event .bits32) → Nat → Prop}

private abbrev Exec := Spec.Exec (Spec.State .bits32)

/-- The first computation belongs to `a`, the second to `b`. -/
private def Agree (loose : Prop) {α : Type} (P : α → Prop) (x y : Spec.Exec α) : Prop :=
  match y with
  | .ok v => x = .ok v ∧ P v
  | .error .invalid => x = .error .invalid
  | .error (.failure why) => loose ∨ ∃ other, other ≠ why ∧ x = .error (.failure other)

private theorem bind {α β : Type} {x : Spec.Exec α} {k l : α → Spec.Exec β} {P : β → Prop}
    (ok : NoFail x) (next : ∀ y, Agree loose P (k y) (l y)) : Agree loose P (x >>= k) (x >>= l) := by
  cases x with
  | ok v => exact next v
  | error e => cases e with
    | invalid => rfl
    | failure f => exact (ok f rfl).elim

private theorem then_ {α β : Type} {x y : Spec.Exec α} {k : α → Spec.Exec β} {P : α → Prop} {Q : β → Prop}
    (same : Agree loose P x y) (next : ∀ v, P v → Agree loose Q (k v) (k v)) :
    Agree loose Q (x >>= k) (y >>= k) := by
  cases y with
  | ok v => obtain ⟨rfl, ok⟩ := same; exact next v ok
  | error e => cases e with
    | invalid => cases same; rfl
    | failure f =>
      rcases same with free | ⟨g, ne, rfl⟩
      · exact .inl free
      · exact .inr ⟨g, ne, rfl⟩

private theorem also {α : Type} {x y : Spec.Exec α} {P Q : α → Prop} (same : Agree loose P x y)
    (more : ∀ v, y = .ok v → Q v) : Agree loose Q x y := by
  cases y with
  | ok v => exact ⟨same.1, more v rfl⟩
  | error e => cases e <;> exact same

private theorem pureOk {α : Type} {P : α → Prop} {v : α} (ok : P v) : Agree loose P (pure v) (pure v) := ⟨rfl, ok⟩

private theorem invalid {α : Type} {P : α → Prop} :
    Agree loose P (throw Spec.Fault.invalid) (throw Spec.Fault.invalid) := rfl

private theorem continueLet {st : Spec.State .bits32} (h : Plain st.frames ∧ I st.rt.trace st.rt.world) (s : Spec.Scope .bits32)
    (x : FVarId) (t : ImpureType) (k : Spec.Code) (v : Spec.Value .bits32) :
    Agree loose (Late I) (Spec.continueLet st s x t k v) (Spec.continueLet st s x t k v) := by
  unfold Spec.continueLet
  exact bind (noFail_checkedValue _ _) fun _ => pureOk ⟨h.1, h.2, trivial⟩

local macro "late_steps " h:ident : tactic => `(tactic|
  repeat' first
    | exact invalid
    | exact pureOk ⟨($h).frames, ($h).kept, trivial⟩
    | exact continueLet ⟨($h).frames, ($h).kept⟩ _ _ _ _ _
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
    | exact fold (fun x y => retain x y 1 true) _ _
    | refine noFail_modifyCtor (fun _ => ?_)
    | refine bind ?_ (fun _ => ?_)
    | refine noFail_bind ?_ (fun _ => ?_)
    | split
    | (intro _ e; cases e))

variable {π : Spec.ExclusivityPolicy .bits32} {st : Spec.State .bits32}

set_option maxHeartbeats 1000000 in
private theorem evalLet (h : Late I st) (s : Spec.Scope .bits32)
    (d : Lean.Compiler.LCNF.LetDecl .impure) (k : Spec.Code) :
    Agree loose (Late I) (Spec.evalLet m π st s d k) (Spec.evalLet m π st s d k) := by
  simp only [Spec.evalLet, Spec.Scope.get, Spec.Constructor.usizeIndex]
  late_steps h

set_option maxHeartbeats 1000000 in
private theorem runCode (h : Late I st) (s : Spec.Scope .bits32) (k : Spec.Code) :
    Agree loose (Late I) (Spec.runCode m π st s k) (Spec.runCode m π st s k) := by
  cases k <;> simp only [Spec.runCode, Spec.Scope.get, Spec.Constructor.usizeIndex]
  all_goals first | exact evalLet h _ _ _ | late_steps h

private theorem applyClosure (h : Late I st) (v : Spec.Value .bits32)
    (args : Array (Spec.Value .bits32)) :
    Agree loose (Late I) (Spec.applyClosure m st v args) (Spec.applyClosure m st v args) := by
  unfold Spec.applyClosure
  late_steps h

private def Answered : Spec.Reply .bits32 → Prop
  | .ok .. => True
  | _ => False

private theorem reportPanic (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32) :
    Agree loose Answered (Spec.reportPanic q rt) (Spec.reportPanic q rt) := by
  unfold Spec.reportPanic
  repeat' first
    | exact invalid
    | exact pureOk trivial
    | exact noFail_need _
    | exact noFail_ensure _ _
    | exact noFail_live _ _
    | exact retain _ _ _ _
    | exact release _ _ _ _
    | refine bind ?_ (fun _ => ?_)
    | split

/-- What `Spec.ask` does with a reply. -/
private def answer (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32) (reply : Spec.Reply .bits32) :
    Spec.Exec (Spec.Runtime .bits32 × Spec.Value .bits32) := do
  match reply with
  | .refuse reason => throw (.failure (.externalRefusal q.name reason))
  | .panic msg => throw (.failure (.panic msg))
  | .ok v h w report =>
    let v ← Spec.checkedValue v q.result
    Spec.ensure .fir (rt.heap.size ≤ h.size)
    if !q.publicIO then Spec.ensure .fir (w == rt.world)
    let event := Spec.Event.mk q.name (← q.args.mapM (Spec.observe rt.heap)) (← Spec.observe h v) w report
    return ({ rt with heap := h, world := w, trace := rt.trace.push event }, v)

private theorem ask_eq (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32) :
    Spec.ask src q rt = (if Spec.isPanicCore q.name q.attr then Spec.reportPanic q rt
      else pure (src q rt.heap rt.world)) >>= answer q rt := by
  unfold Spec.ask
  dsimp only
  split
  all_goals
    congr 1
    funext reply
    cases reply <;> rfl

private theorem answer_ok (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32) (reply : Spec.Reply .bits32)
    (ok : Answered reply) : Agree loose (fun _ => True) (answer q rt reply) (answer q rt reply) := by
  cases reply with
  | ok v h w r =>
    unfold answer
    dsimp only
    repeat' first
      | exact pureOk trivial
      | exact noFail_checkedValue _ _
      | exact noFail_ensure _ _
      | exact noFail_observe _ _
      | exact noFail_arrayMapM (noFail_observe _) _
      | refine bind ?_ (fun _ => ?_)
      | split
  | _ => exact ok.elim

private theorem external (rel : Follows loose a b) (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32) :
    Agree loose (fun _ => True) (Spec.external a q rt) (Spec.external b q rt) := by
  unfold Spec.external
  refine bind (noFail_ensure _ _) fun _ => ?_
  rw [ask_eq, ask_eq]
  split
  · exact then_ (reportPanic q rt) (answer_ok q rt)
  · simp only [pure_bind]
    have same := rel q rt.heap rt.world
    cases reply : b q rt.heap rt.world with
    | ok => rw [reply] at same; rw [same]; exact answer_ok q rt _ trivial
    | refuse r =>
      rw [reply] at same
      rcases same with free | ⟨s, ne, same⟩
      · exact .inl free
      · rw [same]; exact .inr ⟨_, fun e => ne (by injection e), rfl⟩
    | panic r =>
      rw [reply] at same
      rcases same with free | ⟨s, ne, same⟩
      · exact .inl free
      · rw [same]; exact .inr ⟨_, fun e => ne (by injection e), rfl⟩

private theorem invoke (rel : Follows loose a b) (h : Late I st) (f : Name)
    (args : Array (Spec.Value .bits32)) :
    Agree loose (Late (fun _ _ => True)) (Spec.invoke m a st f args) (Spec.invoke m b st f args) := by
  unfold Spec.invoke
  cases found : m.program.findDecl? f with
  | none => exact invalid
  | some d =>
    have get (k : Spec.Decl → Exec) : (Spec.need (some d) >>= k) = k d := rfl
    simp only [get]
    cases value : d.value
    all_goals
      dsimp only
      repeat' first
        | exact invalid
        | exact pureOk ⟨h.frames, trivial, trivial⟩
        | exact noFail_need _
        | exact noFail_ensure _ _
        | exact noFail_bindParams
        | exact noFail_arrayMapM (fun _ => noFail_need _) _
        | exact then_ (external rel _ _)
            fun _ kept => pureOk ⟨h.frames, kept, trivial⟩
        | refine bind ?_ (fun _ => ?_)
        | split

/-- The relation on the results of a step: the first belongs to `a`, the second to `b`. -/
def Next (loose : Prop) (I : Array (Spec.Event .bits32) → Nat → Prop) (x y : Spec.Transition .bits32) : Prop :=
  match y with
  | .inr s => x = .inr s ∧ I s.rt.trace s.rt.world
  | .inl (.definedFail tr w why) => I tr w ∧ (loose ∨ ∃ other, other ≠ why ∧ x = .inl (.definedFail tr w other))
  | .inl (.terminates tr w r) => x = .inl (.terminates tr w r) ∧ I tr w
  | .inl (.goesWrong tr) => x = .inl (.goesWrong tr) ∧ ∃ w, I tr w
  | .inl _ => False

private def Fine (I : Array (Spec.Event .bits32) → Nat → Prop) : Spec.Transition .bits32 → Prop
  | .inr s => Late I s
  | .inl (.terminates tr w _) => I tr w
  | .inl _ => False

private theorem lift {x y : Exec} (h : Agree loose (Late I) x y) :
    Agree loose (Fine I) (do return .inr (← x)) (do return .inr (← y)) := then_ h fun _ ok => pureOk ok

private theorem step (rel : Follows loose a b) (keeps : OnCall m I b st) (h : Late I st) :
    Next loose I (Spec.step m π a st) (Spec.step m π b st) ∧
      ∀ s, Spec.step m π b st = .inr s → Late I s := by
  have all : Agree loose (Fine I) (Spec.advance m π a st) (Spec.advance m π b st) := by
    unfold Spec.advance
    have ctrl := h.control
    have fs := h.frames
    cases eq : st.control with
    | «initialize» ns e xs =>
      rw [eq] at ctrl
      have : ns = [] := ctrl
      subst ns
      exact lift (x := Spec.initNext m st [] e xs) (y := Spec.initNext m st [] e xs) ⟨rfl, fs, h.kept, trivial⟩
    | call f args =>
      have same := invoke (m := m) rel h f args
      refine lift (also same ?_)
      intro next run
      rw [run] at same
      obtain ⟨_, shape⟩ := same
      refine ⟨shape.frames, ?_, shape.control⟩
      rcases Spec.invoke_effect run with unchanged | ⟨q, v, sent, ok, _⟩
      · rw [unchanged]
        exact h.kept
      · exact keeps eq sent ok h.kept
    | apply v args => exact lift (applyClosure h v args)
    | code sc k => exact lift (runCode h sc k)
    | ret v mode =>
      cases stack : st.frames with
      | nil => exact bind (noFail_ensure _ _) fun _ => bind (noFail_observe _ _) fun _ => pureOk h.kept
      | cons frame rest =>
        rw [stack] at fs
        cases frame with
        | init => exact False.elim fs
        | apply => exact pureOk ⟨fs, h.kept, trivial⟩
        | bind s x t k =>
          exact lift (continueLet (st := { st with frames := rest }) ⟨fs, h.kept⟩ s x t k v)
        | cache f =>
          simp only [Spec.cache, bind_assoc, pure_bind]
          exact bind (noFail_ensure _ _) fun _ => bind (persist _ _ _) fun _ => pureOk ⟨fs, h.kept, trivial⟩
  unfold Spec.step
  cases right : Spec.advance m π b st with
  | ok t =>
    rw [right] at all
    obtain ⟨left, fine⟩ := all
    rw [left]
    cases t with
    | inr => exact ⟨⟨rfl, fine.kept⟩, fun _ e => by cases e; exact fine⟩
    | inl o =>
      refine ⟨?_, fun _ e => by cases e⟩
      cases o <;> first | exact ⟨rfl, fine⟩ | exact False.elim fine
  | error e =>
    rw [right] at all
    refine ⟨?_, fun _ bad => by cases e <;> cases bad⟩
    cases e with
    | invalid => rw [show Spec.advance m π a st = .error .invalid from all]; exact ⟨rfl, _, h.kept⟩
    | failure why =>
      rcases all with free | ⟨other, ne, left⟩
      · exact ⟨h.kept, .inl free⟩
      · rw [left]; exact ⟨h.kept, .inr ⟨other, ne, rfl⟩⟩

/-! ## 3. The run -/

variable {entry : Name} {input : SourceInput}

/-- **The two runs are the same up to the first failure**, and the run of `b` keeps the property. -/
theorem follows_reached (rel : Follows loose a b) (keeps : ReachedKept m π b entry input I)
    (empty : m.initOrder = [])
    (first : I input.rt.trace input.rt.world) (n : Nat) :
    Next loose I (Spec.atTime m π a (Spec.start m entry input.args input.rt) n)
      (Spec.atTime m π b (Spec.start m entry input.args input.rt) n) := by
  suffices all : _ ∧ ∀ s, Spec.atTime m π b (Spec.start m entry input.args input.rt) n = .inr s → Late I s
    from all.1
  induction n with
  | zero =>
    have late : Late I (Spec.start m entry input.args input.rt) := ⟨trivial, first, by simp [Spec.start, empty]⟩
    exact ⟨⟨rfl, first⟩, fun _ e => by cases e; exact late⟩
  | succ n ih =>
    obtain ⟨ih, late⟩ := ih
    rw [Spec.atTime, Spec.atTime]
    cases at_ : Spec.atTime m π b (Spec.start m entry input.args input.rt) n with
    | inr s =>
      rw [at_] at ih
      rw [ih.1]
      exact step rel (keeps at_) (late s at_)
    | inl o =>
      rw [at_] at ih
      refine ⟨?_, fun _ e => by cases e⟩
      cases o with
      | definedFail =>
        obtain ⟨kept, free | ⟨other, ne, same⟩⟩ := ih
        · exact ⟨kept, .inl free⟩
        · rw [same]; exact ⟨kept, .inr ⟨other, ne, rfl⟩⟩
      | terminates => obtain ⟨same, kept⟩ := ih; rw [same]; exact ⟨rfl, kept⟩
      | goesWrong => obtain ⟨same, kept⟩ := ih; rw [same]; exact ⟨rfl, kept⟩
      | _ => exact ih.elim

/-- Declaration-wide preservation implies the condition at each reached call. -/
theorem Kept.reached (all : Kept m I b) : ReachedKept m π b entry input I := by
  have calls : AtDispatch m π b entry input (fun _ => True) := fun _ _ => trivial
  intro n st run
  exact AtDispatch.kept calls (fun q _ => all q) run

/-- A host with unconditional preservation is a special case. -/
theorem follows_atTime (rel : Follows loose a b) (keeps : Kept m I b) (empty : m.initOrder = [])
    (first : I input.rt.trace input.rt.world) (n : Nat) :
    Next loose I (Spec.atTime m π a (Spec.start m entry input.args input.rt) n)
      (Spec.atTime m π b (Spec.start m entry input.args input.rt) n) := by
  exact follows_reached rel keeps.reached empty first n

/-- A failure of `b` is a failure of `a` for another reason. -/
theorem follows_failure (rel : Follows False a b) (empty : m.initOrder = []) {n : Nat}
    {tr : Array (Spec.Event .bits32)} {w : Nat} {why : DefinedFailure}
    (failed : Spec.atTime m π b (Spec.start m entry input.args input.rt) n = .inl (.definedFail tr w why)) :
    ∃ other, other ≠ why ∧
      Spec.atTime m π a (Spec.start m entry input.args input.rt) n = .inl (.definedFail tr w other) := by
  have same := follows_atTime (π := π) (entry := entry) (input := input) (I := fun _ _ => True)
    rel (fun _ _ _ _ _ _ _ _ _ _ => trivial) empty trivial n
  rw [failed] at same
  exact same.2.resolve_left id

/-! ## 4. Other reasons -/

/-- The same host, but every refusal and every panic has another reason. -/
def renamed (src : Spec.ExternalOracle .bits32) : Spec.ExternalOracle .bits32 := fun q h w =>
  match src q h w with
  | .refuse r => .refuse (r ++ "!")
  | .panic r => .panic (r ++ "!")
  | reply => reply

theorem other_reason (r : String) : r ++ "!" ≠ r := by
  intro same
  have := congrArg String.length same
  simp at this

theorem renamed_ok {q : Spec.Request .bits32} {h h' : Spec.Heap .bits32} {w w' : Nat}
    {v : Spec.Value .bits32} {r : Option String} :
    renamed src q h w = .ok v h' w' r ↔ src q h w = .ok v h' w' r := by
  unfold renamed
  cases src q h w <;> simp

theorem renamed_admissible (ok : Spec.ExternalOracle.Admissible m src) :
    Spec.ExternalOracle.Admissible m (renamed src) where
  preserves := fun rt caller q o wf call v h w r reply =>
    ok.preserves rt caller q o wf call v h w r (renamed_ok.mp reply)
  equivariant := by
    intro ρ q args h k w heaps vals
    have same := ok.equivariant ρ q args h k w heaps vals
    unfold renamed
    cases left : src q h w <;> cases right : src { q with args } k w <;>
      rw [left, right] at same <;> simp_all [Spec.Renaming.reply]

theorem renamed_follows : Follows False (renamed src) src := by
  intro q h w
  cases reply : src q h w with
  | ok => exact renamed_ok.mpr reply
  | refuse r => exact .inr ⟨_, other_reason r, by simp [renamed, reply]⟩
  | panic r => exact .inr ⟨_, other_reason r, by simp [renamed, reply]⟩

/-- The renamed host makes the same run end with another reason. -/
theorem renamed_atTime (empty : m.initOrder = []) {n : Nat} {tr : Array (Spec.Event .bits32)} {w : Nat}
    {why : DefinedFailure}
    (failed : Spec.atTime m π src (Spec.start m entry input.args input.rt) n = .inl (.definedFail tr w why)) :
    ∃ other, other ≠ why ∧
      Spec.atTime m π (renamed src) (Spec.start m entry input.args input.rt) n =
        .inl (.definedFail tr w other) :=
  follows_failure renamed_follows empty failed

theorem renamed_small (empty : m.initOrder = []) (small : SmallRun m src entry input) :
    SmallRun m (renamed src) entry input := by
  have all := follows_atTime (m := m) (π := Spec.stickyRcPolicy .bits32) (entry := entry) (input := input)
    (I := fun _ _ => True) (renamed_follows (src := src)) (fun _ _ _ _ _ _ _ _ _ _ => trivial) empty trivial
  constructor
  · intro n t wrong
    have same := all n
    rw [wrong] at same
    cases at_ : Spec.atTime m (Spec.stickyRcPolicy .bits32) src (Spec.start m entry input.args input.rt) n with
    | inr => rw [at_] at same; cases same.1
    | inl o =>
      rw [at_] at same
      cases o with
      | goesWrong => exact small.1 _ _ at_
      | definedFail => obtain ⟨_, _, bad⟩ := same.2.resolve_left id; cases bad
      | terminates => cases same.1
      | _ => exact same.elim
  · intro n s here
    have same := all n
    rw [here] at same
    cases at_ : Spec.atTime m (Spec.stickyRcPolicy .bits32) src (Spec.start m entry input.args input.rt) n with
    | inr => rw [at_] at same; cases same.1; exact small.2 _ _ at_
    | inl o =>
      rw [at_] at same
      cases o with
      | definedFail => obtain ⟨_, _, bad⟩ := same.2.resolve_left id; cases bad
      | goesWrong => cases same.1
      | terminates => cases same.1
      | _ => exact same.elim

/-! ## 5. The return -/

/-- A return to the host is no defined failure. -/
theorem return_atTime {n k : Nat} {v : Spec.Value .bits32} {mode : Spec.ResultMode}
    {rt : Spec.Runtime .bits32} {s : Spec.State .bits32} {tr : Array (Spec.Event .bits32)} {w : Nat}
    {why : DefinedFailure}
    (returned : Spec.atTime m π src s n = .inr ⟨.ret v mode, [], rt⟩) :
    Spec.atTime m π src s k ≠ .inl (.definedFail tr w why) := by
  intro failed
  have next : ∃ b, Spec.atTime m π src s (n + 1) = .inl b ∧ ∀ tr w why, b ≠ .definedFail tr w why := by
    rw [Spec.atTime, returned]
    change ∃ b, Spec.step m π src ⟨.ret v mode, [], rt⟩ = .inl b ∧ _
    unfold Spec.step Spec.advance
    dsimp only
    have quiet := noFail_observe rt.heap v
    cases Spec.deepLive rt.heap.size rt.heap v with
    | false => exact ⟨_, rfl, fun _ _ _ e => by cases e⟩
    | true =>
    cases seen : Spec.observe rt.heap v with
    | ok => exact ⟨_, rfl, fun _ _ _ e => by cases e⟩
    | error e => cases e with
      | invalid => exact ⟨_, rfl, fun _ _ _ e => by cases e⟩
      | failure f => exact (quiet f seen).elim
  obtain ⟨b, ended, other⟩ := next
  have stay {i j : Nat} {c} (at_ : Spec.atTime m π src s i = .inl c) (le : i ≤ j) :
      Spec.atTime m π src s j = .inl c := by
    induction le with
    | refl => exact at_
    | step _ ih => rw [Spec.atTime, ih]
  rcases Nat.le_total k (n + 1) with le | le
  · have := (stay failed le).symm.trans ended
    cases this
    exact other _ _ _ rfl
  · have := (stay ended le).symm.trans failed
    cases this
    exact other _ _ _ rfl

end FirTalos.Linking.SourceFailure
