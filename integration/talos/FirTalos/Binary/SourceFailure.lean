import FirTalos.Binary.ExternalOutcome

/-!
# The host causes every defined failure

Take a source host and give each of its refusals and panics another reason. The run of an accepted
program stays the same up to the first failure, and a failure then has another reason
(`renamed_atTime`). So a machine that follows both runs cannot meet a failure.

This needs an empty schedule of initializers. A failed initializer is the only defined failure that does
not come from the host.
-/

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

/-! ## 1. The host with other reasons -/

/-- The same host, but every refusal and every panic has another reason. -/
def renamed (src : Spec.ExternalOracle .bits32) : Spec.ExternalOracle .bits32 := fun q h w =>
  match src q h w with
  | .refuse r => .refuse (r ++ "!")
  | .panic r => .panic (r ++ "!")
  | reply => reply

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}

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
  preserves := fun rt caller q o wf own closed v h w r reply =>
    ok.preserves rt caller q o wf own closed v h w r (renamed_ok.mp reply)
  equivariant := by
    intro ρ q args h k w heaps vals
    have same := ok.equivariant ρ q args h k w heaps vals
    unfold renamed
    cases left : src q h w <;> cases right : src { q with args } k w <;>
      rw [left, right] at same <;> simp_all [Spec.Renaming.reply]

/-! ## 2. One step -/

/-- No initializer is under way, so no step can end with the failure of an initializer. -/
private def Plain : List (Spec.Frame .bits32) → Prop
  | [] => True
  | .init .. :: _ => False
  | _ :: fs => Plain fs

private structure Late (s : Spec.State .bits32) : Prop where
  frames : Plain s.frames
  control : match s.control with
    | .initialize rest .. => rest = []
    | _ => True

private abbrev Exec := Spec.Exec (Spec.State .bits32)

/-- The first computation does not fail for a defined reason, or the second fails for another. -/
private def Agree {α : Type} (P : α → Prop) (x y : Spec.Exec α) : Prop :=
  match x with
  | .ok v => y = .ok v ∧ P v
  | .error .invalid => y = .error .invalid
  | .error (.failure why) => ∃ other, other ≠ why ∧ y = .error (.failure other)

private theorem bind {α β : Type} {x : Spec.Exec α} {k l : α → Spec.Exec β} {P : β → Prop}
    (ok : NoFail x) (next : ∀ y, Agree P (k y) (l y)) : Agree P (x >>= k) (x >>= l) := by
  cases x with
  | ok v => exact next v
  | error e => cases e with
    | invalid => rfl
    | failure f => exact (ok f rfl).elim

private theorem then_ {α β : Type} {x y : Spec.Exec α} {k : α → Spec.Exec β} {P : α → Prop} {Q : β → Prop}
    (same : Agree P x y) (next : ∀ v, P v → Agree Q (k v) (k v)) : Agree Q (x >>= k) (y >>= k) := by
  cases x with
  | ok v => obtain ⟨rfl, ok⟩ := same; exact next v ok
  | error e => cases e with
    | invalid => cases same; rfl
    | failure f => obtain ⟨g, ne, rfl⟩ := same; exact ⟨g, ne, rfl⟩

private theorem pureOk {α : Type} {P : α → Prop} {v : α} (ok : P v) : Agree P (pure v) (pure v) := ⟨rfl, ok⟩

private theorem invalid {α : Type} {P : α → Prop} :
    Agree P (throw Spec.Fault.invalid) (throw Spec.Fault.invalid) := rfl

private theorem continueLet {st : Spec.State .bits32} (h : Plain st.frames) (s : Spec.Scope .bits32)
    (x : FVarId) (t : ImpureType) (k : Spec.Code) (v : Spec.Value .bits32) :
    Agree Late (Spec.continueLet st s x t k v) (Spec.continueLet st s x t k v) := by
  unfold Spec.continueLet
  exact bind (noFail_checkedValue _ _) fun _ => pureOk ⟨h, trivial⟩

local macro "late_steps " h:ident : tactic => `(tactic|
  repeat' first
    | exact invalid
    | exact pureOk ⟨$h, trivial⟩
    | exact continueLet $h _ _ _ _ _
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
private theorem evalLet (h : Plain st.frames) (s : Spec.Scope .bits32)
    (d : Lean.Compiler.LCNF.LetDecl .impure) (k : Spec.Code) :
    Agree Late (Spec.evalLet m π st s d k) (Spec.evalLet m π st s d k) := by
  simp only [Spec.evalLet, Spec.Scope.get, Spec.Constructor.usizeIndex]
  late_steps h

set_option maxHeartbeats 1000000 in
private theorem runCode (h : Plain st.frames) (s : Spec.Scope .bits32) (k : Spec.Code) :
    Agree Late (Spec.runCode m π st s k) (Spec.runCode m π st s k) := by
  cases k <;> simp only [Spec.runCode, Spec.Scope.get, Spec.Constructor.usizeIndex]
  all_goals first | exact evalLet h _ _ _ | late_steps h

private theorem applyClosure (h : Plain st.frames) (v : Spec.Value .bits32)
    (args : Array (Spec.Value .bits32)) :
    Agree Late (Spec.applyClosure m st v args) (Spec.applyClosure m st v args) := by
  unfold Spec.applyClosure
  late_steps h

private def Answered : Spec.Reply .bits32 → Prop
  | .ok .. => True
  | _ => False

private theorem reportPanic (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32) :
    Agree Answered (Spec.reportPanic q rt) (Spec.reportPanic q rt) := by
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
    (ok : Answered reply) : Agree (fun _ => True) (answer q rt reply) (answer q rt reply) := by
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

private theorem external (q : Spec.Request .bits32) (rt : Spec.Runtime .bits32) :
    Agree (fun _ => True) (Spec.external src q rt) (Spec.external (renamed src) q rt) := by
  unfold Spec.external
  refine bind (noFail_ensure _ _) fun _ => ?_
  rw [ask_eq, ask_eq]
  split
  · exact then_ (reportPanic q rt) (answer_ok q rt)
  · simp only [pure_bind]
    unfold renamed
    cases src q rt.heap rt.world with
    | ok => exact answer_ok q rt _ trivial
    | refuse r => exact ⟨_, fun e => other_reason r (by injection e), rfl⟩
    | panic r => exact ⟨_, fun e => other_reason r (by injection e), rfl⟩

private theorem invoke (h : Plain st.frames) (f : Name) (args : Array (Spec.Value .bits32)) :
    Agree Late (Spec.invoke m src st f args) (Spec.invoke m (renamed src) st f args) := by
  unfold Spec.invoke
  repeat' first
    | exact invalid
    | exact pureOk ⟨h, trivial⟩
    | exact noFail_need _
    | exact noFail_ensure _ _
    | exact noFail_bindParams
    | exact noFail_arrayMapM (fun _ => noFail_need _) _
    | exact then_ (external _ _) fun _ _ => pureOk ⟨h, trivial⟩
    | refine bind ?_ (fun _ => ?_)
    | split

/-- The relation on the results of a step. -/
private def Next (x y : Spec.Transition .bits32) : Prop :=
  match x with
  | .inr s => y = .inr s ∧ Late s
  | .inl (.definedFail tr w why) => ∃ other, other ≠ why ∧ y = .inl (.definedFail tr w other)
  | .inl b => y = .inl b

private def Fine : Spec.Transition .bits32 → Prop
  | .inr s => Late s
  | .inl (.definedFail ..) => False
  | .inl _ => True

private theorem lift {x y : Exec} (h : Agree Late x y) :
    Agree Fine (do return .inr (← x)) (do return .inr (← y)) := then_ h fun _ ok => pureOk ok

private theorem step (h : Late st) : Next (Spec.step m π src st) (Spec.step m π (renamed src) st) := by
  have all : Agree Fine (Spec.advance m π src st) (Spec.advance m π (renamed src) st) := by
    unfold Spec.advance
    have ctrl := h.control
    have fs := h.frames
    cases eq : st.control with
    | «initialize» ns e xs =>
      rw [eq] at ctrl
      have : ns = [] := ctrl
      subst ns
      exact lift (x := Spec.initNext m st [] e xs) ⟨rfl, fs, trivial⟩
    | call f args => exact lift (invoke fs f args)
    | apply v args => exact lift (applyClosure fs v args)
    | code sc k => exact lift (runCode fs sc k)
    | ret v mode =>
      cases stack : st.frames with
      | nil => exact bind (noFail_observe _ _) fun _ => pureOk trivial
      | cons frame rest =>
        rw [stack] at fs
        cases frame with
        | init => exact False.elim fs
        | apply => exact pureOk ⟨fs, trivial⟩
        | bind s x t k => exact lift (continueLet (st := { st with frames := rest }) fs s x t k v)
        | ground => exact bind (persist _ _ _) fun _ => pureOk ⟨fs, trivial⟩
        | cache f =>
          simp only [Spec.cache, bind_assoc, pure_bind]
          exact bind (persist _ _ _) fun _ => pureOk ⟨fs, trivial⟩
  unfold Spec.step
  cases left : Spec.advance m π src st with
  | ok t =>
    rw [left] at all
    obtain ⟨right, fine⟩ := all
    rw [right]
    cases t with
    | inr => exact ⟨rfl, fine⟩
    | inl b => cases b <;> first | rfl | exact False.elim fine
  | error e =>
    rw [left] at all
    cases e with
    | invalid => rw [show Spec.advance m π (renamed src) st = .error .invalid from all]; rfl
    | failure why => obtain ⟨other, ne, right⟩ := all; rw [right]; exact ⟨other, ne, rfl⟩

/-! ## 3. The run -/

variable {entry : Name} {input : SourceInput}

private theorem run (empty : m.initOrder = []) (n : Nat) :
    Next (Spec.atTime m π src (Spec.start m entry input.args input.rt) n)
      (Spec.atTime m π (renamed src) (Spec.start m entry input.args input.rt) n) := by
  induction n with
  | zero => exact ⟨rfl, trivial, by simp [Spec.start, empty]⟩
  | succ n ih =>
    rw [Spec.atTime, Spec.atTime]
    cases at_ : Spec.atTime m π src (Spec.start m entry input.args input.rt) n with
    | inr s =>
      rw [at_] at ih
      obtain ⟨same, late⟩ := ih
      rw [same]
      exact step late
    | inl b =>
      rw [at_] at ih
      cases b with
      | definedFail => obtain ⟨other, ne, same⟩ := ih; rw [same]; exact ⟨other, ne, rfl⟩
      | _ => rw [show Spec.atTime m π (renamed src) _ n = _ from ih]; rfl

/-- The renamed host makes the same run end with another reason. -/
theorem renamed_atTime (empty : m.initOrder = []) {n : Nat} {tr : Array (Spec.Event .bits32)} {w : Nat}
    {why : DefinedFailure}
    (failed : Spec.atTime m π src (Spec.start m entry input.args input.rt) n = .inl (.definedFail tr w why)) :
    ∃ other, other ≠ why ∧
      Spec.atTime m π (renamed src) (Spec.start m entry input.args input.rt) n =
        .inl (.definedFail tr w other) := by
  have same := run (m := m) (π := π) (src := src) (entry := entry) (input := input) empty n
  rw [failed] at same
  exact same

theorem renamed_small (empty : m.initOrder = []) (small : SmallRun m src entry input) :
    SmallRun m (renamed src) entry input := by
  constructor
  · intro n t wrong
    have same := run (m := m) (π := Spec.stickyRcPolicy .bits32) (src := src) (entry := entry)
      (input := input) empty n
    cases at_ : Spec.atTime m (Spec.stickyRcPolicy .bits32) src (Spec.start m entry input.args input.rt) n with
    | inr => rw [at_, wrong] at same; cases same.1
    | inl b =>
      rw [at_, wrong] at same
      cases b with
      | definedFail => obtain ⟨_, _, bad⟩ := same; cases bad
      | goesWrong => exact small.1 _ _ at_
      | _ => cases same
  · intro n s here
    have same := run (m := m) (π := Spec.stickyRcPolicy .bits32) (src := src) (entry := entry)
      (input := input) empty n
    cases at_ : Spec.atTime m (Spec.stickyRcPolicy .bits32) src (Spec.start m entry input.args input.rt) n with
    | inr => rw [at_, here] at same; cases same.1; exact small.2 _ _ at_
    | inl b =>
      rw [at_, here] at same
      cases b with
      | definedFail => obtain ⟨_, _, bad⟩ := same; cases bad
      | _ => cases same

/-- A return to the host is no defined failure. -/
theorem return_atTime {n k : Nat} {v : Spec.Value .bits32} {mode : Spec.ResultMode}
    {rt : Spec.Runtime .bits32} {s : Spec.State .bits32} {tr : Array (Spec.Event .bits32)} {w : Nat}
    {why : DefinedFailure}
    (returned : Spec.atTime m π src s n = .inr ⟨.ret v mode, [], rt⟩) :
    Spec.atTime m π src s k ≠ .inl (.definedFail tr w why) := by
  intro failed
  have late : Late (⟨.ret v mode, [], rt⟩ : Spec.State .bits32) := ⟨trivial, trivial⟩
  have next : ∃ b, Spec.atTime m π src s (n + 1) = .inl b ∧ ∀ tr w why, b ≠ .definedFail tr w why := by
    rw [Spec.atTime, returned]
    change ∃ b, Spec.step m π src ⟨.ret v mode, [], rt⟩ = .inl b ∧ _
    unfold Spec.step Spec.advance
    dsimp only
    have quiet := noFail_observe rt.heap v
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
