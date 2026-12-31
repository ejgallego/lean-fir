module

public import Fir.LeanIR.Spec.Proofs.StepProof
public import Fir.LeanIR.Spec.Behavior

/-!
# Runs

A run iterates `step`. It ends, or it continues forever, silently from some point
on or with infinitely many external calls. `executes_unique` shows that each start
has exactly one behavior. There is no fuel and no fairness assumption.
-/

@[expose] public section
namespace Fir.LeanIR.Spec

open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {policy : ExclusivityPolicy a}
  {oracle : ExternalOracle a} {st next : State a} {rt out : Runtime a}

/-- The state after `n` steps, or the outcome if the run ended before. -/
def atTime (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) : Nat → Transition a
  | 0 => .inr st
  | n+1 => match atTime m policy oracle st n with
    | .inl b => .inl b
    | .inr s => step m policy oracle s

/-- An infinite run. -/
structure Path (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) (states : Nat → State a) : Prop where
  start : states 0 = st
  follows : ∀ n, step m policy oracle (states n) = .inr (states (n+1))

/-- The run makes infinitely many external calls, namely `events`. -/
def Emits (states : Nat → State a) (events : Nat → Event a) : Prop :=
  (∀ n i, i < (states n).rt.trace.size → (states n).rt.trace[i]? = some (events i)) ∧
  (∀ i, ∃ n, i < (states n).rt.trace.size)

/-- From some point on, the run makes no external call. -/
def Settles (states : Nat → State a) (tr : Array (Event a)) (w : Nat) : Prop :=
  ∃ cut, ∀ n, cut ≤ n → (states n).rt.trace = tr ∧ (states n).rt.world = w

/-- The outcome of a state, with all external calls in the trace. -/
inductive Runs (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) : Outcome a → Prop where
  | finite {n b} : atTime m policy oracle st n = .inl b → Runs m policy oracle st b
  | silent {states tr w} : Path m policy oracle st states → Settles states tr w →
      Runs m policy oracle st (.silentDiverges tr w)
  | reactive {states events} : Path m policy oracle st states → Emits states events →
      Runs m policy oracle st (.reacts events)

/-- `b` is the behavior of a call of `entry`, with only the public events. The caller
supplies the heap and the world in `rt`. Initialization is part of the run. -/
def Executes (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (entry : Name) (args : Array (Value a)) (rt : Runtime a) (b : Outcome a) : Prop :=
  rt.trace = #[] ∧ ∃ raw, Runs m policy oracle (start m entry args rt) raw ∧
    publicBehavior m rt.world raw = b

variable {states : Nat → State a}

def Records (rt out : Runtime a) : Prop :=
  (out.trace = rt.trace ∧ out.world = rt.world) ∨
    ∃ e, out.trace = rt.trace.push e ∧ out.world = e.worldAfter

/-- A private step may add to the raw trace. The executable check on
the dispatched request forbids it from changing the world. -/
private def StepRecord (m : Module) (rt out : Runtime a) : Prop :=
  (out.trace = rt.trace ∧ out.world = rt.world) ∨
    ∃ e, out.trace = rt.trace.push e ∧ out.world = e.worldAfter ∧
      (isPublic m e = false → rt.world = out.world)

private theorem external_records {q : Request a} {v : Value a} {f xs}
    (origin : Dispatched m f xs q)
    (run : external oracle q rt = .ok (out,v)) : StepRecord m rt out := by
  obtain ⟨name, d, found, attr, _, _, io, _⟩ := origin
  have visible : ∀ e : Event a, e.name = q.name → isPublic m e = false → q.publicIO = false := by
    intro e eq hidden
    simp [isPublic, eq, name, found, attr, io] at hidden
    exact hidden.2.2
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  dsimp only at run
  split at run
  all_goals
    obtain ⟨reply, _, run⟩ := bind_ok run
    cases reply <;> try contradiction
    obtain ⟨_, _, run⟩ := bind_ok run
    obtain ⟨_, _, run⟩ := bind_ok run
    split at run
    · obtain ⟨_, same, run⟩ := bind_ok run
      obtain ⟨_, _, run⟩ := bind_ok run
      obtain ⟨_, _, run⟩ := bind_ok run
      cases run
      exact .inr ⟨_, rfl, rfl, fun _ => (beq_iff_eq.mp (ensure_ok same)).symm⟩
    next pub =>
      obtain ⟨_, _, run⟩ := bind_ok run
      obtain ⟨_, _, run⟩ := bind_ok run
      cases run
      refine .inr ⟨_, rfl, rfl, ?_⟩
      intro hidden
      exact False.elim (pub (by simp [visible _ rfl hidden]))

private theorem code_records {sc : Scope a} {k : Code}
    (run : runCode m policy st sc k = .ok next) : StepRecord m st.rt next.rt := by
  unfold runCode at run
  cases k <;> dsimp only at run
  case «let» =>
    unfold evalLet at run
    obtain ⟨_,_,run⟩ := bind_ok run
    dsimp only at run
    simp only [continueLet,pure_bind] at run
    split at run <;> repeat' first
      | contradiction
      | obtain ⟨_,_,run⟩ := bind_ok run
      | (cases run; exact .inl ⟨rfl,rfl⟩)
      | split at run
  all_goals repeat' first
    | contradiction
    | obtain ⟨_,_,run⟩ := bind_ok run
    | (cases run; exact .inl ⟨rfl,rfl⟩)
    | split at run

private theorem apply_records {fn : Value a} {xs : Array (Value a)}
    (run : applyClosure m st fn xs = .ok next) : StepRecord m st.rt next.rt := by
  unfold applyClosure at run
  repeat' first
    | contradiction
    | obtain ⟨_,_,run⟩ := bind_ok run
    | (cases run; exact .inl ⟨rfl,rfl⟩)
    | split at run

private theorem init_records {name : Name} {kind : DeclInitClass} {v : Value a}
    (run : finishInit m rt name kind v = .ok out) : StepRecord m rt out := by
  unfold finishInit at run
  cases kind <;> dsimp only at run
  all_goals repeat' first
    | contradiction
    | (cases run; exact .inl ⟨rfl,rfl⟩)
    | (obtain ⟨_,e,run⟩ := bind_ok run
       unfold cache at e
       obtain ⟨_,_,e⟩ := bind_ok e
       obtain ⟨_,_,e⟩ := bind_ok e; cases e)
    | obtain ⟨_,_,run⟩ := bind_ok run
    | split at run

private theorem step_record (act : step m policy oracle st = .inr next) : StepRecord m st.rt next.rt := by
  have run : advance m policy oracle st = .ok (.inr next) := by
    unfold step at act
    split at act <;> cases act; assumption
  cases ctrl : st.control <;> simp only [advance,ctrl] at run
  case code =>
    obtain ⟨_,body,run⟩ := bind_ok run; cases run; exact code_records body
  case apply =>
    obtain ⟨_,ap,run⟩ := bind_ok run; cases run; exact apply_records ap
  case call =>
    obtain ⟨_,inv,run⟩ := bind_ok run; cases run
    rcases invoke_effect inv with idle | ⟨_,_,origin,ext,_⟩
    · rw [idle]; exact .inl ⟨rfl,rfl⟩
    · exact external_records origin ext
  case «initialize» =>
    obtain ⟨_,ini,run⟩ := bind_ok run; cases run
    unfold initNext at ini
    split at ini
    · dsimp only at ini
      split at ini <;> obtain ⟨_,_,ini⟩ := bind_ok ini
      all_goals try contradiction
      all_goals
        obtain ⟨_,_,ini⟩ := bind_ok ini
        obtain ⟨_,_,ini⟩ := bind_ok ini
        cases ini; exact .inl ⟨rfl,rfl⟩
    · cases ini; exact .inl ⟨rfl,rfl⟩
  case ret =>
    cases eq : st.frames with
    | nil =>
      rw [eq] at run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run; cases run
    | cons top rest =>
      cases top <;> simp only [eq] at run
      case init =>
        obtain ⟨_,ini,run⟩ := bind_ok run; cases run; exact init_records ini
      case bind =>
        obtain ⟨_,e,run⟩ := bind_ok run; cases run; unfold continueLet at e
        obtain ⟨_,_,e⟩ := bind_ok e; cases e; exact .inl ⟨rfl,rfl⟩
      case cache =>
        obtain ⟨_,e,run⟩ := bind_ok run; cases run; unfold cache at e
        obtain ⟨_,_,e⟩ := bind_ok e
        obtain ⟨_,_,e⟩ := bind_ok e; cases e; exact .inl ⟨rfl,rfl⟩
      all_goals repeat' first
        | obtain ⟨_,_,run⟩ := bind_ok run
        | (cases run; exact .inl ⟨rfl,rfl⟩)

theorem step_records (act : step m policy oracle st = .inr next) : Records st.rt next.rt := by
  rcases step_record act with same | ⟨e, trace, world, _⟩
  · exact .inl same
  · exact .inr ⟨e, trace, world⟩

/-- Erasing an event in the public trace also preserves the previous world.
This holds for every successful step and requires no oracle assumptions. -/
theorem step_private_world {e : Event a} (act : step m policy oracle st = .inr next)
    (pushed : next.rt.trace = st.rt.trace.push e) (privateEvent : isPublic m e = false) :
    st.rt.world = next.rt.world := by
  rcases step_record act with ⟨_, same⟩ | ⟨v, trace, _, privateWorld⟩
  · exact same.symm
  · have equal := congrArg (fun tr => tr[st.rt.trace.size]?) (trace.symm.trans pushed)
    simp at equal
    subst v
    exact privateWorld privateEvent

theorem Path.atTime_eq (p : Path m policy oracle st states) (n : Nat) :
    atTime m policy oracle st n = .inr (states n) := by
  induction n with
  | zero => rw [atTime,p.start]
  | succ n ih => rw [atTime,ih]; exact p.follows n

theorem Path.extendsTrace (p : Path m policy oracle st states) {n k : Nat} (le : n ≤ k) :
    let x := (states n).rt
    let y := (states k).rt
    x.trace.size ≤ y.trace.size ∧
    (∀ i, i < x.trace.size → y.trace[i]? = x.trace[i]?) ∧
    (x.trace.size = y.trace.size → y.trace = x.trace ∧ y.world = x.world) := by
  induction le with
  | refl => exact ⟨Nat.le_refl _,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
  | @step k _ ih =>
    obtain ⟨mono,prev,same⟩ := ih
    dsimp only
    rcases step_records (p.follows k) with ⟨tr,w⟩ | ⟨e,tr,_⟩
    · rw [tr,w]; exact ⟨mono,prev,same⟩
    · rw [tr,Array.size_push]
      refine ⟨by omega,fun i hi => ?_,by omega⟩
      rw [Array.getElem?_push,ite_eq_right (by omega),prev i hi]

theorem Path.outcome (p : Path m policy oracle st states) :
    ∃ b, Runs m policy oracle st b := by
  by_cases stable : ∃ n, ∀ k, n ≤ k →
      (states n).rt.trace.size = (states k).rt.trace.size
  · obtain ⟨n,fixed⟩ := stable
    exact ⟨_,.silent p ⟨n,fun k hk => (p.extendsTrace hk).2.2 (fixed k hk)⟩⟩
  have more (n : Nat) : ∃ k, (states n).rt.trace.size < (states k).rt.trace.size := by
    apply Classical.byContradiction
    intro none
    exact stable ⟨n,fun k le => Nat.le_antisymm (p.extendsTrace le).1
      (Nat.le_of_not_gt fun lt => none ⟨k,lt⟩)⟩
  have grows (i : Nat) : ∃ n, i < (states n).rt.trace.size := by
    induction i with
    | zero =>
      obtain ⟨k,hk⟩ := more 0
      exact ⟨k,by omega⟩
    | succ i ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨k,hk⟩ := more n
      exact ⟨k,by omega⟩
  let stream := fun i => (states (grows i).choose).rt.trace[i]'(grows i).choose_spec
  refine ⟨_,.reactive (events := stream) p ⟨?_,grows⟩⟩
  intro n i hi
  let k := (grows i).choose
  have hk := (grows i).choose_spec
  have eq : (states n).rt.trace[i]? = (states k).rt.trace[i]? := by
    rcases Nat.le_total n k with le | le
    · exact ((p.extendsTrace le).2.1 i hi).symm
    · exact (p.extendsTrace le).2.1 i hk
  rw [eq,Array.getElem?_eq_getElem hk]

theorem runs_total (m : Module) (policy : ExclusivityPolicy a)
    (oracle : ExternalOracle a) (st : State a) : ∃ b, Runs m policy oracle st b := by
  by_cases stops : ∃ n b, atTime m policy oracle st n = .inl b
  · obtain ⟨n,b,eq⟩ := stops; exact ⟨b,.finite eq⟩
  have live (n : Nat) : ∃ s, atTime m policy oracle st n = .inr s := by
    cases e : atTime m policy oracle st n with
    | inl b => exact False.elim (stops ⟨n,b,e⟩)
    | inr s => exact ⟨s,rfl⟩
  let path := fun n => (live n).choose
  have p : Path m policy oracle st path := by
    refine ⟨(Sum.inr.inj (live 0).choose_spec).symm,fun n => ?_⟩
    have next : atTime m policy oracle st (n+1) = .inr (path (n+1)) := (live (n+1)).choose_spec
    rw [atTime,(live n).choose_spec] at next
    exact next
  exact p.outcome

private theorem stopped {n k : Nat} {b : Outcome a}
    (e : atTime m policy oracle st n = .inl b) (le : n ≤ k) :
    atTime m policy oracle st k = .inl b := by
  induction le with
  | refl => exact e
  | step _ ih => rw [atTime,ih]

private theorem Path.unique {ys : Nat → State a} (p : Path m policy oracle st states)
    (q : Path m policy oracle st ys) : states = ys :=
  funext fun n => Sum.inr.inj ((p.atTime_eq n).symm.trans (q.atTime_eq n))

private theorem Settles.bounded {tr w events} (stays : Settles states tr w)
    (emits : Emits states events) (p : Path m policy oracle st states) : False := by
  obtain ⟨cut,stable⟩ := stays
  obtain ⟨n,gt⟩ := emits.2 tr.size
  have le := (p.extendsTrace (Nat.le_max_left n cut)).1
  rw [(stable _ (Nat.le_max_right n cut)).1] at le
  omega

theorem Runs.unique {b c : Outcome a} (x : Runs m policy oracle st b)
    (y : Runs m policy oracle st c) : b = c := by
  cases x with
  | @finite n b e =>
    cases y with
    | @finite k c f =>
      exact Sum.inl.inj ((stopped e (Nat.le_max_left n k)).symm.trans (stopped f (Nat.le_max_right n k)))
    | silent p _ | reactive p _ => rw [p.atTime_eq] at e; contradiction
  | @silent xs t w p quiet =>
    cases y with
    | finite e => rw [p.atTime_eq] at e; contradiction
    | reactive q loud =>
      cases p.unique q; exact False.elim (quiet.bounded loud p)
    | silent q quiet' =>
      cases p.unique q
      obtain ⟨i,hi⟩ := quiet
      obtain ⟨j,hj⟩ := quiet'
      obtain ⟨u,v⟩ := hi _ (Nat.le_max_left i j)
      obtain ⟨r,s⟩ := hj _ (Nat.le_max_right i j)
      rw [← u,← v,r,s]
  | @reactive xs f p loud =>
    cases y with
    | finite e => rw [p.atTime_eq] at e; contradiction
    | silent q quiet => cases p.unique q; exact False.elim (quiet.bounded loud p)
    | @reactive ys g q more =>
      cases p.unique q
      have eq : f = g := by
        funext i
        obtain ⟨n,hi⟩ := loud.2 i
        exact Option.some.inj ((loud.1 n i hi).symm.trans (more.1 n i hi))
      rw [eq]

theorem executes_unique (m : Module) (policy : ExclusivityPolicy a)
    (oracle : ExternalOracle a) (entry : Name) (args : Array (Value a))
    (rt : Runtime a) (empty : rt.trace = #[]) :
    ∃ b, Executes m policy oracle entry args rt b ∧
      ∀ c, Executes m policy oracle entry args rt c → b = c := by
  obtain ⟨raw,run⟩ := runs_total m policy oracle (start m entry args rt)
  refine ⟨_,⟨empty,raw,run,rfl⟩,?_⟩
  rintro c ⟨_,other,e,rfl⟩
  rw [run.unique e]

end Fir.LeanIR.Spec
