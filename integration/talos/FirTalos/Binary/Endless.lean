module

public import FirTalos.GenericTargetMachine
public import FirTalos.Binary.ExecSteps

/-!
# The reports of a run without an end

A run that ends reads the panic reports from its last memory. A run without an
end has no last memory. It reads them at its settled states: those from which
the call depth never falls below its current value. The proof of a helper
describes the memory after the call and not during it. A call that returns has
no settled state, so nothing is read during it.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.Endless

open Fir.Compiler

/-- The depth never falls below its value at `n` again. -/
def Settled (depth : Nat → Nat) (n : Nat) : Prop := ∀ k, n ≤ k → depth n ≤ depth k

/-- A run without an end settles again and again. -/
theorem settles (depth : Nat → Nat) (n : Nat) : ∃ k, n ≤ k ∧ Settled depth k := by
  suffices ∀ d n, depth n ≤ d → ∃ k, n ≤ k ∧ Settled depth k from this _ n (Nat.le_refl _)
  intro d
  induction d with
  | zero => exact fun n low => ⟨n, Nat.le_refl _, fun k _ => by omega⟩
  | succ d ih =>
    intro n low
    by_cases lower : ∃ k, n ≤ k ∧ depth k < depth n
    · obtain ⟨k, le, lt⟩ := lower
      obtain ⟨j, le', h⟩ := ih k (by omega)
      exact ⟨j, by omega, h⟩
    · exact ⟨n, Nat.le_refl _, fun k le => Nat.le_of_not_gt fun lt => lower ⟨k, le, lt⟩⟩

theorem least {p : Nat → Prop} (n : Nat) (h : p n) : ∃ k, p k ∧ ∀ j, j < k → ¬ p j := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases lower : ∃ k, k < n ∧ p k
    · obtain ⟨k, lt, h'⟩ := lower; exact ih k lt h'
    · exact ⟨n, h, fun j lt h' => lower ⟨j, lt, h'⟩⟩

variable {E R : Type}

def Extends (a b : Array E) : Prop := a.size ≤ b.size ∧ ∀ i, i < a.size → b[i]? = a[i]?

theorem Extends.eq {a b : Array E} (h : Extends a b) (same : b.size ≤ a.size) : b = a := by
  apply Array.ext_getElem?
  intro i
  by_cases lt : i < a.size
  · exact h.2 i lt
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- What is read at step `n`: the reports, and whether they are complete. -/
structure Reading (E : Type) where
  settled : Nat → Prop
  events : Nat → Array E
  full : Nat → Prop

namespace Reading
variable (r : Reading E)

def Full : Prop := ∃ n, r.settled n ∧ r.full n

def Grows : Prop := ∀ n k, n ≤ k → r.settled n → r.settled k → Extends (r.events n) (r.events k)

/-- The behavior of a run without an end. -/
def Shows (world : Nat) (witness : Nat → ExhaustionWitness) : Behavior E R ExhaustionWitness → Prop
  | .exhausted t w e => w = world ∧ ∃ n, r.settled n ∧ r.full n ∧
      (∀ k, k < n → r.settled k → ¬ r.full k) ∧ t = r.events n ∧ e = witness n
  | .goesWrong t => ¬ r.Full ∧ ¬ r.Grows ∧ t = #[]
  | .silentDiverges t w => ¬ r.Full ∧ r.Grows ∧ w = world ∧
      ∃ cut, ∀ n, cut ≤ n → r.settled n → r.events n = t
  | .reacts s => ¬ r.Full ∧ r.Grows ∧
      (∀ n i, r.settled n → i < (r.events n).size → (r.events n)[i]? = some (s i)) ∧
      ∀ i, ∃ n, r.settled n ∧ i < (r.events n).size
  | .terminates .. | .definedFail .. => False

variable {r} {world : Nat} {witness : Nat → ExhaustionWitness}

theorem shows_total (often : ∀ n, ∃ k, n ≤ k ∧ r.settled k) :
    ∃ b : Behavior E R ExhaustionWitness, r.Shows world witness b := by
  by_cases full : r.Full
  · obtain ⟨n, at_⟩ := full
    obtain ⟨k, ⟨s, f⟩, first⟩ := least (p := fun n => r.settled n ∧ r.full n) n at_
    exact ⟨.exhausted (r.events k) world (witness k), rfl, k, s, f, fun j lt s f => first j lt ⟨s, f⟩, rfl, rfl⟩
  by_cases grows : r.Grows
  case neg => exact ⟨.goesWrong #[], full, grows, rfl⟩
  by_cases bounded : ∃ n, r.settled n ∧ ∀ k, n ≤ k → r.settled k → (r.events k).size ≤ (r.events n).size
  · obtain ⟨n, s, top⟩ := bounded
    exact ⟨.silentDiverges (r.events n) world, full, grows, rfl, n,
      fun k le s' => (grows n k le s s').eq (top k le s')⟩
  have more : ∀ i, ∃ n, r.settled n ∧ i < (r.events n).size := by
    have next : ∀ n, r.settled n → ∃ k, r.settled k ∧ (r.events n).size < (r.events k).size := by
      intro n s
      apply Classical.byContradiction
      intro none
      exact bounded ⟨n, s, fun k _ s' => Nat.le_of_not_gt fun lt => none ⟨k, s', lt⟩⟩
    intro i
    induction i with
    | zero =>
      obtain ⟨n, _, s⟩ := often 0
      obtain ⟨k, s', lt⟩ := next n s
      exact ⟨k, s', by omega⟩
    | succ i ih =>
      obtain ⟨n, s, lt⟩ := ih
      obtain ⟨k, s', lt'⟩ := next n s
      exact ⟨k, s', by omega⟩
  refine ⟨.reacts fun i => (r.events (more i).choose)[i]'(more i).choose_spec.2, full, grows, ?_, more⟩
  intro n i s lt
  obtain ⟨s', lt'⟩ := (more i).choose_spec
  rw [← Array.getElem?_eq_getElem lt']
  rcases Nat.le_total n (more i).choose with le | le
  · exact ((grows _ _ le s s').2 i lt).symm
  · exact (grows _ _ le s' s).2 i lt'

theorem shows_unique (often : ∀ n, ∃ k, n ≤ k ∧ r.settled k) {b c : Behavior E R ExhaustionWitness}
    (hb : r.Shows world witness b) (hc : r.Shows world witness c) : b = c := by
  have clash : ∀ {t : Array E} {s : Nat → E} {cut : Nat}, r.Grows →
      (∀ n, cut ≤ n → r.settled n → r.events n = t) →
      (∀ i, ∃ n, r.settled n ∧ i < (r.events n).size) → False := by
    intro t _ cut grows still more
    obtain ⟨n, s, lt⟩ := more t.size
    obtain ⟨k, le, s'⟩ := often (max n cut)
    have := (grows n k (by omega) s s').1
    rw [still k (by omega) s'] at this
    omega
  cases b <;> cases c <;> simp only [Shows] at hb hc <;> try exact hb.elim
  case silentDiverges.silentDiverges =>
    obtain ⟨_, _, rfl, i, hi⟩ := hb
    obtain ⟨_, _, rfl, j, hj⟩ := hc
    obtain ⟨n, le, s⟩ := often (max i j)
    rw [← hi n (by omega) s, ← hj n (by omega) s]
  case reacts.reacts s s' =>
    congr
    funext i
    obtain ⟨n, set, lt⟩ := hb.2.2.2 i
    exact Option.some.inj ((hb.2.2.1 n i set lt).symm.trans (hc.2.2.1 n i set lt))
  case exhausted.exhausted =>
    obtain ⟨rfl, n, s, f, first, rfl, rfl⟩ := hb
    obtain ⟨rfl, k, s', f', first', rfl, rfl⟩ := hc
    rcases Nat.lt_trichotomy n k with lt | rfl | lt
    · exact (first' n lt s f).elim
    · rfl
    · exact (first k lt s' f').elim
  case silentDiverges.reacts s => exact (clash (s := s) hb.2.1 hb.2.2.2.choose_spec hc.2.2.2).elim
  case reacts.silentDiverges s _ _ => exact (clash (s := s) hc.2.1 hc.2.2.2.choose_spec hb.2.2.2).elim
  case goesWrong.goesWrong => rw [hb.2.2, hc.2.2]
  case goesWrong.silentDiverges | goesWrong.reacts => exact (hb.2.1 hc.2.1).elim
  case silentDiverges.goesWrong | reacts.goesWrong => exact (hc.2.1 hb.2.1).elim
  case exhausted.silentDiverges | exhausted.goesWrong | exhausted.reacts =>
    obtain ⟨_, n, s, f, _⟩ := hb
    exact (hc.1 ⟨n, s, f⟩).elim
  case silentDiverges.exhausted | goesWrong.exhausted | reacts.exhausted =>
    obtain ⟨_, n, s, f, _⟩ := hc
    exact (hb.1 ⟨n, s, f⟩).elim
  all_goals exact hc.elim

end Reading

open Wasm FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.ExecSteps

/-- Calls that have not returned. -/
def callDepth : List StructuredWasmFrame → Nat
  | [] => 0
  | .call .. :: frames => callDepth frames + 1
  | _ :: frames => callDepth frames

/-- How a run is observed: from its last memory if it ends, and from its
settled states if it does not. -/
structure Observer (E R : Type) where
  world : Nat
  events : Store Unit → Array E
  full : Store Unit → Prop
  witness : Nat → ExhaustionWitness
  returned : Store Unit → List Value → Behavior E R ExhaustionWitness
  trapped : Nat → Store Unit → Behavior E R ExhaustionWitness

namespace Observer

/-- One step of the machine, for a closed module. -/
def step (o : Observer E R) (m : Module) (n : Nat) (s : StructuredWasmState Unit) :
    Sum (Behavior E R ExhaustionWitness) (StructuredWasmState Unit) :=
  targetStepWithTerminal ordinary o.events o.returned o.trapped m {} n s

def reading (o : Observer E R) (states : Nat → StructuredWasmState Unit) : Reading E where
  settled := Settled fun n => callDepth (states n).frames
  events n := o.events (states n).store
  full n := o.full (states n).store

def start (exp : Nat) (store : Store Unit) (args : List Value) : StructuredWasmState Unit :=
  ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩

/-- The behavior of a call of `exp`. -/
def Runs (o : Observer E R) (m : Module) (s : StructuredWasmState Unit) : Behavior E R ExhaustionWitness → Prop :=
  RunsWithOutcome (o.step m) (fun {_ states} _ b => (o.reading states).Shows o.world o.witness b) s

theorem runs_total (o : Observer E R) (m : Module) (s : StructuredWasmState Unit) : ∃ b, o.Runs m s b :=
  totalWithOutcome s fun _ => Reading.shows_total fun n => settles _ n

theorem runs_unique {o : Observer E R} {m : Module} {s : StructuredWasmState Unit}
    {b c : Behavior E R ExhaustionWitness} (hb : o.Runs m s b) (hc : o.Runs m s c) : b = c :=
  uniqueWithOutcome (fun h h' => Reading.shows_unique (fun n => settles _ n) h h') hb hc

end Observer

/-! ## Emitted code never gets stuck -/

/-- Labels open in the current function. -/
def labels : List StructuredWasmFrame → Nat
  | [] => 0
  | .call .. :: _ => 0
  | _ :: frames => labels frames + 1

def FramesFit : List StructuredWasmFrame → Prop
  | [] => True
  | .label _ _ rest :: frames => fits (labels frames) rest = true ∧ FramesFit frames
  | .loop _ _ _ body rest :: frames =>
      fits (labels frames + 1) body = true ∧ fits (labels frames) rest = true ∧ FramesFit frames
  | .call _ _ _ rest :: frames => fits (labels frames) rest = true ∧ FramesFit frames

def Fits (s : StructuredWasmState Unit) : Prop :=
  FramesFit s.frames ∧ match s.control with
    | .running _ p => fits (labels s.frames) p = true
    | .breaking k _ => k < labels s.frames
    | _ => True

theorem step_ordinary {o : Observer E R} {m : Module} {n : Nat} {st : Store Unit} {s : Locals} {i : Instruction}
    {rest : Program} {frames : List StructuredWasmFrame} (h : ordinary i = true) :
    o.step m n ⟨st, .running s (i :: rest), frames⟩ =
      match execOne 1 m st s i {} with
      | .Fallthrough st s => .inr ⟨st, .running s rest, frames⟩
      | .Trap st _ => .inl (o.trapped n st)
      | _ => .inl (.goesWrong (o.events st)) := by
  cases i <;> first
    | (exact absurd h Bool.false_ne_true)
    | (simp only [Observer.step, targetStepWithTerminal, h, ↓reduceIte]
       generalize execOne 1 m st s _ {} = c
       cases c <;> rfl)

theorem fitsOne_ordinary {d : Nat} {i : Instruction} (h : fitsOne d i = true) (a : IsEmittedAtomicInstruction i) :
    ordinary i = true := by
  unfold fitsOne at h
  split at h <;> first | exact a.elim | exact h

theorem step_of {o : Observer E R} {m : Module} {n : Nat} {a b : StructuredWasmState Unit}
    (emitted : Emitted m) (fit : Fits a) (s : StructuredWasmStep m {} a b) :
    o.step m n a = .inr b ∧ Fits b := by
  obtain ⟨frames, control⟩ := fit
  cases s with
  | @atomic fuel st st' l l' i rest fs atom exec =>
    simp only [fits, Bool.and_eq_true] at control
    have ord := fitsOne_ordinary control.1 atom
    have loc := ordinary_local (m := m) (env := {}) (st := st) (s := l) ord
    have same : execOne 1 m st l i {} = .Fallthrough st' l' := by
      cases fuel with
      | zero => rw [execOne.eq_def] at exec; cases exec
      | succ f =>
        rw [← exec]
        exact (execOne_fuel_mono (by omega) (fun none => by rw [none] at loc; exact loc)).symm
    exact ⟨by rw [step_ordinary ord, same], frames, control.2⟩
  | @importedCall fuel id imp st st' l l' rest fs imported exec =>
    cases fuel with
    | zero => rw [execOne.eq_def] at exec; cases exec
    | succ f =>
      rw [execOne_call_eq, run, imported] at exec
      cases exec
  | @enterCall id fn st l rest fs none found =>
    simp only [fits, Bool.and_eq_true] at control
    refine ⟨?_, ⟨control.2, frames⟩, emitted fn (List.mem_of_getElem? found)⟩
    simp only [Observer.step, targetStepWithTerminal, none, found]
  | @enterBlock p r body rest st l fs =>
    simp only [fits, Bool.and_eq_true] at control
    have body : fits (labels fs + 1) body = true := by simpa [fitsOne] using control.1
    exact ⟨rfl, ⟨control.2, frames⟩, body⟩
  | @enterLoop p r body rest st l fs =>
    simp only [fits, Bool.and_eq_true] at control
    cases p with
    | zero =>
      have body : fits (labels fs + 1) body = true := by simpa [fitsOne] using control.1
      exact ⟨rfl, ⟨body, control.2, frames⟩, body⟩
    | succ => simp [fitsOne, ordinary] at control
  | @enterIffThen p r yes no rest st l c vs fs nonzero =>
    simp only [fits, fitsOne, Bool.and_eq_true] at control
    exact ⟨by simp [Observer.step, targetStepWithTerminal, nonzero], ⟨control.2, frames⟩, control.1.1⟩
  | enterIffElse =>
    simp only [fits, fitsOne, Bool.and_eq_true] at control
    exact ⟨by simp [Observer.step, targetStepWithTerminal], ⟨control.2, frames⟩, control.1.2⟩
  | beginBreak =>
    simp only [fits, fitsOne, Bool.and_eq_true, decide_eq_true_eq] at control
    exact ⟨rfl, frames, control.1⟩
  | leaveLabel | leaveCall | breakLabelZero => exact ⟨rfl, frames.2, frames.1⟩
  | leaveLoop => exact ⟨rfl, frames.2.2, frames.2.1⟩
  | breakLoopZero => exact ⟨rfl, frames, frames.1⟩
  | breakLabelSucc => exact ⟨rfl, frames.2, by simp only [labels] at control ⊢; omega⟩
  | breakLoopSucc => exact ⟨rfl, frames.2.2, by simp only [labels] at control ⊢; omega⟩
  | returnLabel => exact ⟨rfl, frames.2, trivial⟩
  | returnLoop => exact ⟨rfl, frames.2.2, trivial⟩
  | returnCall => exact ⟨rfl, frames.2, frames.1⟩
  | beginReturn | haltFallthrough | haltReturn => exact ⟨rfl, frames, trivial⟩

theorem atTime_path {o : Observer E R} {m : Module} {a b c : StructuredWasmState Unit} {n k : Nat}
    (emitted : Emitted m) (before : atTime (o.step m) a n = .inr b) (fit : Fits b)
    (path : FinitePath (StructuredWasmStep m {}) k b c) :
    atTime (o.step m) a (n + k) = .inr c ∧ Fits c := by
  induction path generalizing n with
  | refl => exact ⟨before, fit⟩
  | cons head _ ih =>
    obtain ⟨one, fit'⟩ := step_of (n := n) emitted fit head
    have := ih (n := n + 1) (by rw [atTime_succ, before]; exact one) fit'
    rwa [Nat.succ_add_eq_add_succ] at this

namespace Observer

theorem start_fits (exp : Nat) (st : Store Unit) (args : List Value) : Fits (start exp st args) :=
  ⟨trivial, rfl⟩

/-- A call that returns is observed from its last memory. -/
theorem runs_of_success {o : Observer E R} {m : Module} {exp fuel : Nat} {st st' : Store Unit}
    {args vs : List Value} (emitted : Emitted m) (ran : run fuel m exp st args {} = .Success vs st') :
    o.Runs m (start exp st args) (o.returned st' vs) := by
  obtain ⟨k, path⟩ := run_steps (s := ⟨[], [], args⟩) (rest := []) (frames := []) emitted ran
  obtain ⟨at_, fit⟩ := atTime_path (o := o) (n := 0) emitted (atTime_zero _ _) (start_fits exp st args) path
  have halted : atTime (o.step m) (start exp st args) (0 + k + 1) = .inr ⟨st', .halted vs, []⟩ := by
    rw [atTime_succ]; erw [at_]; rfl
  exact .finite (n := 0 + k + 2) (by rw [atTime_succ, halted]; rfl)

/-- A call that traps is observed from the memory at the trap. -/
theorem runs_of_trap {o : Observer E R} {m : Module} {exp fuel : Nat} {st st' : Store Unit}
    {args : List Value} {msg : String} (emitted : Emitted m) (closed : m.imports = [])
    (ran : run fuel m exp st args {} = .Trap st' msg) :
    ∃ n, o.Runs m (start exp st args) (o.trapped n st') := by
  obtain ⟨last, ⟨k, path⟩, s, i, rest, control, exec, kind⟩ :=
    run_traps (s := ⟨[], [], args⟩) (rest := []) (frames := []) emitted ran
  obtain ⟨at_, _⟩ := atTime_path (o := o) (n := 0) emitted (atTime_zero _ _) (start_fits exp st args) path
  rcases kind with ord | ⟨id, imp, _, imported⟩
  · obtain ⟨store, _, frames⟩ := last
    cases control
    refine ⟨0 + k, .finite (n := 0 + k + 1) ?_⟩
    rw [atTime_succ]; erw [at_]
    dsimp only
    rw [step_ordinary ord, exec]
  · rw [closed] at imported; cases imported

end Observer
end FirTalos.Binary.Endless
