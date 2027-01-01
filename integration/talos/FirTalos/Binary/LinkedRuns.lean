module

public import FirTalos.Binary.Linking

/-!
# Whole runs of a linked module

`Linked.runs`: a run of the linked module refines the run of the ideal module,
also if it never ends. It may run out of memory earlier. The premises are
`Linked` (the shape of the linker's output and one `Operation` for each runtime
operation), `Ideal.Laws` (the hosted machine) and `Agrees` (what is observed of
related memories), and `Supplied` along the ideal run: a call finds its arguments
on the stack. None of them mentions a source program.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Compiler FirTalos.Correctness FirTalos.Binary.Endless FirTalos.GenericTargetMachine FirTalos.ExecSteps

variable {H E R E₀ R₀ : Type}

theorem Walk.times {o : Observer E R} {n : Module} (emitted : Emitted n) {new old : StructuredWasmState Unit → Prop}
    {start a c : StructuredWasmState Unit} (w : Walk n new old a c) :
    ∀ {k : Nat}, atTime (o.step n) start k = .inr a → Fits a →
    ∃ len, 0 < len ∧ atTime (o.step n) start (k + len) = .inr c ∧ Fits c ∧
      ∃ switch, ∀ j, 0 < j → j < len → ∃ x, atTime (o.step n) start (k + j) = .inr x ∧
        (j < switch → old x) ∧ (switch ≤ j → new x) := by
  have next : ∀ {k a b}, atTime (o.step n) start k = .inr a → Fits a → StructuredWasmStep n {} a b →
      atTime (o.step n) start (k + 1) = .inr b ∧ Fits b := by
    intro k a b at_ fit s
    obtain ⟨one, fit'⟩ := step_of (o := o) (n := k) emitted fit s
    exact ⟨by rw [atTime_succ, at_]; exact one, fit'⟩
  induction w with
  | one s =>
    intro k at_ fit
    obtain ⟨at', fit'⟩ := next at_ fit s
    exact ⟨1, by omega, at', fit', 0, fun j _ _ => by omega⟩
  | before s here _ ih =>
    intro k at_ fit
    obtain ⟨at', fit'⟩ := next at_ fit s
    obtain ⟨len, pos, last, fit'', switch, mid⟩ := ih at' fit'
    refine ⟨len + 1, by omega, by rw [show k + (len + 1) = k + 1 + len by omega]; exact last, fit'', max switch 1 + 1, ?_⟩
    intro j lo hi
    by_cases first : j = 1
    · subst first; exact ⟨_, at', fun _ => here, fun h => by omega⟩
    · obtain ⟨x, atx, l, r⟩ := mid (j - 1) (by omega) (by omega)
      refine ⟨x, by rw [show k + j = k + 1 + (j - 1) by omega]; exact atx, ?_, fun h => r (by omega)⟩
      intro h
      exact l (by omega)
  | after s here _ ih =>
    intro k at_ fit
    obtain ⟨at', fit'⟩ := next at_ fit s
    obtain ⟨len, pos, last, fit'', switch, mid⟩ := ih at' fit'
    refine ⟨len + 1, by omega, by rw [show k + (len + 1) = k + 1 + len by omega]; exact last, fit'', 0, ?_⟩
    intro j lo hi
    by_cases first : j = 1
    · subst first; exact ⟨_, at', fun h => by omega, fun _ => here⟩
    · obtain ⟨x, atx, l, r⟩ := mid (j - 1) (by omega) (by omega)
      refine ⟨x, by rw [show k + j = k + 1 + (j - 1) by omega]; exact atx, fun h => by omega, fun _ => ?_⟩
      rcases Nat.lt_or_ge (j - 1) switch with h | h
      · exact l h
      · exact r h

/-- A walk that runs out of memory ends the run. -/
theorem Exhausts.ends {V : Type} {view : Store Unit → V} {full : Store Unit → Prop} {o : Observer E R} {n : Module}
    (emitted : Emitted n) (closed : n.imports = []) {start b : StructuredWasmState Unit} {before : Store Unit}
    (h : Exhausts n view full before b) {k : Nat} (at_ : atTime (o.step n) start k = .inr b) (fit : Fits b) :
    ∃ j st, atTime (o.step n) start j = .inl (o.trapped (j - 1) st) ∧ full st ∧ view st = view before := by
  obtain ⟨last, st, msg, ⟨len, path⟩, ⟨s, i, rest, control, exec, kind⟩, out, same⟩ := h
  obtain ⟨at', _⟩ := atTime_path (o := o) emitted at_ fit path
  refine ⟨k + len + 1, st, ?_, out, same⟩
  rcases kind with ord | ⟨id, imp, _, imported⟩
  · obtain ⟨store, ctl, frames⟩ := last
    dsimp only at control exec; subst control
    rw [atTime_succ, at']
    change o.step n (k + len) _ = _
    rw [step_ordinary ord, exec]; rfl
  · rw [closed] at imported; cases imported

/-! ## Walks put together -/

/-- A run without an end, cut at the positions of the ideal states, shows at each
settled state what one of the ideal states shows, in the same order. -/
theorem indices {S : Type} {V : Type} {depth : S → Nat} {view : S → V} {r : Nat → S} {pos : Nat → Nat} {b : Nat → S}
    (zero : pos 0 = 0) (at_ : ∀ i, r (pos i) = b i) (up : ∀ i, pos i < pos (i + 1))
    (mid : ∀ i, ∃ switch, ∀ j, pos i < j → j < pos (i + 1) →
      (j < switch → depth (b (i + 1)) < depth (r j) ∨ view (r j) = view (b i)) ∧
      (switch ≤ j → depth (b (i + 1)) < depth (r j) ∨ view (r j) = view (b (i + 1)))) :
    ∃ idx : Nat → Nat, (∀ n k, n ≤ k → idx n ≤ idx k) ∧ (∀ i, ∀ n, pos i ≤ n → i ≤ idx n) ∧
      ∀ n, Settled (fun n => depth (r n)) n → view (r n) = view (b (idx n)) := by
  have mono : ∀ i j, i ≤ j → pos i ≤ pos j := by
    intro i j le
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (up _))
  have find : ∀ n, ∃ i, pos i ≤ n ∧ n < pos (i + 1) := by
    intro n
    induction n with
    | zero => exact ⟨0, by omega, by have := up 0; omega⟩
    | succ n ih =>
      obtain ⟨i, lo, hi⟩ := ih
      by_cases h : n + 1 < pos (i + 1)
      · exact ⟨i, by omega, h⟩
      · exact ⟨i + 1, by omega, by have := up (i + 1); omega⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice find
  obtain ⟨sw, hs⟩ := Classical.axiomOfChoice mid
  have less : ∀ n k, n ≤ k → f n ≤ f k := by
    intro n k le
    apply Nat.le_of_not_gt
    intro lt
    have := mono (f k + 1) (f n) lt
    have := (hf n).1
    have := (hf k).2
    omega
  refine ⟨fun n => if n = pos (f n) ∨ n < sw (f n) then f n else f n + 1, ?_, ?_, ?_⟩
  · intro n k le
    have := less n k le
    dsimp only
    rcases Nat.lt_or_eq_of_le this with lt | eq
    · split <;> split <;> omega
    · rw [← eq]
      have := (hf n).1
      split <;> split <;> omega
  · intro i n le
    have : i ≤ f n := by
      apply Nat.le_of_not_gt
      intro lt
      have := mono (f n + 1) i lt
      have := (hf n).2
      omega
    dsimp only
    split <;> omega
  · intro n settled
    have low : ¬ depth (b (f n + 1)) < depth (r n) := by
      have := settled (pos (f n + 1)) (Nat.le_of_lt (hf n).2)
      dsimp only at this
      rw [at_] at this
      omega
    dsimp only
    by_cases first : n = pos (f n)
    · rw [ite_eq_left (.inl first), ← at_, ← first]
    · have inside := hs (f n) n (by have := (hf n).1; omega) (hf n).2
      by_cases early : n < sw (f n)
      · rw [ite_eq_left (.inr early)]; exact (inside.1 early).resolve_left low
      · rw [ite_eq_right (by omega)]; exact (inside.2 (by omega)).resolve_left low

/-! ## The ideal run -/

/-- How the ideal machine is observed. -/
structure Ideal (H E₀ R₀ : Type) where
  atomic : Instruction → Bool
  trace : Store H → Array E₀
  world : Store H → Nat
  terminal : Store H → List Value → Behavior E₀ R₀ ExhaustionWitness
  classify : Nat → Store H → Behavior E₀ R₀ ExhaustionWitness

namespace Ideal

def step (p : Ideal H E₀ R₀) (m : Module) (env : HostEnv H) : Nat → StructuredWasmState H →
    Sum (Behavior E₀ R₀ ExhaustionWitness) (StructuredWasmState H) :=
  targetStepWithTerminal p.atomic p.trace p.terminal p.classify m env

def Runs (p : Ideal H E₀ R₀) (m : Module) (env : HostEnv H) (a : StructuredWasmState H) :
    Behavior E₀ R₀ ExhaustionWitness → Prop :=
  TraceRuns (p.step m env) (fun s => p.trace s.store) (fun s => p.world s.store) a

/-- What the hosted model guarantees about its own machine. -/
structure Laws (p : Ideal H E₀ R₀) (m : Module) (env : HostEnv H) : Prop where
  emitted : ∀ {i}, p.atomic i = true → IsEmittedAtomicInstruction i
  grows : TraceStepLaw (p.step m env) (fun s => p.trace s.store) (fun s => p.world s.store)
  ends : ∀ {k s c}, p.step m env k s = .inl c → c.isSafe →
    (∃ r, c = .terminates (p.trace s.store) (p.world s.store) r) ∨
    ∃ e, c = .exhausted (p.trace s.store) (p.world s.store) e

/-- A safe end is a return or a classified trap. The stepper can reach
`execOne` only for an atomic instruction or a direct call to an import. -/
theorem step_end {p : Ideal H E₀ R₀} {m : Module} {env : HostEnv H} {k : Nat} {s : StructuredWasmState H}
    {c : Behavior E₀ R₀ ExhaustionWitness} (h : p.step m env k s = .inl c) (safe : c.isSafe) :
    (∃ vs, s.control = .halted vs ∧ c = p.terminal s.store vs) ∨
    ∃ l i rest st msg, s.control = .running l (i :: rest) ∧
      (p.atomic i = true ∨ ∃ id imp, i = .call id ∧ m.imports[id]? = some imp) ∧
      execOne 1 m s.store l i env = .Trap st msg ∧ c = p.classify k st := by
  obtain ⟨store, control, frames⟩ := s
  unfold step targetStepWithTerminal at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; exact safe.elim)
    | (cases h; exact .inl ⟨_, rfl, rfl⟩)
    | (cases h
       refine .inr ⟨_, _, _, _, _, rfl, ?_, by assumption, rfl⟩
       first | exact .inl (by assumption) | exact .inr ⟨_, _, rfl, by assumption⟩)

end Ideal

variable {T : Table} {m n : Module} {env : HostEnv H} {Rel : Store H → Store Unit → Prop}
  {full : Store Unit → Prop} {ends : Store H → Prop} {o : Observer E R} {p : Ideal H E₀ R₀}
  {Ev : E → E₀ → Prop} {Res : R → R₀ → Prop}

/-- What the linked module shows of its memory. -/
def shows (o : Observer E R) (st : Store Unit) : Array E × Prop := (o.events st, o.full st)

/-- How the observations of the two machines agree on related stores. No premise
mentions a program. -/
structure Agrees (o : Observer E R) (p : Ideal H E₀ R₀) (m : Module) (env : HostEnv H)
    (Rel : Store H → Store Unit → Prop) (full : Store Unit → Prop) (ends : Store H → Prop)
    (Ev : E → E₀ → Prop) (Res : R → R₀ → Prop) : Prop where
  unique : ∀ {e e' f}, Ev e f → Ev e' f → e = e'
  world : ∀ {a b}, Rel a b → p.world a = o.world
  report : ∀ {a b}, Rel a b → TracePrefixRel Ev (o.events b) (p.trace a) ∧
    (¬ o.full b → (o.events b).size = (p.trace a).size)
  returned : ∀ {a b} vs, Rel a b → (p.terminal a vs).isSafe →
    Behavior.Refines Ev Res (fun _ _ _ => True) (o.returned b vs) (p.terminal a vs)
  trapped : ∀ {a b st} k, Rel a b → full st → shows o st = shows o b →
    ∃ e, o.trapped k st = .exhausted (o.events b) o.world e
  classified : ∀ {a b l i a' msg k}, Rel a b →
    (p.atomic i = true ∨ ∃ id, i = .call id) →
    execOne 1 m a l i env = .Trap a' msg →
    (p.classify k a').isSafe → ends a' ∧ ∃ id imp, i = .call id ∧ m.imports[id]? = some imp
/-- A prefix already observed stays a prefix at every subsequent step.
The world stays fixed for as long as that prefix is the whole trace. -/
theorem Ideal.Laws.later (laws : p.Laws m env) {a s : StructuredWasmState H} {i : Nat}
    (at_ : atTime (p.step m env) a i = .inr s) {t : Array E}
    (pre : TracePrefixRel Ev t (p.trace s.store)) {k : Nat} {s' : StructuredWasmState H}
    (le : i ≤ k) (reached : atTime (p.step m env) a k = .inr s') :
    TracePrefixRel Ev t (p.trace s'.store) ∧
      (t.size = (p.trace s'.store).size → p.world s.store = p.world s'.store) := by
  revert reached
  induction le generalizing s' with
  | refl => intro at'; rw [at_] at at'; cases at'; exact ⟨pre, fun _ => rfl⟩
  | @step k _ ih =>
    intro at'
    rw [atTime_succ] at at'
    cases h : atTime (p.step m env) a k with
    | inl _ => rw [h] at at'; cases at'
    | inr s₁ =>
      rw [h] at at'
      obtain ⟨⟨size, each⟩, same⟩ := ih h
      obtain ⟨up, keep, still⟩ := laws.grows k s₁ s' at'
      dsimp only at up keep still
      refine ⟨⟨by omega, fun j h₁ h₂ => ?_⟩, fun eq => ?_⟩
      · have := keep j (by omega)
        rw [Array.getElem?_eq_getElem h₂, Array.getElem?_eq_getElem (by omega)] at this
        rw [Option.some.inj this]; exact each j h₁ _
      · rw [same (by omega)]; exact (still (by omega)).2.symm

/-- A finite result occurs at a final machine step. -/
theorem Ideal.last {a : StructuredWasmState H} {N : Nat} {c : Behavior E₀ R₀ ExhaustionWitness}
    (h : atTime (p.step m env) a N = .inl c) :
    ∃ k s, atTime (p.step m env) a k = .inr s ∧ p.step m env k s = .inl c := by
  induction N with
  | zero => cases h
  | succ N ih =>
    rw [atTime_succ] at h
    cases h' : atTime (p.step m env) a N with
    | inl _ => rw [h'] at h; cases h; exact ih h'
    | inr s' => rw [h'] at h; exact ⟨N, s', h', h⟩

/-- What the ideal run has shown is the start of what it shows in the end. -/
theorem Ideal.Laws.cut (laws : p.Laws m env) {a s : StructuredWasmState H} {i : Nat}
    {c : Behavior E₀ R₀ ExhaustionWitness} (at_ : atTime (p.step m env) a i = .inr s) (run : p.Runs m env a c)
    (safe : c.isSafe) {t : Array E} (pre : TracePrefixRel Ev t (p.trace s.store)) (e : ExhaustionWitness) :
    Behavior.Refines Ev Res (fun _ _ _ => True) (.exhausted t (p.world s.store) e) c := by
  cases run with
  | @finite N _ h =>
    obtain ⟨k, s', at', last⟩ := Ideal.last h
    have le : i ≤ k := by
      apply Nat.le_of_not_gt
      intro lt
      have : atTime (p.step m env) a (k + 1) = .inl c := by rw [atTime_succ, at']; exact last
      rw [stopped this lt] at at_; cases at_
    obtain ⟨pre', w⟩ := laws.later at_ pre le at'
    rcases laws.ends last safe with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> exact ⟨trivial, pre', w⟩
  | @infinite states _ path shown =>
    cases c with
    | silentDiverges t' w' =>
      obtain ⟨cut, still⟩ := shown
      obtain ⟨pre', w⟩ := laws.later at_ pre (Nat.le_max_left i cut) (path.atTime_eq _)
      obtain ⟨e₁, e₂⟩ := still _ (Nat.le_max_right i cut)
      dsimp only at e₁ e₂
      rw [e₁] at pre' w; rw [e₂] at w
      exact ⟨trivial, pre', w⟩
    | reacts s' =>
      rw [path.atTime_eq] at at_; cases at_
      refine ⟨trivial, fun j h => ?_⟩
      have lt := Nat.lt_of_lt_of_le h pre.1
      have := shown.1 i j lt
      dsimp only at this
      rw [Array.getElem?_eq_getElem lt] at this
      rw [← Option.some.inj this]; exact pre.2 j h lt
    | _ => exact shown.elim

/-! ## The two runs -/

/-- The linked run is at `b`, which matches `s`. -/
structure At (T : Table) (m n : Module) (Rel : Store H → Store Unit → Prop) (o : Observer E R)
    (start : StructuredWasmState Unit) (s : StructuredWasmState H) (x : StructuredWasmState Unit × Nat) : Prop where
  related : Related T m Rel s x.1
  fits : Fits x.1
  time : atTime (o.step n) start x.2 = .inr x.1

/-- One walk, as positions of the linked run. -/
def Leg (o : Observer E R) (n : Module) (start : StructuredWasmState Unit) (x y : StructuredWasmState Unit × Nat) : Prop :=
  x.2 < y.2 ∧ ∃ switch, ∀ j, x.2 < j → j < y.2 → ∃ z, atTime (o.step n) start j = .inr z ∧
    (j < switch → Quiet (shows o) (callDepth y.1.frames) x.1.store z) ∧
    (switch ≤ j → Quiet (shows o) (callDepth y.1.frames) y.1.store z)

theorem Linked.leg (L : Linked T m n env Rel (shows o) full ends) (emitted : Emitted n)
    {start : StructuredWasmState Unit} {s s' : StructuredWasmState H} {x : StructuredWasmState Unit × Nat}
    (at_ : At T m n Rel o start s x) (enough : Supplied m s) (step : StructuredWasmStep m env s s') :
    (∃ y, At T m n Rel o start s' y ∧ Leg o n start x y) ∨ Exhausts n (shows o) full x.1.store x.1 := by
  rcases L.step at_.related enough step with ⟨b, rel, walk⟩ | out
  · obtain ⟨len, pos, last, fit, switch, mid⟩ := walk.times emitted at_.time at_.fits
    refine .inl ⟨(b, x.2 + len), ⟨rel, fit, last⟩, by dsimp only; omega, x.2 + switch, fun j lo hi => ?_⟩
    dsimp only at hi
    obtain ⟨z, atz, l, r⟩ := mid (j - x.2) (by omega) (by omega)
    exact ⟨z, by rw [show j = x.2 + (j - x.2) by omega]; exact atz, fun h => l (by omega), fun h => r (by omega)⟩
  · exact .inr out
/-- A finite prefix of the ideal run has a matching linked state or ends
earlier at a concrete exhaustion. No safety assumption about its endpoint
is needed. Only calls strictly before that endpoint need arguments. -/
theorem Linked.follow (L : Linked T m n env Rel (shows o) full ends) (laws : p.Laws m env)
    (emitted : Emitted n) {a : StructuredWasmState H} {b : StructuredWasmState Unit}
    (rel : Related T m Rel a b) (fit : Fits b) {k : Nat} {s : StructuredWasmState H}
    (enough : ∀ i < k, ∀ u, atTime (p.step m env) a i = .inr u → Supplied m u)
    (at_ : atTime (p.step m env) a k = .inr s) :
    (∃ x, At T m n Rel o b s x) ∨ ∃ i < k, ∃ u x, atTime (p.step m env) a i = .inr u ∧
      At T m n Rel o b u x ∧ Exhausts n (shows o) full x.1.store x.1 := by
  induction k generalizing s with
  | zero =>
    cases at_
    exact .inl ⟨(b, 0), rel, fit, rfl⟩
  | succ k ih =>
    rw [atTime_succ] at at_
    cases before : atTime (p.step m env) a k with
    | inl _ => rw [before] at at_; cases at_
    | inr u =>
      rw [before] at at_
      rcases ih (fun i lt => enough i (Nat.lt_succ_of_lt lt)) before with
        ⟨x, here⟩ | ⟨i, lt, done⟩
      · rcases L.leg emitted here (enough k (Nat.lt_succ_self k) u before)
          (targetStepWithTerminal_sound laws.emitted at_) with ⟨y, there, _⟩ | ex
        · exact .inl ⟨y, there⟩
        · exact .inr ⟨k, Nat.lt_succ_self k, u, x, before, here, ex⟩
      · exact .inr ⟨i, Nat.lt_succ_of_lt lt, done⟩

/-- The actual observer reports exhaustion at the last matching prefix. -/
theorem Linked.exhaustion (L : Linked T m n env Rel (shows o) full ends) (emitted : Emitted n)
    (agree : Agrees o p m env Rel full ends Ev Res) {b : StructuredWasmState Unit}
    {s : StructuredWasmState H} {x : StructuredWasmState Unit × Nat}
    {d : Behavior E R ExhaustionWitness} (linked : o.Runs n b d)
    (here : At T m n Rel o b s x) (ex : Exhausts n (shows o) full x.1.store x.1) :
    ∃ e, d = .exhausted (o.events x.1.store) (p.world s.store) e := by
  obtain ⟨j, st, stop, isFull, same⟩ := ex.ends emitted L.closed here.time here.fits
  obtain ⟨e, eq⟩ := agree.trapped (j - 1) here.related.store isFull same
  rw [eq] at stop
  rw [agree.world here.related.store]
  exact ⟨e, Observer.runs_unique linked (.finite stop)⟩


/-- A run of the linked module refines the run of the ideal module. The linked
run may also run out of memory. -/
theorem Linked.runs (L : Linked T m n env Rel (shows o) full ends) (laws : p.Laws m env)
    (agree : Agrees o p m env Rel full ends Ev Res) (emitted : Emitted n)
    {a : StructuredWasmState H} {b : StructuredWasmState Unit} (rel : Related T m Rel a b) (fit : Fits b)
    (enough : ∀ i s, atTime (p.step m env) a i = .inr s → Supplied m s)
    {c : Behavior E₀ R₀ ExhaustionWitness} {d : Behavior E R ExhaustionWitness}
    (ideal : p.Runs m env a c) (safe : c.isSafe) (linked : o.Runs n b d) :
    Behavior.Refines Ev Res (fun _ _ _ => True) d c := by
  have first : At T m n Rel o b a (b, 0) := ⟨rel, fit, rfl⟩
  have out : ∀ {i s x}, atTime (p.step m env) a i = .inr s → At T m n Rel o b s x →
      Exhausts n (shows o) full x.1.store x.1 → Behavior.Refines Ev Res (fun _ _ _ => True) d c := by
    intro i s x at_ here ex
    obtain ⟨e, rfl⟩ := L.exhaustion emitted agree linked here ex
    exact laws.cut at_ ideal safe (agree.report here.related.store).1 e
  cases ideal with
  | @finite N _ h =>
    obtain ⟨k, s, at_, last⟩ := Ideal.last h
    rcases L.follow laws emitted rel fit (fun i _ => enough i) at_ with
      ⟨x, here⟩ | ⟨i, _, u, x, earlier, here, ex⟩
    case inr => exact out earlier here ex
    rcases Ideal.step_end last safe with ⟨vs, ctl, rfl⟩ | ⟨l, i, rest, st, msg, ctl, allowed, trap, rfl⟩
    · obtain ⟨⟨st, control, frames⟩, time⟩ := x
      obtain ⟨⟨stores, j, control', frs⟩, fits, at'⟩ := here
      dsimp only at stores control' frs at' ⊢
      rw [ctl] at control'
      cases control' with
      | halted =>
        have : s.frames = [] := by
          apply Classical.byContradiction
          intro some
          obtain ⟨store, control, fs⟩ := s
          dsimp only at ctl some; subst ctl
          cases fs with
          | nil => exact some rfl
          | cons => rw [← Sum.inl.inj last] at safe; exact safe.elim
        rw [this] at frs; cases frs
        have stop : atTime (o.step n) b (time + 1) = .inl (o.returned st vs) := by rw [atTime_succ, at']; rfl
        cases Observer.runs_unique linked (.finite stop)
        exact agree.returned vs stores safe
    · have kind : p.atomic i = true ∨ ∃ id, i = .call id :=
        allowed.imp_right fun ⟨id, _, call, _⟩ => ⟨id, call⟩
      obtain ⟨over, id, imp, rfl, imported⟩ := agree.classified here.related.store kind trap safe
      exact out at_ here (L.trap here.related ctl imported trap over)
  | @infinite states _ path shown =>
    have run := path.atTime_eq
    by_cases ex : ∃ i x, At T m n Rel o b (states i) x ∧ Exhausts n (shows o) full x.1.store x.1
    · obtain ⟨i, x, here, ex⟩ := ex; exact out (run i) here ex
    have next : ∀ i (x : {x // At T m n Rel o b (states i) x}),
        ∃ y : {y // At T m n Rel o b (states (i + 1)) y}, Leg o n b x.1 y.1 := by
      intro i x
      rcases L.leg emitted x.2 (enough _ _ (run i)) (targetStepWithTerminal_sound laws.emitted (path.follows i)) with ⟨y, there, leg⟩ | e
      · exact ⟨⟨y, there⟩, leg⟩
      · exact (ex ⟨i, x.1, x.2, e⟩).elim
    let seq : ∀ i, {x // At T m n Rel o b (states i) x} :=
      fun i => Nat.rec ⟨(b, 0), path.start ▸ first⟩ (fun i x => (next i x).choose) i
    have legs : ∀ i, Leg o n b (seq i).1 (seq (i + 1)).1 := fun i => (next i (seq i)).choose_spec
    have far : ∀ i, i ≤ (seq i).1.2 := by
      intro i
      induction i with
      | zero => omega
      | succ i ih => have := (legs i).1; omega
    cases linked with
    | @finite N _ stop =>
      have := (seq N).2.time
      rw [stopped stop (far N)] at this; cases this
    | @infinite r _ path' shown' =>
      have at_ : ∀ i, r (seq i).1.2 = (seq i).1.1 := fun i =>
        Sum.inr.inj ((path'.atTime_eq _).symm.trans (seq i).2.time)
      obtain ⟨idx, mono, late, same⟩ := indices (depth := fun s : StructuredWasmState Unit => callDepth s.frames)
        (view := fun s => shows o s.store) (r := r) (pos := fun i => (seq i).1.2) (b := fun i => (seq i).1.1)
        rfl at_ (fun i => (legs i).1) (by
          intro i
          obtain ⟨_, switch, mid⟩ := legs i
          refine ⟨switch, fun j lo hi => ?_⟩
          obtain ⟨z, atz, l, r'⟩ := mid j lo hi
          cases Sum.inr.inj ((path'.atTime_eq j).symm.trans atz)
          exact ⟨l, r'⟩)
      have events : ∀ k, (o.reading r).settled k → (o.reading r).events k = o.events (seq (idx k)).1.1.store :=
        fun k h => congrArg Prod.fst (same k h)
      have fulls : ∀ k, (o.reading r).settled k → (o.reading r).full k = o.full (seq (idx k)).1.1.store :=
        fun k h => congrArg Prod.snd (same k h)
      have related := fun k => (seq (idx k)).2.related.store
      have worlds : ∀ k, p.world (states k).store = o.world := fun k => agree.world (seq k).2.related.store
      have pre : ∀ k, (o.reading r).settled k →
          TracePrefixRel Ev ((o.reading r).events k) (p.trace (states (idx k)).store) := fun k h => by
        rw [events k h]; exact (agree.report (related k)).1
      have often : ∀ k, ∃ j, k ≤ j ∧ (o.reading r).settled j := fun k => settles _ k
      have grow := fun {i k : Nat} (le : i ≤ k) => path.extendsTrace _ _ laws.grows le
      cases d with
      | exhausted t w e =>
        obtain ⟨rfl, k, set, _, _, rfl, _⟩ := shown'
        rw [← worlds (idx k)]
        exact laws.cut (run _) (.infinite path shown) safe (pre k set) e
      | goesWrong t =>
        obtain ⟨notFull, stuck, _⟩ := shown'
        refine (stuck fun i k le si sk => ?_).elim
        have eqi := (agree.report (related i)).2 (fun f => notFull ⟨i, si, by rw [fulls i si]; exact f⟩)
        have eqk := (agree.report (related k)).2 (fun f => notFull ⟨k, sk, by rw [fulls k sk]; exact f⟩)
        rw [← events i si] at eqi; rw [← events k sk] at eqk
        have g := grow (mono i k le)
        refine ⟨by omega, fun j h => ?_⟩
        have h' : j < ((o.reading r).events k).size := by omega
        have keep := g.2.1 j (by omega)
        rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at keep
        rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem h']
        have one := (pre i si).2 j h (by omega)
        have two := (pre k sk).2 j h' (by omega)
        rw [Option.some.inj keep] at two
        rw [agree.unique two one]
      | silentDiverges t w =>
        obtain ⟨notFull, _, rfl, cut, still⟩ := shown'
        have size : ∀ k, (o.reading r).settled k →
            ((o.reading r).events k).size = (p.trace (states (idx k)).store).size := fun k h => by
          rw [events k h]; exact (agree.report (related k)).2 fun f => notFull ⟨k, h, by rw [fulls k h]; exact f⟩
        cases c with
        | silentDiverges t' w' =>
          obtain ⟨cut', still'⟩ := shown
          obtain ⟨k, le, set⟩ := often (max cut (seq cut').1.2)
          obtain ⟨e₁, e₂⟩ := still' (idx k) (late _ _ (by omega))
          dsimp only at e₁ e₂
          have e₀ := still k (by omega) set
          have := pre k set
          have s := size k set
          rw [e₀, e₁] at this s
          exact ⟨⟨s, this.2⟩, by rw [← e₂, worlds]⟩
        | reacts s' =>
          obtain ⟨i, more⟩ := shown.2 t.size
          obtain ⟨k, le, set⟩ := often (max cut (seq i).1.2)
          have := (grow (late i k (by omega))).1
          have s := size k set
          rw [still k (by omega) set] at s
          dsimp only at this more; omega
        | _ => exact shown.elim
      | reacts s =>
        obtain ⟨_, grows, each, more⟩ := shown'
        cases c with
        | silentDiverges t' w' =>
          obtain ⟨cut', still'⟩ := shown
          obtain ⟨i, si, lt⟩ := more t'.size
          obtain ⟨k, le, sk⟩ := often (max i (seq cut').1.2)
          have := (grows i k (by omega) si sk).1
          have b' := (pre k sk).1
          have eq := (still' (idx k) (late _ _ (by omega))).1
          dsimp only at eq
          rw [eq] at b'; omega
        | reacts s' =>
          intro i
          obtain ⟨k, sk, lt⟩ := more i
          have lt' := Nat.lt_of_lt_of_le lt (pre k sk).1
          have one := each k i sk lt
          have two := shown.1 (idx k) i lt'
          dsimp only at two
          rw [Array.getElem?_eq_getElem lt] at one
          rw [Array.getElem?_eq_getElem lt'] at two
          rw [← Option.some.inj one, ← Option.some.inj two]
          exact (pre k sk).2 i lt lt'
        | _ => exact shown.elim
      | _ => exact shown'.elim

end FirTalos.Linking
