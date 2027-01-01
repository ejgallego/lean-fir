module

public import FirTalos.Binary.Endless
public import FirTalos.Binary.Transport

/-!
# The decoded module behaves as the module that was encoded

The decoder can add an `unreachable` after the last jump of a function body. The
two modules still run in step, so `Observer.runs_same` gives them the same
behaviors, also for runs without an end.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.Endless

open Fir.Compiler Wasm FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.ExecSteps
open FirTalos.Binary.Transport

variable {E R : Type}

/-! ## The decoded module runs in step with the translated one -/

/-- Equal, except for an `unreachable` that the decoder adds after the end. -/
def Same (p q : Program) : Prop :=
  p = q ∨ ∃ pre ending, (ending = .ret ∨ ending = .unreachable) ∧
    p = pre ++ [ending] ∧ q = pre ++ [ending, .unreachable]

theorem Same.nil {q : Program} (h : Same [] q) : q = [] := by
  rcases h with rfl | ⟨pre, ending, _, h, _⟩
  · rfl
  · simp at h

theorem Same.cons {i : Instruction} {p q : Program} (h : Same (i :: p) q) :
    ∃ q', q = i :: q' ∧ (Same p q' ∨ i = .ret ∨ i = .unreachable) := by
  rcases h with rfl | ⟨pre, ending, jump, h, rfl⟩
  · exact ⟨p, rfl, .inl (.inl rfl)⟩
  · cases pre with
    | nil => cases h; exact ⟨_, rfl, .inr jump⟩
    | cons j pre => cases h; exact ⟨_, rfl, .inl (.inr ⟨pre, ending, jump, rfl, rfl⟩)⟩

inductive SameFrames : List StructuredWasmFrame → List StructuredWasmFrame → Prop
  | nil : SameFrames [] []
  | label {r : Nat} {below : List Value} {p q : Program} {fs gs : List StructuredWasmFrame} :
      Same p q → SameFrames fs gs → SameFrames (.label r below p :: fs) (.label r below q :: gs)
  | loop {a r : Nat} {below : List Value} {body p q : Program} {fs gs : List StructuredWasmFrame} :
      Same p q → SameFrames fs gs → SameFrames (.loop a r below body p :: fs) (.loop a r below body q :: gs)
  | call {r : Nat} {below : List Value} {s : Locals} {p q : Program} {fs gs : List StructuredWasmFrame} :
      Same p q → SameFrames fs gs → SameFrames (.call r below s p :: fs) (.call r below s q :: gs)

inductive SameState : StructuredWasmState Unit → StructuredWasmState Unit → Prop
  | running {st : Store Unit} {s : Locals} {p q : Program} {fs gs : List StructuredWasmFrame} :
      Same p q → SameFrames fs gs → SameState ⟨st, .running s p, fs⟩ ⟨st, .running s q, gs⟩
  | breaking {st : Store Unit} {s : Locals} {k : Nat} {fs gs : List StructuredWasmFrame} :
      SameFrames fs gs → SameState ⟨st, .breaking k s, fs⟩ ⟨st, .breaking k s, gs⟩
  | returning {st : Store Unit} {vs : List Value} {fs gs : List StructuredWasmFrame} :
      SameFrames fs gs → SameState ⟨st, .returning vs, fs⟩ ⟨st, .returning vs, gs⟩
  | halted {st : Store Unit} {vs : List Value} {fs gs : List StructuredWasmFrame} :
      SameFrames fs gs → SameState ⟨st, .halted vs, fs⟩ ⟨st, .halted vs, gs⟩

theorem SameFrames.depth {fs gs : List StructuredWasmFrame} (h : SameFrames fs gs) :
    callDepth fs = callDepth gs := by
  induction h <;> simp_all [callDepth]

theorem SameState.seen {a b : StructuredWasmState Unit} (h : SameState a b) :
    a.store = b.store ∧ callDepth a.frames = callDepth b.frames := by
  cases h with
  | running _ f | breaking f | returning f | halted f => exact ⟨rfl, f.depth⟩

theorem ordinary_same {m m' : Module} (agree : CoreModuleAgreement m m') {st : Store Unit} {s : Locals}
    {i : Instruction} (h : ordinary i = true) : execOne 1 m st s i {} = execOne 1 m' st s i {} := by
  have memory64 : m.memIs64 = m'.memIs64 := by simp only [Module.memIs64, agree.memory]
  have cap : st.memoryCap m 0 = st.memoryCap m' 0 := by
    simp only [Store.memoryCap, Module.memoryCap, agree.memory, agree.extraMemories]
  cases i with
  | memorySize => simp only [execOne.eq_def, memory64]
  | memoryGrow => simp only [execOne.eq_def, cap]
  | _ => first
    | exact absurd h Bool.false_ne_true
    | rfl
    | simp only [execOne.eq_def]

/-- Two results of a step agree. -/
def Agree : Sum (Behavior E R ExhaustionWitness) (StructuredWasmState Unit) →
    Sum (Behavior E R ExhaustionWitness) (StructuredWasmState Unit) → Prop
  | .inl b, .inl c => b = c
  | .inr s, .inr t => SameState s t
  | _, _ => False

theorem step_same {o : Observer E R} {m m' : Module} (agree : CoreModuleAgreement m m') (closed : m.imports = [])
    {n : Nat} {a b : StructuredWasmState Unit} (same : SameState a b) (fit : Fits a) :
    Agree (o.step m n a) (o.step m' n b) := by
  have closed' : m'.imports = [] := agree.imports ▸ closed
  cases same with
  | halted frames => cases frames <;> rfl
  | returning frames => cases frames with
    | nil => exact .halted .nil
    | label _ h | loop _ h => exact .returning h
    | call p h => exact .running p h
  | @breaking st s k _ _ frames => cases frames with
    | nil => cases k <;> exact rfl
    | label p h => cases k with
      | zero => exact .running p h
      | succ => exact .breaking h
    | loop p h => cases k with
      | zero => exact .running (.inl rfl) (.loop p h)
      | succ => exact .breaking h
    | call => cases k <;> exact rfl
  | @running st s p q fs gs code frames =>
    cases p with
    | nil =>
      cases code.nil
      cases frames with
      | nil => exact .halted .nil
      | label p h | loop p h | call p h => exact .running p h
    | cons i p =>
      obtain ⟨q', rfl, rest⟩ := code.cons
      have ok := fit.2
      simp only [fits, Bool.and_eq_true] at ok
      by_cases ord : ordinary i = true
      · rw [step_ordinary ord, step_ordinary ord, ← ordinary_same agree ord]
        cases h : execOne 1 m st s i {} with
        | Fallthrough =>
          rcases rest with rest | rfl | rfl
          · exact .running rest frames
          · exact absurd ord Bool.false_ne_true
          · rw [execOne.eq_def] at h; cases h
        | _ => exact rfl
      have one := ok.1
      unfold fitsOne at one
      split at one
      · rcases rest with rest | h | h <;> first | cases h | skip
        exact .running (.inl rfl) (.label rest frames)
      · rcases rest with rest | h | h <;> first | cases h | skip
        exact .running (.inl rfl) (.loop rest frames)
      · rcases rest with rest | h | h <;> first | cases h | skip
        obtain ⟨ps, ls, vs⟩ := s
        cases vs with
        | nil => exact rfl
        | cons v vs => cases v with
          | i32 c =>
            by_cases zero : c = 0
            · simp only [Observer.step, targetStepWithTerminal, zero, ↓reduceIte]
              exact .running (.inl rfl) (.label rest frames)
            · simp only [Observer.step, targetStepWithTerminal, zero, ↓reduceIte]
              exact .running (.inl rfl) (.label rest frames)
          | _ => exact rfl
      · exact .breaking frames
      · rename_i id
        rcases rest with rest | h | h <;> first | cases h | skip
        simp only [Observer.step, targetStepWithTerminal, closed, closed', List.getElem?_nil, List.length_nil,
          Nat.sub_zero]
        cases found : m.funcs[id]? with
        | none =>
          have : m'.funcs[id]? = none :=
            List.getElem?_eq_none (agree.length ▸ List.getElem?_eq_none_iff.mp found)
          rw [this]; exact rfl
        | some f =>
          obtain ⟨_, g, found', row⟩ := agree.rows id f found
          rw [found']
          have code : Same f.body g.body := row.body
          simp only [Function.numParams, Function.toLocals, row.params, row.locals, row.results]
          exact .running code (.call rest frames)
      · exact .returning frames
      · exact absurd one ord

namespace Observer

theorem atTime_same {o : Observer E R} {m m' : Module} (agree : CoreModuleAgreement m m') (closed : m.imports = [])
    (emitted : Emitted m) {a b : StructuredWasmState Unit} (same : SameState a b) (fit : Fits a) :
    ∀ n, Agree (atTime (o.step m) a n) (atTime (o.step m') b n) ∧
      ∀ s, atTime (o.step m) a n = .inr s → Fits s
  | 0 => ⟨same, fun s h => by cases h; exact fit⟩
  | n + 1 => by
    obtain ⟨ih, fits⟩ := atTime_same agree closed emitted same fit n
    rw [atTime_succ, atTime_succ]
    cases ha : atTime (o.step m) a n with
    | inl x =>
      cases hb : atTime (o.step m') b n with
      | inl y => rw [ha, hb] at ih; exact ⟨ih, fun s h => by cases h⟩
      | inr y => rw [ha, hb] at ih; exact ih.elim
    | inr x =>
      cases hb : atTime (o.step m') b n with
      | inl y => rw [ha, hb] at ih; exact ih.elim
      | inr y =>
        rw [ha, hb] at ih
        refine ⟨step_same agree closed ih (fits x ha), fun s h => ?_⟩
        exact (step_of (o := o) (n := n) emitted (fits x ha)
          (targetStepWithTerminal_sound (fun ord => ordinary_emitted ord) h)).2

/-- A run that ends normally ends with a return or a trap of the program. -/
theorem runs_ends {o : Observer E R} {m : Module} {a : StructuredWasmState Unit} {t : Array E} {w : Nat} {r : R}
    (h : o.Runs m a (.terminates t w r)) :
    (∃ st vs, .terminates t w r = o.returned st vs) ∨ ∃ n st, .terminates t w r = o.trapped n st := by
  cases h with
  | infinite _ shows => exact shows.elim
  | @finite n _ h =>
    induction n with
    | zero => cases h
    | succ n ih =>
      rw [atTime_succ] at h
      cases before : atTime (o.step m) a n with
      | inl b => rw [before] at h; cases h; exact ih before
      | inr s =>
        rw [before] at h
        simp only [Observer.step, targetStepWithTerminal] at h
        repeat' split at h
        all_goals first
          | exact .inl ⟨_, _, (Sum.inl.inj h).symm⟩
          | exact .inr ⟨_, _, (Sum.inl.inj h).symm⟩
          | cases h

/-- The two modules have the same behaviors. -/
theorem runs_same {o : Observer E R} {m m' : Module} (agree : CoreModuleAgreement m m') (closed : m.imports = [])
    (emitted : Emitted m) (exp : Nat) (st : Store Unit) (args : List Value) (b : Behavior E R ExhaustionWitness) :
    o.Runs m (start exp st args) b ↔ o.Runs m' (start exp st args) b := by
  have both : ∀ n, Agree (atTime (o.step m) (start exp st args) n) (atTime (o.step m') (start exp st args) n) :=
    fun n => (atTime_same (o := o) agree closed emitted (.running (.inl rfl) .nil) (start_fits exp st args) n).1
  have forward : ∀ {b}, o.Runs m (start exp st args) b → o.Runs m' (start exp st args) b := by
    intro b h
    cases h with
    | @finite n _ h =>
      have := both n
      rw [h] at this
      cases h' : atTime (o.step m') (start exp st args) n with
      | inl c => rw [h'] at this; cases this; exact .finite h'
      | inr c => rw [h'] at this; exact this.elim
    | @infinite states _ path shows =>
      have live : ∀ n, ∃ t, atTime (o.step m') (start exp st args) n = .inr t ∧ SameState (states n) t := by
        intro n
        have := both n
        rw [path.atTime_eq] at this
        cases h' : atTime (o.step m') (start exp st args) n with
        | inl c => rw [h'] at this; exact this.elim
        | inr c => rw [h'] at this; exact ⟨c, rfl, this⟩
      obtain ⟨states', live⟩ := Classical.axiomOfChoice live
      have path' : Path (o.step m') (start exp st args) states' := by
        refine ⟨(Sum.inr.inj (live 0).1).symm, fun n => ?_⟩
        have next := (live (n + 1)).1
        rw [atTime_succ, (live n).1] at next
        exact next
      refine .infinite path' ?_
      have eq : o.reading states' = o.reading states := by
        simp only [Observer.reading, fun n => (live n).2.seen.1, fun n => (live n).2.seen.2]
      rw [eq]; exact shows
  refine ⟨forward, fun h => ?_⟩
  obtain ⟨c, hc⟩ := o.runs_total m (start exp st args)
  cases runs_unique (forward hc) h
  exact hc

end Observer
end FirTalos.Binary.Endless
