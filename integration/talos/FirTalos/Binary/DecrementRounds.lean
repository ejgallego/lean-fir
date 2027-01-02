module

public import FirTalos.Binary.DecrementGood
import all Fir.Wasm.Emit.ResidentCallSite

/-!
# The rounds of the analysis

The analysis repeats `refineFunctionLocalsOnce`. A fact that is new in a round
comes from a rule that matches all assignments of the local (`fact_once`). No fact
is lost, so all rules are justified by the last state.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentCallSite
open Lean (FVarId)
open Fir.Wasm.Emit.ResidentCallSite (occurrenceCount refinedResultLocals assignedLocals
  callArgumentsMatch writesLocal positiveNaturalLiteral literalFactAt hasFact addFact
  refinementFact? factConditionAt)
open Fir.Wasm.Emit.ResidentCallSite (LocalFacts RefinementState.function RefinementState.facts RefinementState.mk)
open Fir.Wasm.Emit.ResidentCallSite (intrinsicFacts RefinementState refineFunctionLocalsOnce)

theorem fact_beq {a b : ValueFact} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem has_iff {F : LocalFacts} {x : FVarId} {e : ValueFact} : hasFact F x e = true ↔ (x, e) ∈ F := by
  simp only [hasFact, Array.any_eq_true']
  constructor
  · rintro ⟨⟨y, e'⟩, mem, h⟩
    simp only [Bool.and_eq_true] at h
    obtain rfl := fvar_eq (x := y) (y := x) h.1
    cases fact_beq h.2
    exact mem
  · intro mem
    refine ⟨_, mem, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨beq_self_eq_true x.name, by cases e <;> rfl⟩

theorem add_iff {F : LocalFacts} {x y : FVarId} {e e' : ValueFact} :
    (x, e) ∈ addFact F y e' ↔ (x, e) ∈ F ∨ (x = y ∧ e = e') := by
  unfold addFact
  split
  · next h =>
    rw [has_iff] at h
    refine ⟨.inl, fun h' => h'.elim id fun ⟨a, b⟩ => a ▸ b ▸ h⟩
  · simp

theorem fold_facts {α : Type} (step : LocalFacts → α → LocalFacts) (new : α → FVarId → ValueFact → Prop)
    (h : ∀ F a x e, (x, e) ∈ step F a ↔ (x, e) ∈ F ∨ new a x e) (l : List α) (F : LocalFacts) (x : FVarId) (e : ValueFact) :
    (x, e) ∈ l.foldl step F ↔ (x, e) ∈ F ∨ ∃ a ∈ l, new a x e := by
  induction l generalizing F with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, h]; simp [or_assoc]

theorem intrinsic_iff {L : LocalKinds} {x : FVarId} {e : ValueFact} :
    (x, e) ∈ intrinsicFacts L ↔ (x, AbiKind.tagged) ∈ L ∧ e = .fitsTaggedNat := by
  unfold intrinsicFacts
  rw [fold_facts _ (fun a x e => a.2 = .tagged ∧ x = a.1 ∧ e = .fitsTaggedNat)]
  · constructor
    · rintro (h | ⟨⟨y, k⟩, mem, h1, h2, h3⟩)
      · simp at h
      · dsimp only at h1 h2; subst h1 h2; exact ⟨mem, h3⟩
    · rintro ⟨mem, rfl⟩
      exact .inr ⟨_, mem, rfl, rfl, rfl⟩
  · intro F a x e
    split
    · next h => rw [add_iff]; simp [kind_beq h]
    · next h =>
      have : a.2 ≠ .tagged := fun e => h (by rw [e]; rfl)
      simp [this]

/-- The rule `w` with refinement `r` gives a small number for `x` in this state. -/
def Gives (rewrites : Array Rewrite) (S : RefinementState) (x : FVarId) (w : Rewrite) (r : ConditionalResultRefinement) : Prop :=
  w ∈ rewrites ∧ w.conditionalResultRefinement? = some r ∧ refinementFact? r = some .fitsTaggedNat ∧
    x ∈ (RefinementState.function S).locals.toList.map Prod.fst ∧
    hits w.target (slots (RefinementState.function S)) (RefinementState.facts S) r (RefinementState.function S).body x =
      writes (RefinementState.function S).body x ∧
    0 < writes (RefinementState.function S).body x

/-- The registry has no rule that promises a positive number. -/
def NoPositive (rewrites : Array Rewrite) : Prop :=
  ∀ w ∈ rewrites, ∀ r, w.conditionalResultRefinement? = some r → refinementFact? r ≠ some .positiveTaggedNat

/-- What holds in each state. -/
structure Sane (S : RefinementState) : Prop where
  tagged : ∀ x, (x, AbiKind.tagged) ∈ slots (RefinementState.function S) → (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts S
  positive : ∀ x, (x, ValueFact.positiveTaggedNat) ∉ RefinementState.facts S

variable {rewrites : Array Rewrite}

theorem candidate {S : RefinementState} {x : FVarId} {r : ConditionalResultRefinement} {found : Array FVarId}
    (mem : (r, found) ∈ rewrites.filterMap fun rewrite => rewrite.conditionalResultRefinement?.map fun refinement =>
      (refinement, refinedResultLocals rewrite.target (slots (RefinementState.function S)) (RefinementState.facts S)
        refinement (RefinementState.function S).body))
    (pos : occurrenceCount found x > 0) (count : (occurrenceCount found x == occurrenceCount (assignedLocals (RefinementState.function S).body) x) = true) :
    ∃ w ∈ rewrites, w.conditionalResultRefinement? = some r ∧
      hits w.target (slots (RefinementState.function S)) (RefinementState.facts S) r (RefinementState.function S).body x =
        writes (RefinementState.function S).body x ∧ 0 < writes (RefinementState.function S).body x := by
  rw [Array.mem_filterMap] at mem
  obtain ⟨w, mem, eq⟩ := mem
  obtain ⟨r', some_, pair⟩ := Option.map_eq_some_iff.mp eq
  cases pair
  exact ⟨w, mem, some_, eq_of_beq count, Nat.lt_of_lt_of_eq pos (eq_of_beq count)⟩

/-- The kind of a local after a round. -/
theorem kind_once (S : RefinementState) {x : FVarId} {k : AbiKind}
    (mem : (x, k) ∈ slots (RefinementState.function (refineFunctionLocalsOnce rewrites S))) :
    (x, k) ∈ slots (RefinementState.function S) ∨ ∃ w ∈ rewrites, ∃ r, w.conditionalResultRefinement? = some r ∧ r.kind = k ∧
      x ∈ (RefinementState.function S).locals.toList.map Prod.fst ∧
      hits w.target (slots (RefinementState.function S)) (RefinementState.facts S) r (RefinementState.function S).body x =
        writes (RefinementState.function S).body x ∧ 0 < writes (RefinementState.function S).body x := by
  simp only [slots, refineFunctionLocalsOnce, Array.toList_map, List.mem_append, List.mem_map] at mem
  obtain mem | ⟨y, mem, eq⟩ := mem
  · exact .inl (List.mem_append_left _ mem)
  · split at eq
    · next kind first =>
      split at eq
      · have mem' := Array.mem_of_getElem? first
        rw [Array.mem_filterMap] at mem'
        obtain ⟨⟨r, found⟩, mem', ok⟩ := mem'
        split at ok
        · next yes =>
          simp only [Bool.and_eq_true] at yes
          cases ok
          cases eq
          obtain ⟨w, a, b, c⟩ := candidate mem' (of_decide_eq_true yes.1.1) yes.1.2
          exact .inr ⟨w, a, r, b, rfl, List.mem_map_of_mem mem, c⟩
        · cases ok
      · cases eq; exact .inl (List.mem_append_right _ mem)
    · cases eq; exact .inl (List.mem_append_right _ mem)

theorem fact_of_tagged {r : ConditionalResultRefinement} (h : r.kind = .tagged) :
    refinementFact? r = some .fitsTaggedNat := by
  unfold refinementFact?
  rw [h]
  rfl

/-- One step of the loop that collects the facts of the rules. -/
theorem produced_once {C : Array (ConditionalResultRefinement × Array FVarId)} {ok : ConditionalResultRefinement × Array FVarId → Bool}
    {F : LocalFacts} {y x : FVarId} {e : ValueFact} (h : (x, e) ∈
      (let applicable := C.filter ok
       let produced := applicable.filterMap fun candidate => refinementFact? candidate.1
       match produced[0]? with
       | some fact => if produced.size == applicable.size && produced.all (· == fact) then addFact F y fact else F
       | none => F)) :
    (x, e) ∈ F ∨ (x = y ∧ ∃ c ∈ C, ok c = true ∧ refinementFact? c.1 = some e) := by
  dsimp only at h
  split at h
  · next fact first =>
    split at h
    · obtain h | ⟨rfl, rfl⟩ := add_iff.mp h
      · exact .inl h
      · have mem := Array.mem_of_getElem? first
        rw [Array.mem_filterMap] at mem
        obtain ⟨c, mem, eq⟩ := mem
        rw [Array.mem_filter] at mem
        exact .inr ⟨rfl, c, mem.1, mem.2, eq⟩
    · exact .inl h
  · exact .inl h

theorem fold_mem {α : Type} {step : LocalFacts → α → LocalFacts} {new : FVarId → ValueFact → Prop} (l : List α)
    (h : ∀ F, ∀ a ∈ l, ∀ x e, (x, e) ∈ step F a → (x, e) ∈ F ∨ new x e) (F : LocalFacts) (x : FVarId) (e : ValueFact)
    (mem : (x, e) ∈ l.foldl step F) : (x, e) ∈ F ∨ new x e := by
  induction l generalizing F with
  | nil => exact .inl mem
  | cons a l ih =>
    exact (ih (fun F b m => h F b (List.mem_cons_of_mem _ m)) _ mem).elim (h F a List.mem_cons_self x e) .inr

theorem fold_keep {α : Type} {step : LocalFacts → α → LocalFacts}
    (h : ∀ F a x e, (x, e) ∈ F → (x, e) ∈ step F a) (l : List α) (F : LocalFacts) (x : FVarId) (e : ValueFact)
    (mem : (x, e) ∈ F) : (x, e) ∈ l.foldl step F := by
  induction l generalizing F with
  | nil => exact mem
  | cons a l ih => exact ih _ (h F a x e mem)

theorem fold_add {G F : LocalFacts} {x : FVarId} {e : ValueFact} :
    (x, e) ∈ G.foldl (init := F) (fun facts entry => addFact facts entry.1 entry.2) ↔ (x, e) ∈ F ∨ (x, e) ∈ G := by
  rw [← Array.foldl_toList, fold_facts _ (fun a x e => x = a.1 ∧ e = a.2) fun F a x e => add_iff]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, by simpa using h, rfl, rfl⟩⟩
  rintro ⟨⟨_, _⟩, mem, rfl, rfl⟩
  simpa using mem

/-- The facts after a round. -/
theorem fact_once (S : RefinementState) {x : FVarId} {e : ValueFact} :
    ((x, e) ∈ RefinementState.facts (refineFunctionLocalsOnce rewrites S) →
      (x, e) ∈ RefinementState.facts S ∨
      ((x, AbiKind.tagged) ∈ slots (RefinementState.function (refineFunctionLocalsOnce rewrites S)) ∧ e = .fitsTaggedNat) ∨
      ∃ w ∈ rewrites, ∃ r, w.conditionalResultRefinement? = some r ∧ refinementFact? r = some e ∧
        x ∈ (RefinementState.function S).locals.toList.map Prod.fst ∧
        hits w.target (slots (RefinementState.function S)) (RefinementState.facts S) r (RefinementState.function S).body x =
          writes (RefinementState.function S).body x ∧ 0 < writes (RefinementState.function S).body x) ∧
    ((x, e) ∈ RefinementState.facts S → (x, e) ∈ RefinementState.facts (refineFunctionLocalsOnce rewrites S)) ∧
    ((x, AbiKind.tagged) ∈ slots (RefinementState.function (refineFunctionLocalsOnce rewrites S)) →
      (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts (refineFunctionLocalsOnce rewrites S)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold refineFunctionLocalsOnce at h
    dsimp only at h
    obtain h | h := fold_add.mp h
    · rw [← Array.foldl_toList] at h
      refine (fold_mem (l := _) (new := fun x e => ∃ w ∈ rewrites, ∃ r, w.conditionalResultRefinement? = some r ∧
        refinementFact? r = some e ∧ x ∈ (RefinementState.function S).locals.toList.map Prod.fst ∧ hits w.target (slots (RefinementState.function S)) (RefinementState.facts S) r
          (RefinementState.function S).body x = writes (RefinementState.function S).body x ∧
          0 < writes (RefinementState.function S).body x) ?_ _ _ _ h).imp id .inr
      intro F a mem_ x e h
      refine (produced_once h).imp id ?_
      rintro ⟨rfl, ⟨r, found⟩, mem, ok, fact⟩
      simp only [Bool.and_eq_true] at ok
      obtain ⟨w, a, b, c⟩ := candidate mem (of_decide_eq_true ok.1) ok.2
      refine ⟨w, a, r, b, fact, ?_, c⟩
      have := List.mem_map_of_mem (f := Prod.fst) mem_
      have names := (refined_once rewrites S).locals
      have names := congrArg (List.map Prod.fst) names
      simp only [List.map_map] at names
      unfold refineFunctionLocalsOnce at names
      exact names ▸ this
    · exact .inr (.inl (intrinsic_iff.mp h))
  · unfold refineFunctionLocalsOnce
    dsimp only
    refine fold_add.mpr (.inl ?_)
    rw [← Array.foldl_toList]
    refine fold_keep ?_ _ _ _ _ h
    intro F a x e h
    split
    · split
      · exact add_iff.mpr (.inl h)
      · exact h
    · exact h
  · unfold refineFunctionLocalsOnce at h ⊢
    dsimp only at h ⊢
    exact fold_add.mpr (.inr (intrinsic_iff.mpr ⟨h, rfl⟩))

theorem sane_once (none : NoPositive rewrites) {S : RefinementState} (h : Sane S) :
    Sane (refineFunctionLocalsOnce rewrites S) := by
  refine ⟨fun x => (fact_once S (e := .fitsTaggedNat)).2.2, fun x mem => ?_⟩
  obtain mem | ⟨_, eq⟩ | ⟨w, a, r, b, c, _⟩ := (fact_once S).1 mem
  · exact h.positive x mem
  · cases eq
  · exact none w a r b c

/-- A new fact comes from a rule. -/
theorem gives_once {S : RefinementState} (sane : Sane S) {x : FVarId}
    (h : (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts (refineFunctionLocalsOnce rewrites S)) :
    (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts S ∨ ∃ w r, Gives rewrites S x w r := by
  obtain h | ⟨h, _⟩ | ⟨w, a, r, b, c, e⟩ := (fact_once S).1 h
  · exact .inl h
  · obtain h | ⟨w, a, r, b, c, e⟩ := kind_once S h
    · exact .inl (sane.tagged x h)
    · exact .inr ⟨w, r, a, b, fact_of_tagged c, e⟩
  · exact .inr ⟨w, r, a, b, c, e⟩

/-- `T` is reached from `S` by rounds. -/
inductive Rounds (rewrites : Array Rewrite) (S : RefinementState) : RefinementState → Prop
  | start : Rounds rewrites S S
  | step {T : RefinementState} : Rounds rewrites S T → Rounds rewrites S (refineFunctionLocalsOnce rewrites T)

theorem Rounds.trans {S T V : RefinementState} (a : Rounds rewrites S T) (b : Rounds rewrites T V) : Rounds rewrites S V := by
  induction b with
  | start => exact a
  | step _ ih => exact ih.step

theorem Rounds.sane (none : NoPositive rewrites) {S T : RefinementState} (h : Rounds rewrites S T) (sane : Sane S) : Sane T := by
  induction h with
  | start => exact sane
  | step _ ih => exact sane_once none ih

theorem Rounds.keep {S T : RefinementState} (h : Rounds rewrites S T) {x : FVarId} {e : ValueFact}
    (mem : (x, e) ∈ RefinementState.facts S) : (x, e) ∈ RefinementState.facts T := by
  induction h with
  | start => exact mem
  | step _ ih => exact (fact_once _).2.1 ih

theorem Rounds.refined {S T : RefinementState} (h : Rounds rewrites S T) :
    Refined (RefinementState.function S) (RefinementState.function T) := by
  induction h with
  | start => exact .refl _
  | step _ ih => exact ih.trans (refined_once _ _)

/-- Each fact was there from the start or comes from a rule in an earlier state. -/
theorem Rounds.gives (none : NoPositive rewrites) {S T : RefinementState} (h : Rounds rewrites S T) (sane : Sane S)
    {x : FVarId} (mem : (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts T) :
    (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts S ∨
      ∃ V w r, Rounds rewrites S V ∧ Rounds rewrites V T ∧ Gives rewrites V x w r := by
  induction h with
  | start => exact .inl mem
  | step h ih =>
    obtain mem | ⟨w, r, g⟩ := gives_once (h.sane none sane) mem
    · refine (ih mem).imp id ?_
      rintro ⟨V, w, r, a, b, c⟩
      exact ⟨V, w, r, a, b.step, c⟩
    · exact .inr ⟨_, w, r, h, .step .start, g⟩

theorem loop_rounds (n : Nat) (S : RefinementState) : Rounds rewrites S (refineFunctionLocals.loop rewrites n S) := by
  induction n generalizing S with
  | zero => exact .start
  | succ n ih =>
    rw [refineFunctionLocals.loop.eq_def]
    dsimp only
    split
    · exact .step .start
    · exact (Rounds.step .start).trans (ih _)

/-- The first state. -/
def firstState (f : Function) : RefinementState := RefinementState.mk f (intrinsicFacts (slots f))

theorem first_sane (f : Function) : Sane (firstState f) := by
  refine ⟨fun x h => intrinsic_iff.mpr ⟨h, rfl⟩, fun x h => ?_⟩
  obtain ⟨_, eq⟩ := intrinsic_iff.mp h
  cases eq

/-- The last state of the analysis. -/
def lastState (rewrites : Array Rewrite) (f : Function) : RefinementState :=
  refineFunctionLocals.loop rewrites (f.locals.size * (rewrites.size + 1)) (firstState f)

theorem last_rounds (f : Function) : Rounds rewrites (firstState f) (lastState rewrites f) := loop_rounds _ _

end FirTalos.DecrementPass
