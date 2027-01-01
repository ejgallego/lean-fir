import Fir.Compiler.LinkCoverage.ExtNatSites

/-!
# Local refinement at resident numeric calls

The linker can refine a caller's locals before planning and again before
reserving inline temporaries. Both uses need the direction of the kind
change and the guarantee on localGetObject, even when several iterations
propagate facts from one site to another.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean Lean.Compiler
open Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage
open Internal

namespace NumericRefinement

open SiteLocals (Entry)

theorem refines_trans {a b k : AbiKind} (ab : a.refines b = true)
    (bk : b.refines k = true) : a.refines k = true := by
  have eq {x y : AbiKind} : (x == y) = true → x = y := by
    cases x <;> cases y <;> decide +kernel
  unfold AbiKind.refines at ab bk ⊢
  rcases Bool.or_eq_true_iff.mp ab with h | h
  · rw [eq h]; exact bk
  rcases Bool.or_eq_true_iff.mp bk with g | g
  · rw [← eq g]; exact Bool.or_eq_true_iff.mpr (.inr h)
  rw [eq (Bool.and_eq_true_iff.mp h).1] at g
  simp [show (AbiKind.tobject == .object) = false from rfl,
    show (AbiKind.tobject == .tagged) = false from rfl] at g

def LocalChange (body : List Instruction) (x y : Entry) : Prop :=
  y.1 = x.1 ∧ y.2.refines x.2 = true ∧
  (body.any (rcsReadsAsObject x.1) = true → y.2 = x.2)

structure Change (f g : Function) : Prop where
  name : g.name = f.name
  params : g.params = f.params
  results : g.results = f.results
  body : g.body = f.body
  locals : ∃ update : Entry → Entry, g.locals = f.locals.map update ∧
    ∀ x, LocalChange f.body x (update x)

variable {f g h : Function}

theorem Change.refl (f : Function) : Change f f :=
  ⟨rfl, rfl, rfl, rfl, id, by simp, fun x => ⟨rfl, by change x.2.refines x.2 = true; cases x.2 <;> rfl, fun _ => rfl⟩⟩

theorem Change.trans (a : Change f g) (b : Change g h) : Change f h := by
  obtain ⟨u, heu, hu⟩ := a.locals
  obtain ⟨v, hev, hv⟩ := b.locals
  refine ⟨b.name.trans a.name, b.params.trans a.params, b.results.trans a.results,
    b.body.trans a.body, v ∘ u, by rw [hev, heu, Array.map_map], ?_⟩
  intro x
  have h1 := hu x
  have h2 := hv (u x)
  refine ⟨h2.1.trans h1.1, refines_trans h2.2.1 h1.2.1, fun h => ?_⟩
  exact (h2.2.2 (by rw [a.body, h1.1]; exact h)).trans (h1.2.2 h)

theorem Change.names (a : Change f g) : g.locals.map Prod.fst = f.locals.map Prod.fst := by
  obtain ⟨u, e, hu⟩ := a.locals
  rw [e, Array.map_map]
  exact congrArg (fun w : Entry → FVarId => f.locals.map w) (funext fun x => (hu x).1)

theorem Change.signature (a : Change f g) : g.signature = f.signature := by
  simp [Function.signature, a.params, a.results]

private theorem once (rws : Array ResidentCallSite.Rewrite) (s : rcsRefinementState) :
    Change (rcsStateFnGen s) (rcsStateFnGen (rcsRefineFunctionLocalsOnce rws s)) := by
  cases s with
  | mk fn facts =>
    unfold rcsRefineFunctionLocalsOnce
    dsimp only [rcsStateFnGen]
    refine ⟨rfl, rfl, rfl, rfl, _, rfl, ?_⟩
    intro x
    split
    · rename_i k hk
      split
      · rename_i ok
        refine ⟨rfl, ?_, ?_⟩
        · have mem := Array.mem_of_getElem? hk
          obtain ⟨p, _, hp⟩ := Array.mem_filterMap.mp mem
          split at hp
          · rename_i applied
            cases hp
            exact (Bool.and_eq_true_iff.mp applied).2
          · cases hp
        · intro read
          simp [read] at ok
      · exact ⟨rfl, by cases x.2 <;> rfl, fun _ => rfl⟩
    · exact ⟨rfl, by cases x.2 <;> rfl, fun _ => rfl⟩

/-- All rounds of propagation preserve the same local refinement rule. -/
theorem change (rws : Array ResidentCallSite.Rewrite) (fn : Function) :
    Change fn (ResidentCallSite.refineFunctionLocals rws fn) := by
  have loop : ∀ n s, Change (rcsStateFnGen s)
      (rcsStateFnGen (ResidentCallSite.refineFunctionLocals.loop rws n s)) := by
    intro n
    induction n with
    | zero => intro s; exact Change.refl _
    | succ k ih =>
      intro s
      unfold ResidentCallSite.refineFunctionLocals.loop
      dsimp only
      split
      · exact once rws s
      · exact (once rws s).trans (ih _)
  unfold ResidentCallSite.refineFunctionLocals
  exact loop _ (rcsRefinementStateMk fn (rcsIntrinsicFacts (fn.params.toList ++ fn.locals.toList)))


theorem Change.same_names (a : Change f g) (v : FVarId) :
    g.locals.any (·.1 == v) = f.locals.any (·.1 == v) := by
  have e := congrArg (fun ids => ids.toList.any (· == v)) a.names
  simpa only [Array.toList_map, List.any_map, Array.any_toList, Function.comp_def] using e

private theorem lookup_map {xs : LocalKinds} {u : Entry → Entry} {body : List Instruction}
    (hu : ∀ x, LocalChange body x (u x)) {v : FVarId} {k : AbiKind}
    (lookup : findLocalKind? xs v = some k) :
    ∃ k', findLocalKind? (xs.map u) v = some k' ∧ k'.refines k = true ∧
      (body.any (rcsReadsAsObject v) = true → k' = k) := by
  induction xs with
  | nil => cases lookup
  | cons x xs ih =>
    obtain ⟨x, kind⟩ := x
    obtain ⟨eq, sub, keep⟩ := hu (x, kind)
    rw [List.map_cons]
    have pair : u (x, kind) = (x, (u (x, kind)).2) := Prod.ext eq rfl
    rw [pair, findLocalKind?]
    rw [findLocalKind?] at lookup
    split <;> rename_i test
    · have h : x = v := by
        cases x; cases v; exact congrArg FVarId.mk (beq_iff_eq.mp test)
      subst x
      simp only [test, ↓reduceIte, Option.some.injEq] at lookup
      subst k
      exact ⟨_, rfl, sub, keep⟩
    · simp only [test] at lookup
      exact ih lookup

theorem Change.lookup (a : Change f g) {v : FVarId} {k : AbiKind}
    (lookup : findLocalKind? (f.params.toList ++ f.locals.toList) v = some k) :
    ∃ k', findLocalKind? (g.params.toList ++ g.locals.toList) v = some k' ∧ k'.refines k = true ∧
      (f.body.any (rcsReadsAsObject v) = true → k' = k) := by
  obtain ⟨u, e, hu⟩ := a.locals
  rw [a.params, e, Array.toList_map]
  generalize f.params.toList = params at lookup ⊢
  induction params with
  | nil => exact lookup_map hu lookup
  | cons x params ih =>
    obtain ⟨x, kind⟩ := x
    rw [List.cons_append, findLocalKind?] at lookup ⊢
    split <;> rename_i test
    · simp only [test, ↓reduceIte, Option.some.injEq] at lookup
      subst k
      exact ⟨_, rfl, by cases kind <;> rfl, fun _ => rfl⟩
    · simp only [test] at lookup
      exact ih lookup


private theorem fold_const {α β : Type} (xs : List α) (init : β) (step : β → α → β)
    (id : ∀ x ∈ xs, step init x = init) : xs.foldl step init = init := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, id x List.mem_cons_self]
    exact ih fun y hy => id y (List.mem_cons_of_mem _ hy)

/-- Nothing can be inferred for a target absent from the whole body,
including nested blocks. -/
theorem no_results (t : CallTarget) (locals : LocalKinds)
    (facts : Array (FVarId × ResidentCallSite.ValueFact))
    (ref : ResidentCallSite.ConditionalResultRefinement) (xs : List Instruction)
    (miss : xs.any (rcsInstructionCalls t) = false) :
    rcsRefinedResultLocals t locals facts ref xs = #[] := by
  induction sz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    subst sz
    rw [rcsRefinedResultLocals]
    dsimp only
    rw [← Array.foldl_toList]
    refine fold_const _ _ _ ?_
    rintro ⟨⟨ins, prop⟩, idx⟩ _
    have mem : ins ∈ xs := List.mem_toArray.mp prop
    have smaller := List.sizeOf_lt_of_mem mem
    have no := Bool.eq_false_iff.mpr (List.any_eq_false.mp miss ins mem)
    dsimp only
    cases ins with
    | call target =>
      simp only [rcsInstructionCalls] at no
      simp only [no, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | block _ body | loop _ body =>
      simp only [rcsInstructionCalls] at no
      simp only [ih (sizeOf body) (by simp +arith at smaller; omega) body no rfl]
      rfl
    | ifElse yes no' =>
      simp only [rcsInstructionCalls, Bool.or_eq_false_iff] at no
      simp only [ih (sizeOf yes) (by simp +arith at smaller; omega) yes no.1 rfl,
        ih (sizeOf no') (by simp +arith at smaller; omega) no' no.2 rfl]
      rfl
    | _ => rfl

/-- Two common reasons refinement has no effect. Probe blocks have no
assignments. Installed helpers cannot call the external declaration. -/
def Inactive (rws : Array ResidentCallSite.Rewrite) (fn : Function) : Prop :=
  rcsAssignedLocals fn.body = #[] ∨
    ∀ rw ∈ rws, rw.conditionalResultRefinement? ≠ none →
      fn.body.any (rcsInstructionCalls rw.target) = false

/-- An inline site on the planning probe may be present even when it
never assigns a result. In that case it supplies no refinement evidence. -/
def NoChange (rws : Array ResidentCallSite.Rewrite) (fn : Function) : Prop :=
  rcsAssignedLocals fn.body = #[] ∨
    ∀ rw ∈ rws, ∀ ref, rw.conditionalResultRefinement? = some ref →
      ∀ locals facts, rcsRefinedResultLocals rw.target locals facts ref fn.body = #[]

theorem no_results_call (t dest : CallTarget) (locals : LocalKinds)
    (facts : Array (FVarId × ResidentCallSite.ValueFact))
    (ref : ResidentCallSite.ConditionalResultRefinement) :
    rcsRefinedResultLocals t locals facts ref [.call dest] = #[] := by
  rw [rcsRefinedResultLocals]
  dsimp only
  rw [← Array.foldl_toList]
  simp only [Array.toList_zipIdx, Array.toList_attach, List.attachWith_cons,
    List.attachWith_nil, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  split <;> rfl

theorem no_results_blocks (t : CallTarget) (locals : LocalKinds)
    (facts : Array (FVarId × ResidentCallSite.ValueFact))
    (ref : ResidentCallSite.ConditionalResultRefinement) (xs : List Instruction)
    (blocks : ∀ i ∈ xs, ∃ l body, i = .block l body ∧
      ((∃ dest, body = [.call dest]) ∨ body.any (rcsInstructionCalls t) = false)) :
    rcsRefinedResultLocals t locals facts ref xs = #[] := by
  rw [rcsRefinedResultLocals]
  dsimp only
  rw [← Array.foldl_toList]
  refine fold_const _ _ _ ?_
  rintro ⟨⟨ins, prop⟩, idx⟩ _
  obtain ⟨l, body, rfl, h⟩ := blocks ins (List.mem_toArray.mp prop)
  dsimp only
  rcases h with ⟨dest, rfl⟩ | off
  · rw [no_results_call]; rfl
  · rw [no_results _ _ _ _ _ off]; rfl

private theorem once_inactive (rws : Array ResidentCallSite.Rewrite)
    (s : rcsRefinementState) (idle : NoChange rws (rcsStateFnGen s)) :
    rcsStateFnGen (rcsRefineFunctionLocalsOnce rws s) = rcsStateFnGen s := by
  cases s with
  | mk fn facts =>
    unfold rcsRefineFunctionLocalsOnce
    dsimp only [rcsStateFnGen] at idle ⊢
    conv => rhs; change {fn with locals := fn.locals}
    congr 1
    apply Array.ext'
    rw [Array.toList_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x _
    split
    · rename_i k hk
      obtain ⟨⟨ref, results⟩, hr, hp⟩ := Array.mem_filterMap.mp (Array.mem_of_getElem? hk)
      dsimp only at hp
      split at hp
      · rename_i count
        obtain ⟨c, _⟩ := Bool.and_eq_true_iff.mp count
        rcases idle with h | h
        · rw [h] at c
          obtain ⟨pos, eq⟩ := Bool.and_eq_true_iff.mp c
          rw [beq_iff_eq.mp eq] at pos
          cases pos
        · obtain ⟨rw, hm, he⟩ := Array.mem_filterMap.mp hr
          cases ho : rw.conditionalResultRefinement? with
          | none => simp [ho] at he
          | some r =>
            simp only [ho, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            rw [← he.2, h rw hm r ho _ _] at c
            simp [rcsOccurrenceCount] at c
      · cases hp
    · rfl

theorem unchanged (rws : Array ResidentCallSite.Rewrite) (fn : Function)
    (idle : NoChange rws fn) : ResidentCallSite.refineFunctionLocals rws fn = fn := by
  have loop : ∀ n s, NoChange rws (rcsStateFnGen s) →
      rcsStateFnGen (ResidentCallSite.refineFunctionLocals.loop rws n s) = rcsStateFnGen s := by
    intro n
    induction n with
    | zero => intro s _; rfl
    | succ k ih =>
      intro s h
      have he := once_inactive rws s h
      unfold ResidentCallSite.refineFunctionLocals.loop
      dsimp only
      split
      · exact he
      · exact (ih _ (by rw [he]; exact h)).trans he
  unfold ResidentCallSite.refineFunctionLocals
  exact loop _ (rcsRefinementStateMk fn (rcsIntrinsicFacts (fn.params.toList ++ fn.locals.toList))) idle


theorem inactive (rws : Array ResidentCallSite.Rewrite) (fn : Function)
    (idle : Inactive rws fn) : ResidentCallSite.refineFunctionLocals rws fn = fn := by
  apply unchanged
  rcases idle with h | h
  · exact .inl h
  right
  intro rw hr ref eq locals facts
  exact no_results _ _ _ _ _ (h rw hr (by rw [eq]; simp))

/-- Lowering emits a strict equality against a UInt8 case discriminator.
The getTag expansion also checks a UInt32 header. Neither compares
two locals whose object representations might be refined. -/
def ordinary : Instruction → Prop
  | .i32Eq | .block _ _ | .loop _ _ | .ifElse _ _ => False
  | _ => True

inductive Guarded : List Instruction → Prop where
  | nil : Guarded []
  | cons {i xs} (ok : ordinary i) (tail : Guarded xs) : Guarded (i :: xs)
  | comparison {u xs} {k : AbiKind} (word : k.valueType = .i32) (fixed : k.isObjectLike = false)
      (tail : Guarded xs) : Guarded (.i32Const k u :: .i32Eq :: xs)
  | block {lab b xs} (body : Guarded b) (tail : Guarded xs) : Guarded (.block lab b :: xs)
  | loop {lab b xs} (body : Guarded b) (tail : Guarded xs) : Guarded (.loop lab b :: xs)
  | branch {t e xs} (yes : Guarded t) (no : Guarded e) (tail : Guarded xs) :
      Guarded (.ifElse t e :: xs)

theorem Guarded.append {xs ys} (hx : Guarded xs) (hy : Guarded ys) : Guarded (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons ok _ ih => exact .cons ok ih
  | comparison a b _ ih => exact .comparison a b ih
  | block b _ _ ih => exact .block b ih
  | loop b _ _ ih => exact .loop b ih
  | branch t e _ _ _ ih => exact .branch t e ih

/-- Only locals used at a selected conditional site require a new
validation argument. Other functions may include arbitrary comparisons. -/
def Precise (fn : Function) : Prop := fn.locals.toList.all (·.2 != .tobject) = true

/-- Cache and rewind helpers have no coarse object locals, so they never
need a new stack argument, regardless of which declarations they use. -/
theorem Change.fixed (a : Change f g) (p : Precise f) : g = f := by
  obtain ⟨u, he, hu⟩ := a.locals
  have eq : g.locals = f.locals := by
    rw [he]
    apply Array.ext'
    rw [Array.toList_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    have ne := List.all_eq_true.mp p x hx
    apply Prod.ext (hu x).1
    have h := (hu x).2.1
    unfold AbiKind.refines at h
    rcases Bool.or_eq_true_iff.mp h with e | e
    · exact (show ∀ a b : AbiKind, (a == b) = true → a = b by
        intro a b; cases a <;> cases b <;> decide +kernel) _ _ e
    · simp [bne, (Bool.and_eq_true_iff.mp e).1] at ne
  exact (show ∀ a b : Function, b.name = a.name → b.params = a.params → b.results = a.results →
    b.body = a.body → b.locals = a.locals → b = a from by
      intro a b; cases a; cases b; simp; grind) f g a.name a.params a.results a.body eq

def Safe (fn : Function) := Guarded fn.body ∨ Precise fn

def Ready (rws : Array ResidentCallSite.Rewrite) (fn : Function) :=
  Inactive rws fn ∨ Safe fn

/-- Quotient of operand kinds used by ordinary control flow and calls. -/
def reprKind (k : AbiKind) : AbiKind := if k.isObjectLike then .tobject else k

private theorem repr_eq {a b : AbiKind} (h : a.refines b = true) :
    reprKind a = reprKind b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem compatible_iff (a b : AbiKind) :
    a.leanCompatible b = true ↔ reprKind a = reprKind b := by
  cases a <;> cases b <;> decide +kernel

abbrev reprStack (xs : OperandStack) := xs.map reprKind
abbrev reprInput (s : Option OperandStack) := s.map reprStack

private theorem stack_iff (xs ys : OperandStack) :
    stackMatches xs ys = true ↔ reprStack xs = reprStack ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [stackMatches, reprStack]
  | cons x xs ih =>
    cases ys with
    | nil => simp [stackMatches, reprStack]
    | cons y ys =>
      simp only [reprStack, List.map_cons, List.cons.injEq, ← ih, stackMatches,
        List.length_cons, beq_iff_eq, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, compatible_iff]
      exact and_left_comm

private theorem equivalent_iff (xs ys : OperandStack) :
    stackEquivalent xs ys = true ↔ reprStack xs = reprStack ys := by
  simp only [stackEquivalent, Bool.and_eq_true, stack_iff]
  exact ⟨And.left, fun h => ⟨h, h.symm⟩⟩


def SameFlow (x y : Flow) : Prop :=
  reprInput x.fallthrough = reprInput y.fallthrough ∧ x.branches = y.branches

/-- Only successful validations must be preserved. In particular this
relation does not constrain the validator's diagnostic messages. -/
def Preserves {α : Type} (rel : α → α → Prop) (x y : Except SymbolicError α) : Prop :=
  ∀ a, x = .ok a → ∃ b, y = .ok b ∧ rel a b

private theorem Preserves.bind {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {x y : Except SymbolicError α} {f g : α → Except SymbolicError β}
    (h : Preserves r x y) (step : ∀ a b, r a b → Preserves s (f a) (g b)) :
    Preserves s (x >>= f) (y >>= g) := by
  intro c ok
  cases hx : x with
  | error _ => simp [hx, Bind.bind, Except.bind] at ok
  | ok a =>
    obtain ⟨b, hy, rel⟩ := h a hx
    rw [hy]
    exact step a b rel c (by rw [hx] at ok; exact ok)

private theorem Preserves.pure {α : Type} {r : α → α → Prop} {x y : α}
    (h : r x y) : Preserves r (.ok x) (.ok y) := by
  intro a e
  cases e
  exact ⟨y, rfl, h⟩

private theorem Preserves.failure {α : Type} {r : α → α → Prop} {e : SymbolicError}
    {y : Except SymbolicError α} : Preserves r (.error e) y := by
  intro _ h
  cases h

abbrev SameStack (xs ys : OperandStack) := reprStack xs = reprStack ys
abbrev SameInput (s t : Option OperandStack) := reprInput s = reprInput t

variable {xs ys as bs : OperandStack} {s t : Option OperandStack}

private theorem length_eq (h : SameStack xs ys) : xs.length = ys.length := by
  simpa only [reprStack, List.length_map] using congrArg List.length h

private theorem take_eq (h : SameStack xs ys) (n : Nat) :
    SameStack (xs.take n) (ys.take n) := by
  simpa only [reprStack, SameStack, List.map_take] using congrArg (List.take n) h

private theorem drop_eq (h : SameStack xs ys) (n : Nat) :
    SameStack (xs.drop n) (ys.drop n) := by
  simpa only [reprStack, SameStack, List.map_drop] using congrArg (List.drop n) h

private theorem append_eq (h : SameStack xs ys) (k : SameStack as bs) :
    SameStack (xs ++ as) (ys ++ bs) := by
  unfold SameStack reprStack at *
  rw [List.map_append, List.map_append, h, k]

private theorem map_append_eq (h : SameInput s t) (k : SameStack as bs) :
    SameInput (s.map (· ++ as)) (t.map (· ++ bs)) := by
  cases s <;> cases t <;> simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h ⊢
  · cases h
  · cases h
  · exact append_eq h k

private theorem mapM_preserves (h : SameInput s t)
    {f g : OperandStack → Except SymbolicError OperandStack}
    (step : ∀ xs ys, SameStack xs ys → Preserves SameStack (f xs) (g ys)) :
    Preserves SameInput (s.mapM f) (t.mapM g) := by
  cases s <;> cases t <;> simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h
  · exact Preserves.pure rfl
  · cases h
  · cases h
  · rename_i xs ys
    change Preserves SameInput (some <$> f xs) (some <$> g ys)
    intro a ok
    cases ex : f xs with
    | error _ => simp [ex, Functor.map, Except.map] at ok
    | ok x =>
      obtain ⟨y, ey, rel⟩ := step xs ys h x ex
      simp only [ex, Functor.map, Except.map, Except.ok.injEq] at ok
      subst a
      exact ⟨some y, by rw [ey]; rfl, congrArg some rel⟩

private theorem pop (n m : Name) (h : SameStack xs ys) (k : SameStack as bs) :
    Preserves SameStack (popKinds n xs as) (popKinds m ys bs) := by
  unfold popKinds
  simp only [length_eq h, length_eq k]
  split
  · exact Preserves.failure
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  split
  · rename_i good
    have good' := (stack_iff _ _).mpr ((drop_eq h _).symm.trans ((stack_iff _ _).mp good |>.trans k))
    simp only [good', ↓reduceIte]
    exact Preserves.pure (take_eq h _)
  · exact Preserves.failure


variable {src dst : CheckContext}

private theorem repr_value (x : AbiKind) : (reprKind x).valueType = x.valueType := by
  cases x <;> rfl

private theorem values_eq (h : SameStack xs ys) :
    xs.map AbiKind.valueType = ys.map AbiKind.valueType := by
  have eq := congrArg (List.map AbiKind.valueType) h
  simpa only [reprStack, List.map_map, Function.comp_def, repr_value] using eq

private theorem last_eq (h : SameStack xs ys) :
    xs.getLast?.map AbiKind.valueType = ys.getLast?.map AbiKind.valueType := by
  simpa only [List.getLast?_map] using congrArg List.getLast? (values_eq h)

private theorem all_eq (h : SameStack xs ys) (k : ValueType) :
    xs.all (·.valueType == k) = ys.all (·.valueType == k) := by
  simpa only [List.all_map, Function.comp_def] using
    congrArg (fun vs => vs.all (· == k)) (values_eq h)

private theorem no_branches (h : SameInput s t) :
    Preserves SameFlow (.ok {fallthrough := s}) (.ok {fallthrough := t}) :=
  Preserves.pure ⟨h, rfl⟩

private theorem unary (h : SameInput s t) (k : ValueType) (out : AbiKind) :
    Preserves SameFlow (checkUnaryPhysical src s k out) (checkUnaryPhysical dst t k out) := by
  unfold checkUnaryPhysical
  refine Preserves.bind (mapM_preserves h ?_) (fun _ _ h' => no_branches h')
  intro xs ys rel
  have empty : xs.isEmpty = ys.isEmpty := by
    simpa only [reprStack, List.isEmpty_map] using congrArg List.isEmpty rel
  rw [empty]
  by_cases em : ys.isEmpty = true
  · simp only [em, ↓reduceIte]; exact Preserves.failure
  simp only [em, Bind.bind, Except.bind, pure, Except.pure]
  have ok := last_eq rel
  cases e1 : xs.getLast? with
  | none => exact Preserves.failure
  | some x =>
    cases e2 : ys.getLast? with
    | none => simp [e1, e2] at ok
    | some y =>
      simp only [e1, e2, Option.map, Option.some.injEq] at ok
      simp only [ok, length_eq rel]
      split
      · exact Preserves.failure
      split
      · exact Preserves.pure (append_eq (take_eq rel _) rfl)
      · exact Preserves.failure

private theorem binary (h : SameInput s t) (k : ValueType) (out : AbiKind) :
    Preserves SameFlow (checkBinaryPhysical src s k out) (checkBinaryPhysical dst t k out) := by
  unfold checkBinaryPhysical
  refine Preserves.bind (mapM_preserves h ?_) (fun _ _ h' => no_branches h')
  intro xs ys rel
  simp only [length_eq rel, all_eq (drop_eq rel _) k]
  split
  · exact Preserves.failure
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  split
  · exact Preserves.pure (append_eq (take_eq rel _) rfl)
  · exact Preserves.failure

private theorem load (h : SameInput s t) (mem : src.module.memory = dst.module.memory)
    (out : AbiKind) :
    Preserves SameFlow (checkLoadPhysical src s out) (checkLoadPhysical dst t out) := by
  unfold checkLoadPhysical
  rw [mem]
  split
  · exact unary (src := src) (dst := dst) h .i32 out
  · exact Preserves.failure

private theorem store (h : SameInput s t) (mem : src.module.memory = dst.module.memory)
    (val : AbiKind) :
    Preserves SameFlow (checkStorePhysical src s val) (checkStorePhysical dst t val) := by
  unfold checkStorePhysical
  rw [mem]
  split
  · simp only [Bind.bind, Except.bind, pure, Except.pure]
    exact Preserves.bind (mapM_preserves h (fun _ _ hh => pop _ _ hh rfl))
      (fun _ _ h' => no_branches h')
  · exact Preserves.failure


/-- The contexts may differ in their local indexes and the stacks
recorded on enclosing labels. -/
structure ContextRel (src dst : CheckContext) (xs : List Instruction) : Prop where
  memory : src.module.memory = dst.module.memory
  globals : src.globalKinds = dst.globalKinds
  results : src.function.results = dst.function.results
  calls : ∀ t, src.callSignature? t = dst.callSignature? t
  locals : ∀ v k, src.localKind? v = some k →
    ∃ k', dst.localKind? v = some k' ∧ reprKind k = reprKind k' ∧
      (xs.any (rcsReadsAsObject v) = true → k = k')
  labels : ∀ v lab, src.findLabel? v = some lab →
    ∃ lab', dst.findLabel? v = some lab' ∧ SameInput lab.stack? lab'.stack?

variable {code more : List Instruction}

private theorem ContextRel.restrict (c : ContextRel src dst code)
    (sub : ∀ v, more.any (rcsReadsAsObject v) = true → code.any (rcsReadsAsObject v) = true) :
    ContextRel src dst more := by
  refine ⟨c.memory, c.globals, c.results, c.calls, ?_, c.labels⟩
  intro v k h
  obtain ⟨k', h', eq, keep⟩ := c.locals v k h
  exact ⟨k', h', eq, keep ∘ sub v⟩

private theorem ContextRel.nest (c : ContextRel src dst code) (v : FVarId) (h : SameInput s t) :
    ContextRel {src with labels := ⟨v,s⟩ :: src.labels}
      {dst with labels := ⟨v,t⟩ :: dst.labels} code := by
  refine ⟨c.memory, c.globals, c.results, c.calls, c.locals, ?_⟩
  intro x lab he
  simp only [CheckContext.findLabel?, List.find?_cons] at he ⊢
  split at he
  · cases he; exact ⟨_, rfl, h⟩
  · exact c.labels _ _ he

private theorem pop_flow (h : SameInput s t) (k : SameStack as bs) (n m : Name) :
    Preserves SameFlow
      (do let s' ← s.mapM fun xs => popKinds n xs as; return { fallthrough := s' })
      (do let t' ← t.mapM fun ys => popKinds m ys bs; return { fallthrough := t' }) :=
  Preserves.bind (mapM_preserves h (fun _ _ rel => pop n m rel k))
    (fun _ _ rel => no_branches rel)

private theorem call_flow (h : SameInput s t) (params results : OperandStack) (n m : Name) :
    Preserves SameFlow
      (do
        let s' ← s.mapM fun xs => do
          let rest ← popKinds n xs params
          return rest ++ results
        return { fallthrough := s' })
      (do
        let t' ← t.mapM fun ys => do
          let rest ← popKinds m ys params
          return rest ++ results
        return { fallthrough := t' }) :=
  Preserves.bind (mapM_preserves h (fun _ _ rel =>
    Preserves.bind (pop n m rel rfl) (fun _ _ eq => Preserves.pure (append_eq eq rfl))))
    (fun _ _ rel => no_branches rel)


private theorem branchTo (h : SameInput s t) (v : FVarId) (c : ContextRel src dst code) :
    Preserves SameFlow (checkInstruction src s (.br v)) (checkInstruction dst t (.br v)) := by
  simp only [checkInstruction]
  cases e : src.findLabel? v with
  | none => exact Preserves.failure
  | some lab =>
    obtain ⟨lab', e', hs⟩ := c.labels v lab e
    rw [e']
    cases s <;> cases t <;> simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h
    · exact Preserves.pure ⟨rfl, rfl⟩
    · cases h
    · cases h
    · cases e1 : lab.stack? <;> cases e2 : lab'.stack? <;>
        simp only [SameInput, reprInput, e1, e2, Option.map, Option.some.injEq] at hs
      · simp only [e1]; exact Preserves.failure
      · cases hs
      · cases hs
      · simp only [e1, e2, equivalent_iff, h, hs]
        split
        · exact Preserves.pure ⟨rfl, rfl⟩
        · exact Preserves.failure

private theorem ret (h : SameInput s t) (c : ContextRel src dst code) :
    Preserves SameFlow (checkInstruction src s .ret) (checkInstruction dst t .ret) := by
  simp only [checkInstruction, c.results]
  cases s <;> cases t <;> simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h
  · exact Preserves.pure ⟨rfl, rfl⟩
  · cases h
  · cases h
  · simp only [stack_iff, h]
    split
    · exact Preserves.pure ⟨rfl, rfl⟩
    · exact Preserves.failure

private theorem read (h : SameInput s t) (v : FVarId) (c : ContextRel src dst code) :
    Preserves SameFlow (checkInstruction src s (.localGet v))
      (checkInstruction dst t (.localGet v)) := by
  simp only [checkInstruction]
  cases e : src.localKind? v with
  | none => exact Preserves.failure
  | some k =>
    obtain ⟨k', e', eq, _⟩ := c.locals v k e
    rw [e']
    exact no_branches (map_append_eq h (by simp [SameStack, reprStack, eq]))

private theorem readObject (h : SameInput s t) (v : FVarId)
    (c : ContextRel src dst [.localGetObject v]) :
    Preserves SameFlow (checkInstruction src s (.localGetObject v))
      (checkInstruction dst t (.localGetObject v)) := by
  simp only [checkInstruction]
  cases e : src.localKind? v with
  | none => exact Preserves.failure
  | some k =>
    obtain ⟨k', e', _, keep⟩ := c.locals v k e
    have eq := keep (by simp [rcsReadsAsObject])
    simp only [e', eq]
    split
    · exact no_branches (map_append_eq h rfl)
    · exact Preserves.failure

private theorem write (h : SameInput s t) (v : FVarId) (c : ContextRel src dst code) :
    Preserves SameFlow (checkInstruction src s (.localSet v))
      (checkInstruction dst t (.localSet v)) := by
  simp only [checkInstruction]
  cases e : src.localKind? v with
  | none => exact Preserves.failure
  | some k =>
    obtain ⟨k', e', eq, _⟩ := c.locals v k e
    rw [e']
    exact pop_flow h (by simp [SameStack, reprStack, eq]) _ _


set_option maxHeartbeats 2400000 in
private theorem ordinary_ok {i : Instruction} (ok : ordinary i)
    (h : SameInput s t) (c : ContextRel src dst [i]) :
    Preserves SameFlow (checkInstruction src s i) (checkInstruction dst t i) := by
  cases i with
  | i32Eq | block | loop | ifElse => cases ok
  | br v => exact branchTo h v c
  | ret => exact ret h c
  | unreachable => simp only [checkInstruction]; exact Preserves.pure ⟨rfl, rfl⟩
  | localGet v => exact read h v c
  | localGetObject v => exact readObject h v c
  | localSet v => exact write h v c
  | call v =>
    simp only [checkInstruction, c.calls]
    cases dst.callSignature? v with
    | none => exact Preserves.failure
    | some sig => exact call_flow h sig.params.toList sig.results.toList _ _
  | globalGet idx k | globalSet idx k =>
    simp only [checkInstruction, c.globals]
    cases dst.globalKinds[idx]? with
    | none => exact Preserves.failure
    | some expected =>
      dsimp only
      split
      · first | exact no_branches (map_append_eq h rfl) | exact pop_flow h rfl _ _
      · exact Preserves.failure
  | i32Const | i64Const | memorySize | memoryGrow =>
    simp only [checkInstruction, c.memory]
    split
    · first | exact no_branches (map_append_eq h rfl) | exact call_flow h [.uint32] [.uint32] _ _
    · exact Preserves.failure
  | f32Const | f64Const =>
    simp only [checkInstruction]
    exact no_branches (map_append_eq h rfl)
  | _ =>
    simp only [checkInstruction]
    first
    | exact unary h _ _
    | exact binary h _ _
    | exact load h c.memory _
    | exact store h c.memory _
    | split
      · first
        | exact load h c.memory _
        | exact store h c.memory _
        | exact unary h _ _
      · exact Preserves.failure


private theorem split_last (xs : OperandStack) :
    xs = [] ∨ ∃ ys k, xs = ys ++ [k] := by
  have eq := List.reverse_reverse xs
  cases h : xs.reverse with
  | nil => exact .inl (by rw [h] at eq; exact eq.symm)
  | cons k ys => exact .inr ⟨ys.reverse, k, by rw [h, List.reverse_cons] at eq; exact eq.symm⟩

private theorem eq_left {a k : AbiKind} (fixed : k.isObjectLike = false) {flow : Flow}
    (ok : checkInstruction src (some (xs ++ [a, k])) .i32Eq = .ok flow) :
    a = k := by
  have nl : ¬ (xs.length + 2 < 2) := by omega
  by_cases e : a = k
  · exact e
  have ref : a.refines k = false := by
    have coarse : (k == .tobject) = false := by cases k <;> first | rfl | cases fixed
    have ne : (a == k) = false := by cases a <;> cases k <;> first | rfl | exact absurd rfl e
    simp [AbiKind.refines, ne, coarse]
  simp [checkInstruction, Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
    pure, Except.pure, nl, ref, throw] at ok

/-- At the one strict comparison the unaltered right operand forces
the left operand to have the same scalar kind in both validations. -/
private theorem comparison {k : AbiKind} (word : k.valueType = .i32) (fixed : k.isObjectLike = false)
    (h : SameInput s t) :
    Preserves SameFlow (checkInstruction src (s.map (· ++ [k])) .i32Eq)
      (checkInstruction dst (t.map (· ++ [k])) .i32Eq) := by
  cases s <;> cases t <;> simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h ⊢
  · exact Preserves.pure ⟨rfl, rfl⟩
  · cases h
  · cases h
  · rename_i xs ys
    rcases split_last xs with rfl | ⟨us, a, rfl⟩
    · exact Preserves.failure
    rcases split_last ys with rfl | ⟨vs, b, rfl⟩
    · simp [reprStack] at h
    intro f ok
    rw [List.append_assoc, List.singleton_append] at ok ⊢
    have same := eq_left fixed ok
    subst a
    simp only [reprStack, List.map_append, List.map_singleton] at h
    have eq := List.append_inj_right' h (by simp)
    rw [List.singleton_inj] at eq
    have hb : b = k := by
      unfold reprKind at eq
      rw [fixed] at eq
      simp only [Bool.false_eq_true, ↓reduceIte] at eq
      split at eq
      · rw [eq] at fixed; cases fixed
      · exact eq.symm
    subst b
    rw [ci_i32Eq_same word] at ok ⊢
    cases ok
    refine ⟨_, rfl, ?_, rfl⟩
    exact congrArg some (append_eq (List.append_inj_left' h (by simp)) rfl)


private theorem merge {u v : Option OperandStack} (h : SameInput s t) (k : SameInput u v)
    (n m : Name) : Preserves SameInput (mergeFallthrough n s u) (mergeFallthrough m t v) := by
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h k <;>
    try contradiction
  · exact Preserves.pure rfl
  · exact Preserves.pure (congrArg some k)
  · exact Preserves.pure (congrArg some h)
  · simp only [mergeFallthrough, equivalent_iff, h, k]
    split
    · exact Preserves.pure (congrArg some h)
    · exact Preserves.failure

private def Checked (code : List Instruction) : Prop :=
  ∀ {src dst : CheckContext} {s t : Option OperandStack},
    ContextRel src dst code → SameInput s t →
    Preserves SameFlow (checkInstructions src s code) (checkInstructions dst t code)

private def CheckedOne (i : Instruction) : Prop :=
  ∀ {src dst : CheckContext} {s t : Option OperandStack},
    ContextRel src dst [i] → SameInput s t →
    Preserves SameFlow (checkInstruction src s i) (checkInstruction dst t i)

private theorem checked_cons {i : Instruction} (hi : CheckedOne i) (rest : Checked code) :
    Checked (i :: code) := by
  intro src dst s t c h
  simp only [checkInstructions]
  refine Preserves.bind (hi (c.restrict (by simp; grind)) h) ?_
  intro f g rel
  refine Preserves.bind (rest (c.restrict (by simp; grind)) rel.1) ?_
  intro a b eq
  exact Preserves.pure ⟨eq.1, by simp only [rel.2, eq.2]⟩

private theorem checked_block {lab : FVarId} (body : Checked code) : CheckedOne (.block lab code) := by
  intro src dst s t c h
  simp only [checkInstruction]
  have sub : ContextRel src dst code := c.restrict (by simp [rcsReadsAsObject])
  refine Preserves.bind (body (sub.nest lab h) h) ?_
  intro f g rel
  obtain ⟨u, bs⟩ := f
  obtain ⟨v, cs⟩ := g
  obtain ⟨eq, same⟩ := rel
  change bs = cs at same
  subst cs
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h eq <;> try contradiction
  · exact Preserves.pure ⟨rfl, rfl⟩
  · exact Preserves.failure
  · refine Preserves.pure ⟨?_, rfl⟩
    simp only [Bool.false_or]
    split <;> first | exact congrArg some h | rfl
  · simp only [equivalent_iff, h, eq]
    split
    · exact Preserves.pure ⟨congrArg some h, rfl⟩
    · exact Preserves.failure

private theorem checked_loop {lab : FVarId} (body : Checked code) : CheckedOne (.loop lab code) := by
  intro src dst s t c h
  simp only [checkInstruction]
  have sub : ContextRel src dst code := c.restrict (by simp [rcsReadsAsObject])
  refine Preserves.bind (body (sub.nest lab h) h) ?_
  intro f g rel
  obtain ⟨u, bs⟩ := f
  obtain ⟨v, cs⟩ := g
  obtain ⟨eq, same⟩ := rel
  change bs = cs at same
  subst cs
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp only [SameInput, reprInput, Option.map, Option.some.injEq] at h eq <;> try contradiction
  · exact Preserves.pure ⟨rfl, rfl⟩
  · exact Preserves.failure
  · refine Preserves.pure ⟨?_, rfl⟩
    dsimp only
    split <;> first | exact congrArg some h | rfl
  · simp only [equivalent_iff, h, eq]
    split
    · exact Preserves.pure ⟨congrArg some h, rfl⟩
    · exact Preserves.failure


private theorem checked_if (yes : Checked code) (no : Checked more) :
    CheckedOne (.ifElse code more) := by
  intro src dst s t c h
  simp only [checkInstruction]
  refine Preserves.bind (mapM_preserves h (fun _ _ rel => pop _ _ rel rfl)) ?_
  intro xs ys input
  have ct : ContextRel src dst code := c.restrict (by simp [rcsReadsAsObject]; grind)
  have ce : ContextRel src dst more := c.restrict (by simp [rcsReadsAsObject]; grind)
  refine Preserves.bind (yes ct input) ?_
  intro f g ht
  refine Preserves.bind (no ce input) ?_
  intro f' g' he
  refine Preserves.bind (merge ht.1 he.1 _ _) ?_
  intro u v eq
  have same : f.branches ++ f'.branches = g.branches ++ g'.branches := by rw [ht.2, he.2]
  cases xs <;> cases ys <;> cases u <;> cases v <;>
    simp only [SameInput, reprInput, Option.map, Option.some.injEq] at input eq <;> try contradiction
  · exact Preserves.pure ⟨rfl, same⟩
  · exact Preserves.failure
  · exact Preserves.pure ⟨rfl, same⟩
  · simp only [equivalent_iff, input, eq]
    split
    · exact Preserves.pure ⟨congrArg some eq, same⟩
    · exact Preserves.failure

private theorem checked_comparison (u : UInt32) {k : AbiKind}
    (word : k.valueType = .i32) (fixed : k.isObjectLike = false) (rest : Checked code) :
    Checked (.i32Const k u :: .i32Eq :: code) := by
  intro src dst s t c h
  have konst (ctx : CheckContext) (a : Option OperandStack) :
      checkInstruction ctx a (.i32Const k u) =
        .ok { fallthrough := a.map (· ++ [k]) } := by
    simp [checkInstruction, word, show (ValueType.i32 == .i32) = true from rfl,
      pure, Except.pure]
  rw [checkInstructions, checkInstructions, konst, konst]
  change Preserves SameFlow
    ((checkInstructions src (s.map (· ++ [k])) (.i32Eq :: code)) >>= fun tail =>
      .ok { fallthrough := tail.fallthrough, branches := [] ++ tail.branches })
    ((checkInstructions dst (t.map (· ++ [k])) (.i32Eq :: code)) >>= fun tail =>
      .ok { fallthrough := tail.fallthrough, branches := [] ++ tail.branches })
  rw [checkInstructions, checkInstructions]
  refine Preserves.bind (r := SameFlow) ?_ (fun _ _ eq => Preserves.pure eq)
  refine Preserves.bind (comparison word fixed h) ?_
  intro f g rel
  refine Preserves.bind (rest (c.restrict (by simp [rcsReadsAsObject])) rel.1) ?_
  intro a b eq
  exact Preserves.pure ⟨eq.1, by simp only [rel.2, eq.2]⟩

/-- All structured control flow, including unreachable code and escaping
branches, is preserved for a guarded function. -/
theorem instructions (guarded : Guarded code) (c : ContextRel src dst code) (h : SameInput s t) :
    Preserves SameFlow (checkInstructions src s code) (checkInstructions dst t code) := by
  suffices Checked code from this c h
  clear c
  induction guarded with
  | nil =>
    intro src dst s t _ rel
    rw [checkInstructions, checkInstructions]
    exact no_branches rel
  | cons ok _ ih => exact checked_cons (fun c h => ordinary_ok ok h c) ih
  | comparison a b _ ih => exact checked_comparison _ a b ih
  | block _ _ body rest => exact checked_cons (checked_block body) rest
  | loop _ _ body rest => exact checked_cons (checked_loop body) rest
  | branch _ _ _ yes no rest => exact checked_cons (checked_if yes no) rest


theorem Change.ids (a : Change f g) :
    (g.params ++ g.locals).map Prod.fst = (f.params ++ f.locals).map Prod.fst := by
  rw [Array.map_append, Array.map_append, a.params, a.names]

private theorem Change.context (a : Change f g) (m : Fir.Wasm.Module) (idx : CheckIndex)
    (ld : firstDuplicateIndexed? ((f.params ++ f.locals).map Prod.fst) = none) :
    ContextRel (validationContext idx m f) (validationContext idx m g) f.body := by
  refine ⟨rfl, rfl, a.results.symm, fun _ => rfl, ?_, ?_⟩
  · intro v k hv
    have ld' : firstDuplicateIndexed? ((g.params ++ g.locals).map Prod.fst) = none := by
      rw [a.ids, ld]
    rw [validationContext_localKind?_of_nodup idx m f ld] at hv
    simp only [validationContext, Array.toList_append] at hv
    obtain ⟨k', hv', eq, same⟩ := a.lookup hv
    refine ⟨k', ?_, (repr_eq eq).symm, fun h => (same h).symm⟩
    rw [validationContext_localKind?_of_nodup idx m g ld']
    simpa only [validationContext, Array.toList_append] using hv'
  · intro v lab hl
    cases hl

theorem Change.valid (a : Change f g) (m : Fir.Wasm.Module) (idx : CheckIndex)
    (guarded : Guarded f.body) (valid : validateFunctionWithIndex idx m f = .ok ()) :
    validateFunctionWithIndex idx m g = .ok () := by
  unfold validateFunctionWithIndex at valid ⊢
  simp only [Bind.bind, Except.bind] at valid ⊢
  rw [a.ids, a.body, a.results]
  cases ld : firstDuplicateIndexed? ((f.params ++ f.locals).map Prod.fst) with
  | some _ => rw [ld] at valid; simp [throw, throwThe, MonadExceptOf.throw] at valid
  | none =>
    rw [ld] at valid
    dsimp only at valid ⊢
    cases labs : firstDuplicateIndexed? (collectLabels f.body).toArray with
    | some _ => simp [labs, throw, throwThe, MonadExceptOf.throw] at valid
    | none =>
      rw [labs] at valid
      dsimp only at valid ⊢
      cases ck : checkInstructions (validationContext idx m f) (some []) f.body with
      | error _ => simp [ck] at valid
      | ok fl =>
        obtain ⟨fl', ck', fall, br⟩ := instructions guarded (a.context m idx ld) rfl fl ck
        simp only [ck, br, stack_iff] at valid
        simp only [ck', a.name, stack_iff]
        cases fs : fl.fallthrough <;> cases ft : fl'.fallthrough <;>
          simp only [reprInput, fs, ft, Option.map, Option.some.injEq] at fall <;> try contradiction
        · rw [fs] at valid; exact valid
        · rw [fs] at valid
          simp only [fall] at valid ⊢
          cases b : fl'.branches.head? <;> rw [b] at valid <;>
            simp [throw, throwThe, MonadExceptOf.throw] at valid ⊢
          split at valid <;> simp_all only [↓reduceIte, reduceCtorEq]

theorem validated (rws : Array ResidentCallSite.Rewrite) (fn : Function)
    (m : Fir.Wasm.Module) (idx : CheckIndex) (ready : Ready rws fn)
    (valid : validateFunctionWithIndex idx m fn = .ok ()) :
    validateFunctionWithIndex idx m (ResidentCallSite.refineFunctionLocals rws fn) = .ok () := by
  rcases ready with idle | (guarded | precise)
  · rw [inactive rws fn idle]; exact valid
  · exact (change rws fn).valid m idx guarded valid
  · rw [(change rws fn).fixed precise]; exact valid


def applyToModule (rws : Array ResidentCallSite.Rewrite) (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  {m with functions := m.functions.map (ResidentCallSite.refineFunctionLocals rws)}

variable (rws : Array ResidentCallSite.Rewrite) (m : Fir.Wasm.Module)

theorem names : (applyToModule rws m).functions.map (·.name) = m.functions.map (·.name) := by
  simp only [applyToModule, Array.map_map, Function.comp_def, (change rws _).name]

theorem signature (target : CallTarget) :
    (applyToModule rws m).callSignature? target = m.callSignature? target := by
  cases target with
  | runtime _ => rfl
  | declaration n =>
    simp only [Module.callSignature?, applyToModule, Array.find?_map, Option.map_map,
      Function.comp_def, (change rws _).name, (change rws _).signature]

theorem cacheKinds : (applyToModule rws m).cacheGlobalKinds = m.cacheGlobalKinds := by
  simp only [Module.cacheGlobalKinds, signature, show (applyToModule rws m).initializers =
    m.initializers from rfl]

theorem cacheValid :
    (applyToModule rws m).lazyCacheInitializersValid = m.lazyCacheInitializersValid := by
  simp only [Module.lazyCacheInitializersValid, signature, show (applyToModule rws m).initializers =
    m.initializers from rfl]

theorem index : (applyToModule rws m).checkIndex = m.checkIndex := by
  simp only [Module.checkIndex, Module.globalKinds, cacheKinds]
  simp only [applyToModule, Array.foldl_map, (change rws _).name, (change rws _).signature]
  simp only [Array.size_map]

theorem runtime : collectRuntimeOps (applyToModule rws m).functions =
    collectRuntimeOps m.functions := by
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, applyToModule, Array.foldl_map,
    (change rws _).body]
  simp only [Array.size_map]

theorem module_valid (valid : validateModule m = .ok ())
    (ready : ∀ fn ∈ m.functions.toList, Ready rws fn) :
    validateModule (applyToModule rws m) = .ok () := by
  refine validateModule_replaceFunctions m _ valid (names rws m) (runtime rws m)
    (index rws m) (cacheValid rws m) ?_
  intro fn hfn
  rw [Array.toList_map] at hfn
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  exact validated rws f m m.checkIndex (ready f hf)
    (validateFunction_ok_of_validateModule m f valid hf)

/-- Neither the caller name nor its initializer dependencies have changed. -/
theorem backed (cache : CacheGlobalsBacked m) : CacheGlobalsBacked (applyToModule rws m) := by
  intro fn hfn
  obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hfn
  have move (n : Name) (calls : List Name) (xs : List Instruction) :
      CacheGlobalIndicesBackedInInstrs m n calls xs →
      CacheGlobalIndicesBackedInInstrs (applyToModule rws m) n calls xs := by
    induction sz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ s ih =>
      subst sz
      cases xs with
      | nil => simp [CacheGlobalIndicesBackedInInstrs]
      | cons i xs =>
        intro h
        unfold CacheGlobalIndicesBackedInInstrs at h ⊢
        refine ⟨?_, ih (sizeOf xs) (by simp +arith) xs rfl h.2⟩
        cases i with
        | block _ b | loop _ b => exact ih _ (by simp +arith) b rfl h.1
        | ifElse t e => exact ⟨ih _ (by simp +arith) t rfl h.1.1, ih _ (by simp +arith) e rfl h.1.2⟩
        | _ => exact h.1
  simp only [functionCalls, (change rws f).name, (change rws f).body]
  exact move _ _ _ (cache f hf)

end NumericRefinement

end Fir.Compiler.LinkCoverageGeneral
