module

public import FirTalos.Binary.DecrementStatic
import all FirTalos.TailCallRefinementSim

/-!
# Leaving out decrements: adapted code

`pass g` is what the linker does: `g` makes kinds of locals more precise, and then
checked decrements are left out by these kinds. `body_code`
relates the adapted body of a function before and after.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit.ResidentRelease FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementInstructions)
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim

/-- The locals of a function, parameters first. The position is the index in Wasm. -/
def slots (f : Function) : LocalKinds := f.params.toList ++ f.locals.toList

/-- The kind of the local with this index. -/
def kindAt (f : Function) (i : Nat) : Option AbiKind := (slots f)[i]?.map Prod.snd

/-- `g` is `f` with other kinds of locals, but the same Wasm types. -/
structure Refined (f g : Function) : Prop where
  name : g.name = f.name
  params : g.params = f.params
  results : g.results = f.results
  body : g.body = f.body
  locals : g.locals.toList.map (fun x => (x.1, x.2.valueType)) = f.locals.toList.map fun x => (x.1, x.2.valueType)

theorem Refined.refl (f : Function) : Refined f f := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first passes of the linker. -/
def pass (g : Function → Function) (m : Module) : Module :=
  specializeCheckedDecrements { m with functions := m.functions.map g }

/-- The rules in function `f`, which has the refined kinds. A call keeps its target,
and the target gives both indices. -/
def rules (m m' : Module) (f : Function) : Rules where
  call k k' := ∃ target, callIndex? m target = some k ∧ callIndex? m' target = some k'
  drop i k := kindAt f i = some .tagged ∧ ∃ a o, callIndex? m (checked a o) = some k

/-! ## Adapted code -/

theorem kind_of_index {l : LocalKinds} {v : Lean.FVarId} {i : Nat} (h : findFVar? l v = some i) :
    l[i]?.map Prod.snd = findLocalKind? l v := by
  induction l generalizing i with
  | nil => cases h
  | cons x l ih =>
    simp only [findFVar?] at h
    simp only [findLocalKind?]
    split at h
    · rename_i eq
      cases h
      simp [eq]
    · rename_i ne
      cases found : findFVar? l v with
      | none => rw [found] at h; cases h
      | some j =>
        rw [found] at h
        cases h
        simpa [ne] using ih found

theorem index_of_names {α β : Type} {l : List (Lean.FVarId × α)} {l' : List (Lean.FVarId × β)}
    (h : l.map Prod.fst = l'.map Prod.fst) (v : Lean.FVarId) : findFVar? l v = findFVar? l' v := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => cases h
  | cons x l ih => cases l' with
    | nil => cases h
    | cons y l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [findFVar?, h.1, ih h.2]

theorem adapt_cons {m : Module} {f : Function} {labels : LabelContext} {i : Instruction} {p : List Instruction}
    {ws : Wasm.Program} (h : FirTalos.instructions m f labels (i :: p) = .ok ws) :
    ∃ w rest, ws = w :: rest ∧ FirTalos.instruction m f labels i = .ok w ∧
      FirTalos.instructions m f labels p = .ok rest := by
  rw [FirTalos.instructions] at h
  cases a : FirTalos.instruction m f labels i with
  | error e => simp only [a, bind, Except.bind] at h; cases h
  | ok w =>
    cases b : FirTalos.instructions m f labels p with
    | error e => simp only [a, b, bind, Except.bind] at h; cases h
    | ok rest =>
      simp only [a, b, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact ⟨w, rest, rfl, rfl, rfl⟩

theorem adapt_nil {m : Module} {f : Function} {labels : LabelContext} {ws : Wasm.Program}
    (h : FirTalos.instructions m f labels [] = .ok ws) : ws = [] := by
  rw [FirTalos.instructions] at h
  cases h
  rfl

theorem adapt_get {m : Module} {f : Function} {labels : LabelContext} {v : Lean.FVarId} {w : Wasm.Instruction}
    (h : FirTalos.instruction m f labels (.localGet v) = .ok w) : ∃ i, findFVar? (slots f) v = some i ∧ w = .localGet i := by
  simp only [FirTalos.instruction, pure, Except.pure] at h
  split at h
  · rename_i i found
    cases h
    exact ⟨i, found, rfl⟩
  · cases h

theorem adapt_getObject {m : Module} {f : Function} {labels : LabelContext} {v : Lean.FVarId} {w : Wasm.Instruction}
    (h : FirTalos.instruction m f labels (.localGetObject v) = .ok w) : ∃ i, findFVar? (slots f) v = some i ∧ w = .localGet i := by
  simp only [FirTalos.instruction, pure, Except.pure] at h
  split at h
  · rename_i i found
    cases h
    exact ⟨i, found, rfl⟩
  · cases h

theorem adapt_set {m : Module} {f : Function} {labels : LabelContext} {v : Lean.FVarId} {w : Wasm.Instruction}
    (h : FirTalos.instruction m f labels (.localSet v) = .ok w) : ∃ i, findFVar? (slots f) v = some i ∧ w = .localSet i := by
  simp only [FirTalos.instruction, pure, Except.pure] at h
  split at h
  · rename_i i found
    cases h
    exact ⟨i, found, rfl⟩
  · cases h

theorem adapt_br {m : Module} {f : Function} {labels : LabelContext} {b : Lean.FVarId} {w : Wasm.Instruction}
    (h : FirTalos.instruction m f labels (.br b) = .ok w) : ∃ i, findLabel? labels b = some i ∧ w = .br i := by
  simp only [FirTalos.instruction, pure, Except.pure] at h
  split at h
  · rename_i i found
    cases h
    exact ⟨i, found, rfl⟩
  · cases h

theorem adapt_call {m : Module} {f : Function} {labels : LabelContext} {t : CallTarget} {w : Wasm.Instruction}
    (h : FirTalos.instruction m f labels (.call t) = .ok w) : ∃ i, callIndex? m t = some i ∧ w = .call i := by
  simp only [FirTalos.instruction, pure, Except.pure] at h
  split at h
  · rename_i i found
    cases h
    exact ⟨i, found, rfl⟩
  · cases h

theorem adapt_block {m : Module} {f : Function} {labels : LabelContext} {b : Lean.FVarId} {p : List Instruction}
    {w : Wasm.Instruction} (h : FirTalos.instruction m f labels (.block b p) = .ok w) :
    ∃ q, FirTalos.instructions m f (some b :: labels) p = .ok q ∧ w = .block 0 0 q := by
  simp only [FirTalos.instruction, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i q inner; cases h; exact ⟨q, inner, rfl⟩

theorem adapt_loop {m : Module} {f : Function} {labels : LabelContext} {b : Lean.FVarId} {p : List Instruction}
    {w : Wasm.Instruction} (h : FirTalos.instruction m f labels (.loop b p) = .ok w) :
    ∃ q, FirTalos.instructions m f (some b :: labels) p = .ok q ∧ w = .loop 0 0 q := by
  simp only [FirTalos.instruction, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i q inner; cases h; exact ⟨q, inner, rfl⟩

theorem adapt_if {m : Module} {f : Function} {labels : LabelContext} {p p' : List Instruction}
    {w : Wasm.Instruction} (h : FirTalos.instruction m f labels (.ifElse p p') = .ok w) :
    ∃ q q', FirTalos.instructions m f (none :: labels) p = .ok q ∧
      FirTalos.instructions m f (none :: labels) p' = .ok q' ∧ w = .iff 0 0 q q' := by
  simp only [FirTalos.instruction, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i q inner
  split at h
  · cases h
  rename_i q' inner'
  cases h
  exact ⟨q, q', inner, inner', rfl⟩

/-- An instruction that has no code inside and is not a call stays the same. -/
theorem adapt_keep {m m' : Module} {f f' : Function} {labels : LabelContext} {i : Instruction} {w w' : Wasm.Instruction}
    (names : ∀ v, findFVar? (slots f) v = findFVar? (slots f') v) (flat : ¬ Nested i)
    (nocall : ∀ t, i ≠ .call t) (h : FirTalos.instruction m f labels i = .ok w)
    (h' : FirTalos.instruction m' f' labels i = .ok w') : w' = w ∧ (Flat w ∨ Stops w) := by
  cases i
  case call => exact absurd rfl (nocall _)
  case localGet v =>
    obtain ⟨i, a, rfl⟩ := adapt_get h
    obtain ⟨i', a', rfl⟩ := adapt_get h'
    rw [← names, a] at a'
    cases a'
    exact ⟨rfl, .inl trivial⟩
  case localGetObject v =>
    obtain ⟨i, a, rfl⟩ := adapt_getObject h
    obtain ⟨i', a', rfl⟩ := adapt_getObject h'
    rw [← names, a] at a'
    cases a'
    exact ⟨rfl, .inl trivial⟩
  case localSet v =>
    obtain ⟨i, a, rfl⟩ := adapt_set h
    obtain ⟨i', a', rfl⟩ := adapt_set h'
    rw [← names, a] at a'
    cases a'
    exact ⟨rfl, .inl trivial⟩
  case br b =>
    obtain ⟨i, a, rfl⟩ := adapt_br h
    obtain ⟨i', a', rfl⟩ := adapt_br h'
    rw [a] at a'
    cases a'
    exact ⟨rfl, .inr trivial⟩
  all_goals first
    | exact absurd trivial flat
    | (simp only [FirTalos.instruction, pure, Except.pure] at h h'
       cases h; cases h'; first | exact ⟨rfl, .inl trivial⟩ | exact ⟨rfl, .inr trivial⟩)

/-- Control never passes these instructions. -/
def Leaves : Instruction → Prop
  | .ret | .unreachable | .br _ => True
  | _ => False

theorem adapt_leaves {m : Module} {f : Function} {labels : LabelContext} {i : Instruction} {w : Wasm.Instruction}
    (h : FirTalos.instruction m f labels i = .ok w) (leaves : Leaves i) : Stops w := by
  cases i <;> try exact absurd leaves id
  case br b =>
    obtain ⟨_, _, rfl⟩ := adapt_br h
    trivial
  all_goals
    simp only [FirTalos.instruction, pure, Except.pure] at h
    cases h
    trivial

theorem last_cons {α : Type} {x y : α} {l : List α} (h : (x :: l).getLast? = some y) :
    (l = [] ∧ x = y) ∨ l.getLast? = some y := by
  cases l with
  | nil => simp at h; exact .inl ⟨rfl, h⟩
  | cons z l => exact .inr (by simpa using h)

/-- The code of a function and what may follow it. If the new code ends with an
instruction that control never passes, then anything may follow. -/
theorem Spec.code {m m' : Module} {f f₁ f' : Function} {p q : List Instruction}
    (names : ∀ v, findFVar? (slots f) v = findFVar? (slots f') v)
    (names₁ : ∀ v, findFVar? (slots f) v = findFVar? (slots f₁) v)
    (h : Spec (slots f₁) p q) :
    ∀ {labels : LabelContext} {ws ws' : Wasm.Program}, FirTalos.instructions m f labels p = .ok ws →
      FirTalos.instructions m' f' labels q = .ok ws' →
      (∀ t t', Code (rules m m' f₁) t t' → Code (rules m m' f₁) (ws ++ t) (ws' ++ t')) ∧
      ∀ i, q.getLast? = some i → Leaves i → ∀ t t', Code (rules m m' f₁) (ws ++ t) (ws' ++ t') := by
  induction h with
  | nil =>
    intro labels ws ws' h h'
    rw [adapt_nil h, adapt_nil h']
    exact ⟨fun _ _ t => t, fun _ e => by cases e⟩
  | drop kind _ ih =>
    intro labels ws ws' h h'
    obtain ⟨_, _, rfl, get, h1⟩ := adapt_cons h
    obtain ⟨_, _, rfl, call, h2⟩ := adapt_cons h1
    obtain ⟨i, index, rfl⟩ := adapt_get get
    obtain ⟨k, target, rfl⟩ := adapt_call call
    obtain ⟨one, two⟩ := ih h2 h'
    have d : (rules m m' f₁).drop i k :=
      ⟨by rw [kindAt, kind_of_index ((names₁ _).symm.trans index), kind], _, _, target⟩
    exact ⟨fun t t' c => .drop d (one t t' c), fun i e s t t' => .drop d (two i e s t t')⟩
  | @keep i p q flat _ ih =>
    intro labels ws ws' h h'
    obtain ⟨w, _, rfl, one, h1⟩ := adapt_cons h
    obtain ⟨w', _, rfl, one', h1'⟩ := adapt_cons h'
    obtain ⟨rest, last⟩ := ih h1 h1'
    by_cases call : ∃ t, i = .call t
    · obtain ⟨t, rfl⟩ := call
      obtain ⟨k, target, rfl⟩ := adapt_call one
      obtain ⟨k', target', rfl⟩ := adapt_call one'
      have c : (rules m m' f₁).call k k' := ⟨t, target, target'⟩
      refine ⟨fun t t' x => .call c (rest t t' x), fun j e s t t' => .call c ?_⟩
      obtain ⟨_, rfl⟩ | e := last_cons e
      · exact absurd s id
      · exact last j e s t t'
    · obtain ⟨rfl, plain⟩ := adapt_keep names flat (fun t e => call ⟨t, e⟩) one one'
      constructor
      · intro t t' x
        obtain a | a := plain
        · exact .plain a (rest t t' x)
        · exact .stop a
      · intro j e s t t'
        obtain ⟨_, rfl⟩ | e := last_cons e
        · exact .stop (adapt_leaves one s)
        · obtain a | a := plain
          · exact .plain a (last j e s t t')
          · exact .stop a
  | block _ _ inner ih =>
    intro labels ws ws' h h'
    obtain ⟨w, _, rfl, one, h1⟩ := adapt_cons h
    obtain ⟨w', _, rfl, one', h1'⟩ := adapt_cons h'
    obtain ⟨c, x, rfl⟩ := adapt_block one
    obtain ⟨c', x', rfl⟩ := adapt_block one'
    obtain ⟨rest, last⟩ := ih h1 h1'
    have body := (inner x x').1 [] [] .nil
    rw [List.append_nil, List.append_nil] at body
    refine ⟨fun t t' x => .block body (rest t t' x), fun j e s t t' => .block body ?_⟩
    obtain ⟨_, rfl⟩ | e := last_cons e
    · exact absurd s id
    · exact last j e s t t'
  | loop _ _ inner ih =>
    intro labels ws ws' h h'
    obtain ⟨w, _, rfl, one, h1⟩ := adapt_cons h
    obtain ⟨w', _, rfl, one', h1'⟩ := adapt_cons h'
    obtain ⟨c, x, rfl⟩ := adapt_loop one
    obtain ⟨c', x', rfl⟩ := adapt_loop one'
    obtain ⟨rest, last⟩ := ih h1 h1'
    have body := (inner x x').1 [] [] .nil
    rw [List.append_nil, List.append_nil] at body
    refine ⟨fun t t' x => .loop body (rest t t' x), fun j e s t t' => .loop body ?_⟩
    obtain ⟨_, rfl⟩ | e := last_cons e
    · exact absurd s id
    · exact last j e s t t'
  | ifElse _ _ _ left right ih =>
    intro labels ws ws' h h'
    obtain ⟨w, _, rfl, one, h1⟩ := adapt_cons h
    obtain ⟨w', _, rfl, one', h1'⟩ := adapt_cons h'
    obtain ⟨c, d, x, y, rfl⟩ := adapt_if one
    obtain ⟨c', d', x', y', rfl⟩ := adapt_if one'
    obtain ⟨rest, last⟩ := ih h1 h1'
    have yes := (left x x').1 [] [] .nil
    have no := (right y y').1 [] [] .nil
    rw [List.append_nil, List.append_nil] at yes no
    refine ⟨fun t t' x => .iff yes no (rest t t' x), fun j e s t t' => .iff yes no ?_⟩
    obtain ⟨_, rfl⟩ | e := last_cons e
    · exact absurd s id
    · exact last j e s t t'

theorem last_leaves {l : LocalKinds} {p q : List Instruction} (h : Spec l p q) {i : Instruction}
    (last : p.getLast? = some i) (leaves : Leaves i) : q.getLast? = some i := by
  induction h with
  | nil => cases last
  | drop _ h ih =>
    obtain ⟨_, rfl⟩ | last := last_cons last
    · exact absurd leaves id
    obtain ⟨_, rfl⟩ | last := last_cons last
    · exact absurd leaves id
    simp only [List.getLast?_cons, ih last, Option.getD_some]
  | @keep i p q _ h ih =>
    obtain ⟨rfl, rfl⟩ | last := last_cons last
    · cases h
      rfl
    simp only [List.getLast?_cons, ih last, Option.getD_some]
  | block _ h _ ih | loop _ h _ ih | ifElse _ _ h _ _ ih =>
    obtain ⟨_, rfl⟩ | last := last_cons last
    · exact absurd leaves id
    simp only [List.getLast?_cons, ih last, Option.getD_some]

/-- The adapter ends code that control never passes with `unreachable`, unless its
last instruction says so already. -/
theorem terminal_eq {m : Module} {f : Function} (valid : validateFunction m f = .ok ()) :
    ∃ c x, checkInstructions c (some []) f.body = .ok x ∧ functionTerminal m f =
      if x.fallthrough.isNone then
        match f.body.getLast? with
        | some .ret | some .unreachable | some (.br _) => []
        | _ => [.unreachable]
      else [] := by
  obtain ⟨x, checked⟩ := checkInstructions_ok_of_validateFunction m f valid
  have nodup := localNamesNodup_of_validateFunction m f valid
  have eq := checkInstructions_unindexed_eq_indexed m f nodup [] (some []) f.body
  refine ⟨_, x, checked, ?_⟩
  unfold functionTerminal
  dsimp only
  rw [eq]
  change (match checkInstructions (validationContext m.checkIndex m f) (some []) f.body with
    | .ok fl => if fl.fallthrough.isNone then _ else [] | .error _ => []) = _
  rw [checked]
  rfl

theorem terminal_open {p : List Instruction} (h : ∀ i, p.getLast? = some i → ¬ Leaves i) :
    (match p.getLast? with
      | some .ret | some .unreachable | some (.br _) => ([] : Wasm.Program)
      | _ => [.unreachable]) = [.unreachable] := by
  split
  · next e => exact absurd trivial (h _ e)
  · next e => exact absurd trivial (h _ e)
  · next e => exact absurd trivial (h _ e)
  · rfl

/-- The adapted bodies are related. -/
theorem body_code {m m' : Module} {f f₁ f' : Function} {ws ws' : Wasm.Program}
    (names : ∀ v, findFVar? (slots f) v = findFVar? (slots f') v)
    (names₁ : ∀ v, findFVar? (slots f) v = findFVar? (slots f₁) v)
    (spec : Spec (slots f₁) f.body f'.body)
    (valid : validateFunction m f = .ok ()) (valid' : validateFunction m' f' = .ok ())
    (h : FirTalos.instructions m f [] f.body = .ok ws)
    (h' : FirTalos.instructions m' f' [] f'.body = .ok ws') :
    Code (rules m m' f₁) (ws ++ functionTerminal m f) (ws' ++ functionTerminal m' f') := by
  obtain ⟨rest, last⟩ := spec.code names names₁ h h'
  obtain ⟨c, x, check, term⟩ := terminal_eq valid
  obtain ⟨c', x', check', term'⟩ := terminal_eq valid'
  have live := (spec.flow rfl check check').1
  by_cases leaves : ∃ i, f'.body.getLast? = some i ∧ Leaves i
  · obtain ⟨i, e, l⟩ := leaves
    exact last i e l _ _
  refine rest _ _ ?_
  rw [term, term']
  cases e : x.fallthrough with
  | some _ =>
    have : x'.fallthrough.isNone = false := by rw [e] at live; simpa using live.symm
    simp only [this]
    exact .nil
  | none =>
    have : x'.fallthrough.isNone = true := by rw [e] at live; simpa using live.symm
    simp only [this, Option.isNone_none, ite_true]
    rw [terminal_open fun i e l => leaves ⟨i, last_leaves spec e l, l⟩, terminal_open fun i e l => leaves ⟨i, e, l⟩]
    exact .stop trivial

end FirTalos.DecrementPass
