module

public import FirTalos.Binary.DecrementLive
import all Fir.Wasm.Validate

/-!
# The analysis gives good code

`good_code`: if each local without a declared shape was refined by a rule that
matches all its assignments, then the adapted code is `Good`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit
open Lean (FVarId)
open Fir.Wasm.Emit.ResidentCallSite (occurrenceCount refinedResultLocals assignedLocals
  callArgumentsMatch writesLocal positiveNaturalLiteral literalFactAt hasFact factConditionAt)
open Fir.Wasm.Emit.ResidentCallSite (LocalFacts)

/-! ## Adapted code -/

theorem adapt_plain {m : Module} {f : Function} {labels : LabelContext} {i : Instruction} {w : Wasm.Instruction}
    (flat : ¬ Nested i) (nocall : ∀ t, i ≠ .call t) (noset : ∀ x, i ≠ .localSet x)
    (h : FirTalos.instruction m f labels i = .ok w) :
    (Flat w ∧ ∀ j, w ≠ .localSet j) ∨ (∃ l, w = .br l) ∨ w = .ret := by
  cases i
  case call => exact absurd rfl (nocall _)
  case localSet => exact absurd rfl (noset _)
  case localGet v => obtain ⟨i, _, rfl⟩ := adapt_get h; exact .inl ⟨trivial, fun _ h => nomatch h⟩
  case localGetObject v => obtain ⟨i, _, rfl⟩ := adapt_getObject h; exact .inl ⟨trivial, fun _ h => nomatch h⟩
  case br b => obtain ⟨i, _, rfl⟩ := adapt_br h; exact .inr (.inl ⟨_, rfl⟩)
  all_goals first
    | exact absurd trivial flat
    | (simp only [FirTalos.instruction, pure, Except.pure] at h
       cases h; first | exact .inl ⟨trivial, fun _ h => nomatch h⟩ | exact .inr (.inr rfl))

theorem fvar_eq {x y : FVarId} (h : (x.name == y.name) = true) : x = y := by
  cases x; cases y; exact congrArg FVarId.mk (beq_iff_eq.mp h)

theorem index_inj {α : Type} {l : List (FVarId × α)} {x y : FVarId} {i : Nat} (a : findFVar? l x = some i)
    (b : findFVar? l y = some i) : x = y := by
  induction l generalizing i with
  | nil => cases a
  | cons z l ih =>
    simp only [findFVar?] at a b
    split at a <;> split at b
    · next p q => exact (fvar_eq p).symm.trans (fvar_eq q)
    · cases a; cases h : findFVar? l y <;> rw [h] at b <;> cases b
    · cases b; cases h : findFVar? l x <;> rw [h] at a <;> cases a
    · cases p : findFVar? l x <;> rw [p] at a <;> cases a
      cases q : findFVar? l y <;> rw [q] at b <;> cases b
      exact ih p q

theorem index_mem {α : Type} {l : List (FVarId × α)} {x : FVarId} {i : Nat} (a : findFVar? l x = some i) :
    x ∈ l.map Prod.fst := by
  induction l generalizing i with
  | nil => cases a
  | cons z l ih =>
    simp only [findFVar?] at a
    split at a
    · next p => rw [← fvar_eq p]; exact List.mem_cons_self
    · cases h : findFVar? l x <;> rw [h] at a <;> cases a
      exact List.mem_cons_of_mem _ (ih h)

/-- Reads of arguments. -/
theorem adapt_gets {m : Module} {f : Function} {labels : LabelContext} (as : List FVarId) {p : List Instruction}
    {ws : Wasm.Program} (h : FirTalos.instructions m f labels (as.map Instruction.localGet ++ p) = .ok ws) :
    ∃ (is : List Nat) (rest : Wasm.Program), as.map (findFVar? (slots f)) = is.map some ∧ ws = is.map Wasm.Instruction.localGet ++ rest ∧
      FirTalos.instructions m f labels p = .ok rest := by
  induction as generalizing ws with
  | nil => exact ⟨[], ws, rfl, rfl, h⟩
  | cons a as ih =>
    obtain ⟨w, _, rfl, one, h1⟩ := adapt_cons h
    obtain ⟨i, at_, rfl⟩ := adapt_get one
    obtain ⟨is, rest, e, rfl, h2⟩ := ih h1
    exact ⟨i :: is, rest, by simp [at_, e], rfl, h2⟩

section

variable {σ : Type} {m : Module} {f : Function} {mod : Wasm.Module} {env : Wasm.HostEnv σ} {I : Wasm.Store σ → Prop}
  {φ : Nat → Option Shape} {d : Nat → Prop} {U : FVarId → Prop}
  {Pick : FVarId → LocalKinds → LocalFacts → CallTarget → ResidentCallSite.ConditionalResultRefinement → Prop}

/-- What the rules of the registry must give. `U` are the locals whose writes
need no justification. -/
structure Justified (m : Module) (f : Function) (mod : Wasm.Module) (env : Wasm.HostEnv σ) (I : Wasm.Store σ → Prop)
    (φ : Nat → Option Shape) (d : Nat → Prop) (U : FVarId → Prop)
    (Pick : FVarId → LocalKinds → LocalFacts → CallTarget → ResidentCallSite.ConditionalResultRefinement → Prop) :
    Prop where
  free : ∀ {x i}, findFVar? (slots f) x = some i → U x → φ i = none ∨ d i
  pick : ∀ {x i}, findFVar? (slots f) x = some i → ¬ U x → ∃ L F t r, Pick x L F t r
  named : ∀ {x L F t r}, Pick x L F t r → ∃ name, t = .declaration name
  literal : ∀ {i labels w}, positiveNaturalLiteral i = true → FirTalos.instruction m f labels i = .ok w →
    Literal mod env I w
  group : ∀ {x L F t r} {p : List Instruction} {s : Nat} {as : List FVarId} {is K : List Nat} {k i : Nat}, Pick x L F t r →
    (∃ ctx out done, Sees m f ctx ∧ At ctx out done p s) →
    p[s + r.argumentKinds.size]? = some (.call t) → p[s + r.argumentKinds.size + 1]? = some (.localSet x) →
    as.length = r.argumentKinds.size →
    (∀ (j : Nat) a, as[j]? = some a → p[s + j]? = some (.localGet a) ∧ ArgOk L F r p s j a) →
    as.map (findFVar? (slots f)) = is.map some →
    (∀ (j : Nat) a i, as[j]? = some a → findFVar? (slots f) a = some i → lit p (s + j) a = true → i ∈ K) →
    callIndex? m t = some k → findFVar? (slots f) x = some i → Group mod env I φ K is k i

/-- The locals that hold a literal at this position. -/
def litAt (f : Function) (p : List Instruction) (n : Nat) : List Nat :=
  ((slots f).map Prod.fst).filterMap fun a => if lit p n a then findFVar? (slots f) a else none

theorem mem_litAt {p : List Instruction} {n i : Nat} :
    i ∈ litAt f p n ↔ ∃ a, findFVar? (slots f) a = some i ∧ lit p n a = true := by
  simp only [litAt, List.mem_filterMap]
  constructor
  · rintro ⟨a, _, h⟩
    split at h
    · exact ⟨a, h, ‹_›⟩
    · cases h
  · rintro ⟨a, h, l⟩
    exact ⟨a, index_mem h, by rw [ite_eq_left l]; exact h⟩

/-- A stretch of code, from position `s` to the write at `e`, that must be taken at once. -/
inductive Piece (Pick : FVarId → LocalKinds → LocalFacts → CallTarget → ResidentCallSite.ConditionalResultRefinement → Prop)
    (p : List Instruction) : Nat → Nat → Prop
  | group {x : FVarId} {L : LocalKinds} {F : LocalFacts} {t : CallTarget}
      {r : ResidentCallSite.ConditionalResultRefinement} {s : Nat} {as : List FVarId} : Pick x L F t r →
      p[s + r.argumentKinds.size]? = some (.call t) → p[s + r.argumentKinds.size + 1]? = some (.localSet x) →
      as.length = r.argumentKinds.size →
      (∀ (j : Nat) a, as[j]? = some a → p[s + j]? = some (.localGet a) ∧ ArgOk L F r p s j a) →
      Piece Pick p s (s + r.argumentKinds.size + 1)
  | literal {s : Nat} {i : Instruction} {x : FVarId} : p[s]? = some i → positiveNaturalLiteral i = true →
      p[s + 1]? = some (.localSet x) → Piece Pick p s (s + 1)

/-- No write is inside a piece. -/
theorem Piece.no_set {p : List Instruction} {s e n : Nat} {x : FVarId} (h : Piece Pick p s e)
    (set : p[n]? = some (.localSet x)) (a : s ≤ n) (b : n < e) : False := by
  cases h with
  | @group y L F t r _ as pick call set' len gets =>
    by_cases eq : n = s + r.argumentKinds.size
    · subst eq; rw [set] at call; cases call
    · have low : n - s < as.length := by omega
      have := (gets (n - s) _ (List.getElem?_eq_getElem low)).1
      rw [show s + (n - s) = n by omega, set] at this
      cases this
  | literal at_ lit _ =>
    obtain rfl : n = s := by omega
    rw [set] at at_
    cases at_
    cases lit

/-- Reading this position does not start in the middle of a piece. -/
def Landing (Pick : FVarId → LocalKinds → LocalFacts → CallTarget → ResidentCallSite.ConditionalResultRefinement → Prop)
    (p : List Instruction) (n : Nat) : Prop := ∀ s e, Piece Pick p s e → s < n → n ≤ e → False

theorem landing_after {p : List Instruction} {n : Nat} {x : FVarId} (set : p[n]? = some (.localSet x)) :
    Landing Pick p (n + 1) := fun _ _ h a b => h.no_set set (by omega) (by omega)

/-- The write of a local that needs a justification ends a piece. -/
theorem set_piece {p : List Instruction} (R : Justified m f mod env I φ d U Pick)
    (counts : ∀ {x L F t r}, Pick x L F t r → hits t L F r p x = writes p x) {n i : Nat} {x : FVarId}
    (set : p[n]? = some (.localSet x)) (index : findFVar? (slots f) x = some i) (need : ¬ U x) :
    ∃ s c t name, Piece Pick p s n ∧ s < n ∧ n = c + 1 ∧ p[c]? = some (.call t) ∧ t = .declaration name := by
  obtain ⟨L, F, t, r, pick⟩ := R.pick index need
  obtain ⟨name, named⟩ := R.named pick
  obtain ⟨c, rfl, call, args⟩ := equal_set named (counts pick) set
  obtain ⟨s, as, rfl, len, gets⟩ := match_gets args
  exact ⟨s, _, t, name, .group pick call set len gets, by omega, rfl, call, named⟩

theorem lit_gets {p : List Instruction} {s : Nat} {a : FVarId} (as : List FVarId)
    (h : ∀ (j : Nat) b, as[j]? = some b → p[s + j]? = some (.localGet b)) (n : Nat) (low : n ≤ as.length)
    (l : lit p (s + n) a = true) : lit p s a = true := by
  induction n with
  | zero => exact l
  | succ n ih =>
    have at_ := h n _ (List.getElem?_eq_getElem (by omega))
    exact ih (by omega) (lit_quiet at_ l fun _ e => nomatch e).2

/-- Only a jump is adapted to a jump. -/
theorem br_only {labels : LabelContext} {i : Instruction} {l : Nat} (no : ∀ b, i ≠ .br b) :
    FirTalos.instruction m f labels i ≠ .ok (.br l) := by
  intro h
  cases i
  case br b => exact no b rfl
  case localGet => obtain ⟨_, _, e⟩ := adapt_get h; cases e
  case localGetObject => obtain ⟨_, _, e⟩ := adapt_getObject h; cases e
  case localSet => obtain ⟨_, _, e⟩ := adapt_set h; cases e
  case call => obtain ⟨_, _, e⟩ := adapt_call h; cases e
  case block => obtain ⟨_, _, e⟩ := adapt_block h; cases e
  case loop => obtain ⟨_, _, e⟩ := adapt_loop h; cases e
  case ifElse => obtain ⟨_, _, _, _, e⟩ := adapt_if h; cases e
  all_goals simp only [FirTalos.instruction, pure, Except.pure] at h; cases h

theorem good_code (R : Justified m f mod env I φ d U Pick) (p : List Instruction)
    {ctx : CheckContext} {out : List FVarId} {done : Bool} (sees : Sees m f ctx) (live : At ctx out done p 0)
    (counts : ∀ {x L F t r}, Pick x L F t r → hits t L F r p x = writes p x) (A : List Nat)
    (kept : ∀ i ∈ A, ∃ a, findFVar? (slots f) a = some i ∧ ∀ e ∈ p, writesLocal a e = false)
    {labels : LabelContext} {ws tail : Wasm.Program} (h : FirTalos.instructions m f labels p = .ok ws)
    {B : Nat → Prop} {fin : Prop} (jumps : Jumps labels out B)
    (last : done = true → ∀ K, Good mod env I φ d B fin A K tail) : Good mod env I φ d B fin A [] (ws ++ tail) := by
  have outside : ∀ {n i : Nat} {x : FVarId}, p[n]? = some (.localSet x) → findFVar? (slots f) x = some i → i ∉ A := by
    intro n i x at_ index mem
    obtain ⟨a, index', no⟩ := kept i mem
    cases index_inj index index'
    have := no _ (List.mem_of_getElem? at_)
    unfold writesLocal at this
    rw [var_refl] at this
    cases this
  have main : ∀ k n, n + k = p.length → Landing Pick p n → At ctx out done p n → ∀ {ws : Wasm.Program},
      FirTalos.instructions m f labels (p.drop n) = .ok ws → Good mod env I φ d B fin A (litAt f p n) (ws ++ tail) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
    intro n len landing here ws h
    cases k with
    | zero =>
      rw [List.drop_of_length_le (by omega)] at h
      rw [adapt_nil h]
      obtain ⟨stack, flow, ok, _, fine⟩ := here
      rw [List.drop_of_length_le (by omega), checkInstructions_nil] at ok
      cases ok
      exact last (fine rfl) _
    | succ k =>
    by_cases piece : ∃ e, Piece Pick p n e
    · obtain ⟨e, piece⟩ := piece
      cases piece with
      | @group x L F t r _ as pick call set size gets =>
        have code : p.drop n = as.map Instruction.localGet ++ .call t :: .localSet x ::
            p.drop (n + r.argumentKinds.size + 1 + 1) := by
          rw [drop_gets as fun j a e => (gets j a e).1, size, drop_get call, drop_get set]
        have bound := (List.getElem?_eq_some_iff.mp set).1
        rw [code] at h
        obtain ⟨is, _, indices, rfl, h1⟩ := adapt_gets as h
        obtain ⟨_, _, rfl, one, h2⟩ := adapt_cons h1
        obtain ⟨_, _, rfl, two, h3⟩ := adapt_cons h2
        obtain ⟨c, target, rfl⟩ := adapt_call one
        obtain ⟨i, index, rfl⟩ := adapt_set two
        have rest := ih (k - r.argumentKinds.size - 1) (by omega) (n + r.argumentKinds.size + 1 + 1) (by omega)
          (landing_after set) (((size ▸ here.gets fun j a e => (gets j a e).1).simple call trivial).simple set trivial) h3
        have known : ∀ {j : Nat} {a : FVarId}, j ≤ r.argumentKinds.size → lit p (n + j) a = true → lit p n a = true :=
          fun low l => lit_gets as (fun j a e => (gets j a e).1) _ (by omega) l
        have g := R.group (K := litAt f p n) pick ⟨ctx, out, done, sees, here⟩ call set size gets indices
          (fun j a i e index l => mem_litAt.mpr ⟨a, index, known
            (by have := (List.getElem?_eq_some_iff.mp e).1; omega) l⟩) target index
        rw [List.append_assoc]
        refine .group (K' := (litAt f p n).filter (· ≠ i)) g (outside set index) (by simp)
          List.filter_sublist.subset (rest.mono fun j mem => ?_)
        obtain ⟨a, index', l⟩ := mem_litAt.mp mem
        obtain ⟨_, _, l⟩ | ⟨ne, l⟩ := lit_set set l
        · rw [Nat.add_sub_cancel, call] at l
          obtain ⟨name, rfl⟩ := R.named pick
          cases l
        · have l := known (Nat.le_refl _) (lit_quiet call l fun _ e => nomatch e).2
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨mem_litAt.mpr ⟨a, index', l⟩, fun e => ne (index_inj index' (e ▸ index))⟩
      | @literal _ e x at_ isLit set =>
        have bound := (List.getElem?_eq_some_iff.mp set).1
        rw [drop_get at_, drop_get set] at h
        obtain ⟨w, _, rfl, one, h1⟩ := adapt_cons h
        obtain ⟨_, _, rfl, two, h2⟩ := adapt_cons h1
        obtain ⟨i, index, rfl⟩ := adapt_set two
        have rest := ih (k - 1) (by omega) (n + 1 + 1) (by omega) (landing_after set)
          ((here.simple at_ (by cases e <;> trivial)).simple set trivial) h2
        have ok : U x := by
          refine Classical.byContradiction fun need => ?_
          obtain ⟨_, c, t, name, _, _, eq, call, rfl⟩ := set_piece R counts set index need
          obtain rfl : n = c := by omega
          rw [at_] at call
          cases call
          cases isLit
        refine .literal (K' := (litAt f p n).filter (· ≠ i)) (R.literal isLit one) (R.free index ok) (outside set index)
          (by simp) List.filter_sublist.subset (rest.mono fun j mem => ?_)
        obtain ⟨a, index', l⟩ := mem_litAt.mp mem
        obtain ⟨eq, _⟩ | ⟨ne, l⟩ := lit_set set l
        · subst eq
          rw [index] at index'
          cases index'
          exact List.mem_cons_self
        · have l := (lit_quiet at_ l fun _ e => by subst e; cases isLit).2
          refine List.mem_cons_of_mem _ ?_
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨mem_litAt.mpr ⟨a, index', l⟩, fun e => ne (index_inj index' (e ▸ index))⟩
    have bound : n < p.length := by omega
    have at_ : p[n]? = some p[n] := List.getElem?_eq_getElem bound
    have next : Landing Pick p (n + 1) := by
      intro s e x a b
      by_cases eq : s = n
      · subst eq; exact piece ⟨e, x⟩
      · exact landing s e x (by omega) (by omega)
    have mem : p[n] ∈ p := List.getElem_mem bound
    rw [drop_get at_] at h
    revert at_ h mem
    generalize p[n] = i
    intro h at_ mem
    obtain ⟨w, _, rfl, one, h1⟩ := adapt_cons h
    obtain ⟨stack, x, checked, subs, onward⟩ := here.next at_
    have rest := fun live => ih k (by omega) (n + 1) (by omega) next (onward live) h1
    have easy : i.hasSimpleFallthrough → x.fallthrough.isSome = true := fun e => by rw [(simple_flow e checked).1]; rfl
    by_cases set : ∃ x, i = .localSet x
    · obtain ⟨x, rfl⟩ := set
      obtain ⟨i, index, rfl⟩ := adapt_set one
      have ok : U x := by
        refine Classical.byContradiction fun need => ?_
        obtain ⟨s, _, _, _, piece, low, _⟩ := set_piece R counts at_ index need
        exact landing s n piece low (Nat.le_refl _)
      refine .set (K' := (litAt f p n).filter (· ≠ i)) (R.free index ok) (outside at_ index) (by simp)
        List.filter_sublist.subset ((rest (easy trivial)).mono fun j mem => ?_)
      obtain ⟨a, index', l⟩ := mem_litAt.mp mem
      obtain ⟨eq, pos, l⟩ | ⟨ne, l⟩ := lit_set at_ l
      · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel] at l
        cases before : p[n]? with
        | none => rw [before] at l; cases l
        | some e =>
          rw [before] at l
          exact (landing n (n + 1) (.literal before l at_) (by omega) (Nat.le_refl _)).elim
      · simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_litAt.mpr ⟨a, index', l⟩, fun e => ne (index_inj index' (e ▸ index))⟩
    have quiet : ∀ {a}, lit p (n + 1) a = true → writesLocal a i = false ∧ lit p n a = true :=
      fun l => lit_quiet at_ l fun x e => set ⟨x, e⟩
    have sub : litAt f p (n + 1) ⊆ litAt f p n := by
      intro j mem
      obtain ⟨a, index, l⟩ := mem_litAt.mp mem
      exact mem_litAt.mpr ⟨a, index, (quiet l).2⟩
    have below : ∀ {b : List Instruction}, (∀ a, writesLocal a i = false → ∀ e ∈ b, writesLocal a e = false) →
        ∀ j ∈ litAt f p (n + 1) ++ A, ∃ a, findFVar? (slots f) a = some j ∧ ∀ e ∈ b, writesLocal a e = false := by
      intro b inside j mem'
      obtain mem' | mem' := List.mem_append.mp mem'
      · obtain ⟨a, index, l⟩ := mem_litAt.mp mem'
        exact ⟨a, index, inside a (quiet l).1⟩
      · obtain ⟨a, index, no⟩ := kept j mem'
        exact ⟨a, index, inside a (no _ mem)⟩
    have smaller := List.sizeOf_lt_of_mem mem
    cases i with
    | localSet x => exact absurd ⟨x, rfl⟩ set
    | call t =>
      obtain ⟨k, _, rfl⟩ := adapt_call one
      exact .call ((rest (easy trivial)).mono sub)
    | block l b =>
      obtain ⟨q, inside, rfl⟩ := adapt_block one
      obtain ⟨ctx', y, sees', inside', falls, jumps'⟩ := block_live sees checked
      have body := good_code R b sees' inside' (fun pick => equal_block (counts pick) at_) (litAt f p (n + 1) ++ A)
        (below fun a no => by unfold writesLocal at no; simpa using no) inside (tail := [])
        (fin := x.fallthrough.isSome = true) (jumps_inside (c := x.fallthrough.isSome = true) jumps (jumps' ▸ subs)
          fun c => by rw [falls, c, Bool.or_true]) fun e _ => .nil (by rw [falls, e]; rfl)
      rw [List.append_nil] at body
      exact .block sub body rest
    | loop l b =>
      obtain ⟨q, inside, rfl⟩ := adapt_loop one
      obtain ⟨ctx', y, sees', inside', falls, jumps'⟩ := loop_live sees checked
      have body := good_code R b sees' inside' (fun pick => equal_loop (counts pick) at_) (litAt f p (n + 1) ++ A)
        (below fun a no => by unfold writesLocal at no; simpa using no) inside (tail := [])
        (fin := x.fallthrough.isSome = true) (jumps_inside (c := True) jumps (jumps' ▸ subs)
          fun _ => trivial) fun e _ => .nil (by rw [falls, e])
      rw [List.append_nil] at body
      exact .loop sub body rest
    | ifElse b b' =>
      obtain ⟨q, q', inside, inside', rfl⟩ := adapt_if one
      obtain ⟨y, z, live1, live2, falls, jumps'⟩ := if_live checked
      rw [jumps'] at subs
      have body := good_code R b sees live1 (fun pick => (equal_if (counts pick) at_).1) (litAt f p (n + 1) ++ A)
        (below fun a no => by unfold writesLocal at no; simp at no; exact no.1) inside (tail := [])
        (fin := x.fallthrough.isSome = true) (jumps_if (c := x.fallthrough.isSome = true) jumps
          fun x mem => subs x (List.mem_append_left _ mem))
        fun e _ => .nil (by rw [falls, e]; rfl)
      have body' := good_code R b' sees live2 (fun pick => (equal_if (counts pick) at_).2) (litAt f p (n + 1) ++ A)
        (below fun a no => by unfold writesLocal at no; simp at no; exact no.2) inside' (tail := [])
        (fin := x.fallthrough.isSome = true) (jumps_if (c := x.fallthrough.isSome = true) jumps
          fun x mem => subs x (List.mem_append_right _ mem))
        fun e _ => .nil (by rw [falls, e, Bool.or_true])
      rw [List.append_nil] at body body'
      exact .iff sub body body' rest
    | br l =>
      obtain ⟨k, index, rfl⟩ := adapt_br one
      refine .br (jumps l (subs l ?_) k index)
      rw [checkInstruction] at checked
      simp only [bind, Except.bind, pure, Except.pure] at checked
      repeat' split at checked
      all_goals first | (cases checked; done) | (cases checked; simp_all)
    | ret => simp only [FirTalos.instruction, pure, Except.pure] at one; cases one; exact .ret
    | unreachable => simp only [FirTalos.instruction, pure, Except.pure] at one; cases one; exact .stop
    | _ =>
      have rest := rest (easy trivial)
      obtain ⟨flat, no⟩ | ⟨l, rfl⟩ | rfl := adapt_plain (by exact id) (by intro _ h; cases h)
        (by intro _ h; cases h) one
      · exact .flat flat no (rest.mono sub)
      · exact absurd one (br_only (by intro _ h; cases h))
      · exact .ret
  have := main p.length 0 (by omega) (fun s e _ a => absurd a (Nat.not_lt_zero s)) live h
  refine this.mono fun j mem => ?_
  obtain ⟨a, _, l⟩ := mem_litAt.mp mem
  rw [lit_zero] at l
  cases l
termination_by sizeOf p
decreasing_by
  all_goals
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at smaller
    omega

end

end FirTalos.DecrementPass
