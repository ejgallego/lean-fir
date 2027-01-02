module

public import FirTalos.Binary.RoutedOperationSet
public import FirTalos.HostedCacheABI
public import FirTalos.ExportRoutingRefinementCommute
public import FirTalos.Binary.RuntimeLayout
public import FirTalos.Binary.GetTagPlacement
import all Fir.Wasm.Emit.CachedExport
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.GetTagPlacement
import all FirTalos.ExportRoutingRefinementRoute
import all FirTalos.HostedCacheABI
import all FirTalos.ExportRoutingRefinementCommute

/-!
# The front of the linker with lazy constants

Relates routing in the linker, where the module also has the panic report
functions, to routing of the prepared module alone. The general front-end
preservation lemmas `RoutedOf`, `Front.routed_unchanged`, and
`Front.routed_general` live in `ImportlessLayout` and `RuntimeLayout`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Routed

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport FirTalos.ExportRoutingRefinement
open Fir.Wasm.Emit.CachedExport (freshEvaluator evaluatorSuffixStep)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private one_internal from FirTalos.ExportRoutingRefinementRoute
open private routeOne_success from FirTalos.ExportRoutingRefinementCommute

/-! ### Routing a module that has more functions

The linker routes the prepared module after the report functions are in it. They are not
constants and their names are not names of evaluators, so the routing makes the same choices,
with the same evaluator names, and the new functions stay in the middle of the table. -/

abbrev M := Fir.Wasm.Module

/-- The place of an index after `k` more elements come in at position `a`. -/
def shift (a k i : Nat) : Nat := if i < a then i else i + k

theorem ins_set {α : Type} (pre extra suf : List α) (i : Nat) (x : α) :
    ∃ pre' suf', (pre ++ suf).set i x = pre' ++ suf' ∧
      (pre ++ extra ++ suf).set (shift pre.length extra.length i) x = pre' ++ extra ++ suf' ∧
      pre'.length = pre.length := by
  unfold shift
  by_cases h : i < pre.length
  · refine ⟨pre.set i x, suf, ?_, ?_, by simp⟩
    · rw [List.set_append, ite_eq_left h]
    · rw [ite_eq_left h, List.append_assoc, List.set_append, ite_eq_left h, List.append_assoc]
  · refine ⟨pre, suf.set (i - pre.length) x, ?_, ?_, rfl⟩
    · rw [List.set_append, ite_eq_right h]
    · rw [ite_eq_right h, List.set_append, ite_eq_right (by simp; omega)]
      congr 2
      simp; omega

theorem ins_get {α : Type} (pre extra suf : List α) (i : Nat) :
    (pre ++ extra ++ suf)[shift pre.length extra.length i]? = (pre ++ suf)[i]? := by
  unfold shift
  by_cases h : i < pre.length
  · rw [ite_eq_left h, List.append_assoc, List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
    congr 1
    simp; omega

theorem ins_find {α : Type} (pre extra suf : List α) (p : α → Bool) (quiet : ∀ g ∈ extra, p g = false) :
    (pre ++ extra ++ suf).findIdx? p = ((pre ++ suf).findIdx? p).map (shift pre.length extra.length) := by
  have none_ : extra.findIdx? p = none := List.findIdx?_eq_none_iff.mpr fun g h => by simp [quiet g h]
  rw [List.append_assoc, List.findIdx?_append, List.findIdx?_append, List.findIdx?_append, none_]
  cases h : pre.findIdx? p with
  | some i =>
    have lt : i < pre.length := (List.findIdx?_eq_some_iff_getElem.mp h).1
    simp [shift, lt]
  | none =>
    cases suf.findIdx? p with
    | none => simp
    | some j => simp [shift]; omega

/-- The choice of a fresh name from the names in use. -/
def pick (stem : Name) (used : List Name) : Name :=
  if !used.contains stem then stem else .num stem (used.foldl (evaluatorSuffixStep stem) 0)

set_option linter.unusedSimpArgs false in
theorem fresh_pick (m : M) (x : Name) :
    freshEvaluator m x = pick (evaluateName x)
      (m.functions.toList.map (·.name) ++ m.imports.toList.filterMap (·.declaration?)) := by
  unfold freshEvaluator pick
  simp only [← Array.foldl_toList, Array.toList_append, Array.toList_map, Array.toList_filterMap,
    Array.contains_eq_mem, List.contains_eq_mem, Array.mem_append, Array.mem_map, Array.mem_filterMap,
    List.mem_append, List.mem_map, List.mem_filterMap, Array.mem_toList_iff]
  rfl

theorem pick_ins (stem : Name) (a ex b c : List Name)
    (plain : ∀ y ∈ ex, y ≠ stem ∧ ∀ i, y ≠ .num stem i) :
    pick stem (a ++ ex ++ b ++ c) = pick stem (a ++ b ++ c) := by
  have fold : ∀ start, ex.foldl (evaluatorSuffixStep stem) start = start := by
    intro start
    induction ex generalizing start with
    | nil => rfl
    | cons y ys ih =>
      rw [List.foldl_cons, ih (fun z h => plain z (List.mem_cons_of_mem _ h))]
      have := (plain y (by simp)).2
      cases y with
      | num parent i =>
        by_cases e : parent = stem
        · exact absurd (by rw [e]) (this i)
        · simp [evaluatorSuffixStep, e]
      | _ => rfl
  have mem : stem ∉ ex := fun h => (plain stem h).1 rfl
  unfold pick
  simp only [List.contains_eq_mem, List.mem_append, List.foldl_append, fold, mem, or_false]

private def suffixVal (stem : Name) : Name → Nat
  | .num parent i => if parent == stem then i + 1 else 0
  | _ => 0

private theorem evaluatorSuffixStep_eq_max (stem : Name) (n : Nat) (y : Name) :
    evaluatorSuffixStep stem n y = max n (suffixVal stem y) := by
  cases y with
  | num parent i =>
    unfold evaluatorSuffixStep suffixVal
    by_cases h : (parent == stem) = true
    · simp [h]
    · simp [h]
  | _ => simp [evaluatorSuffixStep, suffixVal]

private theorem foldl_suffix_le_iff (stem : Name) (xs : List Name) (init k : Nat) :
    xs.foldl (evaluatorSuffixStep stem) init ≤ k ↔ init ≤ k ∧ ∀ y ∈ xs, suffixVal stem y ≤ k := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, evaluatorSuffixStep_eq_max, Nat.max_le]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem pick_of_used_iff (stem : Name) {xs ys plainExtra : List Name}
    (iff : ∀ y, y ∈ xs ↔ y ∈ ys ∨ y ∈ plainExtra)
    (plain : ∀ y ∈ plainExtra, y ≠ stem ∧ ∀ i, y ≠ .num stem i) :
    pick stem xs = pick stem ys := by
  have plainZero : ∀ y ∈ plainExtra, suffixVal stem y = 0 := by
    intro y hy
    cases y with
    | num parent i =>
      by_cases h : parent = stem
      · exact absurd (h ▸ rfl) ((plain (.num parent i) hy).2 i)
      · simp [suffixVal, beq_false_of_ne h]
    | _ => rfl
  have hMem : stem ∈ xs ↔ stem ∈ ys := by
    rw [iff]
    exact ⟨fun h => h.resolve_right fun hp => (plain stem hp).1 rfl, Or.inl⟩
  have hFold : xs.foldl (evaluatorSuffixStep stem) 0 = ys.foldl (evaluatorSuffixStep stem) 0 := by
    apply Nat.le_antisymm
    · rw [foldl_suffix_le_iff]
      refine ⟨Nat.zero_le _, fun y hy => ?_⟩
      rcases (iff y).mp hy with hY | hP
      · exact ((foldl_suffix_le_iff stem ys 0 _).mp (Nat.le_refl _)).2 y hY
      · rw [plainZero y hP]; exact Nat.zero_le _
    · rw [foldl_suffix_le_iff]
      refine ⟨Nat.zero_le _, fun y hy => ?_⟩
      exact ((foldl_suffix_le_iff stem xs 0 _).mp (Nat.le_refl _)).2 y ((iff y).mpr (.inl hy))
  unfold pick
  simp only [List.contains_eq_mem, hMem, hFold]

theorem bang_toList {α : Type} [Inhabited α] (xs : Array α) (i : Nat) :
    xs[i]! = (xs.toList[i]?).getD default := by
  obtain ⟨l⟩ := xs
  simp [getElem!_def]
  cases l[i]? <;> rfl

theorem find_toList {α : Type} (xs : Array α) (p : α → Bool) : xs.findIdx? p = xs.toList.findIdx? p := by
  obtain ⟨l⟩ := xs
  simp

/-- Import replacement leaves the choice of evaluator unchanged for every function prefix. -/
def SamePick (m m' : M) : Prop :=
  ∀ (stemNames : List Name) (x : Name),
    pick (evaluateName x) (stemNames ++ m'.imports.toList.filterMap (·.declaration?)) =
    pick (evaluateName x) (stemNames ++ m.imports.toList.filterMap (·.declaration?))

/-- `n₂` is `n` with the functions `extra` after the first `pre` of its table. -/
structure Wider (extra pre suf : List Function) (n n₂ : M) : Prop where
  imports : SamePick n n₂
  initializers : n₂.initializers = n.initializers
  operations : ∀ op ∈ n.runtimeOperations, op ∈ n₂.runtimeOperations
  left : n.functions.toList = pre ++ suf
  right : n₂.functions.toList = pre ++ extra ++ suf

/-- No name is the name of an evaluator. -/
def Plain (extra : List Function) : Prop :=
  ∀ g ∈ extra, ∀ x, g.name ≠ evaluateName x ∧ ∀ i, g.name ≠ .num (evaluateName x) i

variable {extra pre suf : List Function} {n n₂ out : M} {name : Name}

theorem Wider.sub (W : Wider extra pre suf n n₂) : ∀ f ∈ n.functions, f ∈ n₂.functions := by
  intro f h
  rw [← Array.mem_toList_iff] at h ⊢
  rw [W.left] at h; rw [W.right]
  simp only [List.mem_append] at h ⊢
  tauto

theorem Wider.fresh (W : Wider extra pre suf n n₂) (plain : Plain extra) (x : Name) :
    freshEvaluator n₂ x = freshEvaluator n x := by
  rw [fresh_pick, fresh_pick, W.imports _ x, W.left, W.right]
  simp only [List.map_append]
  exact pick_ins _ _ _ _ _ fun y h => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact plain g hg x

theorem Wider.find (W : Wider extra pre suf n n₂) (quiet : ∀ g ∈ extra, g.name ≠ name) :
    n₂.functions.findIdx? (·.name == name) =
      (n.functions.findIdx? (·.name == name)).map (shift pre.length extra.length) := by
  rw [find_toList, find_toList, W.left, W.right]
  exact ins_find pre extra suf _ fun g h => by simp [quiet g h]

theorem Wider.get (W : Wider extra pre suf n n₂) (i : Nat) :
    n₂.functions[shift pre.length extra.length i]! = n.functions[i]! := by
  rw [bang_toList, bang_toList, W.left, W.right, ins_get]

theorem replace_toList (n : M) (i : Nat) (s : Slot) :
    (replace n i s).functions.toList =
      n.functions.toList.set i { n.functions[i]! with
        locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) } ++
      [{ n.functions[i]! with name := freshEvaluator n s.name }] := by
  unfold ExportRoutingRefinement.replace
  simp [Array.set!_eq_setIfInBounds]

theorem Wider.install (W : Wider extra pre suf n n₂) (plain : Plain extra) (i : Nat) (s : Slot) :
    ∃ pre' suf', Wider extra pre' suf' (replace n i s) (replace n₂ (shift pre.length extra.length i) s) := by
  have L := replace_toList n i s
  have L₂ := replace_toList n₂ (shift pre.length extra.length i) s
  rw [W.fresh plain, W.get] at L₂
  obtain ⟨pre', suf', h1, h2, _⟩ := ins_set pre extra suf i { n.functions[i]! with
    locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) }
  refine ⟨pre', suf' ++ [{ n.functions[i]! with name := freshEvaluator n s.name }],
    W.imports, W.initializers, W.operations, ?_, ?_⟩
  · rw [L, W.left, h1, List.append_assoc]
  · rw [L₂, W.right, h2]; simp only [List.append_assoc]

/-- One request in the two modules. -/
theorem routeOne_wide (W : Wider extra pre suf n n₂) (plain : Plain extra)
    (quiet : ∀ g ∈ extra, g.name ∉ n.initializers) (ok : routeOne n name = .ok out) :
    ∃ out₂ pre' suf', routeOne n₂ name = .ok out₂ ∧ Wider extra pre' suf' out out₂ ∧
      out.initializers = n.initializers := by
  cases init : n.initializers.findIdx? (· == name) with
  | none =>
    have e : out = n := by
      simp [routeOne, init, pure, Except.pure] at ok
      exact ok.symm
    subst e
    exact ⟨n₂, pre, suf, by simp [routeOne, W.initializers, init, pure, Except.pure], W, rfl⟩
  | some slot =>
    have nameIn : name ∈ n.initializers := by
      obtain ⟨lt, hit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp init
      rw [← beq_iff_eq.mp hit]
      exact Array.getElem_mem lt
    have find₂ := W.find (name := name) fun g h e => quiet g h (by rw [e]; exact nameIn)
    cases found : n.functions.findIdx? (·.name == name) with
    | none =>
      rw [found] at find₂
      have find₂ : n₂.functions.findIdx? (·.name == name) = none := find₂
      have e : out = n := by
        simp [routeOne, init, found, pure, Except.pure] at ok
        exact ok.symm
      subst e
      exact ⟨n₂, pre, suf, by simp [routeOne, W.initializers, init, find₂, pure, Except.pure], W, rfl⟩
    | some i =>
      rw [found] at find₂
      have find₂ : n₂.functions.findIdx? (·.name == name) = some (shift pre.length extra.length i) := find₂
      have init₂ : n₂.initializers.findIdx? (· == name) = some slot := by rw [W.initializers]; exact init
      obtain ⟨kind, results, operation, outEq⟩ := one_internal init found ok
      obtain ⟨out₂, ok₂⟩ := routeOne_success init₂ find₂ (by rw [W.get]; exact results)
        (W.operations _ operation)
      obtain ⟨kind', results', _, outEq'⟩ := one_internal init₂ find₂ ok₂
      have sameKind : kind' = kind := by
        rw [W.get, results] at results'
        simpa using results'.symm
      subst sameKind
      have outEq := outEq 0 0
      have outEq' := outEq' 0 0
      rw [W.get] at outEq'
      cases g : hasGuard name slot kind' n.functions[i]!.body with
      | true =>
        rw [g] at outEq outEq'
        simp only [↓reduceIte] at outEq outEq'
        subst outEq outEq'
        exact ⟨_, pre, suf, ok₂, W, rfl⟩
      | false =>
        rw [g] at outEq outEq'
        simp only [Bool.false_eq_true, ↓reduceIte] at outEq outEq'
        subst outEq outEq'
        obtain ⟨pre', suf', W'⟩ := W.install plain i ⟨name, kind', slot, 0, 0⟩
        exact ⟨_, pre', suf', ok₂, W', rfl⟩

theorem routeList_wide (names : List Name) (W : Wider extra pre suf n n₂) (plain : Plain extra)
    (quiet : ∀ g ∈ extra, g.name ∉ n.initializers) (ok : names.foldlM routeOne n = .ok out) :
    ∃ out₂ pre' suf', names.foldlM routeOne n₂ = .ok out₂ ∧ Wider extra pre' suf' out out₂ ∧
      out.initializers = n.initializers := by
  induction names generalizing n n₂ pre suf with
  | nil => cases ok; exact ⟨n₂, pre, suf, rfl, W, rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, rest⟩ := Renaming.ok_bind ok
    obtain ⟨mid₂, pre₁, suf₁, first₂, W₁, inits₁⟩ := routeOne_wide W plain quiet first
    obtain ⟨out₂, pre₂, suf₂, rest₂, W₂, inits₂⟩ := ih W₁ (by rw [inits₁]; exact quiet) rest
    refine ⟨out₂, pre₂, suf₂, ?_, W₂, inits₂.trans inits₁⟩
    rw [List.foldlM_cons, first₂]
    exact rest₂

theorem routeOne_skip (absent : name ∉ n.initializers) : routeOne n name = .ok n := by
  have none_ : n.initializers.findIdx? (· == name) = none :=
    Array.findIdx?_eq_none_iff.mpr fun x h => by
      simp only [beq_eq_false_iff_ne, ne_eq]
      rintro rfl; exact absent h
  simp [routeOne, none_, pure, Except.pure]

theorem routeList_skip (names : List Name) (absent : ∀ x ∈ names, x ∉ n.initializers) :
    names.foldlM routeOne n = .ok n := by
  induction names with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, routeOne_skip (absent x (by simp))]
    exact ih fun y h => absent y (List.mem_cons_of_mem _ h)

/-- **Routing with the report functions.** `n₂` has the functions of `n` and then `extra`, which
are no constants and have no evaluator names. The requests `more` name no constant. Then routing
`n₂` succeeds when routing `n` does, and every function of the routed `n` is a function of the
routed `n₂`, with the same name and the same code. -/
theorem route_extension {extra : List Function} {n n₂ out : M} {entries more : Array Name}
    (imports : SamePick n n₂) (initializers : n₂.initializers = n.initializers)
    (operations : ∀ op ∈ n.runtimeOperations, op ∈ n₂.runtimeOperations)
    (functions : n₂.functions.toList = n.functions.toList ++ extra)
    (plain : Plain extra) (quiet : ∀ g ∈ extra, g.name ∉ n.initializers)
    (absent : ∀ x ∈ more, x ∉ n.initializers) (ok : route n entries = .ok out) :
    ∃ out₂, route n₂ (entries ++ more) = .ok out₂ ∧ (∀ f ∈ out.functions, f ∈ out₂.functions) ∧
      out₂.initializers = out.initializers := by
  have W : Wider extra n.functions.toList [] n n₂ :=
    ⟨imports, initializers, operations, by simp, by simpa using functions⟩
  rw [route, ← Array.foldlM_toList] at ok
  obtain ⟨out₂, pre', suf', ok₂, W', inits⟩ := routeList_wide entries.toList W plain quiet ok
  refine ⟨out₂, ?_, W'.sub, W'.initializers⟩
  rw [route, ← Array.foldlM_toList, Array.toList_append, List.foldlM_append, ok₂]
  exact routeList_skip more.toList fun x h => by
    rw [W'.initializers, inits]; exact absent x (by simpa using h)

open private route_preserves_imports from FirTalos.HostedCacheABI

/-- With unchanged imports and operations we also recover equality of the routed tables. -/
theorem route_wide {extra : List Function} {n n₂ out : M} {entries more : Array Name}
    (imports : n₂.imports = n.imports) (initializers : n₂.initializers = n.initializers)
    (operations : n₂.runtimeOperations = n.runtimeOperations)
    (functions : n₂.functions.toList = n.functions.toList ++ extra)
    (plain : Plain extra) (quiet : ∀ g ∈ extra, g.name ∉ n.initializers)
    (absent : ∀ x ∈ more, x ∉ n.initializers) (ok : route n entries = .ok out) :
    ∃ out₂, route n₂ (entries ++ more) = .ok out₂ ∧ (∀ f ∈ out.functions, f ∈ out₂.functions) ∧
      out₂.imports = out.imports ∧ out₂.initializers = out.initializers ∧
      out₂.runtimeOperations = out.runtimeOperations := by
  obtain ⟨out₂, ok₂, sub, init⟩ := route_extension (n₂ := n₂)
    (fun _ _ => by rw [imports]) initializers (fun op mem => by rw [operations]; exact mem)
    functions plain quiet absent ok
  exact ⟨out₂, ok₂, sub, (route_preserves_imports _ _ _ ok₂).trans
    (imports.trans (route_preserves_imports _ _ _ ok).symm), init,
    (RoutedOps.route_runtimeOperations ok₂).trans
      (operations.trans (RoutedOps.route_runtimeOperations ok).symm)⟩

/-- Generalization of `Wider` allowing `installPanic` to move panic imports from
`imports` to `functions` and add only `plainExtra` genuinely new declaration names. -/
structure WiderFlex (plainExtra : List Name) (extra pre suf : List Function) (n n₂ : M) : Prop where
  used : ∀ x,
    x ∈ n₂.functions.toList.map (·.name) ++ n₂.imports.toList.filterMap (·.declaration?) ↔
    x ∈ n.functions.toList.map (·.name) ++ n.imports.toList.filterMap (·.declaration?) ∨
    x ∈ plainExtra
  initializers : n₂.initializers = n.initializers
  cacheSets : ∀ name kind, RuntimeOp.cacheSet name kind ∈ n.runtimeOperations →
    RuntimeOp.cacheSet name kind ∈ n₂.runtimeOperations
  left : n.functions.toList = pre ++ suf
  right : n₂.functions.toList = pre ++ extra ++ suf

theorem WiderFlex.sub {plainExtra : List Name} (W : WiderFlex plainExtra extra pre suf n n₂) :
    ∀ f ∈ n.functions, f ∈ n₂.functions := by
  intro f h
  rw [← Array.mem_toList_iff] at h ⊢
  rw [W.left] at h; rw [W.right]
  simp only [List.mem_append] at h ⊢
  tauto

theorem WiderFlex.fresh {plainExtra : List Name} (W : WiderFlex plainExtra extra pre suf n n₂)
    (plain : ∀ y ∈ plainExtra, ∀ x, y ≠ evaluateName x ∧ ∀ i, y ≠ .num (evaluateName x) i) (x : Name) :
    freshEvaluator n₂ x = freshEvaluator n x := by
  rw [fresh_pick, fresh_pick]
  exact pick_of_used_iff (evaluateName x) W.used (fun y hy => plain y hy x)

theorem WiderFlex.find {plainExtra : List Name} (W : WiderFlex plainExtra extra pre suf n n₂)
    (quiet : ∀ g ∈ extra, g.name ≠ name) :
    n₂.functions.findIdx? (·.name == name) =
      (n.functions.findIdx? (·.name == name)).map (shift pre.length extra.length) := by
  rw [find_toList, find_toList, W.left, W.right]
  exact ins_find pre extra suf _ fun g h => by simp [quiet g h]

theorem WiderFlex.get {plainExtra : List Name} (W : WiderFlex plainExtra extra pre suf n n₂) (i : Nat) :
    n₂.functions[shift pre.length extra.length i]! = n.functions[i]! := by
  rw [bang_toList, bang_toList, W.left, W.right, ins_get]

private theorem map_name_set_same_name (xs : List Function) (i : Nat) (f : Function)
    (hName : (xs[i]?.map (·.name)) = some f.name ∨ xs.length ≤ i) :
    (xs.set i f).map (·.name) = xs.map (·.name) := by
  induction xs generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons]
      rcases hName with h | h
      · simp at h; rw [h]
      · simp at h
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons]
      congr 1
      apply ih k
      rcases hName with h | h
      · left; simpa using h
      · right; simp at h; omega

theorem WiderFlex.install {plainExtra : List Name} (W : WiderFlex plainExtra extra pre suf n n₂)
    (plain : ∀ y ∈ plainExtra, ∀ x, y ≠ evaluateName x ∧ ∀ i, y ≠ .num (evaluateName x) i)
    (i : Nat) (s : Slot) (hi : i < n.functions.size) :
    ∃ pre' suf', WiderFlex plainExtra extra pre' suf' (replace n i s)
      (replace n₂ (shift pre.length extra.length i) s) := by
  have L := replace_toList n i s
  have L₂ := replace_toList n₂ (shift pre.length extra.length i) s
  rw [W.fresh plain, W.get] at L₂
  obtain ⟨pre', suf', h1, h2, _⟩ := ins_set pre extra suf i { n.functions[i]! with
    locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) }
  have hSameMap₁ : (n.functions.toList.set i { n.functions[i]! with
      locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) }).map (·.name) =
      n.functions.toList.map (·.name) := by
    apply map_name_set_same_name
    left
    have hLt : i < n.functions.toList.length := by simpa using hi
    rw [List.getElem?_eq_getElem hLt]
    simp [bang_toList, List.getElem?_eq_getElem hLt]
  have hShiftLt : shift pre.length extra.length i < n₂.functions.toList.length := by
    have hLen : n.functions.toList.length = pre.length + suf.length := by rw [W.left, List.length_append]
    have hLen₂ : n₂.functions.toList.length = pre.length + extra.length + suf.length := by
      rw [W.right, List.length_append, List.length_append]
    have hi' : i < pre.length + suf.length := by rw [← hLen]; simpa using hi
    unfold shift; split <;> omega
  have hSameMap₂ : (n₂.functions.toList.set (shift pre.length extra.length i) { n.functions[i]! with
      locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) }).map (·.name) =
      n₂.functions.toList.map (·.name) := by
    apply map_name_set_same_name
    left
    rw [List.getElem?_eq_getElem hShiftLt]
    have hGet := W.get i
    rw [bang_toList, List.getElem?_eq_getElem hShiftLt] at hGet
    simp only [Option.getD_some] at hGet
    simp [hGet]
  have hUsed : ∀ x,
      x ∈ (replace n₂ (shift pre.length extra.length i) s).functions.toList.map (·.name) ++
          (replace n₂ (shift pre.length extra.length i) s).imports.toList.filterMap (·.declaration?) ↔
      x ∈ (replace n i s).functions.toList.map (·.name) ++
          (replace n i s).imports.toList.filterMap (·.declaration?) ∨
      x ∈ plainExtra := by
    intro x
    have hImp1 : (replace n i s).imports = n.imports := rfl
    have hImp2 : (replace n₂ (shift pre.length extra.length i) s).imports = n₂.imports := rfl
    rw [L, L₂, hImp1, hImp2, List.map_append, List.map_append, hSameMap₁, hSameMap₂]
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
    have hW := W.used x
    simp only [List.mem_append] at hW
    tauto
  refine ⟨pre', suf' ++ [{ n.functions[i]! with name := freshEvaluator n s.name }],
    hUsed, W.initializers, W.cacheSets, ?_, ?_⟩
  · rw [L, W.left, h1, List.append_assoc]
  · rw [L₂, W.right, h2]; simp only [List.append_assoc]

theorem routeOne_wide_flex {plainExtra : List Name} (W : WiderFlex plainExtra extra pre suf n n₂)
    (plain : ∀ y ∈ plainExtra, ∀ x, y ≠ evaluateName x ∧ ∀ i, y ≠ .num (evaluateName x) i)
    (quiet : ∀ g ∈ extra, g.name ∉ n.initializers) (ok : routeOne n name = .ok out) :
    ∃ out₂ pre' suf', routeOne n₂ name = .ok out₂ ∧ WiderFlex plainExtra extra pre' suf' out out₂ ∧
      out.initializers = n.initializers := by
  cases init : n.initializers.findIdx? (· == name) with
  | none =>
    have e : out = n := by
      simp [routeOne, init, pure, Except.pure] at ok
      exact ok.symm
    subst e
    exact ⟨n₂, pre, suf, by simp [routeOne, W.initializers, init, pure, Except.pure], W, rfl⟩
  | some slot =>
    have nameIn : name ∈ n.initializers := by
      obtain ⟨lt, hit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp init
      rw [← beq_iff_eq.mp hit]
      exact Array.getElem_mem lt
    have find₂ := W.find (name := name) fun g h e => quiet g h (by rw [e]; exact nameIn)
    cases found : n.functions.findIdx? (·.name == name) with
    | none =>
      rw [found] at find₂
      have find₂ : n₂.functions.findIdx? (·.name == name) = none := find₂
      have e : out = n := by
        simp [routeOne, init, found, pure, Except.pure] at ok
        exact ok.symm
      subst e
      exact ⟨n₂, pre, suf, by simp [routeOne, W.initializers, init, find₂, pure, Except.pure], W, rfl⟩
    | some i =>
      have hi : i < n.functions.size := (Array.findIdx?_eq_some_iff_getElem.mp found).1
      rw [found] at find₂
      have find₂ : n₂.functions.findIdx? (·.name == name) = some (shift pre.length extra.length i) := find₂
      have init₂ : n₂.initializers.findIdx? (· == name) = some slot := by rw [W.initializers]; exact init
      obtain ⟨kind, results, operation, outEq⟩ := one_internal init found ok
      obtain ⟨out₂, ok₂⟩ := routeOne_success init₂ find₂ (by rw [W.get]; exact results)
        (W.cacheSets _ _ operation)
      obtain ⟨kind', results', _, outEq'⟩ := one_internal init₂ find₂ ok₂
      have sameKind : kind' = kind := by
        rw [W.get, results] at results'
        simpa using results'.symm
      subst sameKind
      have outEq := outEq 0 0
      have outEq' := outEq' 0 0
      rw [W.get] at outEq'
      cases g : hasGuard name slot kind' n.functions[i]!.body with
      | true =>
        rw [g] at outEq outEq'
        simp only [↓reduceIte] at outEq outEq'
        subst outEq outEq'
        exact ⟨_, pre, suf, ok₂, W, rfl⟩
      | false =>
        rw [g] at outEq outEq'
        simp only [Bool.false_eq_true, ↓reduceIte] at outEq outEq'
        subst outEq outEq'
        obtain ⟨pre', suf', W'⟩ := W.install plain i ⟨name, kind', slot, 0, 0⟩ hi
        exact ⟨_, pre', suf', ok₂, W', rfl⟩

theorem routeList_wide_flex {plainExtra : List Name} (names : List Name)
    (W : WiderFlex plainExtra extra pre suf n n₂)
    (plain : ∀ y ∈ plainExtra, ∀ x, y ≠ evaluateName x ∧ ∀ i, y ≠ .num (evaluateName x) i)
    (quiet : ∀ g ∈ extra, g.name ∉ n.initializers) (ok : names.foldlM routeOne n = .ok out) :
    ∃ out₂ pre' suf', names.foldlM routeOne n₂ = .ok out₂ ∧ WiderFlex plainExtra extra pre' suf' out out₂ ∧
      out.initializers = n.initializers := by
  induction names generalizing n n₂ pre suf with
  | nil => cases ok; exact ⟨n₂, pre, suf, rfl, W, rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, rest⟩ := Renaming.ok_bind ok
    obtain ⟨mid₂, pre₁, suf₁, first₂, W₁, inits₁⟩ := routeOne_wide_flex W plain quiet first
    obtain ⟨out₂, pre₂, suf₂, rest₂, W₂, inits₂⟩ := ih W₁ (by rw [inits₁]; exact quiet) rest
    refine ⟨out₂, pre₂, suf₂, ?_, W₂, inits₂.trans inits₁⟩
    rw [List.foldlM_cons, first₂]
    exact rest₂

/-- **Routing with report and panic functions.** Generalizes `route_wide` when `n₂` also replaces
panic imports by functions of the same name (leaving `used` unchanged except for `plainExtra`). -/
theorem route_wide_flex {plainExtra : List Name} {extra : List Function} {n n₂ out : M}
    {entries more : Array Name}
    (used : ∀ x,
      x ∈ n₂.functions.toList.map (·.name) ++ n₂.imports.toList.filterMap (·.declaration?) ↔
      x ∈ n.functions.toList.map (·.name) ++ n.imports.toList.filterMap (·.declaration?) ∨
      x ∈ plainExtra)
    (initializers : n₂.initializers = n.initializers)
    (cacheSets : ∀ name kind, RuntimeOp.cacheSet name kind ∈ n.runtimeOperations →
      RuntimeOp.cacheSet name kind ∈ n₂.runtimeOperations)
    (functions : n₂.functions.toList = n.functions.toList ++ extra)
    (plain : ∀ y ∈ plainExtra, ∀ x, y ≠ evaluateName x ∧ ∀ i, y ≠ .num (evaluateName x) i)
    (quiet : ∀ g ∈ extra, g.name ∉ n.initializers)
    (absent : ∀ x ∈ more, x ∉ n.initializers) (ok : route n entries = .ok out) :
    ∃ out₂, route n₂ (entries ++ more) = .ok out₂ ∧ (∀ f ∈ out.functions, f ∈ out₂.functions) ∧
      out₂.initializers = out.initializers := by
  have W : WiderFlex plainExtra extra n.functions.toList [] n n₂ :=
    ⟨used, initializers, cacheSets, by simp, by simpa using functions⟩
  rw [route, ← Array.foldlM_toList] at ok
  obtain ⟨out₂, pre', suf', ok₂, W', inits⟩ := routeList_wide_flex entries.toList W plain quiet ok
  refine ⟨out₂, ?_, W'.sub, W'.initializers⟩
  rw [route, ← Array.foldlM_toList, Array.toList_append, List.foldlM_append, ok₂]
  exact routeList_skip more.toList fun x h => by
    rw [W'.initializers, inits]; exact absent x (by simpa using h)

end FirTalos.Routed

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open FirTalos.Linking (RuntimeOnly)
open private compiled_plan from FirTalos.Binary.GetTagPlacement

/-! ### The routed module of a compiled binary -/

/-- The report functions come after the functions of a module without external imports, and
nothing else that routing reads changes. -/
theorem install_shape {m p : Mod} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config} (rt : RuntimeOnly m)
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    p.imports = m.imports ∧ p.initializers = m.initializers ∧
      p.runtimeOperations = m.runtimeOperations ∧
      p.functions.toList = m.functions.toList ++
        [ResidentPanicReport.appendFunction d, ResidentPanicReport.resetFunction d] := by
  have same := installPanic_of_runtimeOnly rt
  unfold ResidentPanicReport.installFunctions at ok
  rw [same] at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same (by assumption)
  cases ‹(Except.ok m : Except ResidentPanicReport.Error _) = .ok _›
  exact ⟨rfl, rfl, rfl, by simp⟩

/-- **The routed module of the linker has the functions of the routed prepared module.** `R` is
the table of the hosted module (`Routed.RoutedLink`), and `Rp` is the module that the front of
the linker routes to. The two premises on names say that the report functions have no evaluator
names, and that no constant has the name of a report function or of an export of the allocator. -/
theorem compiled_routed_sub {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {R : Mod} (ok : compileBinaryArtifact p entries = .ok art) (rt : RuntimeOnly art.source)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (plain : ∀ d, Routed.Plain [ResidentPanicReport.appendFunction d, ResidentPanicReport.resetFunction d])
    (reserved : ∀ x ∈ [ResidentPanicReport.appendName, ResidentPanicReport.resetName] ++
      ResidentLinker.allocatorExports.toList, x ∉ (BinaryNames.prepare art.source).initializers) :
    ∃ pMod d s Rp, ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) ∧
      Front (artifactFrontPolicy art entries) pMod s ∧
      RoutedOf (artifactFrontPolicy art entries) pMod Rp ∧
      (∀ f ∈ R.functions, f ∈ Rp.functions) ∧ Rp.imports = R.imports ∧
      Rp.initializers = R.initializers := by
  obtain ⟨pMod, d, s, out, install, front, _⟩ := compiled_plan ok
  obtain ⟨imps, inits, ops, funs⟩ := install_shape (prepare_runtimeOnly rt) install
  obtain ⟨Rp, okp, sub, i1, i2, _⟩ := Routed.route_wide
    (more := ResidentLinker.allocatorExports.push ResidentPanicReport.resetName) imps inits ops funs (plain d)
    (fun g h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact reserved _ (by simp [ResidentPanicReport.appendFunction])
      · exact reserved _ (by simp [ResidentPanicReport.resetFunction]))
    (fun x h => reserved x (by
      rcases Array.mem_push.mp h with h | rfl
      · simp [h]
      · simp))
    routed
  refine ⟨pMod, d, s, Rp, install, front, ?_, sub, i1, i2⟩
  have e : (entries.map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName =
      entries.map binaryName ++ ResidentLinker.allocatorExports.push ResidentPanicReport.resetName := by simp
  show CachedExport.route pMod ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
    ResidentPanicReport.resetName) = .ok Rp
  rw [e]; exact okp

end FirTalos.Linker
