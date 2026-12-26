import FirTalos.ExportRoutingRefinementCommute
import FirTalos.Binary.RuntimeLayout
import FirTalos.Binary.GetTagPlacement

/-!
# The front of the linker with lazy constants

`Front` first routes the exported constants of its input. The lemmas of `RuntimeLayout` on the
front assume that the input has no constant, so that routing changes nothing. Here they are
stated for the routed module, with no premise on constants: every function of the routed
module goes through the two passes of the front.

The second part relates the routing in the linker, where the module also has the report
functions, to the routing of the prepared module alone.
-/

set_option autoImplicit false

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind validateModule)
open FirTalos.Binary FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompiledAbi
open FirTalos.Linking (RuntimeOnly)
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
open private rewritten_emitted from FirTalos.Binary.TailStable
open private tail_fixed_runtime rewriteFunction_name rewriteFunction_params rewriteFunction_results
  from FirTalos.Binary.RuntimeLayout

/-! ### The two passes of the front on the routed module -/

/-- The module that the front routes its input to. Routing is a function, so there is one. -/
def RoutedOf (policy : ResidentLinker.Policy) (p routed : Mod) : Prop :=
  match policy.publicExports with
  | none => routed = p
  | some exports => CachedExport.route p exports = .ok routed

theorem RoutedOf.unique {policy : ResidentLinker.Policy} {p a b : Mod} (ha : RoutedOf policy p a)
    (hb : RoutedOf policy p b) : a = b := by
  unfold RoutedOf at ha hb
  cases pub : policy.publicExports with
  | none => rw [pub] at ha hb; exact ha.trans hb.symm
  | some exports => rw [pub] at ha hb; exact Except.ok.inj (ha.symm.trans hb)

/-- `Front.runtime_unchanged` without the premise on constants: for a function of the routed
module. -/
theorem Front.routed_unchanged {policy : ResidentLinker.Policy} {p s : Mod} (front : Front policy p s) :
    ∃ routed, RoutedOf policy p routed ∧ ∀ f ∈ routed.functions, TailStable f →
      ResidentRelease.specializeCheckedDecrementFunction
          (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f) =
        ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f →
      ∃ g ∈ s.functions, Kept keep f g := by
  obtain ⟨routed, route, tail, _⟩ := front
  refine ⟨routed, route, fun f mem stable unchanged => ?_⟩
  suffices h : ∃ g ∈ (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed).functions,
      Kept keep f g by
    obtain ⟨g, atG, kept⟩ := h
    rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
    · exact ⟨g, atG, kept⟩
    · exact ⟨_, Array.mem_map.mpr ⟨g, atG, rfl⟩, by rw [tail_fixed_runtime kept stable]; exact kept⟩
  have base : ∃ g ∈ (typed policy routed).functions, Kept keep f g :=
    ⟨_, Array.mem_map.mpr ⟨f, mem, rfl⟩, refineLocals_keeps _ f⟩
  split
  · obtain ⟨g, atG, kept⟩ := base
    have gAt : ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f ∈
        (typed policy routed).functions := Array.mem_map.mpr ⟨f, mem, rfl⟩
    exact ⟨_, Array.mem_map.mpr ⟨_, gAt, unchanged⟩, refineLocals_keeps _ f⟩
  · exact base

/-- `Front.runtime_general` without the premise on constants: for every module `m` whose
functions are functions of the routed module. The kinds of the locals come from the routed
module. -/
theorem Front.routed_general {policy : ResidentLinker.Policy} {p s : Mod} (front : Front policy p s) :
    ∃ routed, RoutedOf policy p routed ∧ ∀ m : Mod, RuntimeOnly m →
      (∀ f ∈ m.functions, f ∈ routed.functions) →
      let base := frontUserBase policy routed m
      ∃ s₁ : Mod,
        (s₁ = base ∨
          s₁ = { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }) ∧
        (∀ f ∈ s₁.functions, f ∈ s.functions) ∧
        RuntimeOnly s₁ ∧
        ((∀ f ∈ m.functions, Free f.name) → ∀ f ∈ s₁.functions, Free f.name) ∧
        ((∀ f ∈ m.functions, emitted f.body = true) → ∀ f ∈ s₁.functions, emitted f.body = true) ∧
        (∀ f ∈ m.functions, ∃ g ∈ s₁.functions,
          g.name = f.name ∧ g.params = f.params ∧ g.results = f.results) := by
  obtain ⟨routed, route, tail, _⟩ := front
  refine ⟨routed, route, fun m rtM sub => ?_⟩
  intro base
  let refine := ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)
  have hBaseSub : ∀ f ∈ base.functions,
      f ∈ (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed).functions := by
    intro f mem
    unfold base frontUserBase at mem
    dsimp only at mem
    split at mem
    · rename_i hRel
      simp only [hRel, ↓reduceIte]
      simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements,
        Array.map_map] at mem
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      have hTyped : refine f0 ∈ (typed policy routed).functions :=
        Array.mem_map.mpr ⟨f0, sub f0 mem0, rfl⟩
      exact Array.mem_map.mpr ⟨refine f0, hTyped, rfl⟩
    · rename_i hRel
      simp only [hRel]
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      exact Array.mem_map.mpr ⟨f0, sub f0 mem0, rfl⟩
  have hBaseMeta : ∀ f ∈ base.functions, ∃ f0 ∈ m.functions,
      f.name = f0.name ∧ (emitted f0.body = true → emitted f.body = true) := by
    intro f mem
    unfold base frontUserBase at mem
    dsimp only at mem
    split at mem
    · simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements] at mem
      obtain ⟨f1, mem1, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem1
      have k := refineLocals_keeps (availableCallSiteRewrites policy.steps routed) f0
      refine ⟨f0, mem0, k.name, fun hEm => ?_⟩
      exact emitted_specializeCheckedDecrementFunction _ (by rw [k.body, subst_keep]; exact hEm)
    · obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      have k := refineLocals_keeps (availableCallSiteRewrites policy.steps routed) f0
      exact ⟨f0, mem0, k.name, fun hEm => by rw [k.body, subst_keep]; exact hEm⟩
  have hBaseImg : ∀ f ∈ m.functions, ∃ g ∈ base.functions,
      g.name = f.name ∧ g.params = f.params ∧ g.results = f.results := by
    intro f mem
    have k := refineLocals_keeps (availableCallSiteRewrites policy.steps routed) f
    unfold base frontUserBase
    dsimp only
    split
    · refine ⟨ResidentRelease.specializeCheckedDecrementFunction (refine f), ?_,
        k.name, k.params, k.results⟩
      simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements]
      exact Array.mem_map.mpr ⟨refine f, Array.mem_map.mpr ⟨f, mem, rfl⟩, rfl⟩
    · exact ⟨refine f, Array.mem_map.mpr ⟨f, mem, rfl⟩, k.name, k.params, k.results⟩
  have hBaseRt : RuntimeOnly base := frontUserBase_runtimeOnly rtM
  rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
  · refine ⟨base, .inl rfl, hBaseSub, hBaseRt, ?_, ?_, hBaseImg⟩
    · intro hFree f mem
      obtain ⟨f0, mem0, hNm, _⟩ := hBaseMeta f mem
      rw [hNm]; exact hFree f0 mem0
    · intro hEm f mem
      obtain ⟨f0, mem0, _, hEm'⟩ := hBaseMeta f mem
      exact hEm' (hEm f0 mem0)
  · let s₁ : Mod := { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
    refine ⟨s₁, .inr rfl, ?_, hBaseRt, ?_, ?_, ?_⟩
    · intro f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      exact Array.mem_map.mpr ⟨g, hBaseSub g memG, rfl⟩
    · intro hFree f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, hNm, _⟩ := hBaseMeta g memG
      rw [rewriteFunction_name, hNm]; exact hFree f0 mem0
    · intro hEm f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, _, hEm'⟩ := hBaseMeta g memG
      exact rewritten_emitted g (hEm' (hEm f0 mem0))
    · intro f mem
      obtain ⟨g, memG, hN, hP, hR⟩ := hBaseImg f mem
      exact ⟨(TailCall.rewriteFunction g).1, Array.mem_map.mpr ⟨g, memG, rfl⟩,
        (rewriteFunction_name g).trans hN, (rewriteFunction_params g).trans hP,
        (rewriteFunction_results g).trans hR⟩

end FirTalos.Linker

namespace FirTalos.Routed

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport FirTalos.ExportRoutingRefinement
open private routeOne freshEvaluator evaluatorSuffixStep from Fir.Wasm.Emit.CachedExport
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

theorem bang_toList {α : Type} [Inhabited α] (xs : Array α) (i : Nat) :
    xs[i]! = (xs.toList[i]?).getD default := by
  obtain ⟨l⟩ := xs
  simp [getElem!_def]
  cases l[i]? <;> rfl

theorem find_toList {α : Type} (xs : Array α) (p : α → Bool) : xs.findIdx? p = xs.toList.findIdx? p := by
  obtain ⟨l⟩ := xs
  simp

/-- `n₂` is `n` with the functions `extra` after the first `pre` of its table. -/
structure Wider (extra pre suf : List Function) (n n₂ : M) : Prop where
  imports : n₂.imports = n.imports
  initializers : n₂.initializers = n.initializers
  operations : n₂.runtimeOperations = n.runtimeOperations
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
  rw [fresh_pick, fresh_pick, W.imports, W.left, W.right]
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
        (by rw [W.operations]; exact operation)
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
theorem route_wide {extra : List Function} {n n₂ out : M} {entries more : Array Name}
    (imports : n₂.imports = n.imports) (initializers : n₂.initializers = n.initializers)
    (operations : n₂.runtimeOperations = n.runtimeOperations)
    (functions : n₂.functions.toList = n.functions.toList ++ extra)
    (plain : Plain extra) (quiet : ∀ g ∈ extra, g.name ∉ n.initializers)
    (absent : ∀ x ∈ more, x ∉ n.initializers) (ok : route n entries = .ok out) :
    ∃ out₂, route n₂ (entries ++ more) = .ok out₂ ∧ (∀ f ∈ out.functions, f ∈ out₂.functions) ∧
      out₂.imports = out.imports ∧ out₂.initializers = out.initializers ∧
      out₂.runtimeOperations = out.runtimeOperations := by
  have W : Wider extra n.functions.toList [] n n₂ :=
    ⟨imports, initializers, operations, by simp, by simpa using functions⟩
  rw [route, ← Array.foldlM_toList] at ok
  obtain ⟨out₂, pre', suf', ok₂, W', inits⟩ := routeList_wide entries.toList W plain quiet ok
  refine ⟨out₂, ?_, W'.sub, W'.imports, W'.initializers, W'.operations⟩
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
