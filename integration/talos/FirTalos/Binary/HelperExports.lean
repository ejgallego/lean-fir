module

public import FirTalos.Binary.CompiledAbi
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.HostedBackend
import all FirTalos.HostedAdapterCoverage
import all Fir.Wasm.Emit.ResidentAllocator
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentCache
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentConstructor
import all Fir.Wasm.Emit.ResidentFallback
import all Fir.Wasm.Emit.ResidentFixedWidth
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentHash
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.ResidentLiteral
import all Fir.Wasm.Emit.ResidentMutation
import all Fir.Wasm.Emit.ResidentName
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentNatMod
import all Fir.Wasm.Emit.ResidentNatShift
import all Fir.Wasm.Emit.ResidentNumeric
import all Fir.Wasm.Emit.ResidentPlatform
import all Fir.Wasm.Emit.ResidentReferenceCount
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentString
import all Fir.Wasm.Emit.ResidentUSize

/-!
# Exports that the linker adds

Each helper family extends the export list of a module. Every name that it
adds is a helper: one component that starts with `fir_`. Pruning refuses a
requested export that is absent, so a requested name that is not a helper was
an export of the module that the linker received.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

namespace FirTalos.Binary.HelperExports

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentLinker (applyStep transform)

/-- The name of a linker helper: one component that starts with `fir_`. -/
def Helper (n : Name) : Prop := ∃ s : String, n = .str .anonymous s ∧ "fir_".toList <+: s.toList

/-- Every new export is a helper. -/
def Grown (a b : Array Name) : Prop := ∀ n ∈ b, n ∈ a ∨ Helper n

theorem Grown.refl (a : Array Name) : Grown a a := fun _ h => .inl h

theorem Grown.trans {a b c : Array Name} (x : Grown a b) (y : Grown b c) : Grown a c := fun n h =>
  (y n h).elim (x n) .inr

theorem Grown.push {a : Array Name} {n : Name} (h : Helper n) : Grown a (a.push n) := by
  intro x member
  rcases Array.mem_push.mp member with old | rfl
  · exact .inl old
  · exact .inr h

theorem Grown.add {a : Array Name} {n : Name} (h : Helper n) : Grown a (addUnique a n) := by
  unfold addUnique
  split
  · exact .refl a
  · exact .push h

theorem Grown.list {α : Type} (φ : α → Name) (xs : List α) (h : ∀ x ∈ xs, Helper (φ x)) :
    ∀ a, Grown a (xs.foldl (fun e x => addUnique e (φ x)) a) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih =>
    intro a
    exact (Grown.add (h x (by simp))).trans (ih (fun y hy => h y (by simp [hy])) _)

theorem Grown.array {α : Type} (φ : α → Name) (xs : Array α) (h : ∀ x ∈ xs, Helper (φ x))
    (a : Array Name) : Grown a (xs.foldl (fun e x => addUnique e (φ x)) a) := by
  rw [← Array.foldl_toList]
  exact Grown.list φ xs.toList (fun x hx => h x (Array.mem_toList_iff.mp hx)) a

/-- A collection of helper names only. -/
def All (a : Array Name) : Prop := ∀ n ∈ a, Helper n

theorem Grown.append {a b : Array Name} (h : All b) : Grown a (a ++ b) := fun n member =>
  (Array.mem_append.mp member).imp id (h n)

theorem Grown.names {a : Array Name} (xs : Array Name) (h : All xs) :
    Grown a (xs.foldl addUnique a) := Grown.array (fun x => x) xs h a

theorem All.nil : All (List.toArray []) := by intro n h; simp at h
theorem All.cons {x : Name} {xs : List Name} (h : Helper x) (t : All xs.toArray) :
    All (x :: xs).toArray := by
  intro n member
  rcases (by simpa using member : n = x ∨ n ∈ xs) with rfl | old
  · exact h
  · exact t n (by simpa using old)
theorem All.push {a : Array Name} {x : Name} (t : All a) (h : Helper x) : All (a.push x) :=
  fun n member => (Array.mem_push.mp member).elim (t n) (· ▸ h)
theorem All.append {a b : Array Name} (x : All a) (y : All b) : All (a ++ b) :=
  fun n member => (Array.mem_append.mp member).elim (x n) (y n)
theorem All.add {a : Array Name} {x : Name} (t : All a) (h : Helper x) : All (addUnique a x) :=
  fun n member => (Grown.add h n member).elim (t n) id
theorem All.map {α : Type} {xs : Array α} {φ : α → Name} (h : ∀ x ∈ xs, Helper (φ x)) :
    All (xs.map φ) := by
  intro n member
  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp member
  exact h x hx

/-- What holds of the value of a computation that succeeds. -/
def Post {ε α : Type} (P : α → Prop) (x : Except ε α) : Prop := ∀ a, x = .ok a → P a

theorem Post.bind {ε α β : Type} {P : β → Prop} {x : Except ε α} {f : α → Except ε β}
    (Q : α → Prop) (first : Post Q x) (next : ∀ a, Q a → Post P (f a)) : Post P (x >>= f) := by
  intro b h
  cases e : x with
  | error _ => rw [e] at h; cases h
  | ok a => rw [e] at h; exact next a (first a e) b h
theorem Post.ok {ε α : Type} {P : α → Prop} {a : α} (h : P a) : Post P (.ok a : Except ε α) := by
  intro b e; cases e; exact h
theorem Post.pure {ε α : Type} {P : α → Prop} {a : α} (h : P a) :
    Post P (Pure.pure a : Except ε α) := .ok h
theorem Post.throw {ε α : Type} {P : α → Prop} {e : ε} : Post P (throw e : Except ε α) := by
  intro b h; cases h
theorem Post.error {ε α : Type} {P : α → Prop} {e : ε} : Post P (.error e : Except ε α) := by
  intro b h; cases h
theorem Post.mapError {ε ε' α : Type} {P : α → Prop} {x : Except ε α} {f : ε → ε'}
    (h : Post P x) : Post P (x.mapError f) := by
  intro a e
  cases x with
  | error _ => cases e
  | ok b => cases e; exact h _ rfl
theorem Post.list {ε α β : Type} {Q : β → Prop} {f : α → Except ε β} (h : ∀ a, Post Q (f a)) :
    ∀ xs : List α, Post (fun ys => ∀ y ∈ ys, Q y) (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure (by simp)
  | x :: xs => by
    rw [List.mapM_cons]
    refine .bind Q (h x) fun y hy => .bind _ (Post.list h xs) fun ys hys => .pure ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hys z hz
theorem Post.array {ε α β : Type} {Q : β → Prop} {f : α → Except ε β} (h : ∀ a, Post Q (f a))
    (xs : Array α) : Post (fun ys => ∀ y ∈ ys, Q y) (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  intro ys e
  cases e' : xs.toList.mapM f with
  | error _ => rw [e'] at e; cases e
  | ok zs => rw [e'] at e; cases e; intro y hy; exact Post.list h _ zs e' y (by simpa using hy)

/-- A loop keeps what each of its steps keeps. -/
theorem Post.loop {ε α σ : Type} {I : σ → Prop} {xs : Array α}
    {f : α → σ → Except ε (ForInStep σ)}
    (h : ∀ x ∈ xs, ∀ s, I s → Post (fun r => I r.value) (f x s)) :
    ∀ s, I s → Post I (forIn xs s f) := by
  rw [← Array.toArray_toList (xs := xs)] at h ⊢
  generalize xs.toList = l at h ⊢
  simp only [List.forIn_toArray]
  induction l with
  | nil => intro s i; exact .pure i
  | cons x l ih =>
    intro s i
    rw [List.forIn_cons]
    refine .bind _ (h x (by simp) s i) fun r i => ?_
    cases r with
    | done s => exact .pure i
    | yield s => exact ih (fun y m => h y (by simp at m ⊢; exact .inr m)) s i
theorem Post.loopAt {ε α σ : Type} {xs : Array α} {f : α → σ → Except ε (ForInStep σ)} {s r : σ}
    (e : forIn xs s f = .ok r) (I : σ → Prop) (i : I s)
    (h : ∀ x ∈ xs, ∀ s, I s → Post (fun r => I r.value) (f x s)) : I r := Post.loop h s i r e
theorem Post.pureBind {ε α β : Type} {P : β → Prop} {a : α} {f : α → Except ε β}
    (h : Post P (f a)) : Post P ((Pure.pure a : Except ε α) >>= f) := h
theorem Post.throwBind {ε α β : Type} {P : β → Prop} {e : ε} {f : α → Except ε β} :
    Post P ((MonadExcept.throw e : Except ε α) >>= f) := by intro b h; cases h
theorem Post.keep {ε α β : Type} {P : β → Prop} {x : Except ε α} {f : α → Except ε β}
    (next : ∀ a, x = .ok a → Post P (f a)) : Post P (x >>= f) :=
  .bind (fun a => x = .ok a) (fun _ h => h) next
theorem Post.ite {ε α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : Except ε α}
    (yes : c → Post P x) (no : ¬c → Post P y) : Post P (if c then x else y) := by
  split
  · exact yes ‹_›
  · exact no ‹_›
/-- A name that every successful run computes is a helper, so the one of this run is. -/
theorem Post.name {ε α : Type} {x : Except ε α} {a : α} {φ : α → Name} (e : x = .ok a)
    (h : Post (fun a => Helper (φ a)) x) : Helper (φ a) := h a e
theorem Post.names {ε α β : Type} {xs : Array α} {f : α → Except ε β} {ys : Array β} {φ : β → Name}
    {y : β} (member : y ∈ ys) (e : xs.mapM f = .ok ys)
    (h : ∀ a, Post (fun a => Helper (φ a)) (f a)) : Helper (φ y) := Post.array h xs ys e y member

theorem Grown.add' {b a : Array Name} {n : Name} (g : Grown b a) (h : Helper n) :
    Grown b (addUnique a n) := g.trans (.add h)
theorem Grown.append' {b a c : Array Name} (g : Grown b a) (h : All c) : Grown b (a ++ c) :=
  g.trans (.append h)
theorem Grown.names' {b a : Array Name} {xs : Array Name} (g : Grown b a) (h : All xs) :
    Grown b (xs.foldl addUnique a) := g.trans (.names xs h)
theorem Grown.array' {α : Type} {φ : α → Name} {xs : Array α} {b a : Array Name} (g : Grown b a)
    (h : ∀ x ∈ xs, Helper (φ x)) : Grown b (xs.foldl (fun e x => addUnique e (φ x)) a) :=
  g.trans (.array φ xs h a)
theorem Grown.list' {α : Type} {φ : α → Name} {xs : List α} {b a : Array Name} (g : Grown b a)
    (h : ∀ x ∈ xs, Helper (φ x)) : Grown b (xs.foldl (fun e x => addUnique e (φ x)) a) :=
  g.trans (.list φ xs h a)

/-- A linker step whose new exports are helpers. -/
abbrev AddsHelpers {ε : Type} (link : Fir.Wasm.Module → Except ε Fir.Wasm.Module) : Prop :=
  ∀ m, Post (fun out => Grown m.exports out.exports) (link m)

/-- Close `Helper` for a name that starts with a literal. -/
macro "helper" : tactic => `(tactic|
  (refine ⟨_, rfl, ?_⟩; first | decide | simp [String.toList_append, toString]; done))

/-- Close `All` for a list built from literals. -/
macro "all_helpers" : tactic => `(tactic| repeat' first
  | exact All.nil
  | assumption
  | refine All.cons ?_ ?_
  | refine All.push ?_ ?_
  | refine All.add ?_ ?_
  | refine All.append ?_ ?_
  | refine All.map fun _ _ => ?_
  | split
  | helper)

/-- Run through a `do` block to each value that it returns. -/
macro "post" : tactic => `(tactic| repeat' with_reducible first
  | exact Post.throw
  | exact Post.error
  | refine Post.pure ?_
  | refine Post.ok ?_
  | refine Post.ite (fun _ => ?_) (fun _ => ?_)
  | exact Post.throwBind
  | refine Post.pureBind ?_
  | refine Post.keep fun _ _ => ?_
  | split
  | dsimp only)

/-- Close `Grown` for exports built from helper names. -/
macro "grown" : tactic => `(tactic| (
  repeat' with_reducible first
    | exact Grown.refl _
    | assumption
    | refine Grown.add' ?_ ?_
    | refine Grown.append' ?_ ?_
    | refine Grown.names' ?_ ?_
    | refine Grown.array' ?_ (fun _ _ => ?_)
    | refine Grown.list' ?_ (fun _ _ => ?_)
    | split
  all_goals try first
    | helper
    | (refine Post.names ‹_› ‹_› (fun _ => ?_); post; all_goals helper)
    | (all_helpers; done)))

macro "installer" : tactic => `(tactic| (
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals grown))

/-! ## Families with one installer -/

theorem allocator_install : AddsHelpers (ResidentAllocator.install · false) := by
  intro m
  unfold ResidentAllocator.install
  installer

theorem bigNumeric_strict : AddsHelpers (ResidentBigNumeric.internalize · false) := by
  intro m
  unfold ResidentBigNumeric.internalize
  installer

theorem constructor_constructors : AddsHelpers
    (ResidentConstructor.internalizeConstructors · false) := by
  intro m
  unfold ResidentConstructor.internalizeConstructors
  installer

theorem natArithmetic_available : AddsHelpers
    (ResidentNatArithmetic.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatArithmetic.internalizeAvailable
  installer

theorem natMod_strict : AddsHelpers (ResidentNatMod.internalize · false) := by
  intro m
  unfold ResidentNatMod.internalize
  installer

theorem natMod_available : AddsHelpers (ResidentNatMod.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
  installer

theorem natShift_available : AddsHelpers (ResidentNatShift.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatShift.internalizeAvailable
  installer

theorem numeric_strict : AddsHelpers (ResidentNumeric.internalize · false) := by
  intro m
  unfold ResidentNumeric.internalize
  installer

theorem numeric_available : AddsHelpers (ResidentNumeric.internalizeAvailable · false) := by
  intro m
  unfold ResidentNumeric.internalizeAvailable
  installer

theorem referenceCount_increments : AddsHelpers
    (ResidentReferenceCount.internalizeIncrements · false) := by
  intro m
  unfold ResidentReferenceCount.internalizeIncrements
  installer

theorem usize_available : AddsHelpers (ResidentUSize.internalizeAvailable · false) := by
  intro m
  unfold ResidentUSize.internalizeAvailable
  installer

/-! ## Families that share one installer -/

section
open Fir.Wasm.Emit.ResidentArray (internalizeSelected)
theorem array_selected (m : Fir.Wasm.Module) (ds : Array Name) (c : _) :
    Post (fun out => Grown m.exports out.exports) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  installer
theorem array_strict : AddsHelpers (ResidentArray.internalize · false) :=
  fun _ => array_selected _ _ _
theorem array_trusted : AddsHelpers (ResidentArray.internalizeTrusted · false) :=
  fun _ => array_selected _ _ _
theorem array_available : AddsHelpers (ResidentArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentArray.internalizeAvailable; exact array_selected _ _ _
theorem array_availableTrusted : AddsHelpers
    (ResidentArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeAvailableTrusted; exact array_selected _ _ _
end

section
open Fir.Wasm.Emit.ResidentFallback (internalizeSelected)
theorem fallback_selected (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Grown m.exports out.exports) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  installer
theorem fallback_strict : AddsHelpers (ResidentFallback.internalize · false) :=
  fun _ => fallback_selected _ _
theorem fallback_available : AddsHelpers (ResidentFallback.internalizeAvailable · false) := by
  intro m
  unfold ResidentFallback.internalizeAvailable
  post
  all_goals first | exact fallback_selected _ _ | grown
end

section
open Fir.Wasm.Emit.ResidentFixedWidth (internalizeSelected)
theorem fixedWidth_selected (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Grown m.exports out.exports) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  installer
theorem fixedWidth_available : AddsHelpers (ResidentFixedWidth.internalizeAvailable · false) := by
  intro m
  unfold ResidentFixedWidth.internalizeAvailable
  post
  all_goals first | exact fixedWidth_selected _ _ | grown
end

/-! ## Runtime operations -/

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  installClosureApplicationGlobals objectProjectionSuffix? scalarProjectionSuffix?
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (internalizeOperationUnchecked internalizeOperationsUnchecked
  validateOutput closureProjectionSuffix? RuntimeBinding RuntimeBinding.name)

theorem output_grown {a : Array Name} (m : Fir.Wasm.Module) (h : Grown a m.exports) :
    Post (fun out => Grown a out.exports) (validateOutput false m) := by
  unfold validateOutput
  simp only [Bool.false_eq_true, ite_false]
  exact .pure h

theorem runtime_getObjTagNat : AddsHelpers (ResidentRuntime.internalizeGetObjTagNat · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetObjTagNat
  post
  all_goals first | exact output_grown _ (.refl _) | grown

theorem operation_grown (op : RuntimeOp) (n : Name) (f : Fir.Wasm.Function) (m : Fir.Wasm.Module)
    (h : Helper n) : Post (fun out => Grown m.exports out.exports)
      (internalizeOperationUnchecked op n f m) := by
  unfold internalizeOperationUnchecked
  post
  all_goals exact .add h

theorem runtime_getTag : AddsHelpers (ResidentRuntime.internalizeGetTag · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  post
  rename_i e
  have named := operation_grown _ _ _ _ ?_ _ e
  · exact output_grown _ named
  · helper

theorem runtime_isShared : AddsHelpers (ResidentRuntime.internalizeIsShared · false) := by
  intro m
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  post
  rename_i e
  have named := operation_grown _ _ _ _ ?_ _ e
  · exact output_grown _ named
  · helper

theorem read_helper {op : RuntimeOp} {n : Name}
    (h : ResidentRuntime.readProjectionName? op = some n) :
    Helper n := by
  unfold ResidentRuntime.readProjectionName? at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; helper
  · cases h; helper
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; helper
  · cases h
  · cases h
theorem closure_helper {op : RuntimeOp} {n : Name}
    (h : ResidentRuntime.closureProjectionName? op = some n) : Helper n := by
  unfold ResidentRuntime.closureProjectionName? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h; helper
theorem match_helper {ds : Array Name} {op : RuntimeOp} {n : Name}
    (h : ResidentRuntime.closureMatchName? ds op = some n) : Helper n := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; helper

/-- The batch installer exports the names of its bindings only. -/
theorem batch_grown (bs : Array RuntimeBinding) (m : Fir.Wasm.Module)
    (h : ∀ b ∈ bs, Helper (RuntimeBinding.name b)) :
    Post (fun out => Grown m.exports out.exports) (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (.refl _)) (fun _ => ?_)
  post
  all_goals
    rename_i e
    refine Post.loopAt e (fun s => Grown m.exports s.1) (.refl _) (fun b member s old => ?_)
    post
    all_goals first
      | exact old
      | exact old.trans (.push (h b member))

theorem runtime_readProjections : AddsHelpers
    (ResidentRuntime.internalizeReadProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeReadProjections
  post
  refine output_grown _ (batch_grown _ _ (fun _ _ => ?_) _ ‹_›)
  refine Post.names ‹_› ‹_› (fun _ => ?_)
  post
  exact read_helper ‹_›
theorem runtime_closureProjections : AddsHelpers
    (ResidentRuntime.internalizeClosureProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, (if c then installClosureApplicationGlobals m
      else (m, g)).1.exports = m.exports := by intro c g; cases c <;> rfl
  post
  all_goals
    rename_i e
    have named := batch_grown _ _ (fun _ _ => ?_) _ e
    · rw [same] at named; exact output_grown _ named
    · refine Post.names ‹_› ‹_› (fun _ => ?_)
      post
      all_goals exact closure_helper ‹_›
theorem runtime_closureMatches : AddsHelpers
    (ResidentRuntime.internalizeClosureMatches · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureMatches
  post
  all_goals first
    | exact .refl _
    | rename_i e
      have named := batch_grown _ _ (fun _ _ => ?_) _ e
      · exact output_grown _ named
      · refine Post.names ‹_› ‹_› (fun _ => ?_)
        post
        all_goals exact match_helper ‹_›
end

/-! ## Other families -/

theorem platform_available : AddsHelpers (ResidentPlatform.internalizeAvailable · false) := by
  intro m
  unfold ResidentPlatform.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  · unfold ResidentPlatform.internalize
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals grown
  · grown

section
open Fir.Wasm.Emit.ResidentMutation (internalizeBindings Binding.name)
theorem mutation_grown (bs : Array _) (m : Fir.Wasm.Module)
    (h : ∀ b ∈ bs, Helper (Binding.name b)) :
    Post (fun out => Grown m.exports out.exports) (internalizeBindings bs m) := by
  unfold internalizeBindings
  post
  exact .array' (.refl _) h
theorem mutation_setters : AddsHelpers (ResidentMutation.internalizeSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine mutation_grown _ _ (fun _ _ => Post.names ‹_› ‹_› (fun _ => ?_)) _ ‹_›
    post
    all_goals helper
theorem mutation_tagSetters : AddsHelpers (ResidentMutation.internalizeTagSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine mutation_grown _ _ (fun _ _ => Post.names ‹_› ‹_› (fun _ => ?_)) _ ‹_›
    post
    all_goals helper
end

section
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching operationName)
theorem literal_helper (i : Nat) (op : RuntimeOp) : Helper (operationName i op) := by
  unfold operationName
  split <;> helper
theorem literal_grown (p : RuntimeOp → Bool) (m : Fir.Wasm.Module) :
    Post (fun out => Grown m.exports out.exports) (internalizeMatching p m false) := by
  unfold internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .array' (.refl _) (fun _ _ => Post.names ‹_› ‹_› (fun _ => ?_))
    post
    all_goals exact literal_helper _ _
theorem literal_immediateNaturals : AddsHelpers
    (ResidentLiteral.internalizeImmediateNaturals · false) :=
  fun _ => literal_grown _ _
theorem literal_strings : AddsHelpers (ResidentLiteral.internalizeStrings · false) :=
  fun _ => literal_grown _ _
end

theorem release_releases : AddsHelpers (ResidentRelease.internalizeReleases · false) := by
  intro m
  unfold ResidentRelease.internalizeReleases
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .list' (φ := Prod.snd) (.refl _) (fun _ member => ?_)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    helper

section
open Fir.Wasm.Emit.ResidentClosureAllocation (Binding.name)
theorem indexed_names {ε α β : Type} {f : Nat → α → Except ε β} {xs : Array α} {ys : Array β}
    {Q : β → Prop} (h : ∀ i a, Post Q (f i a)) (ok : xs.mapIdxM f = .ok ys) : ∀ y ∈ ys, Q y := by
  suffices ∀ i j inv (bs : Array β), (∀ y ∈ bs, Q y) → Post (fun ys => ∀ y ∈ ys, Q y)
      (Array.mapFinIdxM.map xs (fun i a _ => f i a) i j inv bs) from
    this _ _ _ _ (by simp) ys ok
  intro i
  induction i with
  | zero => intro j inv bs old; exact .pure old
  | succ i ih =>
    intro j inv bs old
    unfold Array.mapFinIdxM.map
    refine .bind Q (h _ _) fun y hy => ih _ _ _ fun z member => ?_
    exact (Array.mem_push.mp member).elim (old z) (· ▸ hy)
theorem closureAllocation_partialApplications : AddsHelpers
    (ResidentClosureAllocation.internalizePartialApplications · false) := by
  intro m
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .append (.map (indexed_names (Q := fun b => Helper (Binding.name b))
      (fun _ _ => ?_) ‹_›))
    post
    all_goals helper
end

section
open Fir.Wasm.Emit.ResidentScalarBox (runtimeName? Binding.name)
theorem box_helper {op : RuntimeOp} {n : Name} (h : runtimeName? op = some n) : Helper n := by
  unfold runtimeName? at h
  split at h <;> cases h <;> helper
theorem box_grown (m : Fir.Wasm.Module) (ops : Array RuntimeOp) :
    Post (fun out => Grown m.exports out.exports)
      (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    repeat' with_reducible first
      | split
      | refine Grown.add' ?_ ?_
      | refine Grown.array' (.refl _) (fun _ _ => Post.names ‹_› ‹_› (fun _ => ?_))
    all_goals first
      | helper
      | post
        all_goals exact box_helper ‹_›
theorem scalarBox_available : AddsHelpers (ResidentScalarBox.internalizeAvailable · false) :=
  fun _ => box_grown _ _
end

section
open Fir.Wasm.Emit.ResidentFloat (runtimeName? internalizeRuntimeOne internalizeRuntime)
theorem float_helper {op : RuntimeOp} {n : Name} (h : runtimeName? op = some n) : Helper n := by
  unfold runtimeName? at h
  split at h <;> cases h <;> helper
theorem float_one (m : Fir.Wasm.Module) (op : RuntimeOp) :
    Post (fun out => Grown m.exports out.exports) (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne
  post
  all_goals exact .add (float_helper ‹_›)
theorem Post.fold {ε α : Type} {f : Fir.Wasm.Module → α → Except ε Fir.Wasm.Module}
    (h : ∀ m a, Post (fun out => Grown m.exports out.exports) (f m a)) :
    ∀ (xs : List α) (m : Fir.Wasm.Module),
      Post (fun out => Grown m.exports out.exports) (xs.foldlM f m)
  | [], m => .pure (.refl _)
  | x :: xs, m => by
    rw [List.foldlM_cons]
    exact .bind _ (h m x) fun m' g => fun out e => g.trans (Post.fold h xs m' out e)
theorem float_runtime (m : Fir.Wasm.Module) :
    Post (fun out => Grown m.exports out.exports) (internalizeRuntime m) := by
  unfold internalizeRuntime
  dsimp only
  rw [← Array.foldlM_toList]
  exact Post.fold float_one _ _
theorem float_strict : AddsHelpers (ResidentFloat.internalize · false) := by
  intro m
  unfold ResidentFloat.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .names' (float_runtime _ _ ‹_›) ?_
    unfold ResidentFloat.externalHelperNames
    all_helpers
theorem float_available : AddsHelpers (ResidentFloat.internalizeAvailable · false) := by
  intro m
  unfold ResidentFloat.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact .refl _
    | exact .names' (float_runtime _ _ ‹_›) (.map fun _ _ => by helper)
end

/-! ## String helpers and their users -/

section
open Fir.Wasm.Emit.ResidentString (internalizeSelected implementationHelperNames)
theorem All.when {c : Prop} [Decidable c] {a : Array Name} {x : Name} (t : All a) (h : Helper x) :
    All (if c then addUnique a x else a) := by
  split
  · exact t.add h
  · exact t
theorem string_names (ds : Array Name) : All (implementationHelperNames ds) := by
  unfold implementationHelperNames
  dsimp only
  repeat' with_reducible refine All.when ?_ ?_
  all_goals all_helpers
theorem string_internal : All ResidentString.internalHelperNames := by
  unfold ResidentString.internalHelperNames
  all_helpers
theorem All.functions {fs : List Fir.Wasm.Function} (h : All (fs.map (·.name)).toArray) :
    ∀ f ∈ fs.toArray, Helper f.name := fun f member =>
  h _ (by simpa using ⟨f, by simpa using member, rfl⟩)
theorem string_internalFunctions : ∀ f ∈ ResidentString.internalFunctions, Helper f.name := by
  unfold ResidentString.internalFunctions
  refine All.functions ?_
  simp only [List.map_cons, List.map_nil]
  all_helpers
theorem ensure_grown (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Grown m.exports out.exports) (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers
  have external : ∀ f ∈ ResidentString.externalFunctions.filter fun function =>
      (implementationHelperNames ds).contains function.name &&
        !m.functions.any (·.name == function.name), Helper f.name := by
    intro f member
    have := (Array.mem_filter.mp member).2
    simp only [Bool.and_eq_true, Array.contains_iff_mem] at this
    exact string_names _ _ this.1
  post
  all_goals first
    | exact .refl _
    | refine .names _ (.map fun f member => ?_)
      rcases Array.mem_append.mp member with member | member
      · first
        | exact string_internalFunctions f member
        | simp at member
      · exact external f member
theorem string_selected (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Grown m.exports out.exports) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  have last : ∀ m : Fir.Wasm.Module, Grown m.exports ((ResidentString.internalHelperNames ++
      implementationHelperNames ds).foldl addUnique m.exports) :=
    fun m => .names _ (string_internal.append (string_names ds))
  post
  all_goals
    refine Grown.trans ?_ (last _)
    repeat' first
      | exact .refl _
      | exact Post.mapError (referenceCount_increments _) _ ‹_›
      | exact Post.mapError (box_grown _ _) _ ‹_›
      | refine Grown.trans ?_ (Post.mapError (box_grown _ _) _ ‹_›)
theorem string_strict : AddsHelpers (ResidentString.internalize · false) :=
  fun _ => string_selected _ _
theorem string_available : AddsHelpers (ResidentString.internalizeAvailable · false) := by
  intro m
  unfold ResidentString.internalizeAvailable
  post
  · exact .refl _
  · exact string_selected _ _
theorem name_available : AddsHelpers (ResidentName.internalizeAvailable · false) := by
  intro m
  unfold ResidentName.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact .refl _
    | exact .add' (Post.mapError (ensure_grown _ _) _ ‹_›) (by helper)
theorem hash_available : AddsHelpers (ResidentHash.internalizeAvailable · false) := by
  intro m
  unfold ResidentHash.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact .refl _
    | exact .names' (Post.mapError (ensure_grown _ _) _ ‹_›) (.map fun _ _ => by helper)
    | grown
end

section
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected selectedInternalHelperNames)
theorem All.if {c : Prop} [Decidable c] {a b : Array Name} (x : All a) (y : All b) :
    All (if c then a else b) := by split <;> assumption
theorem byteArray_names (ds : Array Name) (c : _) : All (selectedInternalHelperNames ds c) := by
  unfold selectedInternalHelperNames
  dsimp only
  repeat' with_reducible first
    | assumption
    | refine All.if ?_ ?_
    | refine All.push ?_ ?_
    | exact All.nil
    | refine All.cons ?_ ?_
  all_goals helper
theorem byteArray_selected (m : Fir.Wasm.Module) (ds : Array Name) (c : _) :
    Post (fun out => Grown m.exports out.exports) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals exact .names _ ((byteArray_names _ _).append (.map fun _ _ => by helper))
theorem byteArray_available : AddsHelpers (ResidentByteArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailable
  post
  all_goals first
    | exact .refl _
    | exact byteArray_selected _ _ _
    | rename_i e
      have first := Post.mapError (box_grown _ _) _ e
      exact fun out e => first.trans (byteArray_selected _ _ _ out e)
theorem byteArray_availableTrusted : AddsHelpers
    (ResidentByteArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailableTrusted
  post
  all_goals first
    | exact .refl _
    | exact byteArray_selected _ _ _
    | rename_i e
      have first := Post.mapError (box_grown _ _) _ e
      exact fun out e => first.trans (byteArray_selected _ _ _ out e)
end

/-! ## The linker -/

section
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan applyStepsPlanned
  transform helperTailCalls requiresMaterializedBodies)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private route_preserves_exports from FirTalos.HostedBackend
open Fir.Wasm.Emit.ResidentCache (installCacheAwareRewind)
open CompiledAbi (mapError_ok transform_ok)
open FirTalos.HostedSteps (boundOk)

theorem cacheRewind_exports {m out : Fir.Wasm.Module} {n : Nat}
    (ok : installCacheAwareRewind m n = .ok out) : out.exports = m.exports := by
  unfold installCacheAwareRewind at ok
  peel ok
  all_goals (cases ok; rfl)

theorem cacheSets_grown : AddsHelpers (ResidentCache.internalizeCacheSets · false) := by
  intro m
  have rows : ∀ (ops : List RuntimeOp), Grown m.exports ((ops.zipIdx.map fun x =>
      (x.1, ResidentCache.cacheSetName x.2)).foldl (fun e x => addUnique e x.2) m.exports) := by
    intro ops
    refine .list' (φ := Prod.snd) (.refl _) (fun _ member => ?_)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    helper
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact .refl _
    | exact rows _
    | rename_i e
      rw [cacheRewind_exports e]
      exact rows _

theorem tailCalls_exports {m : Fir.Wasm.Module} {out : TailCall.Result}
    (ok : TailCall.eliminateDirectSelfCalls m false = .ok out) :
    out.module.exports = m.exports := by
  unfold TailCall.eliminateDirectSelfCalls at ok
  cases ok
  rfl

theorem transform_post {ε : Type} [Repr ε] {label : String}
    {link : Fir.Wasm.Module → Except ε Fir.Wasm.Module} {m : Fir.Wasm.Module}
    {limit : ε → Option Fir.Wasm.Emit.Source.CompileError}
    {P : Fir.Wasm.Module → Prop} (h : Post P (link m)) : Post P (transform label link m limit) :=
  Post.mapError h

/-- Each step of the linker exports helpers only. -/
theorem step_grown (step : ResidentLinker.Step) (m : Fir.Wasm.Module) :
    Post (fun out => Grown m.exports out.exports) (applyStep false step m) := by
  cases step <;> unfold applyStep <;> dsimp only
  all_goals first
    | refine transform_post ?_
      with_reducible first
      | exact allocator_install _
      | exact bigNumeric_strict _
      | exact constructor_constructors _
      | exact natArithmetic_available _
      | exact natMod_strict _
      | exact natMod_available _
      | exact natShift_available _
      | exact numeric_strict _
      | exact numeric_available _
      | exact referenceCount_increments _
      | exact usize_available _
      | exact array_strict _
      | exact array_trusted _
      | exact array_available _
      | exact array_availableTrusted _
      | exact fallback_strict _
      | exact fallback_available _
      | exact fixedWidth_available _
      | exact runtime_getObjTagNat _
      | exact runtime_getTag _
      | exact runtime_isShared _
      | exact runtime_readProjections _
      | exact runtime_closureProjections _
      | exact runtime_closureMatches _
      | exact platform_available _
      | exact mutation_setters _
      | exact mutation_tagSetters _
      | exact literal_immediateNaturals _
      | exact literal_strings _
      | exact release_releases _
      | exact closureAllocation_partialApplications _
      | exact scalarBox_available _
      | exact float_strict _
      | exact float_available _
      | exact string_strict _
      | exact string_available _
      | exact name_available _
      | exact hash_available _
      | exact byteArray_available _
      | exact byteArray_availableTrusted _
      | exact cacheSets_grown _
    | post
      all_goals
        rename_i e _
        rw [tailCalls_exports (mapError_ok e)]
        exact .refl _
    | post
      rename_i e
      rw [tailCalls_exports (mapError_ok e)]
      exact .refl _

theorem plainSteps_grown : ∀ (steps : List ResidentLinker.Step) (m : Fir.Wasm.Module),
    Post (fun out => Grown m.exports out.exports) (applySteps false steps m)
  | [], m => by rw [applySteps]; exact .pure (.refl _)
  | step :: steps, m => by
    rw [applySteps]
    exact .bind _ (step_grown step m) fun a g =>
      fun out e => g.trans (plainSteps_grown steps a out e)

theorem persistent_grown (steps : Array ResidentLinker.Step) (m : Fir.Wasm.Module) :
    Post (fun out => Grown m.exports out.exports) (applyPersistentPlan steps m) := by
  intro out ok
  unfold applyPersistentPlan at ok
  peel ok
  all_goals cases ok
  · exact .refl _
  all_goals
    have grown := plainSteps_grown _ _ _ ‹applySteps _ _ _ = .ok _›
    exact grown

theorem plannedSteps_grown (n : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m : Fir.Wasm.Module),
      Post (fun out => Grown m.exports out.exports) (applyStepsPlanned n steps pending m) := by
  induction steps with
  | nil => intro pending m; rw [applyStepsPlanned]; exact persistent_grown _ _
  | cons step steps ih =>
    intro pending m
    rw [applyStepsPlanned]
    split
    · exact .bind _ (persistent_grown _ _) fun a first => fun out e => first.trans (ih _ (helperTailCalls n a) out e)
    split
    · exact .bind _ (persistent_grown _ _) fun a first => .bind _ (step_grown step a)
        fun b second => fun out e => (first.trans second).trans (ih _ _ out e)
    · exact ih _ _

/-- Pruning refuses a requested export that the module does not have. -/
theorem prune_available {m out : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    ∀ n ∈ exports, n ∈ m.exports := by
  unfold ResidentDeadCode.pruneToExports at ok
  obtain ⟨_, loop, _⟩ := boundOk ok
  clear ok
  rw [← Array.toArray_toList (xs := exports)] at loop ⊢
  generalize exports.toList = names at loop ⊢
  simp only [List.forIn_toArray] at loop
  intro n member
  induction names with
  | nil => simp at member
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    by_cases has : m.exports.contains x = true
    · rw [ite_eq_left has] at loop
      rcases (by simpa using member : n = x ∨ n ∈ xs) with rfl | old
      · exact Array.contains_iff_mem.mp has
      · exact ih loop (by simpa using old)
    · rw [ite_eq_right has] at loop
      cases loop

theorem sourceTailCalls_exports {steps : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : sourceTailCalls steps m = .ok out) : out.exports = m.exports := by
  rcases ResidentLinker.sourceTailCalls_ok ok with rfl | rfl <;> rfl

/-- The linker exports a requested name only if its input does, or a helper has it. -/
theorem linkModule_available {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {exports : Array Name} (public_ : policy.publicExports = some exports)
    (once : policy.validateEachStep = false)
    (ok : ResidentLinker.linkModule policy m = .ok out) :
    ∀ n ∈ exports, n ∈ m.exports ∨ Helper n := by
  unfold ResidentLinker.linkModule at ok
  simp only [public_, once] at ok
  peel ok
  all_goals try contradiction
  all_goals
    intro n requested
    have present := prune_available (transform_ok (by assumption)) n requested
    have grown := plannedSteps_grown _ _ _ _ _ ‹applyStepsPlanned _ _ _ _ = .ok _› n present
    rw [sourceTailCalls_exports ‹sourceTailCalls _ _ = .ok _›] at grown
    rw [← route_preserves_exports _ _ _ (mapError_ok (by assumption))]
    split at grown <;> exact grown
end

end FirTalos.Binary.HelperExports
