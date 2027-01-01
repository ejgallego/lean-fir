module

public import Fir.Compiler.RuntimeOps
public import FirTalos.Binary.LinkerAdapt
public import FirTalos.ExportRoutingRefinementRoute
import all FirTalos.ExportRoutingRefinementRoute

/-!
# The runtime operations of a routed module

The table of runtime operations of a module lists the operations that its functions call.
Export routing moves the body of an exported constant to the end of the functions, so the order
of first use changes, but the operations stay the same: the moved body is kept under the name of
the evaluator, and the cache read calls only the cache operation that routing asks the table to
have. Nothing here uses the validator.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open FirTalos.Linker (targets targetsOne)
open FirTalos.ExportRoutingRefinement
open Fir.Wasm.Emit.CachedExport (freshEvaluator)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private one_internal from FirTalos.ExportRoutingRefinementRoute

/-! ### What the collector collects -/

private abbrev State := Array RuntimeOp × Std.HashSet RuntimeOp
private abbrev visit := collectRuntimeOpsFrom.collectInstruction

/-- The set of the collector holds only operations of its array. -/
private def Good (s : State) : Prop := ∀ op ∈ s.2, op ∈ s.1

private theorem list_spec {α : Type} {f : State → α → State} {tg : α → List CallTarget} {xs : List α}
    {s : State} (ok : Good s)
    (each : ∀ i ∈ xs, ∀ t, Good t → Good (f t i) ∧ ∀ op, op ∈ (f t i).1 ↔ op ∈ t.1 ∨ .runtime op ∈ tg i) :
    Good (xs.foldl f s) ∧
      ∀ op, op ∈ (xs.foldl f s).1 ↔ op ∈ s.1 ∨ ∃ i ∈ xs, CallTarget.runtime op ∈ tg i := by
  induction xs generalizing s with
  | nil => exact ⟨ok, fun op => by simp⟩
  | cons x xs ih =>
    obtain ⟨good, first⟩ := each x List.mem_cons_self s ok
    obtain ⟨last, rest⟩ := ih good fun i h => each i (List.mem_cons_of_mem _ h)
    refine ⟨last, fun op => ?_⟩
    rw [List.foldl_cons, rest, first]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem targets_mem {t : CallTarget} : ∀ {p : List Instruction}, t ∈ targets p ↔ ∃ i ∈ p, t ∈ targetsOne i
  | [] => by simp [targets]
  | i :: is => by
    rw [targets, List.mem_append, targets_mem (p := is)]
    simp only [List.mem_cons, exists_eq_or_imp]

private theorem visit_spec (i : Instruction) (s : State) (ok : Good s) :
    Good (visit s i) ∧ ∀ op, op ∈ (visit s i).1 ↔ op ∈ s.1 ∨ CallTarget.runtime op ∈ targetsOne i := by
  rw [visit, collectRuntimeOpsFrom.collectInstruction.eq_def]
  generalize hi : i = current
  split
  · rename_i operation
    simp only [targetsOne, List.mem_singleton, CallTarget.runtime.injEq]
    split
    · rename_i seen
      refine ⟨ok, fun op => ⟨.inl, ?_⟩⟩
      rintro (old | rfl)
      · exact old
      · exact ok op (Std.HashSet.mem_iff_contains.mpr seen)
    · refine ⟨fun op member => ?_, fun op => ?_⟩
      · rcases Std.HashSet.mem_insert.mp member with eq | old
        · exact Array.mem_push.mpr (.inr (beq_iff_eq.mp eq).symm)
        · exact Array.mem_push.mpr (.inl (ok op old))
      · exact Array.mem_push
  · rename_i body
    have h := list_spec (xs := body) (f := visit) (tg := targetsOne) ok fun j _ => visit_spec j
    simpa only [targetsOne, targets_mem] using h
  · rename_i body
    have h := list_spec (xs := body) (f := visit) (tg := targetsOne) ok fun j _ => visit_spec j
    simpa only [targetsOne, targets_mem] using h
  · rename_i yes no
    have left := list_spec (xs := yes) (f := visit) (tg := targetsOne) ok fun j _ => visit_spec j
    have right := list_spec (xs := no) (f := visit) (tg := targetsOne) left.1 fun j _ => visit_spec j
    refine ⟨right.1, fun op => ?_⟩
    rw [right.2, left.2]
    simp only [targetsOne, List.mem_append, targets_mem, or_assoc]
  · rename_i notCall notBlock notLoop notIf
    refine ⟨ok, fun op => ⟨.inl, ?_⟩⟩
    rintro (old | hit)
    · exact old
    · exfalso
      cases current with
      | call t =>
        cases t with
        | runtime o => exact notCall o rfl
        | declaration n => simp [targetsOne] at hit
      | block l b => exact notBlock l b rfl
      | loop l b => exact notLoop l b rfl
      | ifElse a b => exact notIf a b rfl
      | _ => simp [targetsOne] at hit
termination_by sizeOf i
decreasing_by
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    subst i
    simp_wf
    omega

/-- **The collector collects the operations that some body calls**, at any depth. -/
theorem mem_collectRuntimeOps {functions : Array Function} {op : RuntimeOp} :
    op ∈ collectRuntimeOps functions ↔ ∃ f ∈ functions, CallTarget.runtime op ∈ targets f.body := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  have empty : Good (#[], Array.foldl (fun seen operation => seen.insert operation)
      (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + functions.size)) (#[] : Array RuntimeOp)) :=
    fun op h => (Std.HashSet.not_mem_emptyWithCapacity h).elim
  have h := list_spec (xs := functions.toList) (tg := fun f : Function => targets f.body)
    (f := fun state function => function.body.foldl visit state) empty
    fun f _ t good => by
      have one := list_spec (xs := f.body) (f := visit) (tg := targetsOne) good fun j _ => visit_spec j
      simpa only [targets_mem] using one
  rw [h.2 op]
  simp

/-! ### Routing -/

/-- A request changes nothing, or installs a cache read whose operation is in the table. -/
theorem routeOne_table {n out : Fir.Wasm.Module} {name : Name} (ok : routeOne n name = .ok out) :
    out = n ∨ ∃ i s, i < n.functions.size ∧ RuntimeOp.cacheSet s.name s.kind ∈ n.runtimeOperations ∧
      out = replace n i s := by
  cases init : n.initializers.findIdx? (· == name) with
  | none =>
    left
    simp [routeOne, init, pure, Except.pure] at ok
    exact ok.symm
  | some slot =>
    cases found : n.functions.findIdx? (·.name == name) with
    | none =>
      left
      simp [routeOne, init, found, pure, Except.pure] at ok
      exact ok.symm
    | some i =>
      obtain ⟨kind, _, table, outEq⟩ := one_internal init found ok
      have e := outEq 0 0
      split at e
      · exact .inl e
      · exact .inr ⟨i, ⟨name, kind, slot, 0, 0⟩, (selected found).1, table, e⟩

/-- The installation of a cache read keeps the operations that the bodies call, when the table
has the operation of the cache. -/
theorem replace_calls {n : Fir.Wasm.Module} {i : Nat} (s : Slot) (hi : i < n.functions.size) (op : RuntimeOp) :
    (∃ f ∈ (replace n i s).functions, CallTarget.runtime op ∈ targets f.body) ↔
      (∃ f ∈ n.functions, CallTarget.runtime op ∈ targets f.body) ∨ op = .cacheSet s.name s.kind := by
  have old : n.functions[i]! ∈ n.functions := by rw [atBang hi]; exact Array.getElem_mem hi
  have load : CallTarget.runtime op ∈ targets (loadBody s.name s.slot s.kind (freshEvaluator n s.name)) ↔
      op = .cacheSet s.name s.kind := by
    simp [loadBody, targets, targetsOne]
  unfold ExportRoutingRefinement.replace
  dsimp only
  constructor
  · rintro ⟨f, mem, hit⟩
    rcases Array.mem_push.mp mem with mem | rfl
    · rw [Array.set!_eq_setIfInBounds] at mem
      rcases Array.mem_or_eq_of_mem_setIfInBounds mem with mem | rfl
      · exact .inl ⟨f, mem, hit⟩
      · exact .inr (load.mp hit)
    · exact .inl ⟨_, old, hit⟩
  · rintro (⟨f, mem, hit⟩ | rfl)
    · obtain ⟨j, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
      by_cases same : j = i
      · subst same
        refine ⟨_, Array.mem_push.mpr (.inr rfl), ?_⟩
        rw [atBang hi]; exact hit
      · refine ⟨n.functions[j], Array.mem_push.mpr (.inl ?_), hit⟩
        rw [Array.set!_eq_setIfInBounds]
        refine Array.mem_iff_getElem.mpr ⟨j, by simpa using lt, ?_⟩
        grind
    · refine ⟨{ n.functions[i]! with locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) },
        Array.mem_push.mpr (.inl ?_), load.mpr rfl⟩
      rw [Array.set!_eq_setIfInBounds]
      exact Array.mem_setIfInBounds hi

variable {m r : Fir.Wasm.Module} {names : Array Name}

/-- Routing keeps the table of runtime operations. -/
theorem route_runtimeOperations (ok : route m names = .ok r) : r.runtimeOperations = m.runtimeOperations := by
  rw [route, ← Array.foldlM_toList] at ok
  generalize names.toList = l at ok
  induction l generalizing m with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases first : routeOne m x with
    | error e => rw [first] at ok; cases ok
    | ok mid =>
      rw [first] at ok
      exact (ih ok).trans (routeOne_preserves_runtimeOperations m x mid first)

/-- **Routing keeps the set of runtime operations that the functions call.** When the table of
the module has exactly the operations of its functions, the functions of the routed module call
exactly the operations of that table. -/
theorem route_covers (ok : route m names = .ok r)
    (covers : ∀ op, op ∈ collectRuntimeOps m.functions ↔ op ∈ m.runtimeOperations) :
    ∀ op, op ∈ collectRuntimeOps r.functions ↔ op ∈ m.runtimeOperations := by
  rw [route, ← Array.foldlM_toList] at ok
  generalize names.toList = l at ok
  induction l generalizing m with
  | nil => cases ok; exact covers
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases first : routeOne m x with
    | error e => rw [first] at ok; cases ok
    | ok mid =>
      rw [first] at ok
      have table := routeOne_preserves_runtimeOperations m x mid first
      rw [← table]
      refine ih (fun op => ?_) ok
      rw [table]
      rcases routeOne_table first with rfl | ⟨i, s, hi, has, rfl⟩
      · exact covers op
      · rw [mem_collectRuntimeOps, replace_calls s hi, ← mem_collectRuntimeOps, covers]
        exact ⟨fun h => h.elim id (fun e => e ▸ has), .inl⟩

/-- One-way variant: routing keeps every collected runtime operation inside the module's table. -/
theorem route_covers_sub (ok : route m names = .ok r)
    (covers : ∀ op, op ∈ collectRuntimeOps m.functions → op ∈ m.runtimeOperations) :
    ∀ op, op ∈ collectRuntimeOps r.functions → op ∈ m.runtimeOperations := by
  rw [route, ← Array.foldlM_toList] at ok
  generalize names.toList = l at ok
  induction l generalizing m with
  | nil => cases ok; exact covers
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases first : routeOne m x with
    | error e => rw [first] at ok; cases ok
    | ok mid =>
      rw [first] at ok
      have table := routeOne_preserves_runtimeOperations m x mid first
      rw [← table]
      refine ih (fun op hop => ?_) ok
      rw [table]
      rcases routeOne_table first with rfl | ⟨i, s, hi, has, rfl⟩
      · exact covers op hop
      · rw [mem_collectRuntimeOps, replace_calls s hi, ← mem_collectRuntimeOps] at hop
        exact hop.elim (covers op) (fun e => e ▸ has)

/-- The same for the table of the routed module. -/
theorem route_covers_table (ok : route m names = .ok r)
    (covers : ∀ op, op ∈ collectRuntimeOps m.functions ↔ op ∈ m.runtimeOperations) :
    ∀ op, op ∈ collectRuntimeOps r.functions ↔ op ∈ r.runtimeOperations := by
  rw [route_runtimeOperations ok]; exact route_covers ok covers

theorem route_covers_table_sub (ok : route m names = .ok r)
    (covers : ∀ op, op ∈ collectRuntimeOps m.functions → op ∈ m.runtimeOperations) :
    ∀ op, op ∈ collectRuntimeOps r.functions → op ∈ r.runtimeOperations := by
  rw [route_runtimeOperations ok]; exact route_covers_sub ok covers

/-- Routing keeps a table without duplicates. -/
theorem route_nodup (ok : route m names = .ok r) (nodup : m.runtimeOperations.toList.Nodup) :
    r.runtimeOperations.toList.Nodup := by
  rw [route_runtimeOperations ok]; exact nodup

end FirTalos.RoutedOps
