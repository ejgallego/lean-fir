module

public import FirTalos.Binary.OperationCode
public import FirTalos.Binary.BinaryPureBridge
public import FirTalos.Binary.HostedClosureStart
public import FirTalos.Binary.CoreHelperStays
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.Binary.HostedClosureStart

/-!
# The slots and the frontier through the linker

The linker counts two globals for each initializer and numbers its own globals from there. No step changes the
initializers, so the count of the source is the count at every step. The allocator comes before every other step that adds
a global, so its frontier is the first global behind the slots, and every later global is above it.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.CoreHelperStays
open FirTalos.Linker (Code PlanResult persistentPlan probeModule bind_ok Front Free Placed Moves regl)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan applyStepsPlanned
  helperTailCalls isTailCallStep requiresMaterializedBodies rewriteProbeName)
open Fir.Wasm.Emit.ResidentCache (cacheSetFunction installCacheAwareRewind)
open private installClosureApplicationGlobals from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (isClosureApplicationOperation)
open Fir.Wasm.Emit.ResidentRuntime (validateOutput)
open private step_preserves_data_and_init persistent_preserves_data_and_init persistent_preserves_globals
  from FirTalos.Binary.BinaryPureBridge
open private closureMatches_step_globals internalizeOperationsUnchecked_preserves_globals_init from FirTalos.Binary.HostedClosureStart

/-! ## What one step does to the globals -/

/-- The allocator takes the first global behind the slots when it is the first step that adds one. -/
theorem allocator_step_at {m out : Fir.Wasm.Module} (empty : m.globals = #[]) (ok : applyStep false .allocator m = .ok out) :
    ResidentAllocator.allocateFunction m.cacheGlobalCount ∈ out.functions ∧ out.globals.size = 1 := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentAllocator.install at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  peel ok
  all_goals
    cases ok
    exact ⟨Array.mem_append_right _ (by simp [ResidentAllocator.functions, empty]), by simp [empty]⟩

theorem allocator_step_grows {m out : Fir.Wasm.Module} (ok : applyStep false .allocator m = .ok out) :
    m.globals.size ≤ out.globals.size := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentAllocator.install at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  peel ok
  all_goals
    cases ok
    simp

theorem projections_step_grows {m out : Fir.Wasm.Module} (ok : applyStep false .closureProjections m = .ok out) :
    m.globals.size ≤ out.globals.size := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentRuntime.internalizeClosureProjections at ok
  cases has : m.runtimeOperations.any isClosureApplicationOperation <;>
    (dsimp only at ok; rw [has] at ok; simp only [Bool.false_eq_true, ↓reduceIte] at ok; peel ok; unfold validateOutput at ok; cases ok
     rw [(internalizeOperationsUnchecked_preserves_globals_init (out := out) (by assumption)).1])
  all_goals first | exact Nat.le_refl _ | simp [installClosureApplicationGlobals]

theorem rewind_globals {m out : Fir.Wasm.Module} {index : Nat} (ok : installCacheAwareRewind m index = .ok out) :
    out.globals = m.globals := by
  unfold installCacheAwareRewind at ok
  peel ok
  all_goals
    cases ok
    rfl

theorem cacheSets_step_grows {m out : Fir.Wasm.Module} (ok : applyStep false .cacheSets m = .ok out) :
    m.globals.size ≤ out.globals.size := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  revert out
  show Post (fun out => m.globals.size ≤ out.globals.size) (ResidentCache.internalizeCacheSets m false)
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact Nat.le_refl _
    | (rename_i out _; rw [rewind_globals (out := out) (by assumption)]; simp)
    | simp

/-- No step takes a global away. -/
theorem step_globals_grow (s : ResidentLinker.Step) {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    m.globals.size ≤ out.globals.size := by
  by_cases a : s = .allocator
  · subst a; exact allocator_step_grows ok
  by_cases b : s = .closureProjections
  · subst b; exact projections_step_grows ok
  by_cases c : s = .closureMatches
  · subst c; rw [(closureMatches_step_globals ok).1]
  by_cases d : s = .cacheSets
  · subst d; exact cacheSets_step_grows ok
  rw [(step_preserves_data_and_init s m out ok).2.2 a b c d]

theorem steps_globals_grow : ∀ (xs : List ResidentLinker.Step) {m out : Fir.Wasm.Module},
    applySteps false xs m = .ok out → m.globals.size ≤ out.globals.size
  | [], m, out, ok => by rw [applySteps] at ok; cases ok; exact Nat.le_refl _
  | s :: xs, m, out, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, later⟩ := bind_ok ok
    exact Nat.le_trans (step_globals_grow s first) (steps_globals_grow xs later)

/-- A plan takes its globals from the run on the probe, which starts with those of the module. -/
theorem plan_globals_grow {xs : Array ResidentLinker.Step} {m out : Fir.Wasm.Module} (ok : applyPersistentPlan xs m = .ok out) :
    m.globals.size ≤ out.globals.size := by
  rcases persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact Nat.le_refl _
  · rw [r.rest.2.2.2.2]
    exact steps_globals_grow (m := probeModule m) xs.toList r.steps

/-! ## The order of the steps -/

/-- The allocator comes before every other step that adds a global or reads how many there are. -/
def FrontierAhead : List ResidentLinker.Step → Prop
  | [] => True
  | s :: ss => s = .allocator ∨ (s ≠ .closureProjections ∧ s ≠ .closureMatches ∧ s ≠ .cacheSets ∧ FrontierAhead ss)

theorem FrontierAhead.drop {xs ys : List ResidentLinker.Step} (ahead : FrontierAhead (xs ++ ys)) (absent : .allocator ∉ xs) :
    FrontierAhead ys ∧ ∀ s ∈ xs, s ≠ .allocator ∧ s ≠ .closureProjections ∧ s ≠ .closureMatches ∧ s ≠ .cacheSets := by
  induction xs with
  | nil => exact ⟨ahead, fun _ h => nomatch h⟩
  | cons x xs ih =>
    rw [List.cons_append, FrontierAhead] at ahead
    simp only [List.mem_cons, not_or] at absent
    obtain ⟨a, b, c, rest⟩ := ahead.resolve_left (Ne.symm absent.1)
    obtain ⟨tail, each⟩ := ih rest absent.2
    refine ⟨tail, fun s mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨Ne.symm absent.1, a, b, c⟩
    · exact each s mem

/-- The allocator of a run that starts without globals has the first global behind the slots. -/
theorem steps_allocator_at : ∀ (xs ys : List ResidentLinker.Step) (m out : Fir.Wasm.Module), m.globals = #[] →
    FrontierAhead (xs ++ ys) → .allocator ∈ xs → applySteps false xs m = .ok out →
      Has out.functions [ResidentAllocator.allocateFunction m.cacheGlobalCount] ∧ 0 < out.globals.size
  | [], _, _, _, _, _, mem, _ => nomatch mem
  | s :: xs, ys, m, out, empty, ahead, mem, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, later⟩ := bind_ok ok
    rw [List.cons_append, FrontierAhead] at ahead
    by_cases is : s = .allocator
    · subst is
      obtain ⟨at_, one⟩ := allocator_step_at empty first
      exact ⟨(has_singleton at_).stay (allocateFunction_group _) (steps xs a out later),
        Nat.lt_of_lt_of_le (by omega) (steps_globals_grow xs later)⟩
    · obtain ⟨p, q, r, rest⟩ := ahead.resolve_left is
      have kept := step_preserves_data_and_init s m a first
      have count : a.cacheGlobalCount = m.cacheGlobalCount := by
        unfold Fir.Wasm.Module.cacheGlobalCount; rw [kept.2.1]
      rw [← count]
      exact steps_allocator_at xs ys a out ((kept.2.2 is p q r).trans empty) rest
        ((List.mem_cons.mp mem).resolve_left (Ne.symm is)) later

/-! ## The invariants -/

/-- The initializers are those of the source, so the number of slots is too. A global is there, which is the frontier, or
none is there and the allocator comes first. The probes of the plans keep this. -/
def SlotsReady (source : Fir.Wasm.Module) (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  m.initializers = source.initializers ∧ (0 < m.globals.size ∨ (m.globals = #[] ∧ FrontierAhead ss))

theorem SlotsReady.count {source m : Fir.Wasm.Module} {ss : List ResidentLinker.Step} (ready : SlotsReady source ss m) :
    m.cacheGlobalCount = source.cacheGlobalCount := by
  unfold Fir.Wasm.Module.cacheGlobalCount; rw [ready.1]

theorem slotsReady_invariant (source : Fir.Wasm.Module) : PlanInvariant (SlotsReady source) where
  probe h := ⟨h.1, h.2⟩
  step := by
    intro s ss m out _ h ok
    refine ⟨(step_preserves_data_and_init s m out ok).2.1.trans h.1, ?_⟩
    rcases h.2 with some_ | ⟨empty, ahead⟩
    · exact .inl (Nat.lt_of_lt_of_le some_ (step_globals_grow s ok))
    · rw [FrontierAhead] at ahead
      by_cases is : s = .allocator
      · subst is
        exact .inl (by rw [(allocator_step_at empty ok).2]; exact Nat.one_pos)
      · obtain ⟨p, q, r, rest⟩ := ahead.resolve_left is
        exact .inr ⟨((step_preserves_data_and_init s m out ok).2.2 is p q r).trans empty, rest⟩
  tails := by
    intro s ss m n tail h
    refine ⟨h.1, h.2.imp id fun ⟨empty, ahead⟩ => ⟨empty, ?_⟩⟩
    rw [FrontierAhead] at ahead
    rcases ahead with rfl | ahead
    · cases tail
    · exact ahead.2.2.2
  plan := by
    intro xs ss m out _ h ok
    refine ⟨(persistent_preserves_data_and_init ok).2.trans h.1, ?_⟩
    rcases h.2 with some_ | ⟨empty, ahead⟩
    · exact .inl (Nat.lt_of_lt_of_le some_ (plan_globals_grow ok))
    · by_cases mem : .allocator ∈ xs.toList
      · rcases persistentPlan xs m out ok with ⟨none, _⟩ | ⟨p, plan, r⟩
        · have : xs.toList = [] := by simpa using none
          simp [this] at mem
        · rw [r.rest.2.2.2.2]
          exact .inl (steps_allocator_at xs.toList ss (probeModule m) p empty ahead mem r.steps).2
      · obtain ⟨rest, each⟩ := ahead.drop mem
        exact .inr ⟨(persistent_preserves_globals each ok).trans empty, rest⟩

/-- `SlotsReady` for the modules that the linker really makes: the allocator that is there has the first global behind the
slots of the source. A probe has no bodies, so it cannot keep this. -/
def FrontierAt (source : Fir.Wasm.Module) (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  m.initializers = source.initializers ∧
    ((0 < m.globals.size ∧ Has m.functions [ResidentAllocator.allocateFunction source.cacheGlobalCount]) ∨
      (m.globals = #[] ∧ FrontierAhead ss))

theorem frontierAt_run (source : Fir.Wasm.Module) : RunInvariant (FrontierAt source) where
  cache := by
    intro ss m out h ok
    refine ⟨(step_preserves_data_and_init _ m out ok).2.1.trans h.1, ?_⟩
    rcases h.2 with ⟨some_, has⟩ | ⟨_, ahead⟩
    · exact .inl ⟨Nat.lt_of_lt_of_le some_ (step_globals_grow _ ok), has.stay (allocateFunction_group _) (step _ m out ok)⟩
    · rw [FrontierAhead] at ahead
      rcases ahead with is | ahead
      · cases is
      · exact absurd rfl ahead.2.2.1
  tails := by
    intro s ss m n tail h
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨some_, has⟩ | ⟨empty, ahead⟩
    · exact .inl ⟨some_, has.stay (allocateFunction_group _) (tails_stay n m)⟩
    · rw [FrontierAhead] at ahead
      rcases ahead with rfl | ahead
      · cases tail
      · exact .inr ⟨empty, ahead.2.2.2⟩
  plan := by
    intro xs ss m out _ h ok
    refine ⟨(persistent_preserves_data_and_init ok).2.trans h.1, ?_⟩
    rcases h.2 with ⟨some_, has⟩ | ⟨empty, ahead⟩
    · exact .inl ⟨Nat.lt_of_lt_of_le some_ (plan_globals_grow ok), plan_keeps ok (allocateFunction_group _) has⟩
    · by_cases mem : .allocator ∈ xs.toList
      · rcases persistentPlan xs m out ok with ⟨none, _⟩ | ⟨p, plan, r⟩
        · have : xs.toList = [] := by simpa using none
          simp [this] at mem
        · obtain ⟨has, some_⟩ := steps_allocator_at xs.toList ss (probeModule m) p empty ahead mem r.steps
          have count : (probeModule m).cacheGlobalCount = source.cacheGlobalCount := by
            unfold Fir.Wasm.Module.cacheGlobalCount; exact congrArg (2 * ·.size) h.1
          rw [count] at has
          refine .inl ⟨by rw [r.rest.2.2.2.2]; exact some_, plan_new r has fun f at_ => ?_⟩
          rw [List.mem_singleton.mp at_]
          exact allocateFunction_real _
      · obtain ⟨rest, each⟩ := ahead.drop mem
        exact .inr ⟨(persistent_preserves_globals each ok).trans empty, rest⟩

end FirTalos.Binary.HelperStays
