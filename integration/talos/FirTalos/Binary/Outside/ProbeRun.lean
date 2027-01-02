module

public import FirTalos.Binary.Outside.ProbePlan
import all FirTalos.Binary.JointLink

/-!
# Declaration blocks throughout the persistent plan

The stage invariant of `Joint.planned_table` can carry one more fact.
Every declaration, including those outside the table, has a nonempty
replacement that falls through. The cache step is identity there,
and each batch is justified on the actual probe.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (substOne keep andThen planCode persistentPlan bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applyStep applyPersistentPlan applyStepsPlanned helperTailCalls
  isTailCallStep requiresMaterializedBodies)
open private cache_table plan_caches unmoved_invariant from FirTalos.Binary.JointLink

variable {Own : CallTarget → Prop} {make : Make} {source : FwModule}
variable {G : Maker} {D : RuntimeOp → Prop} {I : List ResidentLinker.Step → FwModule → Prop}

private theorem cache_batch {m out : FwModule} (own : CachesAt G D m)
    (caches : ∀ op, ResidentCache.isCacheSet op = true → D op)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (ok : applyStep false .cacheSets m = .ok out) (k : Nat) :
    ∃ c, Stage G D k m.functions out.functions c ∧ MarkerStage m.closureDescriptors m.functions out.functions c ∧
      TableStage make source Own out.functions c ∧ Preserves c ∧ FloorAt out c := by
  let targets : CallTarget → Prop := fun t => Own t ∨ ∃ n, t = .declaration n
  have separate (op) (h : targets (.runtime op)) : ResidentCache.isCacheSet op = false := by
    rcases h with ok | ⟨_, bad⟩
    · exact apart op ok
    · cases bad
  obtain ⟨c, stage, mark, stays, floor⟩ := cache_table (make := fun _ _ _ _ => False)
    (source := source) (Own := targets) own caches separate ok k
  have fixed (t) (h : targets t) : c t = [.call t] :=
    (stays t h).resolve_right (by rintro ⟨_, bad, _⟩; exact bad)
  exact ⟨c, stage, mark, fun t h => .inl (fixed t (.inl h)),
    .of_declarations (fun n => .inl ⟨n, fixed _ (.inr ⟨n, rfl⟩)⟩), floor⟩

theorem planned (H : HelperInstalled Own make) (inv : PlanInvariant I)
    (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (caches : ∀ op, ResidentCache.isCacheSet op = true → D op)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → KnownUnder I G D s) (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, (s ≠ .cacheSets ∧ isTailCallStep s = false) ∧ KnownUnder I G D s)
    (allowed : ∀ s ∈ pending.toList ++ steps, Allowed s)
    {m out : FwModule} (ready : I (pending.toList ++ steps) m) (named : H.Names source (pending.toList ++ steps) m)
    (last : QuietEnd (pending.toList ++ steps)) (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, Stage G D k m.functions out.functions c ∧ MarkerStage m.closureDescriptors m.functions out.functions c ∧
      TableStage make source Own out.functions c ∧ Preserves c ∧ FloorAt out c := by
  have names := H.names source
  have oneBatch : ∀ {rest : List ResidentLinker.Step} {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, (s ≠ .cacheSets ∧ isTailCallStep s = false) ∧ KnownUnder I G D s) →
      (∀ s ∈ rest.head?, s = .cacheSets ∨ isTailCallStep s = true) →
      (∀ s ∈ xs.toList, Allowed s) →
      I (xs.toList ++ rest) a → H.Names source (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
      ∃ c, Stage G D k a.functions b.functions c ∧ MarkerStage a.closureDescriptors a.functions b.functions c ∧
        TableStage make source Own b.functions c ∧ Preserves c ∧
        ∀ op, ResidentCache.isCacheSet op = true → c (.runtime op) = [.call (.runtime op)] := by
    intro rest xs a b known closed can ready named ok
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨keep, .refl _ _, .refl _ _, .keep _, .keep, fun _ _ => rfl⟩
    · refine ⟨planCode plan,
        plan_stage_of inv rest (fun s mem => ⟨(known s mem).1.2, (known s mem).2 (known s mem).1.2⟩) ready r k,
        plan_marked (fun s mem => ⟨(known s mem).1.2, (known s mem).1.1⟩) r a.closureDescriptors,
        table_plan r (fun s mem => (known s mem).1.2) fun t own => ?_,
        ProbeFlow.plan r (batch (ss := rest)
          ⟨fun s mem => (known s (by simpa using mem)).1, closed⟩ can _ _ r.steps),
        fun op set => plan_caches r (fun s mem => (known s mem).1) set⟩
      exact H.batch source t own ⟨fun s mem => (known s (by simpa using mem)).1, closed⟩ (names.probe named) r.steps
  have later {a : Array FwFunction} {b : FwModule} {c d : Linker.Code}
      (one : ∀ op, ResidentCache.isCacheSet op = true → c (.runtime op) = [.call (.runtime op)])
      (two : FloorAt b d) : FloorAt b (andThen c d) := by
    intro op set
    rw [andThen, one op set, FirTalos.Linker.subst_single, substOne]
    exact two op set
  induction steps generalizing pending m out with
  | nil =>
    rw [applyStepsPlanned] at ok
    obtain ⟨c, one, mark, table, flow, sets⟩ := oneBatch known (by simp)
      (fun s mem => allowed s (List.mem_append_left _ mem)) ready named ok
    exact ⟨c, one, mark, table, flow, fun op set => .inl (sets op set)⟩
  | cons s xs ih =>
    have rest := ih fun t mem => all t (List.mem_cons_of_mem s mem)
    have earlier := fun t (mem : t ∈ pending.toList) => allowed t (List.mem_append_left _ mem)
    have after : ∀ t ∈ (#[] : Array ResidentLinker.Step).toList ++ xs, Allowed t := by
      simpa using (fun t (mem : t ∈ xs) => allowed t (List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
    have light := fun t (mem : t ∈ pending) => (known t mem).1.2
    have tables := fun a (first : applyPersistentPlan pending m = .ok a) =>
      congrArg Prod.snd (FirTalos.Binary.ClosureTables.persistent pending m a first)
    have ended := (List.pairwise_append.mp last).2.1
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one, mark, table, flow, sets⟩ := oneBatch known (by simp [tail]) earlier ready named first
      obtain ⟨d, two, more, table', flow', floor⟩ := rest #[] (by simp) after (inv.tails k tail (inv.plan light ready first))
        (names.tails k tail (names.plan light named first)) (List.pairwise_cons.mp ended).2 run
      rw [show (helperTailCalls k a).closureDescriptors = m.closureDescriptors from tables a first] at more
      have mid : Stage G D k a.functions (helperTailCalls k a).functions keep := tails_stage k a
      refine ⟨_, (one.trans mid).trans two, (mark.trans (tails_marked k a m.closureDescriptors)).trans more,
        (table.trans (.keep _) mid).trans table' two, (flow.trans .keep).trans flow',
        later (a := a.functions) (fun op set => ?_) floor⟩
      rw [andThen, sets op set, FirTalos.Linker.subst_keep]
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have cache : s = .cacheSets := by
        cases s <;> first | rfl |
          (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
          (simp only [isTailCallStep, not_true_eq_false] at plain)
      subst cache
      obtain ⟨c, one, mark, table, flow, sets⟩ := oneBatch known (by simp) earlier ready named first
      have left := inv.plan light ready first
      obtain ⟨d, two, put, table', flow', floor⟩ := cache_batch (make := make) (source := source) (own a left) caches apart second k
      obtain ⟨e, three, more, table'', flow'', final⟩ := rest #[] (by simp) after (inv.step rfl left second)
        (names.step rfl (names.plan light named first) second) (List.pairwise_cons.mp ended).2 run
      rw [show a.closureDescriptors = m.closureDescriptors from tables a first] at put
      rw [show b.closureDescriptors = m.closureDescriptors from
        (congrArg Prod.snd (FirTalos.Binary.ClosureTables.step _ a b second)).trans (tables a first)] at more
      refine ⟨_, (one.trans two).trans three, (mark.trans put).trans more,
        (table.trans table' two).trans table'' three, (flow.trans flow').trans flow'', fun op set => ?_⟩
      have still := planned_invariant (unmoved_invariant b.globals b.initializers) k xs #[] (by simp) b out
        ⟨fun s mem => (List.pairwise_cons.mp ended).1 s (by simpa using mem) rfl, rfl, rfl⟩ run
      have same : andThen c d (.runtime op) = d (.runtime op) := by
        rw [andThen, sets op set, FirTalos.Linker.subst_single, substOne]
      rcases floor op set with stays | ⟨f, ⟨k', x, made, code, index⟩, root⟩
      · rw [andThen, same, stays, FirTalos.Linker.subst_single, substOne]
        exact final op set
      · have fixed : andThen (andThen c d) e (.runtime op) = [.call (.declaration f.name)] := by
          rw [andThen, same, code, FirTalos.Linker.subst_single, substOne]
          rcases two.code op (caches op set) with stays | ⟨g, _, rooted, calls⟩
          · rw [code] at stays; cases stays
          · rw [code, Calls, CallsOne] at calls
            obtain ⟨h, mem, named⟩ := rooted.here
            rw [calls.1, ← named.name]; exact three.calls h mem
        refine .inr ⟨f, ⟨k', x, made, fixed, fun y is => ?_⟩, three.roots f root⟩
        have count : out.cacheGlobalCount = b.cacheGlobalCount := by
          unfold Fir.Wasm.Module.cacheGlobalCount; rw [still.2.2]
        rw [count, still.2.1]
        exact index y is
    · rename_i light'
      refine rest (pending.push s) (fun t mem => ?_) (by simpa using allowed)
        (by simpa using ready) (by simpa using named)
        (by simpa using last) ok
      rcases Array.mem_push.mp mem with mem | rfl
      · exact known t mem
      · have other : t ≠ .cacheSets := by rintro rfl; exact light' rfl
        exact ⟨⟨other, by simpa using plain⟩, all t (by simp) other⟩

end FirTalos.Linking.Joint.ProbeFlow
