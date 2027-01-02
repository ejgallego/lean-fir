module

public import FirTalos.Binary.JointClosure
import all Fir.Wasm.Emit.ResidentCache
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.AllocOpsPlaced
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.Binary.ExternalFinish

/-!
# One run of the linker for a whole table

A table gives its linker part as one `HelperInstalled`. `planned_table` runs the steps of the linker once, for the
core and cache operations, for the table and for the floor of the cache helpers, and gives one code map for all of
them. `link_table` takes this through pruning, and `compiled_table` is the result for a compiled binary.

Nothing here knows a family, and nothing assumes that the program has no closures.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (subst substOne keep andThen planCode PlanResult persistentPlan planTargets_defined planTargets
  probeModule bind_ok rewriteFunctionBatch_keeps Front Free Placed)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan applyStepsPlanned
  helperTailCalls isTailCallStep requiresMaterializedBodies rewriteFunctionBatch RewritePlan
  rewriteProbeName rewriteProbeLabel)
open private step_preserves_data_and_init persistent_preserves_data_and_init from FirTalos.Binary.BinaryPureBridge
open Fir.Wasm.Emit.ResidentCache (cacheSetFunction installCacheAwareRewind u32)
open private heapStartGlobal from Fir.Wasm.Emit.ResidentPanicReport
open private link_joint_post from FirTalos.Binary.ExternalFinish
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint from FirTalos.Binary.AllocOpsPlaced
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)

variable {Own : CallTarget → Prop} {make : Make} {source : FwModule}

/-! ## 1. The code for the calls of the table -/

/-- The code `c` for each call in `Own` is the call itself, or the code that the family makes, whose helper is in `b`. -/
def TableStage (make : Make) (source : FwModule) (Own : CallTarget → Prop) (b : Array FwFunction) (c : Linker.Code) : Prop :=
  ∀ t, Own t → c t = [.call t] ∨ ∃ fs, make source t (c t) fs ∧ (∀ f ∈ fs.head?, Rooted b f) ∧
    Calls (fun n => ∃ f ∈ fs.head?, n = f.name) (c t)

theorem TableStage.keep (b : Array FwFunction) : TableStage make source Own b keep := fun _ _ => .inl rfl

theorem TableStage.trans {G : Maker} {D : RuntimeOp → Prop} {k : Nat} {a b : Array FwFunction} {c d : Linker.Code}
    (one : TableStage make source Own a c) (two : TableStage make source Own b d) (next : Stage G D k a b d) :
    TableStage make source Own b (andThen c d) := by
  intro t own
  rcases one t own with same | ⟨fs, made, root, calls⟩
  · rw [andThen, same, FirTalos.Linker.subst_single, substOne]
    exact two t own
  · have fixed : subst d (c t) = c t := by
      refine subst_fixed (P := fun n => ∃ f ∈ fs.head?, n = f.name) (fun n ⟨f, mem, e⟩ => ?_) _ calls
      obtain ⟨g, inside, same⟩ := (root f mem).here
      rw [e, ← same.name]; exact next.calls g inside
    rw [andThen, fixed]
    exact .inr ⟨fs, made, fun f mem => next.roots f (root f mem), calls⟩

/-- The names of the helpers in the probe are in the output. -/
private theorem plan_probed {steps : Array ResidentLinker.Step} {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult steps m out p plan) (light : ∀ s ∈ steps, isTailCallStep s = false) {n : Name}
    (helper : isHelper n = true) (there : ∃ g ∈ p.functions, g.name = n) : ∃ g ∈ out.functions, g.name = n := by
  have names : Names m.functions out.functions := by
    obtain ⟨fs, mapped, eq⟩ := r.functions
    intro f mem
    obtain ⟨g, at_, one⟩ := mapM_image mapped f mem
    exact ⟨g, by rw [eq]; exact Array.mem_append_left _ at_, (rewriteFunctionBatch_keeps (plan_stays r mem) one).name⟩
  have track := steps_track (W := fun _ => False) steps.toList
    (fun s mem => ⟨light s (by simpa using mem), fun _ h => h.elim⟩) (probeModule m) p r.steps
  obtain ⟨g, mem, name⟩ := there
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  obtain ⟨fs, _, eq⟩ := r.functions
  rcases Nat.lt_trichotomy i m.functions.size with small | rfl | big
  · obtain ⟨g', there, link⟩ := track i { m.functions[i] with body := [] } (by
      simp only [probeModule]; rw [Array.getElem?_push_lt (by simpa using small)]; simp)
    rw [Array.getElem?_eq_getElem lt] at there
    cases there
    obtain ⟨k, mem, same⟩ := names _ (Array.getElem_mem small)
    exact ⟨k, mem, same.trans (link.name.symm.trans name)⟩
  · have := r.probe
    rw [getElem!_pos p.functions _ lt, name] at this
    rw [this] at helper
    exact absurd helper (by decide +kernel)
  · refine ⟨_, ?_, name⟩
    rw [eq]
    refine Array.mem_append_right _ (Array.mem_iff_getElem.mpr ⟨i - (m.functions.size + 1), by simp; omega, ?_⟩)
    rw [Array.getElem_extract]
    congr 1; omega

/-- What the batch does on the probe is what the plan puts in the place of the calls. -/
theorem table_plan {steps : Array ResidentLinker.Step} {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult steps m out p plan) (light : ∀ s ∈ steps, isTailCallStep s = false)
    (batch : ∀ t, Own t → StepAt (make source t) t (probeModule m) p) :
    TableStage make source Own out.functions (planCode plan) := by
  intro t own
  rcases r.code t with same | ⟨i, l, target, block⟩
  · exact .inl same
  obtain ⟨q, kind, rows⟩ := batch t own
  let probe : FwFunction := { name := rewriteProbeName, params := #[], results := #[], locals := #[]
                              body := (planTargets m).toList.zipIdx.map fun (t, i) =>
                                Instruction.block (rewriteProbeLabel i) [.call t] }
  have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
    simp only [probeModule]
    rw [Array.getElem?_push, ite_eq_left (by simp)]
  have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide_names, fun i mem => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
  obtain ⟨g, there, put⟩ := rows _ _ at_ cells
  have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call t]) := by
    show (List.map _ _)[i]? = _
    rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]; simp
  have := put i _ here
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
  rw [getElem!_pos p.functions _ lt, eq, this] at block
  cases block
  rcases kind with same | ⟨fs, made, root, calls⟩
  · exact .inl same
  · refine .inr ⟨fs, made, fun f mem => ?_, calls⟩
    have rooted := root f mem
    refine ⟨?_, rooted.settled, ?_, rooted.helper, rooted.real⟩
    · obtain ⟨g, mem, same⟩ := plan_new r (fs := [f]) (fun k mem => by rw [List.mem_singleton.mp mem]; exact rooted.here)
        (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨rooted.real, rooted.helper⟩) f (by simp)
      exact ⟨g, mem, same⟩
    · exact (rooted.settled.calls.and _ rooted.calls).imp (fun n h => plan_probed r light h.1 h.2) _

/-! ## 2. The floor of the cache helpers

The step for the caches puts the floor behind all globals of the runtime, and no later step adds a global. So the
floor is known by its first value, which is not 0. The two globals of an application start with 0. -/

/-- The step adds no global. -/
def quiet : ResidentLinker.Step → Bool
  | .allocator | .closureProjections | .closureMatches | .cacheSets => false
  | _ => true

def isCaches : ResidentLinker.Step → Bool
  | .cacheSets => true
  | _ => false

/-- Behind the step for the caches come only steps that add no global. -/
def QuietEnd (ss : List ResidentLinker.Step) : Prop := ss.Pairwise fun a b => isCaches a = true → quiet b = true

theorem quietEnd_invariant : PlanInvariant (fun ss _ => QuietEnd ss) where
  probe h := h
  step _ h _ := (List.pairwise_cons.mp h).2
  tails _ _ h := (List.pairwise_cons.mp h).2
  plan _ h _ := (List.pairwise_append.mp h).2.1

theorem closed_quietEnd (m : FwModule) (exports : Array Name) :
    QuietEnd (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList := by
  simp only [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
    ResidentLinker.commonSteps, Array.toList_append, Array.toList_filter]
  cases getTag : m.runtimeOperations.contains .getTag <;>
    cases shared : m.runtimeOperations.contains .isShared <;>
      simp [List.filter, QuietEnd, isCaches, quiet, ResidentLinker.closedApplicationFamilySteps]

private theorem step_quiet {s : ResidentLinker.Step} (still : quiet s = true) {m out : FwModule}
    (ok : applyStep false s m = .ok out) : out.globals = m.globals ∧ out.initializers = m.initializers := by
  have h := step_preserves_data_and_init s m out ok
  exact ⟨h.2.2 (by rintro rfl; cases still) (by rintro rfl; cases still) (by rintro rfl; cases still)
    (by rintro rfl; cases still), h.2.1⟩

private theorem steps_quiet : ∀ (xs : List ResidentLinker.Step), (∀ s ∈ xs, quiet s = true) → ∀ {m out : FwModule},
    applySteps false xs m = .ok out → out.globals = m.globals ∧ out.initializers = m.initializers
  | [], _, m, out, ok => by rw [applySteps] at ok; cases ok; exact ⟨rfl, rfl⟩
  | s :: xs, all, m, out, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, ok⟩ := bind_ok ok
    have one := step_quiet (all s (by simp)) first
    have more := steps_quiet xs (fun s mem => all s (List.mem_cons_of_mem _ mem)) ok
    exact ⟨more.1.trans one.1, more.2.trans one.2⟩

/-- Quiet steps keep the globals. -/
private def Unmoved (globals : Array GlobalDecl) (initializers : Array Name) (ss : List ResidentLinker.Step)
    (m : FwModule) : Prop :=
  (∀ s ∈ ss, quiet s = true) ∧ m.globals = globals ∧ m.initializers = initializers

private theorem unmoved_invariant (globals : Array GlobalDecl) (initializers : Array Name) :
    PlanInvariant (Unmoved globals initializers) where
  probe h := h
  step _ h ok :=
    have one := step_quiet (h.1 _ (List.mem_cons_self ..)) ok
    ⟨fun s mem => h.1 s (List.mem_cons_of_mem _ mem), one.1.trans h.2.1, one.2.trans h.2.2⟩
  tails _ _ h := ⟨fun s mem => h.1 s (List.mem_cons_of_mem _ mem), h.2⟩
  plan := by
    intro xs ss m out _ h ok
    refine ⟨fun s mem => h.1 s (List.mem_append_right _ mem), ?_⟩
    rcases persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, _, r⟩
    · exact h.2
    · have one := steps_quiet xs.toList (fun s mem => h.1 s (List.mem_append_left _ mem)) r.steps
      exact ⟨r.rest.2.2.2.2.trans (one.1.trans h.2.1), r.rest.2.1.trans (one.2.trans h.2.2)⟩

/-- The global that the step for the caches adds. -/
def floorGlobal : GlobalDecl := { kind := .uint32, init := .i32 (u32 Concrete.heapBase) }

/-- The floor of the helper `f` is a global of `m` behind the globals of the program, or `m` does not have it. -/
def FloorMade (m : FwModule) (op : RuntimeOp) (p : List Ins) (f : FwFunction) : Prop :=
  ∃ k floor, cacheSetFunction k op floor = .ok f ∧ p = [.call (.declaration f.name)] ∧
    ∀ x, floor = some x → m.cacheGlobalCount ≤ x ∧ ∀ v, m.globals[x - m.cacheGlobalCount]? = some v → v = floorGlobal

def FloorAt (m : FwModule) (c : Linker.Code) : Prop :=
  ∀ op, ResidentCache.isCacheSet op = true → c (.runtime op) = [.call (.runtime op)] ∨
    ∃ f, FloorMade m op (c (.runtime op)) f ∧ Rooted m.functions f

/-- The step adds the floor, or nothing. -/
theorem cacheSets_globals {m out : FwModule} (ok : applyStep false .cacheSets m = .ok out) :
    out.globals = m.globals ∨ out.globals = m.globals.push floorGlobal := by
  have rewind : ∀ m0 k, Post (fun m1 : FwModule => m1.globals = m0.globals) (installCacheAwareRewind m0 k) := by
    intro m0 k
    unfold installCacheAwareRewind
    post
  have post : Post (fun out : FwModule => out.globals = m.globals ∨ out.globals = m.globals.push floorGlobal)
      (ResidentCache.internalizeCacheSets m false) := by
    unfold ResidentCache.internalizeCacheSets
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals first
      | exact .inl rfl
      | exact .inr rfl
      | (have same := rewind _ _ _ ‹installCacheAwareRewind _ _ = .ok _›; exact .inr same)
  unfold applyStep at ok
  exact post out (CompiledAbi.transform_ok ok)

/-- A plan without the step for the caches leaves their operations. -/
private theorem plan_caches {steps : Array ResidentLinker.Step} {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult steps m out p plan) (light : ∀ s ∈ steps, s ≠ .cacheSets ∧ isTailCallStep s = false)
    {op : RuntimeOp} (set : ResidentCache.isCacheSet op = true) :
    planCode plan (.runtime op) = [.call (.runtime op)] := by
  have stage := plan_stage_of PlanInvariant.any [] (G := fun _ _ _ => False)
    (D := fun op => ResidentCache.isCacheSet op = true)
    (fun s mem => ⟨(light s mem).2, fun op object => fun {_} m _ => Does.other (light s mem).2 (by
      cases op <;> try cases object
      cases s <;> first | rfl | exact absurd rfl (light _ mem).1) m⟩)
    trivial r 0
  rcases stage.code op set with same | ⟨_, made, _⟩
  · exact same
  · exact made.elim

/-! ## 3. The run -/

variable {G : Maker} {D : RuntimeOp → Prop} {I : List ResidentLinker.Step → FwModule → Prop}

/-- The step for the caches: it does the cache operations, leaves the calls of the table, and gives the floor. -/
private theorem cache_table {m out : FwModule} (own : CachesAt G D m)
    (caches : ∀ op, ResidentCache.isCacheSet op = true → D op)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (ok : applyStep false .cacheSets m = .ok out) (k : Nat) :
    ∃ c, Stage G D k m.functions out.functions c ∧ MarkerStage m.closureDescriptors m.functions out.functions c ∧
      TableStage make source Own out.functions c ∧ FloorAt out c := by
  have inits : out.cacheGlobalCount = m.cacheGlobalCount := by
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [(step_preserves_data_and_init _ m out ok).2.1]
  let G' : Maker := fun op p f => ResidentCache.isCacheSet op = true ∧ G op p f ∧ FloorMade out op p f
  have own' : CachesAt G' (fun _ => True) m := by
    intro op _ set k floor f floors index made
    refine ⟨set, own op (caches op set) set k floor f floors index made, k, floor, made, rfl, fun x is => ?_⟩
    have at_ := index x is
    refine ⟨by omega, fun v there => ?_⟩
    rw [inits, at_, Nat.add_sub_cancel_left] at there
    rcases cacheSets_globals ok with same | same
    · rw [same] at there; simp at there
    · rw [same] at there; simpa using there.symm
  obtain ⟨c, stage, decl, marker⟩ := cache_stage_marked own' ok k
  have code : ∀ op, c (.runtime op) = [.call (.runtime op)] ∨
      ∃ f, G' op (c (.runtime op)) f ∧ Rooted out.functions f ∧ Calls (fun n => n = f.name) (c (.runtime op)) :=
    fun op => stage.code op trivial
  refine ⟨c, ⟨stage.keeps, fun op _ => ?_, stage.names, stage.roots, stage.calls⟩, marker, fun t own => .inl ?_,
    fun op _ => ?_⟩
  · exact (code op).imp id fun ⟨f, made, rest⟩ => ⟨f, made.2.1, rest⟩
  · cases t with
    | declaration n => exact decl n
    | runtime op =>
      rcases code op with same | ⟨f, made, _⟩
      · exact same
      · exact absurd made.1 (by rw [apart op own]; simp)
  · exact (code op).imp id fun ⟨f, made, root, _⟩ => ⟨f, made.2.2, root⟩

/-- **One run of the steps, one code map** for the core operations, the marker, the table and the floor. -/
theorem planned_table (H : HelperInstalled Own make) (inv : PlanInvariant I)
    (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (caches : ∀ op, ResidentCache.isCacheSet op = true → D op)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → KnownUnder I G D s) (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, (s ≠ .cacheSets ∧ isTailCallStep s = false) ∧ KnownUnder I G D s)
    {m out : FwModule} (ready : I (pending.toList ++ steps) m) (named : H.Names source (pending.toList ++ steps) m)
    (last : QuietEnd (pending.toList ++ steps)) (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, Stage G D k m.functions out.functions c ∧ MarkerStage m.closureDescriptors m.functions out.functions c ∧
      TableStage make source Own out.functions c ∧ FloorAt out c := by
  have names := H.names source
  have batch : ∀ {rest : List ResidentLinker.Step} {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, (s ≠ .cacheSets ∧ isTailCallStep s = false) ∧ KnownUnder I G D s) →
      (∀ s ∈ rest.head?, s = .cacheSets ∨ isTailCallStep s = true) →
      I (xs.toList ++ rest) a → H.Names source (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
      ∃ c, Stage G D k a.functions b.functions c ∧ MarkerStage a.closureDescriptors a.functions b.functions c ∧
        TableStage make source Own b.functions c ∧
        ∀ op, ResidentCache.isCacheSet op = true → c (.runtime op) = [.call (.runtime op)] := by
    intro rest xs a b known closed ready named ok
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨keep, .refl _ _, .refl _ _, .keep _, fun _ _ => rfl⟩
    · refine ⟨planCode plan,
        plan_stage_of inv rest (fun s mem => ⟨(known s mem).1.2, (known s mem).2 (known s mem).1.2⟩) ready r k,
        plan_marked (fun s mem => ⟨(known s mem).1.2, (known s mem).1.1⟩) r a.closureDescriptors,
        table_plan r (fun s mem => (known s mem).1.2) fun t own => ?_,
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
    obtain ⟨c, one, mark, table, sets⟩ := batch known (by simp) ready named ok
    exact ⟨c, one, mark, table, fun op set => .inl (sets op set)⟩
  | cons s xs ih =>
    have rest := ih fun t mem => all t (List.mem_cons_of_mem s mem)
    have light := fun t (mem : t ∈ pending) => (known t mem).1.2
    have tables := fun a (first : applyPersistentPlan pending m = .ok a) =>
      congrArg Prod.snd (FirTalos.Binary.ClosureTables.persistent pending m a first)
    have ended := (List.pairwise_append.mp last).2.1
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one, mark, table, sets⟩ := batch known (by simp [tail]) ready named first
      obtain ⟨d, two, more, table', floor⟩ := rest #[] (by simp) (inv.tails k tail (inv.plan light ready first))
        (names.tails k tail (names.plan light named first)) (List.pairwise_cons.mp ended).2 run
      rw [show (helperTailCalls k a).closureDescriptors = m.closureDescriptors from tables a first] at more
      have mid : Stage G D k a.functions (helperTailCalls k a).functions keep := tails_stage k a
      refine ⟨_, (one.trans mid).trans two, (mark.trans (tails_marked k a m.closureDescriptors)).trans more,
        (table.trans (.keep _) mid).trans table' two, later (a := a.functions) (fun op set => ?_) floor⟩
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
      obtain ⟨c, one, mark, table, sets⟩ := batch known (by simp) ready named first
      have left := inv.plan light ready first
      obtain ⟨d, two, put, table', floor⟩ := cache_table (make := make) (source := source) (own a left) caches apart second k
      obtain ⟨e, three, more, table'', final⟩ := rest #[] (by simp) (inv.step rfl left second)
        (names.step rfl (names.plan light named first) second) (List.pairwise_cons.mp ended).2 run
      rw [show a.closureDescriptors = m.closureDescriptors from tables a first] at put
      rw [show b.closureDescriptors = m.closureDescriptors from
        (congrArg Prod.snd (FirTalos.Binary.ClosureTables.step _ a b second)).trans (tables a first)] at more
      refine ⟨_, (one.trans two).trans three, (mark.trans put).trans more,
        (table.trans table' two).trans table'' three, fun op set => ?_⟩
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
      refine rest (pending.push s) (fun t mem => ?_) (by simpa using ready) (by simpa using named)
        (by simpa using last) ok
      rcases Array.mem_push.mp mem with mem | rfl
      · exact known t mem
      · have other : t ≠ .cacheSets := by rintro rfl; exact light' rfl
        exact ⟨⟨other, by simpa using plain⟩, all t (by simp) other⟩

/-! ## 4. After pruning -/

/-- The code for each call in `Own` is the call itself, or the code of the family, and the helpers behind it are in the
output as they were made, if pruning did not remove them. -/
def TablePlaced (make : Make) (source : FwModule) (Own : CallTarget → Prop) (out : FwModule) (c : Linker.Code)
    (ρ : Nat → Nat) : Prop :=
  ∀ t, Own t → c t = [.call t] ∨ ∃ fs, make source t (c t) fs ∧
    ∀ u ∈ fs, (∃ h ∈ out.functions, h.name = u.name) → ∃ h ∈ out.functions, Moved ρ u h

/-- The start of the floor in the output. -/
def FloorStarts (out : FwModule) (c : Linker.Code) : Prop :=
  ∀ {h : FwFunction} {name : Name} {kind : AbiKind} {y ordinal : Nat}, h ∈ out.functions →
    cacheSetFunction ordinal (.cacheSet name kind) (some y) = .ok h →
    c (.runtime (.cacheSet name kind)) = [.call (.declaration h.name)] →
    ∃ v : UInt32, v ≠ 0 ∧ out.cacheGlobalKinds.size ≤ y ∧
      out.globals[y - out.cacheGlobalKinds.size]? = some { kind := .uint32, init := .i32 v }

private theorem range_start {n i : Nat} {gs out : Array GlobalDecl} {d : ResidentPanicReport.Descriptor}
    (at_ : gs[i]? = some floorGlobal ∨ gs[i]? = some (Linker.heapStart d)) :
    ∀ {ks : List Nat}, (forIn ks gs fun k (gs : Array GlobalDecl) => (do
      unless gs[k - n]? == some heapStartGlobal do throw ResidentPanicReport.Error.unrecognizedAllocator
      pure (ForInStep.yield (gs.set! (k - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) })) :
        Except ResidentPanicReport.Error _)) = .ok out →
      out[i]? = some floorGlobal ∨ out[i]? = some (Linker.heapStart d) := by
  intro ks
  induction ks generalizing gs with
  | nil => intro ok; cases ok; exact at_
  | cons k ks ih =>
    intro ok
    rw [List.forIn_cons] at ok
    by_cases is : (gs[k - n]? == some heapStartGlobal) = true
    · simp only [is, ↓reduceIte] at ok
      refine ih (gs := gs.set! (k - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) }) ?_ ok
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      split
      · next eq =>
        subst eq
        have lt : k - n < gs.size := by rcases at_ with h | h <;> exact (Array.getElem?_eq_some_iff.mp h).1
        rw [ite_eq_left lt]; exact .inr rfl
      · exact at_
    · simp only [is] at ok
      cases ok

private theorem reserveRange_floor {d : ResidentPanicReport.Descriptor} {m out : FwModule} {i : Nat}
    (ok : ResidentPanicReport.reserveRange d m = .ok out) (at_ : m.globals[i]? = some floorGlobal) :
    out.globals[i]? = some floorGlobal ∨ out.globals[i]? = some (Linker.heapStart d) := by
  unfold ResidentPanicReport.reserveRange at ok
  peel ok
  rename_i _ checked
  cases ok
  exact range_start (.inl at_) ‹forIn (_ ++ _) _ _ = Except.ok _›

theorem floor_starts {x out : FwModule} {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat}
    (floor : FloorAt x c) (ends : Ends x out d ρ) (finish : d.finish = 66568) : FloorStarts out c := by
  intro h name kind y ordinal mem made calls
  rcases floor (.cacheSet name kind) rfl with same | ⟨f, ⟨k, fl, built, code, index⟩, root⟩
  · rw [same] at calls; cases calls
  have named : h.name = f.name := by
    rw [code] at calls
    injection calls with head _
    injection head with target
    injection target with same
    exact same.symm
  obtain ⟨g, inside, same⟩ := root.here
  have free : Free g.name := by
    rw [same.name, (cache_helper built).1]
    exact cache_free k
  have moved := ends_moved ends inside free mem (named.trans same.name.symm)
  have placed : Moved ρ f h := by
    subst moved
    exact ⟨same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩
  have floors := (cacheSet_globals (FirTalos.Linking.cacheSet_moved placed built)).symm.trans (cacheSet_globals made)
  cases fl with
  | none => cases floors
  | some x₀ =>
    have is : ρ x₀ = y := by simpa using floors
    obtain ⟨low, value⟩ := index x₀ rfl
    obtain ⟨l, last, _, _, places⟩ := ends
    obtain ⟨k0, reserved⟩ := FirTalos.Linker.reserveRange_reserved last
    have valid := reserved.valid.2
    have inits : out.initializers = l.initializers :=
      (congrArg Fir.Wasm.Module.initializers reserved.rest).trans (bounds_rest d l).1
    have kinds : out.cacheGlobalKinds.size = l.cacheGlobalCount := by
      rw [Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule valid]
      unfold Fir.Wasm.Module.cacheGlobalCount; rw [inits]
    have bound : y < out.cacheGlobalKinds.size + out.globals.size :=
      FirTalos.Linker.code_globals valid mem y (by rw [cacheSet_globals made]; simp)
    have at_ := places.runtime x₀ low
    have size : out.globals.size = x.globals.size := by
      rw [reserved.globals, (bounds_rest d l).2, places.globals]
    have there : x.globals[x₀ - x.cacheGlobalCount]? = some floorGlobal := by
      have lt : x₀ - x.cacheGlobalCount < x.globals.size := by omega
      rw [Array.getElem?_eq_getElem lt]
      exact congrArg some (value _ (Array.getElem?_eq_getElem lt))
    have final := reserveRange_floor last (i := x₀ - x.cacheGlobalCount)
      (by rw [(bounds_rest d l).2, places.globals]; exact there)
    have place : y - out.cacheGlobalKinds.size = x₀ - x.cacheGlobalCount := by omega
    rw [place]
    rcases final with final | final
    · exact ⟨_, by decide, by omega, final⟩
    · exact ⟨UInt32.ofNat d.finish, by rw [finish]; decide, by omega, final⟩

/-- **The core, the caches and the whole table in one linked module.** It is `link_core_caches_with` for a table. -/
theorem link_table (H : HelperInstalled Own make)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (tableFree : ∀ {t p fs}, Own t → make source t p fs → ∀ f ∈ fs, Free f.name)
    {config : ResidentPanicReport.Config} {out : FwModule}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy) (ahead : FrontierOrder policy)
    (quietly : QuietEnd policy.steps.toList)
    (start : ∀ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      (s.initializers = source.initializers ∧ s.globals = #[]) ∧
        H.Names source policy.steps.toList s ∧ H.Real source policy.steps.toList s)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Linker.Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        Resolved CacheSets IsCacheSet out c ρ ∧ MarkerResolved out c ∧ FloorLinked source out d c ρ ∧
        TablePlaced make source Own out c ρ ∧ (d.finish = 66568 → FloorStarts out c) ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op → Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  let G := ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or (Guarded (AllocatingMaker source) AllocatingOps)).or
    (FloorSets source.cacheGlobalCount)
  let D := fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op
  have notCache : ∀ op, NonAllocatingOps op ∨ AllocatingOps op → ResidentCache.isCacheSet op = false := fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have core : ∀ s, s ≠ .cacheSets → KnownUnder (AllocReady source)
      ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or (Guarded (AllocatingMaker source) AllocatingOps))
      (fun op => NonAllocatingOps op ∨ AllocatingOps op) s := fun s nc =>
    (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc)).or
      (KnownUnder.guarded (allocating_known source s))
  have inv := (allocReady_invariant source).and (slotsReady_invariant source)
  let P := fun (s x : FwModule) (c : Linker.Code) => FrontierAt source [] x ∧ H.Real source [] x ∧
    MarkerStage s.closureDescriptors s.functions x.functions c ∧ TableStage make source Own x.functions c ∧ FloorAt x c
  have plans : ∀ p s x, ResidentPanicReport.installFunctions config source = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      ∃ c, ExternalSlots.Joint G D (fun _ _ => False) (fun _ => False) s.functions.size s.functions x.functions c ∧
        P s x c := by
    intro p s x install front steps
    obtain ⟨rest, named, real⟩ := start p s install front
    obtain ⟨c, stage, mark, table, floor⟩ := planned_table (G := G) (D := D) (source := source) H inv
      (fun {_} x ready => by
        rintro op (one | one) set k floor f floors index made
        · rw [notCache op one] at set; cases set
        · exact .inr (floorSets_own source x ready.2 op one set k floor f floors index made))
      (fun op set => .inr (by cases op <;> first | exact ⟨_, _, rfl⟩ | cases set)) apart
      s.functions.size policy.steps.toList
      (fun s _ other => ((core s other).weaken fun _ _ h => h.1).or (floorSets_known _ s other).under)
      #[] (by simp) (m := s) (out := x)
      ⟨allocReady_start order.before install front, rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩ (by simpa using named)
      (by simpa using quietly) steps
    exact ⟨c, ⟨stage, fun _ h => h.elim⟩,
      planned_run (frontierAt_run source) _ _ #[] (by simp) _ _ ⟨rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩ steps,
      planned_run (H.real source) _ _ #[] (by simp) _ _ (by simpa using real) steps, mark, table, floor⟩
  obtain ⟨p, s, install, front, c, ρ, shape, all, _, x, ⟨at_, real, mark, table, floorAt⟩, ends, marker⟩ :=
    link_joint_post (policy := policy) (P := P) plain
      (by
        rintro op p f _ ((⟨non, made⟩ | ⟨_, made⟩) | made)
        · exact nonAllocatingRecycled_free _ _ _ non made
        · exact (allocating_core made).free
        · exact cacheSets_free made.cacheSets)
      (fun _ _ h => h.elim) plans ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inl h)) ?_
    rintro op p f b ((⟨_, made⟩ | ⟨a, _⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
    · cases notCache _ (.inl b)
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inr h)) ?_
    rintro op p f a ((⟨b, _⟩ | ⟨_, made⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
    · cases notCache _ (.inr a)
  have floor : Resolved (FloorSets source.cacheGlobalCount) IsCacheSet out c ρ := by
    refine all.pick (fun _ => .inr) ?_
    rintro _ p f ⟨_, _, rfl⟩ ((⟨b, _⟩ | ⟨a, _⟩) | made)
    · cases notCache _ (.inl b)
    · cases notCache _ (.inr a)
    · exact made
  refine ⟨p, s, install, front, c, ρ, shape, non, alloc,
    floor.pick (fun _ h => h) (fun _ _ _ _ made => made.cacheSets), marker mark, ⟨floor, x, at_, ends⟩, ?_,
    fun finish => floor_starts floorAt ends finish,
    fun _ h => h.elim (nonAllocatingRecycled_falls non) (allocating_falls alloc)⟩
  intro t own
  refine (table t own).imp id fun ⟨fs, made, root, _⟩ => ⟨fs, made, fun u mem there => ?_⟩
  obtain ⟨g, inside, same⟩ := H.finish source t _ fs x own made real
    (fun f head v one => by rw [List.mem_singleton.mp one]; exact (root f head).here) u mem
  obtain ⟨h, memH, name⟩ := there
  have moved := ends_moved ends inside (by rw [same.name]; exact tableFree own made u mem) memH (name.trans same.name.symm)
  refine ⟨h, memH, ?_⟩
  subst moved
  exact ⟨same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩

/-- **Every compiled binary has the whole table at one placement**, that of the core and the cache operations. -/
theorem compiled_table {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (H : HelperInstalled Own make)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (tableFree : ∀ {source t p fs}, Own t → make source t p fs → ∀ f ∈ fs, Free f.name)
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Linker.Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s d c ρ g ∧
      TablePlaced make (BinaryNames.prepare art.source) Own art.linked c ρ ∧ FloorStarts art.linked c := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  obtain ⟨g, heap⟩ := FirTalos.Linker.compiled_heapStart success
  have storage := lowerWithTailCalls_empty_storage (Fir.Compiler.Contract.compileBinaryArtifact_source success)
  have meta_ := FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source
  have empty : (BinaryNames.prepare art.source).globals = #[] := meta_.2.1.trans storage.2.1
  obtain ⟨data, range, _⟩ := FirTalos.Linker.link_reserved rfl link
  have finish : d.finish = 66568 := by
    rw [meta_.1.trans storage.1] at range
    have same : d = { start := 1024, byteLength := 65544 } := (Except.ok.inj range).symm
    rw [same]; rfl
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, caches, marker, floor, table, starts, falls⟩ :=
    link_table H apart (fun own made => tableFree own made) rfl (closed_before_allocator _ _) (closed_frontier_ahead _ _)
      (closed_quietEnd _ _)
      (fun p s first front => ⟨⟨(front_rest front).1.trans (install_rest first).1,
        (front_rest front).2.trans ((install_rest first).2.trans empty)⟩, H.start success first front⟩) link
  exact ⟨p, s, d, c, ρ, g, ⟨install, front, shape, non, alloc, caches, marker, floor, heap, falls⟩, table, starts finish⟩

end FirTalos.Linking.Joint
