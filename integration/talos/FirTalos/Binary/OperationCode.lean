import FirTalos.Binary.HelperStays
import FirTalos.Binary.LinkerPlaces
import FirTalos.Binary.MarkerStays

/-!
# The code for a runtime operation

`link_shape` says that the linker puts the same code for an operation at all its calls. Here
it is said which code: it calls the helper that the linker's own step for the operation
makes, and that helper comes out as it was made. To use this for an operation one shows what its
own step does (`Does`). All other steps leave the operation alone, which `step_track` gives.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code subst substOne subst_subst subst_keep keep andThen keep_then planCode PlanResult persistentPlan planTargets_defined planTargets probeModule
  bind_ok KeepsFirst Keeps.first KeepsFirst.trans rewriteFunctionBatch_keeps Front Free Placed)
open FirTalos.Linker (steps_keep Moves last_moves shape_moves linkModule_runs link_shape slots regl then_keep reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open private applyStep applySteps applyPersistentPlan applyStepsPlanned helperTailCalls isTailCallStep requiresMaterializedBodies
  rewriteFunctionBatch RewritePlan rewriteProbeName rewriteProbeLabel from Fir.Wasm.Emit.ResidentLinker

/-- The helper that belongs to an operation, and the code that calls it. -/
abbrev Maker := RuntimeOp → List Instruction → Function → Prop

/-- The names of `a` are in `b`. -/
def Names (a b : Array Function) : Prop := ∀ f ∈ a, ∃ g ∈ b, g.name = f.name

theorem Names.refl (a : Array Function) : Names a a := fun f mem => ⟨f, mem, rfl⟩
theorem Names.trans {a b c : Array Function} (x : Names a b) (y : Names b c) : Names a c := fun f mem =>
  let ⟨g, mem, one⟩ := x f mem
  let ⟨h, mem, two⟩ := y g mem
  ⟨h, mem, two.trans one⟩
theorem Track.names {W : RuntimeOp → Prop} {a b : Array Function} (t : Track W a b) : Names a b := fun f mem => by
  obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
  obtain ⟨g, at_, link⟩ := t i f at_
  exact ⟨g, Array.mem_of_getElem? at_, link.name⟩

/-- The helper `f` is in `a`, and so are the helpers that it calls. -/
structure Rooted (a : Array Function) (f : Function) : Prop where
  here : ∃ g ∈ a, Same f g
  settled : Settled f
  calls : Calls (fun n => ∃ g ∈ a, g.name = n) f.body
  helper : isHelper f.name = true
  real : f.body ≠ []

theorem Rooted.next {a b : Array Function} {f : Function} (h : Rooted a f) (stay : Stay a b) (names : Names a b) : Rooted b f where
  here := by
    obtain ⟨g, mem, same⟩ := h.here
    obtain ⟨k, mem, more⟩ := stay g mem (same.settled h.settled)
    exact ⟨k, mem, same.trans more⟩
  settled := h.settled
  calls := h.calls.imp (fun n ⟨g, mem, name⟩ => let ⟨k, mem, more⟩ := names g mem; ⟨k, mem, more.trans name⟩) _
  helper := h.helper
  real := h.real

/-- `p` stands for `op`: it is the call itself, or it calls the helper of the operation. -/
def Stands (G : Maker) (a : Array Function) (op : RuntimeOp) (p : List Instruction) : Prop :=
  p = [.call (.runtime op)] ∨ ∃ f, G op p f ∧ Rooted a f ∧ Calls (fun n => n = f.name) p

theorem Stands.next {G : Maker} {a b : Array Function} {op : RuntimeOp} {p : List Instruction} (h : Stands G a op p)
    (stay : Stay a b) (names : Names a b) : Stands G b op p := by
  rcases h with h | ⟨f, made, rooted, calls⟩
  · exact .inl h
  · exact .inr ⟨f, made, rooted.next stay names, calls⟩

/-- What a step does to the blocks of an operation. -/
def DoesAt (G : Maker) (op : RuntimeOp) (step : ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  ∀ out : Fir.Wasm.Module, applyStep false step m = .ok out → ∃ p, Stands G out.functions op p ∧
    ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, out.functions[i]? = some g ∧
      ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.runtime op)]) → g.body[j]? = some (.block l p)

def Does (G : Maker) (op : RuntimeOp) (step : ResidentLinker.Step) : Prop :=
  ∀ m, DoesAt G op step m

/-- A step that does not replace the operation. -/
theorem Does.other {G : Maker} {op : RuntimeOp} {step : ResidentLinker.Step} (plain : isTailCallStep step = false) (free : touches step op = false) :
    Does G op step := fun m out ok => ⟨_, .inl rfl, fun i f at_ cells => by
  obtain ⟨g, there, link⟩ := step_track (W := (· = op)) plain (fun o e => by rw [e]; exact free) m out ok i f at_
  exact ⟨g, there, fun j l block => (link.cells cells).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)⟩⟩

/-- A property of the module and the suffix of the policy yet to run.
A persistent plan runs the ordinary steps on a probe and transfers the
result to the real functions. Both executions have to preserve the property. -/
structure PlanInvariant (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop) : Prop where
  probe : ∀ {ss m}, I ss m → I ss (probeModule m)
  step : ∀ {s ss m out}, isTailCallStep s = false → I (s :: ss) m →
    applyStep false s m = .ok out → I ss out
  tails : ∀ {s ss m} n, isTailCallStep s = true → I (s :: ss) m → I ss (helperTailCalls n m)
  plan : ∀ {xs : Array ResidentLinker.Step} {ss m out},
    (∀ s ∈ xs, isTailCallStep s = false) → I (xs.toList ++ ss) m →
    applyPersistentPlan xs m = .ok out → I ss out

theorem PlanInvariant.any : PlanInvariant (fun _ _ => True) where
  probe _ := trivial
  step _ _ _ := trivial
  tails _ _ _ := trivial
  plan _ _ _ := trivial

/-- A single placement obligation, under the invariant of the current step. -/
def DoesUnder (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (G : Maker) (op : RuntimeOp) (s : ResidentLinker.Step) : Prop :=
  ∀ {ss} m, I (s :: ss) m → DoesAt G op s m

theorem Does.under {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G : Maker} {op : RuntimeOp} {s : ResidentLinker.Step} (h : Does G op s) :
    DoesUnder I G op s := fun {_} m _ => h m

theorem steps_stand_under {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) (rest : List ResidentLinker.Step) {G : Maker} {op : RuntimeOp} : ∀ (xs : List ResidentLinker.Step), (∀ s ∈ xs, isTailCallStep s = false ∧ DoesUnder I G op s) →
    ∀ (m out : Fir.Wasm.Module), I (xs ++ rest) m → applySteps false xs m = .ok out → ∀ p, Stands G m.functions op p → ∃ q, Stands G out.functions op q ∧
      ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, out.functions[i]? = some g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l p) → g.body[j]? = some (.block l q)
  | [], _, m, out, _, ok, p, stands => by
    rw [applySteps] at ok; cases ok
    exact ⟨p, stands, fun i f at_ _ => ⟨f, at_, fun _ _ h => h⟩⟩
  | s :: xs, all, m, out, ready, ok, p, stands => by
    rw [applySteps] at ok
    obtain ⟨a, first, ok⟩ := bind_ok ok
    have one := all s (by simp)
    have track := step_track (W := fun _ => False) one.1 (fun _ h => h.elim) m a first
    have more : ∃ q, Stands G a.functions op q ∧ ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, a.functions[i]? = some g ∧ Cells g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l p) → g.body[j]? = some (.block l q) := by
      rcases stands with rfl | ⟨f, made, rooted, calls⟩
      · obtain ⟨q, stands, does⟩ := one.2 m ready a first
        refine ⟨q, stands, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, blocks⟩ := does i f at_ cells
        obtain ⟨g', there', link⟩ := track i f at_
        cases there.symm.trans there'
        exact ⟨g, there, (link.cells cells).cells, blocks⟩
      · refine ⟨p, .inr ⟨f, made, rooted.next track.stay track.names, calls⟩, fun i h at_ cells => ?_⟩
        obtain ⟨g, there, link⟩ := track i h at_
        exact ⟨g, there, (link.cells cells).cells, fun j l block => (link.cells cells).stays j l _ block
          (calls.imp (fun n e => by rw [e]; exact rooted.helper) _)⟩
    obtain ⟨q, stands, blocks⟩ := more
    obtain ⟨r, last, rest⟩ := steps_stand_under inv rest xs (fun s mem => all s (by simp [mem])) a out (inv.step one.1 ready first) ok q stands
    refine ⟨r, last, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, cells, one⟩ := blocks i f at_ cells
    obtain ⟨h, there, two⟩ := rest i g there cells
    exact ⟨h, there, fun j l block => two j l (one j l block)⟩

theorem steps_stand {G : Maker} {op : RuntimeOp} : ∀ (xs : List ResidentLinker.Step), (∀ s ∈ xs, isTailCallStep s = false ∧ Does G op s) →
    ∀ (m out : Fir.Wasm.Module), applySteps false xs m = .ok out → ∀ p, Stands G m.functions op p → ∃ q, Stands G out.functions op q ∧
      ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, out.functions[i]? = some g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l p) → g.body[j]? = some (.block l q) :=
  fun xs all m out => steps_stand_under PlanInvariant.any [] xs
    (fun s mem => ⟨(all s mem).1, fun m _ => (all s mem).2 m⟩) m out trivial

/-- What a part of the linker does to the module, and to the calls of the operations in `D`. -/
structure Stage (G : Maker) (D : RuntimeOp → Prop) (n : Nat) (a b : Array Function) (c : Code) : Prop where
  keeps : KeepsFirst n c a b
  code : ∀ op, D op → Stands G b op (c (.runtime op))
  names : Names a b
  roots : ∀ f, Rooted a f → Rooted b f
  /-- Calls of what is there stay. -/
  calls : ∀ f ∈ a, c (.declaration f.name) = [.call (.declaration f.name)]

theorem Stage.refl {G : Maker} {D : RuntimeOp → Prop} (n : Nat) (a : Array Function) : Stage G D n a a keep :=
  ⟨fun _ f _ at_ _ => ⟨f, at_, .refl f⟩, fun _ _ => .inl rfl, .refl a, fun _ h => h, fun _ _ => rfl⟩

theorem Stage.trans {G : Maker} {D : RuntimeOp → Prop} {n : Nat} {x y z : Array Function} {c d : Code} (a : Stage G D n x y c) (b : Stage G D n y z d) :
    Stage G D n x z (andThen c d) where
  keeps := a.keeps.trans b.keeps
  names := a.names.trans b.names
  roots f h := b.roots f (a.roots f h)
  calls f mem := by
    obtain ⟨g, mem', name⟩ := a.names f mem
    rw [andThen, a.calls f mem, FirTalos.Linker.subst_single, substOne, ← name, b.calls g mem']
  code op inside := by
    rcases a.code op inside with same | ⟨f, made, rooted, calls⟩
    · rw [andThen, same, FirTalos.Linker.subst_single, substOne]; exact b.code op inside
    · have fixed : subst d (c (.runtime op)) = c (.runtime op) := by
        refine subst_fixed (P := fun n => n = f.name) (fun n e => ?_) _ calls
        obtain ⟨g, mem, same⟩ := rooted.here
        rw [e, ← same.name]; exact b.calls g mem
      rw [andThen, fixed]
      exact .inr ⟨f, made, b.roots f rooted, calls⟩

mutual
theorem Calls.and {P Q : Name → Prop} {W : RuntimeOp → Prop} : ∀ p, Calls P p W → Calls Q p W → Calls (fun n => P n ∧ Q n) p W
  | [], _, _ => by rw [Calls]; trivial
  | i :: is, a, b => by rw [Calls] at a b ⊢; exact ⟨CallsOne.and i a.1 b.1, Calls.and is a.2 b.2⟩
termination_by p => sizeOf p
theorem CallsOne.and {P Q : Name → Prop} {W : RuntimeOp → Prop} : ∀ i, CallsOne P i W → CallsOne Q i W → CallsOne (fun n => P n ∧ Q n) i W
  | i, x, y => by
    cases i
    case call t => cases t <;> rw [CallsOne] at x y ⊢ <;> first | exact ⟨x, y⟩ | exact x
    case block l b => rw [CallsOne] at x y ⊢; exact Calls.and b x y
    case loop l b => rw [CallsOne] at x y ⊢; exact Calls.and b x y
    case ifElse a b => rw [CallsOne] at x y ⊢; exact ⟨Calls.and a x.1 y.1, Calls.and b x.2 y.2⟩
    all_goals (rw [CallsOne] <;> simp)
termination_by i => sizeOf i
end

theorem plan_stays {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {f : Function} (mem : f ∈ m.functions) : planCode plan (.declaration f.name) = [.call (.declaration f.name)] := by
  rcases r.code (.declaration f.name) with stays | ⟨i, _, at_, _⟩
  · exact stays
  · exact absurd (Array.mem_of_getElem? at_) (planTargets_defined mem)

theorem plan_keep {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan) :
    FirTalos.Linker.Keeps (planCode plan) m.functions n.functions := by
  obtain ⟨fs, mapped, eq⟩ := r.functions
  rw [eq, ← FirTalos.Linker.then_keep (planCode plan)]
  exact .trans (.mapM mapped fun f mem _ => rewriteFunctionBatch_keeps (plan_stays r mem)) (.append _ _)

/-- A plan does nothing to a helper that is already there. -/
theorem plan_helper {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {f : Function} (h : Rooted m.functions f) : ∃ g ∈ n.functions, Same f g := by
  obtain ⟨g, mem, same⟩ := h.here
  obtain ⟨k, mem, more⟩ := plan_one r mem (same.settled h.settled) (by rw [same.body]; exact h.calls)
  exact ⟨k, mem, same.trans more⟩

/-- What a plan does, with the code that it puts in the place of each call. -/
theorem plan_stage_of {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) (rest : List ResidentLinker.Step) {G : Maker} {D : RuntimeOp → Prop} {xs : Array ResidentLinker.Step} (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ op, D op → DoesUnder I G op s)
    {m out p : Fir.Wasm.Module} {plan : RewritePlan} (ready : I (xs.toList ++ rest) m)
    (r : PlanResult xs m out p plan) (n : Nat) : Stage G D n m.functions out.functions (planCode plan) := by
  have names : Names m.functions out.functions := by
    obtain ⟨fs, mapped, eq⟩ := r.functions
    intro f mem
    obtain ⟨g, at_, one⟩ := mapM_image mapped f mem
    exact ⟨g, by rw [eq]; exact Array.mem_append_left _ at_, (rewriteFunctionBatch_keeps (plan_stays r mem) one).name⟩
  have track := steps_track (W := fun _ => False) xs.toList (fun s mem => ⟨(all s (by simpa using mem)).1, fun _ h => h.elim⟩) (probeModule m) p r.steps
  have probed : ∀ {n : Name}, isHelper n = true → (∃ g ∈ p.functions, g.name = n) → ∃ g ∈ out.functions, g.name = n := by
    intro n helper ⟨g, mem, name⟩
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
  refine ⟨(plan_keep r).first n, fun op inside => ?_, names, fun f h => ?_, fun f mem => plan_stays r mem⟩
  · rcases r.code (.runtime op) with stays | ⟨i, l, target, block⟩
    · exact .inl stays
    obtain ⟨q, stands, blocks⟩ := steps_stand_under inv rest xs.toList (fun s mem => ⟨(all s (by simpa using mem)).1, (all s (by simpa using mem)).2 op inside⟩)
      (probeModule m) p (inv.probe ready) r.steps _ (.inl rfl)
    let probe : Function := { name := rewriteProbeName, params := #[], results := #[], locals := #[]
                              body := (planTargets m).toList.zipIdx.map fun (t, i) => Instruction.block (rewriteProbeLabel i) [.call t] }
    have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
      simp only [probeModule]
      rw [Array.getElem?_push, ite_eq_left (by simp)]
    have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide +kernel, fun i mem => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
    obtain ⟨g, there, put⟩ := blocks _ _ at_ cells
    have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.runtime op)]) := by
      show (List.map _ _)[i]? = _
      rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]; simp
    have := put i _ here
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [getElem!_pos p.functions _ lt, eq, this] at block
    cases block
    rcases stands with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · refine .inr ⟨f, made, ⟨?_, rooted.settled, ?_, rooted.helper, rooted.real⟩, calls⟩
      · obtain ⟨g, mem, same⟩ := plan_new r (fs := [f]) (fun k mem => by rw [List.mem_singleton.mp mem]; exact rooted.here)
          (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨rooted.real, rooted.helper⟩) f (by simp)
        exact ⟨g, mem, same⟩
      · exact (rooted.settled.calls.and _ rooted.calls).imp (fun n h => probed h.1 h.2) _
  · exact ⟨plan_helper r h, h.settled, h.calls.imp (fun n ⟨g, mem, name⟩ => let ⟨k, mem, more⟩ := names g mem; ⟨k, mem, more.trans name⟩) _, h.helper, h.real⟩

theorem plan_stage_under {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) (rest : List ResidentLinker.Step) {G : Maker} {D : RuntimeOp → Prop} {xs : Array ResidentLinker.Step} (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ op, D op → DoesUnder I G op s)
    {m out : Fir.Wasm.Module} (ready : I (xs.toList ++ rest) m)
    (ok : applyPersistentPlan xs m = .ok out) (n : Nat) : ∃ c, Stage G D n m.functions out.functions c := by
  rcases persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact ⟨_, .refl _ _⟩
  · exact ⟨_, plan_stage_of inv rest all ready r n⟩

theorem plan_stage {G : Maker} {D : RuntimeOp → Prop} {xs : Array ResidentLinker.Step} (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ op, D op → Does G op s)
    {m out : Fir.Wasm.Module} (ok : applyPersistentPlan xs m = .ok out) (n : Nat) : ∃ c, Stage G D n m.functions out.functions c :=
  plan_stage_under PlanInvariant.any [] (fun s mem =>
    ⟨(all s mem).1, fun op h => (fun m _ => (all s mem).2 op h m)⟩) trivial ok n

section
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
mutual
/-- Code that never calls `f` has no tail call of `f`. -/
theorem calls_open {f : Function} : ∀ {p : List Instruction}, Calls (fun n => n ≠ f.name) p → containsDirectSelfTailCall f p = false
  | p, h => by
    rw [containsDirectSelfTailCall.eq_def]
    split
    · simp only [Calls, CallsOne] at h
      exact beq_false_of_ne h.1
    · simp only [Calls, CallsOne] at h
      simp [beq_false_of_ne h.1]
    · next i is _ _ =>
      rw [Calls] at h
      rw [calls_openOne h.1, calls_open h.2]; rfl
    · rfl
termination_by p => sizeOf p
theorem calls_openOne {f : Function} : ∀ {i : Instruction}, CallsOne (fun n => n ≠ f.name) i → instructionContainsDirectSelfTailCall f i = false
  | i, h => by
    cases i with
    | block l b => rw [CallsOne] at h; simp [instructionContainsDirectSelfTailCall, calls_open h]
    | loop l b => rw [CallsOne] at h; simp [instructionContainsDirectSelfTailCall, calls_open h]
    | ifElse a b => rw [CallsOne] at h; simp [instructionContainsDirectSelfTailCall, calls_open h.1, calls_open h.2]
    | _ => simp [instructionContainsDirectSelfTailCall]
termination_by i => sizeOf i
end

/-- Code without calls has no tail call. -/
theorem silent_open {f : Function} {p : List Instruction} (h : Calls (fun _ => False) p) : containsDirectSelfTailCall f p = false :=
  calls_open (h.imp (fun _ x => x.elim) _)
end

/-! ## Names with a number -/

/-- The name starts with `pre`. -/
def Under (pre : String) : Name → Bool
  | .str .anonymous s => pre.toList.isPrefixOf s.toList
  | _ => false

theorem under_numbered (pre : String) (k : Nat) : Under pre (Name.mkSimple (toString pre ++ toString k)) = true := by
  show pre.toList.isPrefixOf (String.toList (pre ++ toString k)) = true
  rw [List.isPrefixOf_iff_prefix, String.toList_append]
  exact ⟨_, rfl⟩

theorem Under.helper {pre : String} {n : Name} (h : Under pre n = true) (start : "fir_".toList.isPrefixOf pre.toList = true)
    (none : ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all fun n => !Under pre n) = true) : isHelper n = true := by
  unfold Under at h
  split at h
  · next s =>
    unfold isHelper
    rw [Bool.and_eq_true]
    refine ⟨List.isPrefixOf_iff_prefix.mpr ((List.isPrefixOf_iff_prefix.mp start).trans (List.isPrefixOf_iff_prefix.mp h)), ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro mem
    have := Array.all_eq_true_iff_forall_mem.mp none _ (by simpa using mem)
    simp only [Under, h] at this; cases this
  · cases h

theorem Under.free {pre : String} {n : Name} (h : Under pre n = true) (rewind : Under pre ResidentAllocator.rewindName = false)
    (append : Under pre ResidentPanicReport.appendBoundsName = false) (bounds : (ResidentArray.boundsFunctions.all fun h => !Under pre h.name) = true) : Free n := by
  refine ⟨fun e => ?_, fun e => ?_, fun k mem e => ?_⟩
  · rw [e, rewind] at h; cases h
  · rw [e, append] at h; cases h
  · have := Array.all_eq_true_iff_forall_mem.mp bounds k mem
    rw [e, h] at this; cases this
/-! ## All steps -/

section
open FirTalos.Linker (cacheCode cache_subst cacheRewind_keeps)
open private rewriteInstruction rewriteFunction cacheSetFunction markPersistentFunction markPersistentName retainedObjectCache installCacheAwareRewind
  from Fir.Wasm.Emit.ResidentCache

/-- The operation stores an object. -/
def keepsObject : RuntimeOp → Bool
  | .cacheSet _ value => value.isObjectLike
  | _ => false

/-- What a part of the linker does to the function that marks a graph, made for `ds`: it carries it on, and the module has
it when the code for the cache operation of an object is no longer the call of the operation. -/
structure MarkerStage (ds : Array (Array AbiKind)) (a b : Array Function) (c : Code) : Prop where
  carries : ∀ f, Carried a f → Carried b f
  code : ∀ op, keepsObject op = true → c (.runtime op) = [.call (.runtime op)] ∨ ∃ f, markPersistentFunction ds = .ok f ∧ Carried b f

theorem MarkerStage.refl (ds : Array (Array AbiKind)) (a : Array Function) : MarkerStage ds a a keep := ⟨fun _ h => h, fun _ _ => .inl rfl⟩

theorem MarkerStage.trans {ds : Array (Array AbiKind)} {x y z : Array Function} {c d : Code} (a : MarkerStage ds x y c) (b : MarkerStage ds y z d) :
    MarkerStage ds x z (andThen c d) where
  carries f h := b.carries f (a.carries f h)
  code op object := by
    rcases a.code op object with same | ⟨f, made, here⟩
    · rw [andThen, same, FirTalos.Linker.subst_single, substOne]; exact b.code op object
    · exact .inr ⟨f, made, b.carries f here⟩

/-- Only the step for the caches replaces the cache operation of an object. -/
theorem object_spared {s : ResidentLinker.Step} {op : RuntimeOp} (object : keepsObject op = true) (other : s ≠ .cacheSets) :
    touches s op = false := by
  cases op <;> first | (cases object; done) | skip
  cases s <;> first | rfl | exact absurd rfl other

/-- A plan without the step for the caches carries the marker on and leaves the cache operations. -/
theorem plan_marked {xs : Array ResidentLinker.Step} (plain : ∀ s ∈ xs, isTailCallStep s = false ∧ s ≠ .cacheSets)
    {m out p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult xs m out p plan) (ds : Array (Array AbiKind)) :
    MarkerStage ds m.functions out.functions (planCode plan) := by
  have stage := plan_stage_of PlanInvariant.any [] (G := fun _ _ _ => False) (D := fun op => keepsObject op = true)
    (fun s mem => ⟨(plain s mem).1, fun op object => fun {_} m _ => Does.other (plain s mem).1 (object_spared object (plain s mem).2) m⟩)
    trivial r 0
  refine ⟨fun f h => h.plan r stage.names, fun op object => ?_⟩
  rcases stage.code op object with same | ⟨_, made, _⟩
  · exact .inl same
  · exact made.elim

/-- `plan_stage_under`, and what the plan does to the marker. -/
theorem plan_stage_marked {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) (rest : List ResidentLinker.Step) {G : Maker} {D : RuntimeOp → Prop} {xs : Array ResidentLinker.Step} (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ op, D op → DoesUnder I G op s)
    {m out : Fir.Wasm.Module} (ready : I (xs.toList ++ rest) m)
    (ok : applyPersistentPlan xs m = .ok out) (n : Nat) (ds : Array (Array AbiKind)) :
    ∃ c, Stage G D n m.functions out.functions c ∧ ((∀ s ∈ xs, s ≠ .cacheSets) → MarkerStage ds m.functions out.functions c) := by
  rcases persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact ⟨_, .refl _ _, fun _ => .refl _ _⟩
  · exact ⟨_, plan_stage_of inv rest all ready r n, fun other => plan_marked (fun s mem => ⟨(all s mem).1, other s mem⟩) r ds⟩

/-- The maker has the helpers for the cache operations in `D`. A helper that moves the floor stores an object. -/
def Caches (G : Maker) (D : RuntimeOp → Prop) : Prop := ∀ op, D op → ResidentCache.isCacheSet op = true → ∀ k floor f,
  (floor ≠ none → keepsObject op = true) → cacheSetFunction k op floor = .ok f → G op [.call (.declaration f.name)] f

theorem cache_helper {k : Nat} {op : RuntimeOp} {floor : Option Nat} {f : Function} (made : cacheSetFunction k op floor = .ok f) :
    f.name = ResidentCache.cacheSetName k ∧ f.body ≠ [] ∧
      Calls (fun n => keepsObject op = true ∧ (n = markPersistentName ∨ n = ResidentAllocator.frontierName) ∨ n = ResidentAllocator.frontierName ∧ floor ≠ none) f.body := by
  unfold cacheSetFunction at made
  revert f
  change Post _ _
  post
  all_goals
    refine ⟨rfl, by simp, ?_⟩
    simp_all [Calls, CallsOne, keepsObject]

theorem cache_under (k : Nat) : Under "fir_cache_set_" (ResidentCache.cacheSetName k) = true := under_numbered _ _

theorem cache_free (k : Nat) : Free (ResidentCache.cacheSetName k) :=
  Under.free (cache_under k) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cache_rooted {a : Array Function} {k : Nat} {op : RuntimeOp} {floor : Option Nat} {f : Function} (made : cacheSetFunction k op floor = .ok f)
    (here : ∃ g ∈ a, Same f g) (mark : keepsObject op = true → ∃ g ∈ a, g.name = markPersistentName)
    (frontier : keepsObject op = true ∨ floor ≠ none → ∃ g ∈ a, g.name = ResidentAllocator.frontierName) : Rooted a f := by
  obtain ⟨name, real, calls⟩ := cache_helper made
  have other : ∀ n, n = markPersistentName ∨ n = ResidentAllocator.frontierName → isHelper n = true ∧ n ≠ f.name := by
    intro n either
    have under := cache_under k
    rw [← name] at under
    refine ⟨by rcases either with rfl | rfl <;> decide +kernel, fun e => ?_⟩
    rw [← e] at under
    rcases either with rfl | rfl <;> revert under <;> decide +kernel
  have which : ∀ n, keepsObject op = true ∧ (n = markPersistentName ∨ n = ResidentAllocator.frontierName) ∨ n = ResidentAllocator.frontierName ∧ floor ≠ none →
      n = markPersistentName ∨ n = ResidentAllocator.frontierName := by
    rintro n (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact .inr h
  refine ⟨here, ⟨by rw [name]; exact (cache_free k).1, calls.imp (fun n h => (other n (which n h)).1) _, calls_open (calls.imp (fun n h => (other n (which n h)).2) _)⟩,
    calls.imp ?_ _, by rw [name]; exact Under.helper (cache_under k) (by decide +kernel) (by decide +kernel), real⟩
  rintro n (⟨object, rfl | rfl⟩ | ⟨rfl, retained⟩)
  · exact mark object
  · exact frontier (.inl object)
  · exact frontier (.inr retained)

theorem mapM_list {ε α β : Type} {φ : α → Except ε β} {xs : List α} {ys : List β} (ok : xs.mapM φ = .ok ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, φ x = .ok y := by
  have array : xs.toArray.mapM φ = .ok ys.toArray := by rw [List.mapM_toArray, ok]; rfl
  exact fun x mem => let ⟨y, inside, eq⟩ := mapM_image array x (by simpa using mem); ⟨y, by simpa using inside, eq⟩

/-- `Caches` in one module. The floor is the global that the step adds behind the others. -/
def CachesAt (G : Maker) (D : RuntimeOp → Prop) (m : Fir.Wasm.Module) : Prop :=
  ∀ op, D op → ResidentCache.isCacheSet op = true → ∀ k floor f, (floor ≠ none → keepsObject op = true) →
    (∀ x, floor = some x → x = m.cacheGlobalCount + m.globals.size) → cacheSetFunction k op floor = .ok f →
      G op [.call (.declaration f.name)] f

theorem Caches.at {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D) (m : Fir.Wasm.Module) : CachesAt G D m :=
  fun op inside set k floor f floors _ made => own op inside set k floor f floors made

/-- What the step for the caches puts in the place of an operation. -/
theorem cache_stands {G : Maker} {D : RuntimeOp → Prop} {m : Fir.Wasm.Module} (own : CachesAt G D m) {ops : Array RuntimeOp} {a : Array Function} {ws : List Function}
    {floor : RuntimeOp → Option Nat} (made : (ops.filter ResidentCache.isCacheSet).toList.zipIdx.mapM (fun x => cacheSetFunction x.2 x.1 (floor x.1)) = .ok ws)
    (here : ∀ f ∈ ws, (∃ k op floor, cacheSetFunction k op floor = .ok f) → ∃ g ∈ a, Same f g)
    (mark : (ops.filter ResidentCache.isCacheSet).any keepsObject = true → ∃ g ∈ a, g.name = markPersistentName)
    (frontier : (ops.filter ResidentCache.isCacheSet).any keepsObject = true → ∃ g ∈ a, g.name = ResidentAllocator.frontierName)
    (floors : ∀ op, floor op ≠ none → keepsObject op = true)
    (index : ∀ op x, floor op = some x → x = m.cacheGlobalCount + m.globals.size) {op : RuntimeOp} (inside : D op) :
    Stands G a op (cacheCode ((ops.filter ResidentCache.isCacheSet).toList.zipIdx.map fun x => (x.1, ResidentCache.cacheSetName x.2)) (.runtime op)) := by
  simp only [cacheCode]
  rw [rewriteInstruction]
  split
  · next o name found =>
    have same := List.find?_some found
    obtain ⟨⟨o', k⟩, mem, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    cases eq
    cases beq_iff_eq.mp same
    have isSet : ResidentCache.isCacheSet o' = true := numbered mem
    obtain ⟨f, inW, made⟩ := mapM_list made _ mem
    have there : o' ∈ ops.filter ResidentCache.isCacheSet := Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
    have some_ : keepsObject o' = true → (ops.filter ResidentCache.isCacheSet).any keepsObject = true := fun object =>
      Array.any_eq_true'.mpr ⟨o', there, object⟩
    have rooted := cache_rooted made (here f inW ⟨_, _, _, made⟩) (fun h => mark (some_ h)) (fun h => frontier (some_ (h.elim id (floors o'))))
    refine .inr ⟨f, ?_, rooted, ?_⟩
    · have := own o' inside isSet _ _ _ (floors o') (index o') made
      rwa [(cache_helper made).1] at this
    · rw [Calls, CallsOne, Calls]; exact ⟨(cache_helper made).1.symm, trivial⟩
  · exact .inl rfl
theorem retained_object {m : Fir.Wasm.Module} {o : RuntimeOp} (kept : retainedObjectCache m o = true) : keepsObject o = true := by
  unfold retainedObjectCache at kept
  split at kept
  · exact (Bool.and_eq_true_iff.mp kept).1
  · cases kept

/-- Nothing is asked when `D` has no cache operation. -/
theorem Caches.none {G : Maker} {D : RuntimeOp → Prop} (free : ∀ op, D op → ResidentCache.isCacheSet op = false) : Caches G D :=
  fun op inside set => by rw [free op inside] at set; cases set

/-- The marker that is made for `ds` is among the functions, with the function that reads the frontier. -/
def MarkerInstalled (ds : Array (Array AbiKind)) (a : Array Function) : Prop :=
  ∃ f g, markPersistentFunction ds = .ok f ∧ g ∈ a ∧ Same f g ∧ ∃ k ∈ a, k.name = ResidentAllocator.frontierName

theorem MarkerInstalled.track {W : RuntimeOp → Prop} {ds : Array (Array AbiKind)} {a b : Array Function} (h : MarkerInstalled ds a) (t : Track W a b) :
    MarkerInstalled ds b := by
  obtain ⟨f, g, made, mem, same, k, memK, name⟩ := h
  obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
  obtain ⟨g', there, more⟩ := t.firm at_ (same.firm (marker_firm made))
  obtain ⟨k', memK', name'⟩ := t.names k memK
  exact ⟨f, g', made, Array.mem_of_getElem? there, same.trans more, k', memK', name'.trans name⟩

/-- The step for the caches, which runs on the whole module. Its code leaves the calls of declarations. When it replaces the
cache operation of an object, it installs the marker for the closures of the module. -/
theorem cache_stage_marked {G : Maker} {D : RuntimeOp → Prop} {m out : Fir.Wasm.Module} (own : CachesAt G D m)
    (ok : applyStep false .cacheSets m = .ok out) (n : Nat) :
    ∃ c, Stage G D n m.functions out.functions c ∧ (∀ n, c (.declaration n) = [.call (.declaration n)]) ∧
      MarkerStage m.closureDescriptors m.functions out.functions c := by
  have track := step_track (step := .cacheSets) (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
  have key : ∃ c : Code, FirTalos.Linker.Keeps c m.functions out.functions ∧ (∀ n, c (.declaration n) = [.call (.declaration n)]) ∧
      (∀ op, D op → Stands G out.functions op (c (.runtime op))) ∧
      ∀ op, keepsObject op = true → c (.runtime op) = [.call (.runtime op)] ∨ MarkerInstalled m.closureDescriptors out.functions := by
    unfold applyStep at ok
    replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
    have rewritten : ∀ (rs : List (RuntimeOp × Name)) (p w : Array Function),
        FirTalos.Linker.Keeps (cacheCode rs) m.functions (m.functions.map (rewriteFunction rs) ++ p ++ w) := by
      intro rs p w
      have a : FirTalos.Linker.Keeps (cacheCode rs) m.functions (m.functions.map (rewriteFunction rs)) :=
        .map _ _ fun f _ => ⟨rfl, rfl, rfl, ⟨[], by simp [rewriteFunction]⟩, cache_subst rs _,
          by simp [cacheCode, rewriteInstruction]⟩
      rw [← then_keep (cacheCode rs), ← then_keep (cacheCode rs)]
      exact (a.trans (.append _ p)).trans (.append _ w)
    have decl : ∀ (rs : List (RuntimeOp × Name)) n, cacheCode rs (.declaration n) = [.call (.declaration n)] := by
      intro rs n; simp [cacheCode, rewriteInstruction]
    unfold ResidentCache.internalizeCacheSets at ok
    simp only [Bool.false_eq_true, ite_false] at ok
    have names : ∀ (rs : List (RuntimeOp × Name)) (p w : Array Function), (m.functions.any (·.name == ResidentAllocator.frontierName)) = true →
        ∃ g ∈ m.functions.map (rewriteFunction rs) ++ p ++ w, g.name = ResidentAllocator.frontierName := by
      intro rs p w there
      obtain ⟨g, mem, eq⟩ := Array.any_eq_true'.mp there
      exact ⟨rewriteFunction rs g, by simp only [Array.mem_append]; exact .inl (.inl (Array.mem_map.mpr ⟨g, mem, rfl⟩)), beq_iff_eq.mp eq⟩
    have fits : ∀ {q : RuntimeOp → Bool} {t : List Function} {p : Array Function} {floor : RuntimeOp → Option Nat}, (∀ o, q o = keepsObject o) →
        (m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.mapM (fun x => cacheSetFunction x.2 x.1 (floor x.1)) = .ok t →
        ¬((m.runtimeOperations.filter ResidentCache.isCacheSet).any q && !m.functions.any (·.name == ResidentAllocator.frontierName)) = true →
        ((m.runtimeOperations.filter ResidentCache.isCacheSet).any q = true → ∃ g ∈ p, g.name = markPersistentName) →
        (∀ o, floor o ≠ none → keepsObject o = true) → (∀ o x, floor o = some x → x = m.cacheGlobalCount + m.globals.size) → ∀ op, D op →
        Stands G (m.functions.map (rewriteFunction ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun x => (x.1, ResidentCache.cacheSetName x.2))) ++ p ++ t.toArray)
          op (cacheCode ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun x => (x.1, ResidentCache.cacheSetName x.2)) (.runtime op)) := by
      intro q t p floor is made front mark floors index op inside
      obtain rfl : q = keepsObject := funext is
      refine cache_stands own made (fun f mem _ => ⟨f, Array.mem_append_right _ (by simpa using mem), .refl f⟩) (fun h => ?_) (fun h => ?_) floors index inside
      · obtain ⟨g, mem, name⟩ := mark h
        exact ⟨g, Array.mem_append_left _ (Array.mem_append_right _ mem), name⟩
      · exact names _ _ _ (by simpa [h] using front)
    have marks : ∀ {q : RuntimeOp → Bool} {t : List Function} {p : Array Function}, (∀ o, q o = keepsObject o) →
        ¬((m.runtimeOperations.filter ResidentCache.isCacheSet).any q && !m.functions.any (·.name == ResidentAllocator.frontierName)) = true →
        ((m.runtimeOperations.filter ResidentCache.isCacheSet).any q = true → ∃ f ∈ p, markPersistentFunction m.closureDescriptors = .ok f) →
        ∀ op, keepsObject op = true →
          cacheCode ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun x => (x.1, ResidentCache.cacheSetName x.2)) (.runtime op) = [.call (.runtime op)] ∨
          MarkerInstalled m.closureDescriptors (m.functions.map (rewriteFunction ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map fun x => (x.1, ResidentCache.cacheSetName x.2))) ++ p ++ t.toArray) := by
      intro q t p is front mark op object
      obtain rfl : q = keepsObject := funext is
      simp only [cacheCode]
      rw [rewriteInstruction]
      split
      · next o name found =>
        have same := List.find?_some found
        obtain ⟨⟨o', k⟩, mem, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
        cases eq
        cases beq_iff_eq.mp same
        have there : o' ∈ m.runtimeOperations.filter ResidentCache.isCacheSet :=
          Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
        have some_ : (m.runtimeOperations.filter ResidentCache.isCacheSet).any keepsObject = true := Array.any_eq_true'.mpr ⟨o', there, object⟩
        obtain ⟨f, inP, made⟩ := mark some_
        exact .inr ⟨f, f, made, Array.mem_append_left _ (Array.mem_append_right _ inP), .refl f, names _ _ _ (by simpa [some_] using front)⟩
      · exact .inl rfl
    have marker : ∀ {ds f}, markPersistentFunction ds = .ok f → f.name = markPersistentName := by
      intro ds f made
      unfold markPersistentFunction at made
      revert f
      change Post _ _
      post
      all_goals rfl
    have floors : ∀ (x : Option Nat) o, (if retainedObjectCache m o = true then x else none) ≠ none → keepsObject o = true := by
      intro x o some_
      split at some_
      · next kept => exact retained_object kept
      · exact absurd rfl some_
    have index : ∀ (x : Option Nat), (∀ y, x = some y → y = m.cacheGlobalCount + m.globals.size) →
        ∀ o y, (if retainedObjectCache m o = true then x else none) = some y → y = m.cacheGlobalCount + m.globals.size := by
      intro x fine o y eq
      split at eq
      · exact fine y eq
      · cases eq
    clear track
    revert out
    change Post (fun out : Fir.Wasm.Module => ∃ c : Code, FirTalos.Linker.Keeps c m.functions out.functions ∧ (∀ n, c (.declaration n) = [.call (.declaration n)]) ∧
      (∀ op, D op → Stands G out.functions op (c (.runtime op))) ∧
      ∀ op, keepsObject op = true → c (.runtime op) = [.call (.runtime op)] ∨ MarkerInstalled m.closureDescriptors out.functions) _
    post
    all_goals first
      | (with_reducible refine ⟨keep, .refl _, ?_, ?_, ?_⟩
         · exact fun _ => rfl
         · exact fun _ _ => .inl rfl
         · exact fun _ _ => .inl rfl)
      | (refine ⟨_, rewritten _ _ _, decl _, fits ?_ (by assumption) (by assumption) ?_ (floors _) (index _ ?_), marks ?_ (by assumption) ?_⟩
         · intro o; cases o <;> rfl
         · first
             | exact fun _ => ⟨_, Array.mem_singleton.mpr rfl, marker (by assumption)⟩
             | exact fun h => absurd h (by assumption)
         · intro y eq
           first
             | (split at eq <;> first | (cases eq; rfl) | cases eq)
             | (cases eq; rfl)
             | cases eq
         · intro o; cases o <;> rfl
         · first
             | exact fun _ => ⟨_, Array.mem_singleton.mpr rfl, by assumption⟩
             | exact fun h => absurd h (by assumption))
      | (rename_i done
         have both := (rewritten _ _ _).trans (cacheRewind_keeps done)
         rw [then_keep] at both
         have moved := rewind done (.refl (W := fun _ => False) _)
         refine ⟨_, both, decl _, fun op inside => ?_, fun op object => (marks ?_ (by assumption) ?_ op object).imp id fun h => h.track moved⟩
         refine Stands.next (fits ?_ (by assumption) (by assumption) ?_ (floors _) (index _ ?_) op inside) moved.stay moved.names
         · intro o; cases o <;> rfl
         · first
             | exact fun _ => ⟨_, Array.mem_singleton.mpr rfl, marker (by assumption)⟩
             | exact fun h => absurd h (by assumption)
         · intro y eq
           first
             | (split at eq <;> first | (cases eq; rfl) | cases eq)
             | (cases eq; rfl)
             | cases eq
         · intro o; cases o <;> rfl
         · first
             | exact fun _ => ⟨_, Array.mem_singleton.mpr rfl, by assumption⟩
             | exact fun h => absurd h (by assumption))
  obtain ⟨c, keeps, decl, run, marked⟩ := key
  refine ⟨c, ⟨keeps.first n, run, track.names, fun f h => h.next track.stay track.names, fun _ _ => decl _⟩, decl,
    fun f h => h.track track, fun op object => (marked op object).imp id fun h => ?_⟩
  obtain ⟨f, g, made, mem, same, k, memK, name⟩ := h
  refine ⟨f, made, marker_firm made, marker_closes made, ⟨g, mem, .inl same⟩, (marker_calls made).imp ?_ _⟩
  rintro _ (rfl | rfl)
  · exact ⟨g, mem, same.name.trans (marker_name made)⟩
  · exact ⟨k, memK, name⟩

/-- The step for the caches, which runs on the whole module. -/
theorem cache_stage_at {G : Maker} {D : RuntimeOp → Prop} {m out : Fir.Wasm.Module} (own : CachesAt G D m)
    (ok : applyStep false .cacheSets m = .ok out) (n : Nat) : ∃ c, Stage G D n m.functions out.functions c :=
  let ⟨c, stage, _, _⟩ := cache_stage_marked own ok n
  ⟨c, stage⟩
end

theorem cache_stage {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D) {m out : Fir.Wasm.Module}
    (ok : applyStep false .cacheSets m = .ok out) (n : Nat) : ∃ c, Stage G D n m.functions out.functions c :=
  cache_stage_at (own.at m) ok n

theorem tails_stage {G : Maker} {D : RuntimeOp → Prop} (n : Nat) (m : Fir.Wasm.Module) :
    Stage G D n m.functions (helperTailCalls n m).functions keep := by
  have names : Names m.functions (helperTailCalls n m).functions := by
    intro f mem
    obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
    refine ⟨(helperTailCalls n m).functions[i]'(by simpa [helperTailCalls] using lt), Array.getElem_mem _, ?_⟩
    simp only [helperTailCalls, Array.getElem_mapIdx]
    split
    · rfl
    · exact (TailCall.rewriteFunction_preservesHeader _).1
  exact ⟨FirTalos.Linker.helperTailCalls_keeps n m, fun _ _ => .inl rfl, names, fun f h => h.next (tails_stay n m) names, fun _ _ => rfl⟩

theorem tails_marked (n : Nat) (m : Fir.Wasm.Module) (ds : Array (Array AbiKind)) :
    MarkerStage ds m.functions (helperTailCalls n m).functions keep :=
  ⟨fun _ h => h.tails n, fun _ _ => .inl rfl⟩

/-- For each operation in `D`, each step is its own step or leaves it alone. The step for the caches is not asked: `cache_stage` covers it. -/
def Known (G : Maker) (D : RuntimeOp → Prop) (s : ResidentLinker.Step) : Prop := isTailCallStep s = false → ∀ op, D op → Does G op s

def KnownUnder (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop) (G : Maker)
    (D : RuntimeOp → Prop) (s : ResidentLinker.Step) : Prop :=
  isTailCallStep s = false → ∀ op, D op → DoesUnder I G op s

theorem Known.under {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {s : ResidentLinker.Step} (h : Known G D s) :
    KnownUnder I G D s := fun plain op inside => (h plain op inside).under

/-- What the steps do, and what they do to the marker for the closures of the module. The batch that is open must not have
the step for the caches, which never stands in a batch. -/
theorem planned_stage_marked {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) {G : Maker} {D : RuntimeOp → Prop} (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m) (n : Nat) (steps_ : List ResidentLinker.Step) :
    (∀ s ∈ steps_, s ≠ .cacheSets → KnownUnder I G D s) → ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false ∧ KnownUnder I G D s) →
      ∀ (m out : Fir.Wasm.Module), I (pending.toList ++ steps_) m → applyStepsPlanned n steps_ pending m = .ok out →
        ∃ c, Stage G D n m.functions out.functions c ∧
          ((∀ s ∈ pending, s ≠ .cacheSets) → MarkerStage m.closureDescriptors m.functions out.functions c) := by
  induction steps_ with
  | nil =>
    intro _ pending known m out ready ok
    rw [applyStepsPlanned] at ok
    exact plan_stage_marked inv [] (fun s mem => ⟨(known s mem).1, (known s mem).2 (known s mem).1⟩) ready ok n _
  | cons s xs ih =>
    intro all pending known m out ready ok
    have rest := ih fun s mem => all s (by simp [mem])
    have plan := fun a ok => plan_stage_marked inv (s :: xs) (m := m) (out := a) (fun s mem => ⟨(known s mem).1, (known s mem).2 (known s mem).1⟩) ready ok n m.closureDescriptors
    have left := fun a ok => inv.plan (xs := pending) (out := a) (fun s mem => (known s mem).1) ready ok
    have table := fun a (ok : applyPersistentPlan pending m = .ok a) =>
      congrArg Prod.snd (FirTalos.Binary.ClosureTables.persistent pending m a ok)
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one, mark⟩ := plan a first
      obtain ⟨d, two, more⟩ := rest #[] (by simp) _ _ (inv.tails n (by assumption) (left a first)) run
      have more := more (by simp)
      rw [show (helperTailCalls n a).closureDescriptors = m.closureDescriptors from table a first] at more
      exact ⟨_, (one.trans (tails_stage n a)).trans two, fun other => ((mark other).trans (tails_marked n a _)).trans more⟩
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      obtain ⟨c, one, mark⟩ := plan a first
      have cache : s = .cacheSets := by
        cases s <;> first | rfl | (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) | (simp only [isTailCallStep, not_true_eq_false] at plain; done)
      subst cache
      obtain ⟨d, two, _, put⟩ := cache_stage_marked (own a (left a first)) second n
      obtain ⟨e, three, last⟩ := rest #[] (by simp) _ _ (inv.step rfl (left a first) second) run
      have last := last (by simp)
      rw [show a.closureDescriptors = m.closureDescriptors from table a first] at put
      rw [show b.closureDescriptors = m.closureDescriptors from
        (congrArg Prod.snd (FirTalos.Binary.ClosureTables.step _ a b second)).trans (table a first)] at last
      exact ⟨_, (one.trans two).trans three, fun other => ((mark other).trans put).trans last⟩
    · rename_i light
      obtain ⟨c, stage, mark⟩ := rest (pending.push s) (fun t mem => by
        rcases Array.mem_push.mp mem with mem | rfl
        · exact known t mem
        · exact ⟨by simpa using plain, all t (by simp) (by rintro rfl; exact light rfl)⟩) _ _ (by simpa using ready) ok
      refine ⟨c, stage, fun other => mark fun t mem => ?_⟩
      rcases Array.mem_push.mp mem with mem | rfl
      · exact other t mem
      · rintro rfl; exact light rfl

theorem planned_stage_floor {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) {G : Maker} {D : RuntimeOp → Prop} (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m) (n : Nat) (steps_ : List ResidentLinker.Step) :
    (∀ s ∈ steps_, s ≠ .cacheSets → KnownUnder I G D s) → ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false ∧ KnownUnder I G D s) →
      ∀ (m out : Fir.Wasm.Module), I (pending.toList ++ steps_) m → applyStepsPlanned n steps_ pending m = .ok out → ∃ c, Stage G D n m.functions out.functions c :=
  fun all pending known m out ready ok =>
    let ⟨c, stage, _⟩ := planned_stage_marked inv own n steps_ all pending known m out ready ok
    ⟨c, stage⟩

theorem planned_stage_under {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D) (n : Nat) (steps_ : List ResidentLinker.Step) :
    (∀ s ∈ steps_, s ≠ .cacheSets → KnownUnder I G D s) → ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false ∧ KnownUnder I G D s) →
      ∀ (m out : Fir.Wasm.Module), I (pending.toList ++ steps_) m → applyStepsPlanned n steps_ pending m = .ok out → ∃ c, Stage G D n m.functions out.functions c :=
  planned_stage_floor inv (fun {_} m _ => own.at m) n steps_

/-- The invariant holds at the end of the steps. -/
theorem planned_invariant {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop} (inv : PlanInvariant I) (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false) → ∀ (m out : Fir.Wasm.Module), I (pending.toList ++ steps_) m →
      applyStepsPlanned n steps_ pending m = .ok out → I [] out := by
  induction steps_ with
  | nil =>
    intro pending plain m out ready ok
    rw [applyStepsPlanned] at ok
    exact inv.plan plain ready ok
  | cons s xs ih =>
    intro pending known m out ready ok
    have left := fun a ok => inv.plan (xs := pending) (out := a) known ready ok
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      exact ih #[] (by simp) _ _ (inv.tails n (by assumption) (left a first)) run
    next plain =>
    split at ok
    · obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      exact ih #[] (by simp) _ _ (inv.step (by simpa using plain) (left a first) second) run
    · refine ih _ (fun t mem => ?_) _ _ (by simpa using ready) ok
      rcases Array.mem_push.mp mem with mem | rfl
      · exact known t mem
      · simpa using plain

/-- An invariant of the modules that the linker really makes. No probe of a plan has to keep it. Of the steps that run on the
whole module, only the one for the caches is no tail step. -/
structure RunInvariant (R : List ResidentLinker.Step → Fir.Wasm.Module → Prop) : Prop where
  cache : ∀ {ss m out}, R (.cacheSets :: ss) m → applyStep false .cacheSets m = .ok out → R ss out
  tails : ∀ {s ss m} n, isTailCallStep s = true → R (s :: ss) m → R ss (helperTailCalls n m)
  plan : ∀ {xs : Array ResidentLinker.Step} {ss m out},
    (∀ s ∈ xs, isTailCallStep s = false) → R (xs.toList ++ ss) m →
    applyPersistentPlan xs m = .ok out → R ss out

theorem RunInvariant.any : RunInvariant (fun _ _ => True) where
  cache _ _ := trivial
  tails _ _ _ := trivial
  plan _ _ _ := trivial

theorem PlanInvariant.run {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop} (inv : PlanInvariant I) : RunInvariant I where
  cache := inv.step rfl
  tails := inv.tails
  plan := inv.plan

/-- The invariant holds at the end of the steps. -/
theorem planned_run {R : List ResidentLinker.Step → Fir.Wasm.Module → Prop} (inv : RunInvariant R) (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false) → ∀ (m out : Fir.Wasm.Module), R (pending.toList ++ steps_) m →
      applyStepsPlanned n steps_ pending m = .ok out → R [] out := by
  induction steps_ with
  | nil =>
    intro pending plain m out ready ok
    rw [applyStepsPlanned] at ok
    exact inv.plan plain ready ok
  | cons s xs ih =>
    intro pending known m out ready ok
    have left := fun a ok => inv.plan (xs := pending) (out := a) known ready ok
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      exact ih #[] (by simp) _ _ (inv.tails n (by assumption) (left a first)) run
    next plain =>
    split at ok
    next whole =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have is : s = .cacheSets := by
        cases s <;> first | rfl | (simp [requiresMaterializedBodies, isTailCallStep] at whole plain; done)
      subst is
      exact ih #[] (by simp) _ _ (inv.cache (left a first) second) run
    · refine ih _ (fun t mem => ?_) _ _ (by simpa using ready) ok
      rcases Array.mem_push.mp mem with mem | rfl
      · exact known t mem
      · simpa using plain

theorem planned_stage {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D) (n : Nat) (steps_ : List ResidentLinker.Step) :
    (∀ s ∈ steps_, s ≠ .cacheSets → Known G D s) → ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false ∧ Known G D s) →
      ∀ (m out : Fir.Wasm.Module), applyStepsPlanned n steps_ pending m = .ok out → ∃ c, Stage G D n m.functions out.functions c := by
  intro all pending known m out
  exact planned_stage_under PlanInvariant.any own n steps_ (fun s mem neq => (all s mem neq).under)
    pending (fun s mem => ⟨(known s mem).1, (known s mem).2.under⟩) m out trivial

/-- A helper in the output: the same, with the globals at new places. -/
structure Moved (ρ : Nat → Nat) (f g : Function) : Prop where
  name : g.name = f.name
  params : g.params = f.params
  results : g.results = f.results
  locals : slots g.locals = slots f.locals
  body : g.body = regl ρ f.body

/-- The code for each operation in `D` is the call itself, or it calls the helper of the operation, which is in the output as it was made. -/
def Resolved (G : Maker) (D : RuntimeOp → Prop) (out : Fir.Wasm.Module) (c : Code) (ρ : Nat → Nat) : Prop :=
  ∀ op, D op → c (.runtime op) = [.call (.runtime op)] ∨ ∃ f, G op (c (.runtime op)) f ∧ Calls (fun n => n = f.name) (c (.runtime op)) ∧
    ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Moved ρ f g)

/-- What the linker does behind its steps: it can prune, which gives the module `l` that it checks, and it reserves the range
of the report. -/
def Ends (x out : Fir.Wasm.Module) (d : ResidentPanicReport.Descriptor) (ρ : Nat → Nat) : Prop :=
  ∃ l, ResidentPanicReport.reserveRange d (ResidentPanicReport.installBounds d l) = .ok out ∧
    Fir.Wasm.validateModule l = .ok () ∧ Moves x l ρ ∧ FirTalos.Linker.Places x l ρ

section
open private markPersistentName markPersistentFunction from Fir.Wasm.Emit.ResidentCache

/-- The code leaves the cache operations of objects, or the module has the marker for its closures in a form in which it
ships. As in `Resolved`, pruning can remove it: then no function has its name. -/
def MarkerResolved (out : Fir.Wasm.Module) (c : Code) : Prop := ∀ op, keepsObject op = true →
  c (.runtime op) = [.call (.runtime op)] ∨
    ((∃ g ∈ out.functions, g.name = markPersistentName) → MarkerShips out out.closureDescriptors)

theorem marker_free : Free markPersistentName :=
  Under.free (pre := "fir_mark_persistent") (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `link_code_marked` with a second invariant, which only the modules that the linker really makes have to keep. -/
theorem link_code_run {I R : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) (run : RunInvariant R) {G : Maker} {D : RuntimeOp → Prop} (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (known : ∀ s ∈ policy.steps, s ≠ .cacheSets → KnownUnder I G D s)
    (start : ∀ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      I policy.steps.toList s ∧ R policy.steps.toList s)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧ Resolved G D out c ρ ∧
        (∃ x, I [] x ∧ R [] x ∧ Ends x out d ρ) ∧ MarkerResolved out c := by
  have whole := FirTalos.Binary.ClosureTables.link planned ok
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs (by exact planned) linked
  obtain ⟨c, stage, marked⟩ := planned_stage_marked inv own _ _ (fun s mem => known s (by simpa using mem)) #[] (by simp) _ _ (start p s first front).1 steps
  have tables : s.closureDescriptors = out.closureDescriptors := by
    have one := FirTalos.Binary.ClosureTables.plannedSteps _ _ #[] s x steps
    have two : FirTalos.Binary.ClosureTables.tables l = FirTalos.Binary.ClosureTables.tables x := by
      rcases ending with rfl | ⟨exports, pruned⟩
      · rfl
      · exact FirTalos.Binary.ClosureTables.prune pruned
    have three := FirTalos.Binary.ClosureTables.linkModule (by exact planned) linked
    have four := FirTalos.Binary.ClosureTables.installFunctions first
    exact congrArg Prod.snd ((one.symm.trans two.symm).trans ((three.trans four).trans whole.symm))
  have held := planned_invariant inv _ _ #[] (by simp) _ _ (start p s first front).1 steps
  have real := planned_run run _ _ #[] (by simp) _ _ (start p s first front).2 steps
  obtain ⟨ρ, moves, places⟩ := FirTalos.Linker.last_places ending
  have shape := shape_moves stage.keeps moves
  have back : ∀ {n : Name}, Free n → (∃ g ∈ out.functions, g.name = n) → ∃ g ∈ l.functions, g.name = n := by
    intro n free ⟨g, memG, same⟩
    obtain ⟨h, memH, eq⟩ := reserveRange_names last memG
    rcases installBounds_names memH with bad | ⟨k, memK, eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k, memK, eq'.trans (eq.trans same)⟩
  have forth : ∀ {g : Function}, Free g.name → g ∈ l.functions → g ∈ out.functions := fun free mem =>
    reserveRange_keeps last (installBounds_keeps _ _ mem free) free.1
  refine ⟨p, s, first, front, c, ρ, fun f mem free => ⟨(shape f mem free.1).1, fun there => ?_⟩, fun op inside => ?_, ⟨_, held, real, l, last, FirTalos.Linker.linkModule_valid (by exact planned) linked, moves, places⟩,
    fun op object => ?_⟩
  · obtain ⟨g, at_, placed⟩ := (shape f mem free.1).2 (back free there)
    exact ⟨g, forth (placed.name ▸ free) at_, placed⟩
  · rcases stage.code op inside with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · refine .inr ⟨f, made, calls, fun there => ?_⟩
      have free := named op _ f inside made
      obtain ⟨g, mem, same⟩ := rooted.here
      obtain ⟨h, memH, eq⟩ := back free there
      have at_ := moves g mem ⟨h, memH, eq.trans same.name.symm⟩
      exact ⟨_, forth (by show Free g.name; rw [same.name]; exact free) at_, same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩
  · rcases (marked (by simp)).code op object with same | ⟨f, made, carried⟩
    · exact .inl same
    · refine .inr fun there => ?_
      obtain ⟨g, mem, ship⟩ := carried.here
      have name : g.name = markPersistentName := ship.name.trans (marker_name made)
      obtain ⟨h, memH, eq⟩ := back marker_free there
      have at_ := moves g mem ⟨h, memH, eq.trans name.symm⟩
      rw [ship.still (marker_still made) ρ] at at_
      exact ⟨f, g, by rw [← tables]; exact made, forth (by rw [name]; exact marker_free) at_, ship⟩

/-- `link_code_ends`, and the marker when the cache operation of an object is replaced. -/
theorem link_code_marked {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) {G : Maker} {D : RuntimeOp → Prop} (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (known : ∀ s ∈ policy.steps, s ≠ .cacheSets → KnownUnder I G D s)
    (start : ∀ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      I policy.steps.toList s)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧ Resolved G D out c ρ ∧
        (∃ x, I [] x ∧ Ends x out d ρ) ∧ MarkerResolved out c := by
  obtain ⟨p, s, first, front, c, ρ, shape, resolved, ⟨x, held, _, ends⟩, marker⟩ :=
    link_code_run inv RunInvariant.any own named planned known (fun p s first front => ⟨start p s first front, trivial⟩) ok
  exact ⟨p, s, first, front, c, ρ, shape, resolved, ⟨x, held, ends⟩, marker⟩
end

/-- `link_shape`, and which code it is. The invariant holds before the last part of the linker, and `Ends` says what that does. -/
theorem link_code_ends {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) {G : Maker} {D : RuntimeOp → Prop} (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (known : ∀ s ∈ policy.steps, s ≠ .cacheSets → KnownUnder I G D s)
    (start : ∀ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      I policy.steps.toList s)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧ Resolved G D out c ρ ∧ ∃ x, I [] x ∧ Ends x out d ρ := by
  obtain ⟨p, s, first, front, c, ρ, shape, resolved, ends, _⟩ := link_code_marked inv own named planned known start ok
  exact ⟨p, s, first, front, c, ρ, shape, resolved, ends⟩

/-- `link_shape`, and which code it is. -/
theorem link_code_under {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (known : ∀ s ∈ policy.steps, s ≠ .cacheSets → KnownUnder I G D s)
    (start : ∀ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      I policy.steps.toList s)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧ Resolved G D out c ρ := by
  obtain ⟨p, s, first, front, c, ρ, shape, resolved, _⟩ := link_code_ends inv (fun {_} m _ => own.at m) named planned known start ok
  exact ⟨p, s, first, front, c, ρ, shape, resolved⟩

theorem link_code {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (known : ∀ s ∈ policy.steps, s ≠ .cacheSets → Known G D s)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧ Resolved G D out c ρ :=
  link_code_under PlanInvariant.any own named planned
    (fun s mem neq => (known s mem neq).under) (fun _ _ _ _ => trivial) ok

/-! ## Several operations together

`link_code` gives one code for all operations in `D`. So the results for single operations
are put together before it is used. -/

/-- The makers of two sets of operations. -/
def Maker.or (G H : Maker) : Maker := fun op p f => G op p f ∨ H op p f

theorem DoesAt.mono {m : Fir.Wasm.Module} {G H : Maker} {op : RuntimeOp} {s : ResidentLinker.Step} (sub : ∀ p f, G op p f → H op p f) (d : DoesAt G op s m) : DoesAt H op s m :=
  fun out ok => by
    obtain ⟨p, stands, blocks⟩ := d out ok
    refine ⟨p, ?_, blocks⟩
    rcases stands with same | ⟨f, made, rest⟩
    · exact .inl same
    · exact .inr ⟨f, sub _ _ made, rest⟩

theorem Does.mono {G H : Maker} {op : RuntimeOp} {s : ResidentLinker.Step} (sub : ∀ p f, G op p f → H op p f) (d : Does G op s) : Does H op s :=
  fun m => (d m).mono sub

theorem Known.or {G H : Maker} {D E : RuntimeOp → Prop} {s : ResidentLinker.Step} (one : Known G D s) (two : Known H E s) :
    Known (G.or H) (fun op => D op ∨ E op) s := fun plain op inside => by
  rcases inside with inside | inside
  · exact (one plain op inside).mono fun _ _ => .inl
  · exact (two plain op inside).mono fun _ _ => .inr

/-- Combine operations proved under the same linker invariant. Ordinary
unconditional steps enter this composition through `Known.under`. -/
theorem KnownUnder.or {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G H : Maker} {D E : RuntimeOp → Prop} {s : ResidentLinker.Step}
    (one : KnownUnder I G D s) (two : KnownUnder I H E s) :
    KnownUnder I (G.or H) (fun op => D op ∨ E op) s := by
  intro plain op inside ss m ready
  rcases inside with left | right
  · exact (one plain op left m ready).mono fun _ _ => .inl
  · exact (two plain op right m ready).mono fun _ _ => .inr

/-- From the code for several operations, the code for some of them. The other makers make nothing for these. -/
theorem Resolved.pick {G H : Maker} {D E : RuntimeOp → Prop} {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat} (r : Resolved H E out c ρ)
    (sub : ∀ op, D op → E op) (made : ∀ op p f, D op → H op p f → G op p f) : Resolved G D out c ρ := fun op inside => by
  rcases r op (sub op inside) with same | ⟨f, m, rest⟩
  · exact .inl same
  · exact .inr ⟨f, made _ _ _ inside m, rest⟩

mutual
theorem Calls.wider {P : Name → Prop} {V W : RuntimeOp → Prop} : ∀ {p}, Calls P p V → (∀ op, V op → W op) → Calls P p W
  | [], _, _ => by rw [Calls]; trivial
  | i :: is, a, sub => by rw [Calls] at a ⊢; exact ⟨CallsOne.wider a.1 sub, Calls.wider a.2 sub⟩
termination_by p => sizeOf p
theorem CallsOne.wider {P : Name → Prop} {V W : RuntimeOp → Prop} : ∀ {i}, CallsOne P i V → (∀ op, V op → W op) → CallsOne P i W
  | i, x, sub => by
    cases i
    case call t => cases t <;> rw [CallsOne] at x ⊢ <;> first | exact sub _ x | exact x
    case block l b => rw [CallsOne] at x ⊢; exact Calls.wider x sub
    case loop l b => rw [CallsOne] at x ⊢; exact Calls.wider x sub
    case ifElse a b => rw [CallsOne] at x ⊢; exact ⟨Calls.wider x.1 sub, Calls.wider x.2 sub⟩
    all_goals (rw [CallsOne] <;> simp)
termination_by i => sizeOf i
end

/-! ## A step in parts

Most steps rewrite the calls with a table and add the helpers behind the functions. Some
run another step first. -/

/-- `Does`, for a part of a step. -/
def Puts (G : Maker) (op : RuntimeOp) (a b : Array Function) : Prop := ∃ p, Stands G b op p ∧
  ∀ (i : Nat) f, a[i]? = some f → Cells f → ∃ g, b[i]? = some g ∧ Cells g ∧
    ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.runtime op)]) → g.body[j]? = some (.block l p)

theorem Stands.calls {G : Maker} {a : Array Function} {op : RuntimeOp} {p : List Instruction} (h : Stands G a op p) :
    Calls (fun n => isHelper n = true) p (· = op) := by
  rcases h with rfl | ⟨f, _, rooted, calls⟩
  · rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩
  · exact (calls.imp (fun n e => by rw [e]; exact rooted.helper) _).wider fun _ h => h.elim

theorem Track.puts {G : Maker} {op : RuntimeOp} {a b : Array Function} (t : Track (· = op) a b) : Puts G op a b :=
  ⟨_, .inl rfl, fun i f at_ cells => by
    obtain ⟨g, there, link⟩ := t i f at_
    exact ⟨g, there, (link.cells cells).cells, fun j l block => (link.cells cells).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)⟩⟩

theorem Puts.next {G : Maker} {op : RuntimeOp} {a b c : Array Function} (h : Puts G op a b) (t : Track (· = op) b c) : Puts G op a c := by
  obtain ⟨p, stands, blocks⟩ := h
  refine ⟨p, stands.next t.stay t.names, fun i f at_ cells => ?_⟩
  obtain ⟨g, there, cells, one⟩ := blocks i f at_ cells
  obtain ⟨h, there, link⟩ := t i g there
  exact ⟨h, there, (link.cells cells).cells, fun j l block => (link.cells cells).stays j l _ (one j l block) stands.calls⟩

theorem Puts.first {G : Maker} {op : RuntimeOp} {a b c : Array Function} (t : Track (· = op) a b) (h : Puts G op b c) : Puts G op a c := by
  obtain ⟨p, stands, blocks⟩ := h
  refine ⟨p, stands, fun i f at_ cells => ?_⟩
  obtain ⟨g, there, link⟩ := t i f at_
  obtain ⟨h, there, cells', one⟩ := blocks i g there (link.cells cells).cells
  exact ⟨h, there, cells', fun j l block => one j l ((link.cells cells).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩))⟩

/-- A rewriter whose code for the operation stands for it afterwards. -/
theorem Puts.map {G : Maker} {op : RuntimeOp} {a b : Array Function} {φ : Instruction → Instruction} (w : Rewriter φ)
    (stands : Stands G b op [φ (.call (.runtime op))]) (rest : Track (· = op) (a.map fun f => { f with body := f.body.map φ }) b) : Puts G op a b := by
  refine ⟨_, stands, fun i f at_ cells => ?_⟩
  have mapped : Cells { f with body := f.body.map φ } := ⟨cells.name, fun j mem => by
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cells.blocks k inside
    exact ⟨l, _, w.block l b⟩⟩
  obtain ⟨g, there, link⟩ := rest i _ (by rw [Array.getElem?_map, at_]; rfl)
  refine ⟨g, there, (link.cells mapped).cells, fun j l block => (link.cells mapped).stays j l _ ?_ stands.calls⟩
  rw [List.getElem?_map, block]
  exact congrArg some (w.block l _)

theorem Puts.does {G : Maker} {op : RuntimeOp} {s : ResidentLinker.Step} (h : ∀ m, Post (fun out => Puts G op m.functions out.functions) (applyStep false s m)) :
    Does G op s := fun m out ok =>
  let ⟨p, stands, blocks⟩ := h m out ok
  ⟨p, stands, fun i f at_ cells => let ⟨g, there, _, one⟩ := blocks i f at_ cells; ⟨g, there, one⟩⟩

/-- What the table has for an operation comes from an entry. -/
theorem entry_of {β δ : Type} {op : β → RuntimeOp} {name : β → δ} {n : Nat} {bs : Array β} {o : RuntimeOp} {d : δ}
    (found : (bs.foldl (fun t b => t.insert (op b) (name b)) (Std.HashMap.emptyWithCapacity n)).get? o = some d) : ∃ b ∈ bs, op b = o ∧ name b = d := by
  rw [← Array.foldl_toList] at found
  have key : ∀ (xs : List β) (t : Std.HashMap RuntimeOp δ), (xs.foldl (fun t b => t.insert (op b) (name b)) t).get? o = some d →
      (∃ b ∈ xs, op b = o ∧ name b = d) ∨ t.get? o = some d := by
    intro xs
    induction xs with
    | nil => intro t h; exact .inr h
    | cons x xs ih =>
      intro t h
      rcases ih _ h with ⟨b, mem, eq⟩ | h
      · exact .inl ⟨b, by simp [mem], eq⟩
      · simp only [Std.HashMap.get?_eq_getElem?] at h ⊢
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · next same => exact .inl ⟨x, by simp, beq_iff_eq.mp same, Option.some.inj h⟩
        · exact .inr h
  rcases key _ _ found with ⟨b, mem, eq⟩ | h
  · exact ⟨b, by simpa using mem, eq⟩
  · simp at h

/-- A loop that adds one function for each entry. -/
theorem loop_adds {ε β : Type} (fn : β → Function) {φ : β → Array Function → Except ε (ForInStep (Array Function))}
    (each : ∀ x a, Post (fun r => r = .yield (a.push (fn x))) (φ x a)) {xs : Array β} {a b : Array Function} (ok : forIn xs a φ = .ok b) : b = a ++ xs.map fn := by
  rw [← Array.toArray_toList (xs := xs)] at ok ⊢
  simp only [List.forIn_toArray] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; simp
  | cons x xs ih =>
    intro a ok
    rw [List.forIn_cons] at ok
    obtain ⟨r, first, ok⟩ := bind_ok ok
    cases each _ _ _ first
    rw [ih ok]
    apply Array.toList_inj.mp
    simp

end FirTalos.Binary.HelperStays
