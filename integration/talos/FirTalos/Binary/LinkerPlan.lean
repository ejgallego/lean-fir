module

public import FirTalos.Binary.LinkerSubst
public import Fir.Wasm.RuntimeOpLaws
public import Fir.Wasm.ValidateLaws
import all Fir.Wasm.Emit.ResidentLinker

/-! # What a successful persistent plan returns -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Instruction Function CallTarget RuntimeOp collectRuntimeOps runtimeImport)
open private addUnique from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (rewriteFunctionBatch applyPersistentPlan RewritePlan applySteps
  rewriteProbeName rewriteProbeLabel availableCallSiteRewrites rewriteInstructionBatch
  RewritePlan.callSiteRewrites)

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem forIn_inv {ε α β : Type} (Inv : β → Prop) (g : α → β → Except ε (ForInStep β)) :
    ∀ (xs : List α) (s out : β), (∀ x ∈ xs, ∀ s r, g x s = .ok r → Inv s → ∃ s', r = .yield s' ∧ Inv s') →
      forIn xs s g = .ok out → Inv s → Inv out
  | [], s, out, _, h, i => by cases h; exact i
  | x :: xs, s, out, each, h, i => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨s', rfl, i'⟩ := each x (List.mem_cons_self ..) s r hr i
    exact forIn_inv Inv g xs s' out (fun y hy => each y (List.mem_cons_of_mem _ hy)) h i'

/-- A loop that only tests. -/
theorem forIn_checks {ε : Type} {n : Nat} {c : Nat → Bool} {e : Nat → Except ε (ForInStep PUnit)} {out : PUnit}
    (ok : (forIn [:n] PUnit.unit fun i _ => if c i = true then pure (ForInStep.yield PUnit.unit) else
      (do let _ ← e i; pure (ForInStep.yield PUnit.unit) : Except ε (ForInStep PUnit))) = .ok out)
    (stops : ∀ i, ∃ x, e i = .error x) : ∀ i < n, c i = true := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  have key : ∀ xs : List Nat, (forIn xs PUnit.unit fun i _ => if c i = true then pure (ForInStep.yield PUnit.unit) else
      (do let _ ← e i; pure (ForInStep.yield PUnit.unit) : Except ε (ForInStep PUnit))) = .ok out → ∀ i ∈ xs, c i = true := by
    intro xs
    induction xs with
    | nil => intro _ i mem; cases mem
    | cons x xs ih =>
      intro ok i mem
      rw [List.forIn_cons] at ok
      by_cases h : c x = true
      · rw [ite_eq_left h] at ok
        rcases List.mem_cons.mp mem with rfl | mem
        · exact h
        · exact ih ok i mem
      · rw [ite_eq_right h] at ok
        obtain ⟨y, eq⟩ := stops x
        rw [eq] at ok; cases ok
  exact fun i lt => key _ ok i (by simp [Std.Legacy.Range.size, List.mem_range']; exact lt)

/-- The targets whose calls the plan can replace. -/
def planTargets (m : Fir.Wasm.Module) : Array CallTarget :=
  m.runtimeOperations.map CallTarget.runtime ++
    ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map CallTarget.declaration

/-- The plan does not touch the calls of a function that the module defines. -/
theorem planTargets_defined {m : Fir.Wasm.Module} {f : Function} (mem : f ∈ m.functions) :
    CallTarget.declaration f.name ∉ planTargets m := by
  intro bad
  rcases Array.mem_append.mp bad with bad | bad
  · obtain ⟨_, _, eq⟩ := Array.mem_map.mp bad; cases eq
  · obtain ⟨n, at_, eq⟩ := Array.mem_map.mp bad; cases eq
    have := (Array.mem_filter.mp at_).2
    simp only [Bool.not_eq_true', Array.any_eq_false'] at this
    exact this f mem (by simp)

/-- The module that the steps see: the headers of all functions, and a function
that calls each target once. -/
def probeModule (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let probe : Function := {
    name := rewriteProbeName, params := #[], results := #[], locals := #[]
    body := (planTargets m).toList.zipIdx.map fun (t, i) => Instruction.block (rewriteProbeLabel i) [.call t] }
  { m with functions := (m.functions.map fun f => { f with body := [] }).push probe }

/-- The result of a persistent plan, read from the module `p` that the steps give
on the probe. -/
structure PlanResult (steps : Array ResidentLinker.Step) (m n p : Fir.Wasm.Module) (plan : RewritePlan) : Prop where
  sites : RewritePlan.callSiteRewrites plan = availableCallSiteRewrites steps m
  steps : applySteps false steps.toList (probeModule m) = .ok p
  /-- The code of a target stands in the probe. Other calls stay. -/
  code : ∀ t, planCode plan t = [.call t] ∨
    ∃ (i : Nat) (l : FVarId), (planTargets m)[i]? = some t ∧ (p.functions[m.functions.size]!).body[i]? = some (Instruction.block l (planCode plan t))
  size : m.functions.size + 1 ≤ p.functions.size
  functions : ∃ fs, m.functions.mapM (rewriteFunctionBatch plan) = .ok fs ∧
    n.functions = fs ++ p.functions.extract (m.functions.size + 1)
  rest : n.exports = p.exports ∧ n.initializers = p.initializers ∧ n.memory = p.memory ∧
    n.dataSegments = p.dataSegments ∧ n.globals = p.globals
  /-- In front of the new helpers stand the headers and the probe. -/
  headers : ∀ i < m.functions.size, (p.functions[i]!).body = []
  probe : (p.functions[m.functions.size]!).name = rewriteProbeName

theorem persistentPlan (steps : Array ResidentLinker.Step) (m n : Fir.Wasm.Module)
    (h : applyPersistentPlan steps m = .ok n) : (steps.isEmpty ∧ n = m) ∨ ∃ p plan, PlanResult steps m n p plan := by
  unfold applyPersistentPlan at h
  split at h
  · next e => cases h; exact .inl ⟨e, rfl⟩
  extract_lets exts targets probe skeletons prefixSize empty sites k₁ at h
  split at h
  · cases h
  simp only [k₁] at h
  obtain ⟨p, applied, h⟩ := bind_ok h
  have sk : skeletons.size = m.functions.size := by simp [skeletons]
  split at h
  case isFalse => cases h
  next large =>
  obtain ⟨_, checked, h⟩ := bind_ok h
  split at h
  case isFalse => cases h
  next shape =>
  obtain ⟨table, loop, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨fs, mapped, h⟩ := bind_ok h
  cases h
  refine .inr ⟨p, _, rfl, applied, ?_, by simp only [prefixSize, sk] at large; exact large, ⟨fs, mapped, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · have inv : ∀ t, table.getD t [.call t] = [.call t] ∨
        ∃ (i : Nat) (l : FVarId), targets[i]? = some t ∧
          (p.functions[skeletons.size]!).body[i]? = some (Instruction.block l (table.getD t [.call t])) := by
      rw [← Array.forIn_toList] at loop
      refine forIn_inv (fun s => ∀ t, s.getD t [.call t] = [.call t] ∨
        ∃ (i : Nat) (l : FVarId), targets[i]? = some t ∧
          (p.functions[skeletons.size]!).body[i]? = some (Instruction.block l (s.getD t [.call t]))) _ _ _ _ ?_ loop ?_
      · rintro ⟨⟨t, ins⟩, i⟩ mem s r step inv
        have at_ : targets[i]? = some t ∧ (p.functions[skeletons.size]!).body[i]? = some ins := by
          have := Array.mem_zipIdx_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
          have := Array.getElem?_zip_eq_some.mp this
          exact ⟨this.1, by simpa using this.2⟩
        dsimp only at step
        split at step
        case h_2 => cases step
        next l body =>
        split at step
        case isFalse => cases step
        have done : r = .yield s ∨ r = .yield (s.insert t body) := by
          split at step
          · split at step
            · cases step; exact .inl rfl
            · cases step; exact .inr rfl
          · rw [ite_eq_right_iff.mpr (fun h => nomatch h)] at step
            cases step; exact .inr rfl
        rcases done with rfl | rfl
        · exact ⟨s, rfl, inv⟩
        · clear step
          refine ⟨_, rfl, fun t' => ?_⟩
          by_cases eq : t = t'
          · subst eq
            exact .inr ⟨i, l, at_.1, by simpa using at_.2⟩
          · have : ∀ d, (s.insert t body).getD t' d = s.getD t' d := fun d => by
              rw [Std.HashMap.getD_insert]; simp [eq]
            simp only [this]; exact inv t'
      · intro t; left; simp [empty]
    intro t
    have eq : ∀ q : RewritePlan, planCode q t = rewriteInstructionBatch q (.call t) := fun _ => rfl
    rw [eq, ← sk]
    simp only [rewriteInstructionBatch]
    exact inv t
  · simp only [prefixSize, sk]
  · intro i lt
    have ok := forIn_checks checked (fun i => ⟨_, rfl⟩) i (by rw [sk]; exact lt)
    simp only [Bool.and_eq_true] at ok
    exact List.isEmpty_iff.mp ok.2
  · rw [← sk]
    simp only [Bool.and_eq_true] at shape
    exact beq_iff_eq.mp shape.1
end FirTalos.Linker
