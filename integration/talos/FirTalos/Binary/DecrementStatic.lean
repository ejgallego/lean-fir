module

public import FirTalos.Binary.DecrementSim
public import Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Validate

/-!
# Leaving out decrements: the code

`Spec` is the pass as a relation on symbolic code. From it follow the relation on
adapted code (`Spec.code`) and that validation sees the same control flow
(`Spec.flow`), which decides if the adapter adds a last `unreachable`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementInstructions)

/-- The instruction has code inside. -/
def Nested : Instruction → Prop
  | .block .. | .loop .. | .ifElse .. => True
  | _ => False

abbrev checked (amount : Nat) (fields : Option Nat) : CallTarget := .runtime (.dec amount true fields)

/-- What the pass does with the code of a function with these kinds of locals. -/
inductive Spec (l : LocalKinds) : List Instruction → List Instruction → Prop
  | nil : Spec l [] []
  | drop {v : Lean.FVarId} {a : Nat} {o : Option Nat} {p q : List Instruction} :
      findLocalKind? l v = some .tagged → Spec l p q →
      Spec l (.localGet v :: .call (checked a o) :: p) q
  | keep {i : Instruction} {p q : List Instruction} : ¬ Nested i → Spec l p q → Spec l (i :: p) (i :: q)
  | block {b : Lean.FVarId} {c c' p q : List Instruction} : Spec l c c' → Spec l p q →
      Spec l (.block b c :: p) (.block b c' :: q)
  | loop {b : Lean.FVarId} {c c' p q : List Instruction} : Spec l c c' → Spec l p q →
      Spec l (.loop b c :: p) (.loop b c' :: q)
  | ifElse {c c' d d' p q : List Instruction} : Spec l c c' → Spec l d d' → Spec l p q →
      Spec l (.ifElse c d :: p) (.ifElse c' d' :: q)

theorem spec_specialize (l : LocalKinds) (p : List Instruction) :
    Spec l p (specializeCheckedDecrementInstructions l p) := by
  induction size : sizeOf p using Nat.strongRecOn generalizing p with
  | _ size ih =>
  subst size
  rw [specializeCheckedDecrementInstructions.eq_def]
  split
  · exact .nil
  · rename_i v a o rest
    have tail := ih _ (by simp +arith) rest rfl
    split
    · rename_i kind; exact .drop kind tail
    · exact .keep id (.keep id tail)
  · rename_i i rest _
    have tail := ih _ (by simp +arith) rest rfl
    dsimp only
    split
    · exact .block (ih _ (by simp +arith) _ rfl) tail
    · exact .loop (ih _ (by simp +arith) _ rfl) tail
    · exact .ifElse (ih _ (by simp +arith) _ rfl) (ih _ (by simp +arith) _ rfl) tail
    · rename_i h1 h2 h3
      refine .keep (fun n => ?_) tail
      cases i <;> first | exact n | exact h1 _ _ rfl | exact h2 _ _ rfl | exact h3 _ _ rfl

/-- A result for some of the kinds holds for all of them. -/
theorem Spec.more {l l' : LocalKinds} {p q : List Instruction} (h : Spec l p q)
    (sub : ∀ v, findLocalKind? l v = some .tagged → findLocalKind? l' v = some .tagged) : Spec l' p q := by
  induction h with
  | nil => exact .nil
  | drop kind _ ih => exact .drop (sub _ kind) ih
  | keep flat _ ih => exact .keep flat ih
  | block _ _ a b => exact .block a b
  | loop _ _ a b => exact .loop a b
  | ifElse _ _ _ a b c => exact .ifElse a b c

/-- What the pass does with a function, in terms of all its locals. -/
theorem spec_function (f : Function) :
    Spec (f.params.toList ++ f.locals.toList) f.body
      (Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrementFunction f).body :=
  (spec_specialize (Fir.Wasm.Emit.ResidentRelease.droppableKinds f) f.body).more fun _ kind => nomatch kind

/-! ## Validation -/

theorem check_cons {c : CheckContext} {s : Option OperandStack} {i : Instruction} {p : List Instruction} {fl : Flow}
    (h : checkInstructions c s (i :: p) = .ok fl) :
    ∃ x y, checkInstruction c s i = .ok x ∧ checkInstructions c x.fallthrough p = .ok y ∧
      fl.fallthrough = y.fallthrough ∧ fl.branches = x.branches ++ y.branches := by
  rw [checkInstructions_cons] at h
  cases first : checkInstruction c s i with
  | error e => simp only [first, bind, Except.bind] at h; cases h
  | ok x =>
    cases second : checkInstructions c x.fallthrough p with
    | error e => simp only [first, second, bind, Except.bind] at h; cases h
    | ok y =>
      simp only [first, second, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact ⟨x, y, rfl, second, rfl, rfl⟩

/-- A flow matches another: control passes in both or in none, with the same branches. -/
def SameFlow (x y : Flow) : Prop :=
  x.fallthrough.isSome = y.fallthrough.isSome ∧ x.branches = y.branches

theorem simple_flow {c : CheckContext} {s : Option OperandStack} {i : Instruction} {x : Flow}
    (simple : i.hasSimpleFallthrough) (h : checkInstruction c s i = .ok x) :
    x.fallthrough.isSome = s.isSome ∧ x.branches = [] := by
  refine ⟨?_, checkInstruction_branches_nil_of_simple c s i simple x h⟩
  cases s with
  | none => rw [checkInstruction_fallthrough_none_of_unreachable_simple c i x simple h]
  | some s => rw [checkInstruction_fallthrough_some_of_simple c s i simple x h]; rfl

theorem keep_flow {c c' : CheckContext} {s s' : Option OperandStack} {i : Instruction} {x y : Flow}
    (flat : ¬ Nested i) (live : s.isSome = s'.isSome) (h : checkInstruction c s i = .ok x)
    (h' : checkInstruction c' s' i = .ok y) : SameFlow x y := by
  by_cases simple : i.hasSimpleFallthrough
  · obtain ⟨a, b⟩ := simple_flow simple h
    obtain ⟨a', b'⟩ := simple_flow simple h'
    exact ⟨by rw [a, a', live], by rw [b, b']⟩
  · cases i <;> try first | exact absurd trivial simple | exact absurd trivial flat
    case br label =>
      have form : ∀ {c : CheckContext} {s : Option OperandStack} {x : Flow},
          checkInstruction c s (.br label) = .ok x →
          x = { fallthrough := none, branches := if s.isSome then [label] else [] } := by
        intro c s x h
        simp only [checkInstruction, bind, Except.bind, pure, Except.pure] at h
        repeat' split at h
        all_goals first | (cases h; done) | (cases h; rfl) | (cases h; simp_all)
      rw [form h, form h', live]
      exact ⟨rfl, rfl⟩
    case ret =>
      have form : ∀ {c : CheckContext} {s : Option OperandStack} {x : Flow},
          checkInstruction c s .ret = .ok x → x = { fallthrough := none } := by
        intro c s x h
        simp only [checkInstruction, bind, Except.bind, pure, Except.pure] at h
        repeat' split at h
        all_goals first | (cases h; done) | (cases h; rfl)
      rw [form h, form h']
      exact ⟨rfl, rfl⟩
    case unreachable =>
      simp only [checkInstruction, pure, Except.pure] at h h'
      cases h
      cases h'
      exact ⟨rfl, rfl⟩

theorem block_flow {c : CheckContext} {s : Option OperandStack} {b : Lean.FVarId} {p : List Instruction} {x : Flow}
    (h : checkInstruction c s (.block b p) = .ok x) :
    ∃ c' y, checkInstructions c' s p = .ok y ∧
      x.fallthrough.isSome = (s.isSome && (y.fallthrough.isSome || y.branches.any (·.name == b.name))) ∧
      x.branches = y.branches.filter (·.name != b.name) := by
  simp only [checkInstruction, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i y inner
  refine ⟨_, y, inner, ?_⟩
  cases s <;> cases f : y.fallthrough <;> simp only [f] at h
  · cases h; simp
  · cases h
  · cases h
    cases y.branches.any (·.name == b.name) <;> simp
  · split at h
    · cases h; simp
    · cases h

theorem loop_flow {c : CheckContext} {s : Option OperandStack} {b : Lean.FVarId} {p : List Instruction} {x : Flow}
    (h : checkInstruction c s (.loop b p) = .ok x) :
    ∃ c' y, checkInstructions c' s p = .ok y ∧
      x.fallthrough.isSome = (s.isSome && y.fallthrough.isSome) ∧
      x.branches = y.branches.filter (·.name != b.name) := by
  simp only [checkInstruction, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i y inner
  refine ⟨_, y, inner, ?_⟩
  cases s <;> cases f : y.fallthrough <;> simp only [f] at h
  · cases h; simp
  · cases h
  · cases h; simp
  · split at h
    · cases h; simp
    · cases h

theorem ifElse_flow {c : CheckContext} {s : Option OperandStack} {p q : List Instruction} {x : Flow}
    (h : checkInstruction c s (.ifElse p q) = .ok x) :
    ∃ s' y z, s'.isSome = s.isSome ∧ checkInstructions c s' p = .ok y ∧ checkInstructions c s' q = .ok z ∧
      x.fallthrough.isSome = (y.fallthrough.isSome || z.fallthrough.isSome) ∧
      x.branches = y.branches ++ z.branches := by
  simp only [checkInstruction, bind, Except.bind] at h
  split at h
  · cases h
  rename_i s' popped
  have live : s'.isSome = s.isSome := by
    cases s with
    | none => simp only [Option.mapM_none, pure, Except.pure] at popped; cases popped; rfl
    | some s =>
      simp only [Option.mapM_some, Functor.map, Except.map] at popped
      split at popped <;> cases popped
      rfl
  split at h
  · cases h
  rename_i y first
  split at h
  · cases h
  rename_i z second
  refine ⟨s', y, z, live, first, second, ?_⟩
  split at h
  · cases h
  rename_i m merged
  have both : m.isSome = (y.fallthrough.isSome || z.fallthrough.isSome) := by
    unfold mergeFallthrough at merged
    cases f : y.fallthrough <;> cases g : z.fallthrough <;> simp only [f, g, pure, Except.pure] at merged
    · cases merged; rfl
    · cases merged; rfl
    · cases merged; rfl
    · simp only [bind, Except.bind] at merged
      repeat' split at merged
      all_goals first | (cases merged; done) | (cases merged; rfl)
  rw [← both]
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)

theorem Spec.flow {l : LocalKinds} {p q : List Instruction} (h : Spec l p q) :
    ∀ {c c' : CheckContext} {s s' : Option OperandStack} {x y : Flow}, s.isSome = s'.isSome →
      checkInstructions c s p = .ok x → checkInstructions c' s' q = .ok y → SameFlow x y := by
  induction h with
  | nil =>
    intro c c' s s' x y live hx hy
    rw [checkInstructions_nil] at hx hy
    cases hx
    cases hy
    exact ⟨live, rfl⟩
  | drop _ _ ih =>
    intro c c' s s' x y live hx hy
    obtain ⟨x1, y1, a1, b1, e1, f1⟩ := check_cons hx
    obtain ⟨x2, y2, a2, b2, e2, f2⟩ := check_cons b1
    obtain ⟨g1, k1⟩ := simple_flow (by trivial) a1
    obtain ⟨g2, k2⟩ := simple_flow (by trivial) a2
    obtain ⟨u, v⟩ := ih (by rw [g2, g1, live]) b2 hy
    exact ⟨by rw [e1, e2, u], by rw [f1, f2, k1, k2, v]; rfl⟩
  | keep flat _ ih =>
    intro c c' s s' x y live hx hy
    obtain ⟨x1, y1, a1, b1, e1, f1⟩ := check_cons hx
    obtain ⟨x1', y1', a1', b1', e1', f1'⟩ := check_cons hy
    obtain ⟨g, k⟩ := keep_flow flat live a1 a1'
    obtain ⟨u, v⟩ := ih g b1 b1'
    exact ⟨by rw [e1, e1', u], by rw [f1, f1', k, v]⟩
  | block _ _ inner ih =>
    intro c c' s s' x y live hx hy
    obtain ⟨x1, y1, a1, b1, e1, f1⟩ := check_cons hx
    obtain ⟨x1', y1', a1', b1', e1', f1'⟩ := check_cons hy
    obtain ⟨_, z, i1, i2, i3⟩ := block_flow a1
    obtain ⟨_, z', i1', i2', i3'⟩ := block_flow a1'
    obtain ⟨g, k⟩ := inner live i1 i1'
    obtain ⟨u, v⟩ := ih (by rw [i2, i2', g, k, live]) b1 b1'
    exact ⟨by rw [e1, e1', u], by rw [f1, f1', i3, i3', k, v]⟩
  | loop _ _ inner ih =>
    intro c c' s s' x y live hx hy
    obtain ⟨x1, y1, a1, b1, e1, f1⟩ := check_cons hx
    obtain ⟨x1', y1', a1', b1', e1', f1'⟩ := check_cons hy
    obtain ⟨_, z, i1, i2, i3⟩ := loop_flow a1
    obtain ⟨_, z', i1', i2', i3'⟩ := loop_flow a1'
    obtain ⟨g, k⟩ := inner live i1 i1'
    obtain ⟨u, v⟩ := ih (by rw [i2, i2', g, live]) b1 b1'
    exact ⟨by rw [e1, e1', u], by rw [f1, f1', i3, i3', k, v]⟩
  | ifElse _ _ _ left right ih =>
    intro c c' s s' x y live hx hy
    obtain ⟨x1, y1, a1, b1, e1, f1⟩ := check_cons hx
    obtain ⟨x1', y1', a1', b1', e1', f1'⟩ := check_cons hy
    obtain ⟨_, z, w, i1, i2, i3, i4, i5⟩ := ifElse_flow a1
    obtain ⟨_, z', w', i1', i2', i3', i4', i5'⟩ := ifElse_flow a1'
    obtain ⟨g, k⟩ := left (by rw [i1, i1', live]) i2 i2'
    obtain ⟨g', k'⟩ := right (by rw [i1, i1', live]) i3 i3'
    obtain ⟨u, v⟩ := ih (by rw [i4, i4', g, g']) b1 b1'
    exact ⟨by rw [e1, e1', u], by rw [f1, f1', i5, i5', k, k', v]⟩

end FirTalos.DecrementPass
