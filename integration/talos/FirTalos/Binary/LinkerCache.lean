import FirTalos.Binary.LinkerKeep
import FirTalos.Binary.CompiledAbi

/-! # The cache step, and the steps together -/

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Instruction Function CallTarget RuntimeOp AbiKind)
open private rewriteInstruction rewriteFunction installCacheAwareRewind from Fir.Wasm.Emit.ResidentCache
open private list_mapM_getElem? from FirTalos.HostedBackend
open private applyPersistentPlan from Fir.Wasm.Emit.ResidentLinker

/-- Every function of `a` stands at its place in `b`, with its calls replaced.
The cache step writes the rewind helper anew. -/
def Keeps (c : Code) (a b : Array Function) : Prop :=
  ∀ (i : Nat) f, a[i]? = some f → f.name ≠ ResidentAllocator.rewindName → ∃ g, b[i]? = some g ∧ Kept c f g

theorem Keeps.refl (a : Array Function) : Keeps keep a a := fun _ f at_ _ => ⟨f, at_, .refl f⟩

theorem Keeps.trans {c d : Code} {x y z : Array Function} (a : Keeps c x y) (b : Keeps d y z) :
    Keeps (andThen c d) x z := by
  intro i f at_ named
  obtain ⟨g, atG, fg⟩ := a i f at_ named
  obtain ⟨h, atH, gh⟩ := b i g atG (fg.name ▸ named)
  exact ⟨h, atH, fg.trans gh⟩

theorem then_keep (c : Code) : andThen c keep = c := by funext t; simp only [andThen, subst_keep]

theorem Keeps.append (a b : Array Function) : Keeps keep a (a ++ b) := by
  intro i f at_ _
  obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp at_
  exact ⟨f, by rw [Array.getElem?_append_left inside]; exact at_, .refl f⟩

theorem Keeps.map {c : Code} (a : Array Function) (φ : Function → Function)
    (same : ∀ f, f.name ≠ ResidentAllocator.rewindName → Kept c f (φ f)) : Keeps c a (a.map φ) :=
  fun i f at_ named => ⟨φ f, by simp [at_], same f named⟩

theorem Keeps.mapM {ε : Type} {c : Code} {φ : Function → Except ε Function} {a b : Array Function}
    (ok : a.mapM φ = .ok b) (same : ∀ f ∈ a, ∀ g, φ f = .ok g → Kept c f g) : Keeps c a b := by
  intro i f at_ _
  obtain ⟨g, atG, eq⟩ := list_mapM_getElem? (Binary.CompiledAbi.mapM_at ok) (index := i) (x := f) (by simpa using at_)
  exact ⟨g, by simpa using atG, same f (Array.mem_of_getElem? at_) g eq⟩

/-- What the cache step puts in place of a call. -/
def cacheCode (rs : List (RuntimeOp × Name)) : Code := fun t => [rewriteInstruction rs (.call t)]

mutual
theorem cache_subst (rs : List (RuntimeOp × Name)) : ∀ p, p.map (rewriteInstruction rs) = subst (cacheCode rs) p
  | [] => by simp [subst]
  | i :: is => by rw [List.map_cons, cache_subst rs is, subst, ← cacheOne_subst rs i]; rfl
termination_by p => sizeOf p
theorem cacheOne_subst (rs : List (RuntimeOp × Name)) : ∀ i, [rewriteInstruction rs i] = substOne (cacheCode rs) i
  | .call t => by simp only [substOne, cacheCode]
  | .block l b => by rw [rewriteInstruction, substOne, cache_subst rs b]
  | .loop l b => by rw [rewriteInstruction, substOne, cache_subst rs b]
  | .ifElse a b => by rw [rewriteInstruction, substOne, cache_subst rs a, cache_subst rs b]
  | i => by
    cases i <;> first
      | (simp only [substOne, cacheCode]; done)
      | (simp only [rewriteInstruction, substOne]; done)
      | (rename_i a b; simp only [rewriteInstruction, substOne]; rw [cache_subst rs a, cache_subst rs b]; done)
      | (rename_i l b; simp only [rewriteInstruction, substOne]; rw [cache_subst rs b])
termination_by i => sizeOf i
end

theorem cacheRewind_keeps {m out : Fir.Wasm.Module} {n : Nat} (ok : installCacheAwareRewind m n = .ok out) :
    Keeps keep m.functions out.functions := by
  unfold installCacheAwareRewind at ok
  split at ok
  · next at_ =>
    split at ok
    · cases ok
      refine .map _ _ fun f named => ?_
      rw [ite_eq_right (by simpa using named)]
      exact .refl f
    · cases ok
  · cases ok

theorem cacheSets_keeps {m out : Fir.Wasm.Module} (ok : ResidentCache.internalizeCacheSets m false = .ok out) :
    ∃ c, Keeps c m.functions out.functions := by
  have rewritten : ∀ (rs : List (RuntimeOp × Name)) (p w : Array Function),
      Keeps (cacheCode rs) m.functions (m.functions.map (rewriteFunction rs) ++ p ++ w) := by
    intro rs p w
    have a : Keeps (cacheCode rs) m.functions (m.functions.map (rewriteFunction rs)) :=
      .map _ _ fun f _ => ⟨rfl, rfl, rfl, ⟨[], by simp [rewriteFunction]⟩, cache_subst rs _,
        by simp [cacheCode, rewriteInstruction]⟩
    rw [← then_keep (cacheCode rs), ← then_keep (cacheCode rs)]
    exact (a.trans (.append _ p)).trans (.append _ w)
  unfold ResidentCache.internalizeCacheSets at ok
  peel ok
  all_goals cases ok
  all_goals first
    | exact ⟨keep, .refl _⟩
    | exact ⟨_, rewritten _ _ _⟩
    | exact ⟨_, (rewritten _ _ _).trans (cacheRewind_keeps (by assumption))⟩
    | (rename_i done; cases done; exact ⟨_, rewritten _ _ _⟩)

theorem persistentPlan_keeps {steps : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : applyPersistentPlan steps m = .ok out) : ∃ c, Keeps c m.functions out.functions := by
  rcases persistentPlan steps m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact ⟨keep, .refl _⟩
  · obtain ⟨fs, mapped, eq⟩ := r.functions
    rw [eq]
    refine ⟨planCode plan, ?_⟩
    rw [← then_keep (planCode plan)]
    refine Keeps.trans (.mapM mapped fun f mem _ => rewriteFunctionBatch_keeps ?_) (.append _ _)
    rcases r.code (.declaration f.name) with stays | ⟨i, _, at_, _⟩
    · exact stays
    · exact absurd (Array.mem_of_getElem? at_) (planTargets_defined mem)
end FirTalos.Linker
