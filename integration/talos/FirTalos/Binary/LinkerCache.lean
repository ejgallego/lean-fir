module

public import FirTalos.Binary.LinkerKeep
public import FirTalos.Binary.CompiledAbi
import all FirTalos.HostedBackend
import all Fir.Wasm.Emit.ResidentCache

/-! # The cache step, and the steps together -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Instruction Function CallTarget RuntimeOp AbiKind)
open Fir.Wasm.Emit.ResidentCache (rewriteInstruction rewriteFunction installCacheAwareRewind)
open private list_mapM_getElem? from FirTalos.HostedBackend
open Fir.Wasm.Emit.ResidentLinker (applyPersistentPlan)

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

/-- The pointwise traversal has the same order and nesting as substituting
a singleton for each target in the linker semantics. -/
theorem mapCalls_subst (rename : Name → Name) (resolve : RuntimeOp → Option Name)
    (p : List Instruction) :
    p.map (Instruction.mapCalls rename resolve) =
      subst (fun t => [Instruction.mapCalls rename resolve (.call t)]) p := by
  let φ := Instruction.mapCalls rename resolve
  induction p using Instruction.rec_1 (motive_1 := fun i =>
    [φ i] = substOne (fun t => [φ (.call t)]) i)
  case nil => rw [subst]; rfl
  case cons i is hi hs => rw [List.map_cons, hs, subst, ← hi]; rfl
  case call => rw [substOne]
  case block _ _ ih | loop _ _ ih =>
    unfold φ; rw [Instruction.mapCalls, substOne, ih]
  case ifElse _ _ ha hb =>
    unfold φ; rw [Instruction.mapCalls, substOne, ha, hb]
  all_goals simp [φ, Instruction.mapCalls, substOne]

theorem cache_subst (rs : List (RuntimeOp × Name)) (p : List Instruction) :
    p.map (rewriteInstruction rs) = subst (cacheCode rs) p :=
  mapCalls_subst id _ p

theorem cacheOne_subst (rs : List (RuntimeOp × Name)) (i : Instruction) :
    [rewriteInstruction rs i] = substOne (cacheCode rs) i := by
  simpa only [List.map_cons, List.map_nil, subst_single] using cache_subst rs [i]

theorem cacheCode_declaration (rs : List (RuntimeOp × Name)) (n : Name) :
    cacheCode rs (.declaration n) = [.call (.declaration n)] := by
  simp [cacheCode, rewriteInstruction, Instruction.mapCalls]

theorem cacheCode_keeps (fs : Array Function) (rs : List (RuntimeOp × Name))
    (p w : Array Function) : Keeps (cacheCode rs) fs (fs.map (rewriteFunction rs) ++ p ++ w) := by
  have a : Keeps (cacheCode rs) fs (fs.map (rewriteFunction rs)) :=
    .map _ _ fun f _ => ⟨rfl, rfl, rfl, ⟨[], by simp [rewriteFunction]⟩, cache_subst rs _,
      by simp [cacheCode_declaration]⟩
  rw [← then_keep (cacheCode rs), ← then_keep (cacheCode rs)]
  exact (a.trans (.append _ p)).trans (.append _ w)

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
  have rewritten := cacheCode_keeps m.functions
  unfold ResidentCache.internalizeCacheSets at ok
  peel ok
  all_goals cases ok
  all_goals first
    | exact ⟨keep, .refl _⟩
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
