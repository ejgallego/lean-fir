module

public import FirTalos.Binary.ExternalEmbeddingHeap

/-!
# The size guard for a checked decrement

A failing guard depends on the payload of the object being released.
Additional unrelated heap cells cannot change that payload or turn a
non-reference argument into a reference.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec

variable {ρ : Renaming} {h k : H} {v w : Val} {n : Nat} {check : Bool}

private theorem sized_of_right (heaps : Heaps ρ h k) (values : V ρ v w)
    (form : ReleaseForm k w check (some n)) : ReleaseForm h v check (some n) := by
  obtain ⟨l, c, obj, ptr, hit, alive, shape, size⟩ := form
  cases values with
  | heap pair =>
    cases ptr
    obtain ⟨a, b, left, right, rel⟩ := heaps.atPair pair
    have eq := Option.some.inj (right.symm.trans hit)
    subst b
    have liveA := rel.live.trans alive
    have objects := rel.obj liveA
    rw [shape] at objects
    generalize shape' : a.object = orig at objects
    cases objects with
    | ctor fields => exact ⟨_, a, _, rfl, left, liveA, shape', size.trans fields.fields.1.symm⟩
  | _ => contradiction

private theorem sized_fail (bad : ¬ ReleaseForm h v check (some n)) :
    release h v check (some n) = .error .invalid := by
  cases loc : v.loc? with
  | none => simp [release, loc, need, Bind.bind, Except.bind]
  | some i =>
    cases atI : h[i]? with
    | none => simp [release, loc, need, live, atI, Bind.bind, Except.bind]
    | some c =>
      cases alive : c.live with
      | false => simp [release, loc, need, live, atI, alive, ensure, Bind.bind, Except.bind]
      | true =>
        cases shape : c.object with
        | ctor obj =>
          have ne : n ≠ obj.objectFields.size := fun eq => bad ⟨i, c, obj, loc, atI, alive, shape, eq⟩
          simp [release, loc, need, live_of atI alive, shape, ensure, ne, Bind.bind, Except.bind]
        | _ => simp [release, loc, need, live_of atI alive, shape, Bind.bind, Except.bind] <;> rfl

theorem sized_right (heaps : Heaps ρ h k) (values : V ρ v w)
    (bad : ¬ ReleaseForm h v check (some n)) :
    release k w check (some n) = .error .invalid :=
  sized_fail fun form => bad (sized_of_right heaps values form)

end FirTalos.Binary.ExternalEmbedding
