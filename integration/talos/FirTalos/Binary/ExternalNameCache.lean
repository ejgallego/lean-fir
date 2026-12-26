import FirTalos.Binary.ExternalNameGrowth
import FirTalos.Binary.OperationCode

/-! # Cache installation preserves hierarchical function names -/

set_option autoImplicit false

namespace FirTalos.Binary.ExternalNames
open Fir.Wasm Fir.Wasm.Emit
open private cacheSetFunction markPersistentFunction rewriteFunction installCacheAwareRewind
  from Fir.Wasm.Emit.ResidentCache

private theorem marker_flat {ds f} (made : markPersistentFunction ds = .ok f) : Flat f.name := by
  unfold markPersistentFunction at made
  peel made
  cases made; exact ⟨_, rfl⟩

private theorem wrappers_flat {ops : List (RuntimeOp × Nat)} {wrappers : List Function}
    {floor : RuntimeOp × Nat → Option Nat}
    (made : ops.mapM (fun x => cacheSetFunction x.2 x.1 (floor x)) = .ok wrappers) :
    ∀ f ∈ wrappers.toArray, Flat f.name := by
  intro f mem
  obtain ⟨x, _, eq⟩ := list_mapM_member made (List.mem_toArray.mp mem)
  rw [(HelperStays.cache_helper eq).1]
  exact ⟨_, rfl⟩

private theorem rewind_grows {m out : Fir.Wasm.Module} {index : Nat}
    (run : installCacheAwareRewind m index = .ok out) : Growth m.functions out.functions := by
  unfold installCacheAwareRewind at run
  peel run
  cases run
  refine (Growth.refl _).map _ (fun f => ?_)
  split
  · exact (beq_iff_eq.mp (by assumption)).symm
  · rfl

theorem cacheSets : Grows (ResidentCache.internalizeCacheSets · false) := by
  intro m
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first | exact .refl _ | try (rename_i e; refine Growth.trans ?_ (rewind_grows e))
  all_goals
    refine (((Growth.refl _).map (rewriteFunction _) (fun _ => rfl)).append ?_).append ?_
    · intro f mem
      first
      | exact False.elim (Array.not_mem_empty _ mem)
      | rw [Array.mem_singleton] at mem; subst f; exact marker_flat (by assumption)
    · exact wrappers_flat (by assumption)

end FirTalos.Binary.ExternalNames
