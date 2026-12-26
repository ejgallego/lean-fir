import FirTalos.Binary.IncrementPlaced

/-!
# The code for a cache operation

The linker puts the call of a generated helper in the place of an operation that stores the value of a constant. The step
that does this runs on the whole module, between two plans.
-/

set_option autoImplicit false
namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Code Free Front)
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private cacheSetFunction from Fir.Wasm.Emit.ResidentCache

def IsCacheSet (op : RuntimeOp) : Prop := ∃ initializer kind, op = .cacheSet initializer kind

/-- The code calls the helper that the emitter makes for the cache operation. -/
def CacheSets : Maker := fun op p f => ∃ ordinal floor initializer kind, op = .cacheSet initializer kind ∧
  (floor ≠ none → kind.isObjectLike = true) ∧ cacheSetFunction ordinal op floor = .ok f ∧ p = [.call (.declaration f.name)]

theorem cacheSets_own : Caches CacheSets IsCacheSet := by
  rintro _ ⟨initializer, kind, rfl⟩ _ k floor f floors made
  exact ⟨k, floor, initializer, kind, rfl, floors, made, rfl⟩

/-- No other step touches the cache operations. -/
theorem cacheSets_known (s : ResidentLinker.Step) (other : s ≠ .cacheSets) : Known CacheSets IsCacheSet s := by
  intro plain op one
  refine .other plain ?_
  obtain ⟨initializer, kind, rfl⟩ := one
  cases s <;> first | rfl | exact absurd rfl other

theorem cacheSets_free {op : RuntimeOp} {p : List Instruction} {f : Function} (made : CacheSets op p f) : Free f.name := by
  obtain ⟨k, _, _, _, _, _, made, _⟩ := made
  rw [(cache_helper made).1]; exact cache_free k

/-- `link_shape` with the code for increments, decrements and cache operations. All three speak of the same code, and so does
what is said of the marker. -/
theorem link_counts_caches_marked {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, FirTalos.Linker.Placed c ρ f g)) ∧
        Resolved Increments IsIncrement out c ρ ∧ Resolved Decrements IsDecrement out c ρ ∧ Resolved CacheSets IsCacheSet out c ρ ∧
        MarkerResolved out c := by
  have own : Caches ((Increments.or Decrements).or CacheSets) (fun op => (IsIncrement op ∨ IsDecrement op) ∨ IsCacheSet op) := by
    rintro op ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | one) set k floor f floors made
    · cases set
    · cases set
    · exact .inr (cacheSets_own op one set k floor f floors made)
  obtain ⟨p, s, first, front, c, ρ, shape, all, _, marker⟩ := link_code_marked PlanInvariant.any (G := (Increments.or Decrements).or CacheSets) (D := fun op => (IsIncrement op ∨ IsDecrement op) ∨ IsCacheSet op)
    (fun {_} m _ => own.at m)
    (by
      rintro _ _ f _ ((⟨_, _, _, _, made, _⟩ | ⟨k, _, _, _, made, _⟩) | made)
      · exact increment_free made
      · rw [wrapper_name made]; exact release_free k
      · exact cacheSets_free made)
    planned (fun s _ other => (((increments_known s).or (decrements_known s)).or (cacheSets_known s other)).under) (fun _ _ _ _ => trivial) ok
  refine ⟨p, s, first, front, c, ρ, shape, all.pick (fun _ h => .inl (.inl h)) ?_, all.pick (fun _ h => .inl (.inr h)) ?_, all.pick (fun _ => .inr) ?_, marker⟩
  · rintro _ _ _ ⟨_, _, rfl⟩ ((made | ⟨_, _, _, eq, _⟩) | ⟨_, _, _, _, eq, _⟩)
    · exact made
    · cases eq
    · cases eq
  · rintro _ _ _ ⟨_, _, rfl⟩ ((⟨_, _, _, eq, _⟩ | made) | ⟨_, _, _, _, eq, _⟩)
    · cases eq
    · exact made
    · cases eq
  · rintro _ _ _ ⟨_, _, rfl⟩ ((⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩) | made)
    · cases eq
    · cases eq
    · exact made

/-- `link_shape` with the code for increments, decrements and cache operations. All three speak of the same code. -/
theorem link_counts_caches {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, FirTalos.Linker.Placed c ρ f g)) ∧
        Resolved Increments IsIncrement out c ρ ∧ Resolved Decrements IsDecrement out c ρ ∧ Resolved CacheSets IsCacheSet out c ρ := by
  obtain ⟨p, s, first, front, c, ρ, shape, one, two, three, _⟩ := link_counts_caches_marked planned ok
  exact ⟨p, s, first, front, c, ρ, shape, one, two, three⟩

end FirTalos.Binary.HelperStays
