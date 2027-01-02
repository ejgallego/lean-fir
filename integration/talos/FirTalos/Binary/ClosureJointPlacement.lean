module

public import FirTalos.Binary.ClosureCells
public import FirTalos.Binary.JointClosure
import all FirTalos.Binary.ClosurePlacement

/-! The closure entry's installed helpers and reserved runtime cells. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.CompiledTransport
open private closure_disjoint_nonAlloc closure_disjoint_alloc from FirTalos.Binary.ClosurePlacement

theorem ClosureCall.runtime {t : CallTarget} (call : ClosureCall t) :
    ∃ op, t = .runtime op ∧ ¬ (NonAllocatingOps op ∨ AllocatingOps op) ∧ ¬ IsCacheSet op := by
  obtain ⟨op, rfl, covered⟩ := call
  refine ⟨op, rfl, fun h => h.elim (closure_disjoint_nonAlloc covered)
    (closure_disjoint_alloc covered), ?_⟩
  rintro ⟨_, _, rfl⟩
  cases closureOps_not_cacheSet _ covered

/-- Keep the installation offsets with the projection body. The linked
offsets can be smaller if pruning removes an initializer. -/
def closurePairMake : Make := fun source t p fs =>
  ∃ op f gs, t = .runtime op ∧ ClosurePairMaker source op p f ∧ gs = [] ∧ fs = f :: gs

def closurePairInstalled : HelperInstalled ClosureCall closurePairMake :=
  .of_known (G := ClosurePairMaker) (D := ClosureOps) (I := ClosurePairReady)
    (fun _ gs => gs = []) closurePairInvariant closurePairStart
    (fun source s _ => closurePairKnown source s)
    (fun _ => ⟨[], rfl⟩) (by rintro _ _ _ rfl _ _ mem; cases mem)

theorem closurePairMake_free {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : closurePairMake source t p fs) : ∀ f ∈ fs, Linker.Free f.name := by
  obtain ⟨op, f, _, _, made, rfl, rfl⟩ := made
  intro g mem
  cases List.mem_singleton.mp mem
  rcases made with proj | matcher
  · obtain ⟨_, _, _, _, _, _, _, _, _, emit, _⟩ := proj
    exact (closureProjectionFunction_facts emit).2.1
  · obtain ⟨_, _, _, _, emit, _⟩ := matcher
    exact (closureMatchFunction_facts emit).2.1

theorem closurePairMake_falls {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : closurePairMake source t p fs) : Linker.Falls p ∧ p ≠ [] := by
  obtain ⟨op, f, gs, key, made, empty, eq⟩ := made
  exact closureMake_falls ⟨op, f, gs, key, Or.imp closureProjsWith_forget id made, empty, eq⟩

/-- The `cells` field of the joint entry uses the table's own renaming
and frontier, for either a matcher or a projection import. -/
theorem closurePairCells {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (used : ∃ row ∈ art.source.imports, ClosureCall (targetOf art.source row)) :
    ∃ obj rem, AppSlots art.linked obj rem ∧ obj ≠ rem ∧ obj ≠ g ∧ rem ≠ g ∧
      (∀ i, i < art.source.cacheGlobalCount → ρ i ≠ obj ∧ ρ i ≠ rem) ∧
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[obj]? = some (.i32 0) ∧
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[rem]? = some (.i32 0) := by
  apply compiled_closure_cells site.compiled site.bytes site.placed.floor site.frontier
  obtain ⟨row, mem, op, key, covered⟩ := used
  unfold targetOf at key
  cases h : row.key <;> rw [h] at key
  · cases key
    exact ⟨row, mem, _, h, covered⟩
  · cases key

end FirTalos.Linking.Joint
