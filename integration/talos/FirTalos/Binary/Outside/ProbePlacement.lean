import FirTalos.Binary.Outside.ProbeLink
import FirTalos.Binary.ImportsCoveredProducer
import FirTalos.Binary.ClosureEntry

/-!
# Every import of a checked compiled module falls through

Typed lowering classifies the runtime operations. Declaration calls
use the probe invariant directly, without semantic assumptions about
the name of any imported function.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit.BinaryNames (prepare reference)

variable {prims : Primitives} {host : TableHost} {entries : Array Name} {art : BinaryArtifact}
  {before p s : FwModule} {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat}
  {g₀ : Nat} {E : HelperEntry prims host}

theorem placement (E : HelperEntry prims host) (K : ClosureEntry host) {program : ImpureProgram}
    (compiled : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Linker.Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s d c ρ g ∧
      TablePlaced (tableMake E K) (prepare art.source) (TableOwn E K) art.linked c ρ ∧
      FloorStarts art.linked c ∧ Preserves c := by
  refine ProbeFlow.compiled (tableInstalled E K) ?_ ?_ compiled
  · rintro op (own | own)
    · obtain ⟨_, eq, _, other⟩ := K.runtime own
      cases eq
      exact Bool.eq_false_iff.mpr fun h => other (cacheSet_iff.mp h)
    · exact own.2.2 op rfl
  · rintro source t p fs _ (⟨_, made⟩ | ⟨_, made⟩)
    · exact K.free made
    · exact E.free made

theorem falls {m : Spec.Module} {entry : Name}
    (accepted : Accepted m entry)
    (compiled : compileBinaryArtifact m.program entries = .ok art)
    (base : before.imports = (prepare art.source).imports)
    (pass : Preserves c)
    (placed : CoreCachePlaced entries art p s d c ρ g₀)
    (table : TablePlaced (tableMake E (ClosureEntry.pair host)) (prepare art.source)
      (TableOwn E (ClosureEntry.pair host)) art.linked c ρ) :
    ∀ f ∈ before.functions, ∀ t ∈ Linker.targets f.body, ∀ k,
      FirTalos.callIndex? before t = some k → k < before.imports.size → Linker.Falls (c t) ∧ c t ≠ [] := by
  intro f inF t called k index inside
  have small : k < art.source.imports.size := by
    rw [base, Renaming.prepare_eq, Renaming.renMod_eq] at inside
    simpa using inside
  have at_ := Array.getElem?_eq_getElem small
  obtain rfl := row_target compiled base at_ index
  cases key : art.source.imports[k].key with
  | external n =>
    simp only [targetOf, key]
    exact pass.through n
  | runtime op =>
    rcases runtimeImport_covered accepted compiled (Array.getElem_mem small) key with one | closure
    · have eq : targetOf art.source art.source.imports[k] = .runtime (Renaming.renOp (reference art.source) op) := by
        simp only [targetOf, key]
      rw [eq]
      rcases (show WarmFamily op from one).rename (reference art.source) with core | cache
      · exact placed.falls _ core
      rcases placed.caches _ cache with same | ⟨f, ⟨_, _, _, _, _, _, _, code⟩, _⟩
      · rw [same]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
      · rw [code]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
    · exact table.falls (.inl closure)

end FirTalos.Linking.Joint.ProbeFlow
