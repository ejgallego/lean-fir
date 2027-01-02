module

public import FirTalos.Binary.ExternalWarmMixed
public import FirTalos.Binary.RoutedPlaced
import all FirTalos.Binary.ExternalImport
import all FirTalos.Binary.ExternalLayout

/-!
# Control flow of the mixed import table

The runtime operation key may be renamed, including the constant named by
a cache setter. The external key and its index stay fixed. Each code
fragment for a live import falls through and is nonempty.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open FirTalos.Linker (Falls flows flowsOne)
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open private prepared_external_import_target_same_imports from FirTalos.Binary.ExternalImport
open private allocating_operation from FirTalos.Binary.ExternalLayout

def WarmFamily (op : RuntimeOp) : Prop :=
  (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op

def WarmFamilies (Ext : Name → Prop) (m : Fir.Wasm.Module) : Prop :=
  ∀ i ∈ m.imports,
    (∃ op, i.key = .runtime op ∧ WarmFamily op) ∨ (∃ n, i.key = .external n ∧ Ext n)

variable {Ext : Name → Prop} {m : Fir.Wasm.Module} {art : BinaryArtifact}
  {hosted : HostedArtifact} {before : Fir.Wasm.Module}

theorem WarmFamily.rename {op : RuntimeOp} (h : WarmFamily op) (ρ : Name → Name) :
    WarmFamily (Renaming.renOp ρ op) := by
  rcases h with (non | alloc) | ⟨name, kind, rfl⟩
  · rw [show Renaming.renOp ρ op = op from nonAllocating_operation_fixed ρ non]
    exact .inl (.inl non)
  · exact .inl (.inr (allocating_operation ρ alloc))
  · exact .inr ⟨ρ name, kind, rfl⟩

theorem WarmFamilies.prepared (h : WarmFamilies Ext m) : WarmFamilies Ext (BinaryNames.prepare m) := by
  rw [Renaming.prepare_eq, Renaming.renMod_eq]
  intro i mem
  obtain ⟨imp, found, rfl⟩ := Array.mem_map.mp mem
  rcases h imp found with ⟨op, key, one⟩ | ⟨n, key, ext⟩
  · exact .inl ⟨_, by rw [Renaming.renImport_key, key], one.rename _⟩
  · exact .inr ⟨n, by rw [Renaming.renImport_key, key], ext⟩

theorem WarmFamilies.external (h : WarmFamilies Ext m) {i : Fir.Wasm.Import} (mem : i ∈ m.imports)
    {n : Name} (key : i.key = .external n) : Ext n := by
  rcases h i mem with ⟨op, eq, _⟩ | ⟨x, eq, known⟩
  · cases eq.symm.trans key
  · cases eq.symm.trans key
    exact known

theorem WarmImports.falls {entries : Array Name} {p s : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat} {g : Nat}
    {tgt : TargetOracle}
    (imports : WarmImports art hosted before)
    (ops : WarmFamilies Ext art.source)
    (placed : CoreCachePlaced entries art p s d c ρ g)
    (decl : ExtPlaced Ext { art with source := hosted.symbolic } hosted c ρ tgt) :
    ∀ t k, callIndex? before t = some k → k < before.imports.size →
      Falls (c t) ∧ c t ≠ [] := by
  have classified : WarmFamilies Ext before := by
    intro i mem
    rw [imports.base] at mem
    exact ops.prepared i mem
  refine externalImports_falls_for (Ext := Ext) (D := WarmFamily) classified ?_ ?_
  · intro op one
    rcases one with core | cache
    · exact placed.falls op core
    rcases placed.caches op cache with same | ⟨f, ⟨_, _, _, _, _, _, _, code⟩, _⟩
    · rw [same]; exact ⟨by simp [Falls, flows, flowsOne], by simp⟩
    · rw [code]; exact ⟨by simp [Falls, flows, flowsOne], by simp⟩
  · intro n ext k found
    apply decl.falls n ext k
    change findImportTarget? (BinaryNames.prepare hosted.symbolic) _ = _
    rw [prepared_external_import_target_same_imports imports.same]
    simpa only [findImportTarget?, imports.base] using found

end FirTalos.Linking
