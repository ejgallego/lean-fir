module

public import FirTalos.HostedCacheABI
public import FirTalos.HostedInstanceImage
import all FirTalos.HostedBackend

/-!
# Cache rows of a compiled module

Compilation fixes both the order and the representation of the slots.
Whether the source program may use these slots is a separate condition.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm FirTalos.Concrete
open private hostedCompile_lower_and_route findDecl_of_nameUnique_mem from FirTalos.HostedBackend

/-- Each row has the kind selected by lowering the original declaration. -/
def CacheSources (mod : Spec.Module) (art : HostedArtifact) : Prop :=
  ∀ name kind, (name, kind) ∈ cacheDeclarations art.symbolic →
    ∃ decl ty, mod.program.findDecl? name = some decl ∧
      ImpureType.ofExpr? decl.type = some ty ∧
      effectiveDeclarationResultKind? decl = some kind

/-- The source of each generated slot is recoverable even when no reachable
call in the execution uses that slot. -/
theorem cacheSources_of_compile {mod : Spec.Module} {art : HostedArtifact}
    {entries : Array Name} (checked : Spec.checkModule .bits32 mod)
    (compiled : FirTalos.hostedBackend.compile mod.program entries = .ok art) :
    CacheSources mod art := by
  have typed := (Spec.checkModule_sound checked).typed
  obtain ⟨lowered, loweredOk, routed⟩ := hostedCompile_lower_and_route compiled
  intro name kind declared
  unfold cacheDeclarations at declared
  obtain ⟨sourceName, member, selected⟩ := List.mem_filterMap.mp declared
  obtain ⟨signature, lookup, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨result, resultEq, pairEq⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pairEq)
  obtain ⟨decl, ty, found, repr, effective, _⟩ :=
    hostedCacheInitializer_sourceKind loweredOk routed typed.names
      (fun d hd => checkedModule_declarationParams_nodup checked
        (findDecl_of_nameUnique_mem typed.names hd rfl))
      (fun d hd => by
        obtain ⟨ty, _, repr, _, _⟩ := typed.declarations d hd
        exact ⟨ty, repr⟩)
      (Array.mem_toList_iff.mp member) (Option.bind_eq_some_iff.mpr ⟨signature, lookup, resultEq⟩)
  exact ⟨decl, ty, found, repr, effective⟩

/-- An index returned by the compiler context selects exactly this declaration
and kind in the physical instance. -/
def CacheRows (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name) : Prop :=
  ∀ name decl kind slot, mod.program.findDecl? name = some decl →
    effectiveDeclarationResultKind? decl = some kind →
    caches.findIdx? (· == name) = some slot →
    (cacheDeclarations art.symbolic)[slot]? = some (name, kind)

theorem CacheSources.rows {mod : Spec.Module} {art : HostedArtifact}
    {entries : Array Name} (sources : CacheSources mod art)
    (compiled : FirTalos.hostedBackend.compile mod.program entries = .ok art) :
    CacheRows mod art (cachedDeclarationNames mod.program) := by
  intro name decl kind slot found result index
  obtain ⟨bound, atName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp index
  have rowName : art.symbolic.initializers.toList[slot]? = some name := by
    rw [hostedArtifact_initializers_eq compiled, Array.getElem?_toList,
      Array.getElem?_eq_some_getElem _ _ bound, beq_iff_eq.mp atName]
  rw [← cacheDeclarationNames art, List.getElem?_map] at rowName
  obtain ⟨⟨other, rep⟩, atSlot, identical⟩ := Option.map_eq_some_iff.mp rowName
  change other = name at identical
  subst other
  obtain ⟨decl', _, found', _, result'⟩ := sources _ _ (List.mem_of_getElem? atSlot)
  have sameDecl := Option.some.inj (found.symm.trans found')
  subst decl'
  have sameKind := Option.some.inj (result.symm.trans result')
  subst rep
  exact atSlot

/-- Facts required at a cache call. -/
structure CacheLayout (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name) : Prop where
  rows : CacheRows mod art caches

theorem CacheRows.withPolicy {mod : Spec.Module} {art : HostedArtifact} {names : Array Name}
    (rows : CacheRows mod art names) :
    CacheLayout mod art names :=
  ⟨rows⟩

theorem CacheLayout.empty (mod : Spec.Module) (art : HostedArtifact) :
    CacheLayout mod art #[] :=
  ⟨by simp [CacheRows]⟩

end FirTalos.HostedSteps
