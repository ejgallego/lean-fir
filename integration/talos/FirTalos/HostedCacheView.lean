import FirTalos.HostedCacheSource
import FirTalos.HostedModel
import Fir.Compiler.HeapResult

/-!
# Relating the source global list to the hosted cache projection

New source globals are prepended in evaluation order. The host reads
declared slots in initializer order and preserves undeclared input
caches. At a running step we need lookups for all declared slots, and
a witness for every physical value. When returning to the caller we
use those same witnesses to construct the exact ordered `CachesRel`
required by the contract.
-/

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open private lookup_cache_rel lookup_none_cache_rel from FirTalos.HostedCacheSource

/-- The visible list is in physical slot order. Selection never invents a
source global, and preserves the lookup of every declared slot. -/
def CacheView (slots : List Name) (am : AddrMap)
    (globals : List (Name × Spec.Value .bits32)) (caches : List (Name × ConcreteValue)) : Prop :=
  ∃ visible : List (Name × Spec.Value .bits32), visible ⊆ globals ∧
    (∀ name ∈ slots, visible.lookup name = globals.lookup name) ∧
    CachesRel am visible caches

namespace CacheView

variable {slots : List Name} {am am' : AddrMap} {gs : List (Name × Spec.Value .bits32)}
  {cs : List (Name × ConcreteValue)} {name : Name} {v : Spec.Value .bits32}

theorem exactView (h : CachesRel am gs cs) : CacheView slots am gs cs :=
  ⟨gs,List.Subset.refl _,fun _ _ => rfl,h⟩

theorem mono (h : CacheView slots am gs cs) (ext : am.Extends am') :
    CacheView slots am' gs cs := by
  obtain ⟨visible,sub,lookup,rel⟩ := h
  refine ⟨visible,sub,lookup,rel.1,fun i hi hj => ?_⟩
  obtain ⟨key,val⟩ := rel.2 i hi hj
  exact ⟨key,val.mono ext⟩

theorem hit (h : CacheView slots am gs cs) (slot : name ∈ slots)
    (found : gs.lookup name = some v) :
    ∃ c, cs.lookup name = some c ∧ SpecValueRel am c v := by
  obtain ⟨_,_,same,rel⟩ := h
  exact lookup_cache_rel rel ((same _ slot).trans found)

theorem miss (h : CacheView slots am gs cs) (slot : name ∈ slots)
    (absent : gs.lookup name = none) : cs.lookup name = none := by
  obtain ⟨_,_,same,rel⟩ := h
  exact lookup_none_cache_rel rel ((same _ slot).trans absent)

/-- The representation runtime used for a return shares the source heap,
world and result. Its global list contains the source witnesses in exactly
the order required by the target state. Ownership and cache provenance
both restrict along the inclusion. -/
theorem result {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {H : HeapRelation}
    {rt : Spec.Runtime .bits32} {mode : Spec.ResultMode}
    {start : AddrMap} {input : SourceInput} {init : TargetInit} {c : ConcreteValue}
    {out : InstanceState}
    (h : CacheView slots am rt.globals out.caches)
    (held : Contract.ListRel (fun l a => start l = some a ∧ a.classify = .heap) input.base init.hostAddrs)
    (kept : ∀ l ∈ input.base, ∀ addr, start l = some addr → am l = some addr)
    (heap : H rt.heap out.mem am)
    (genuine : GenuineCaches m src rt)
    (owned : Spec.Owned m ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base)
    (val : SpecValueRel am c v) :
    ResultRel m src H ⟨⟨out, c⟩, init.hostAddrs⟩ ⟨rt, v, mode, input.base⟩ := by
  obtain ⟨visible,sub,_,rel⟩ := h
  let rep := {rt with globals := visible}
  have own : Spec.Owned m ⟨.ret v mode, [], rep⟩ [] Spec.noSlots input.base :=
    ⟨owned.aligned,{owned.heap with global := fun p hp => owned.heap.global p (sub hp)}⟩
  have real : GenuineCaches m src rep := fun p hp => genuine p (sub hp)
  exact ResultRel.of_owned_return (input := input) (init := init) (rt := rep)
    (out := out) held kept heap rel real own val

end CacheView
end FirTalos.HostedSteps
