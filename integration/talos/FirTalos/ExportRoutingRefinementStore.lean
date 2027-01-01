module

public import FirTalos.ExportRoutingRefinementTables
public import FirTalos.HostedCacheState
import all FirTalos.HostedCacheState

/-!
# Starting a routed instance

The private functions have new Talos function IDs. They do not introduce
new globals or change host declarations. Initialization commutes with
reserving their IDs, even for invalid supplied caches and partial restores.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.HostedSteps (initializeCacheSlot)
open FirTalos.HostedSteps (initializeCacheSlots)

variable {m n : Fir.Wasm.Module} {a b : AdaptedModule} {spell : Name → String}
  {p : Plan} {before after : HostedArtifact}

/-- A fresh store gives consecutive identifiers to imports and definitions.
The protocol must reserve identifiers for all appended evaluators as well. -/
def Plan.reserve {σ : Type} (p : Plan) (imports : Nat) (store : Wasm.Store σ) :
    Wasm.Store σ :=
  {store with functionIds := List.range (imports + p.names.size)}

theorem Image.declarations (img : Image m n p) (valid : validateModule m = .ok ()) :
    cacheDeclarations n = cacheDeclarations m := by
  unfold cacheDeclarations
  rw [img.initializers]
  refine List.filterMap_congr rfl ?_
  intro name member
  obtain ⟨_,ok⟩ := initializerResultKind_of_validateModule valid member
  rw [img.stable.known (name := name) (by intro h; rw [h] at ok; contradiction)]

theorem Image.resolverIn (reuse : FirTalos.Concrete.Hosting) (img : Image m n p) (pre : validateModule m = .ok ())
    (post : validateModule n = .ok ()) :
    FirTalos.Concrete.resolveHostsIn reuse n = FirTalos.Concrete.resolveHostsIn reuse m := by
  simp only [FirTalos.Concrete.resolveHostsIn, post, pre, img.stable.imports]

theorem Image.resolver (img : Image m n p) (pre : validateModule m = .ok ())
    (post : validateModule n = .ok ()) :
    FirTalos.Concrete.resolveHosts n = FirTalos.Concrete.resolveHosts m :=
  img.resolverIn .frontier pre post

theorem Image.start {σ : Type} [Inhabited σ] (img : Image m n p)
    (pre : adapt m spell = .ok a) (post : adapt n spell = .ok b) :
    b.wasmModule.initialStore (α := σ) =
      p.reserve a.wasmModule.imports.length a.wasmModule.initialStore := by
  have kinds := img.stable.cache (adapt_source_valid pre) img.initializers
  have globals : n.globals = m.globals := by rw [img.data]
  have memory : n.memory = m.memory := by rw [img.data]
  have segments : n.dataSegments = m.dataSegments := by rw [img.data]
  have len := (Tables.of_adapt post).length
  obtain ⟨fs,_,old⟩ := adapt_preserves_module_layout pre
  obtain ⟨gs,_,new⟩ := adapt_preserves_module_layout post
  rw [new] at len
  change gs.length = n.functions.size at len
  rw [old,new]
  simp only [Wasm.Module.initialStore, Plan.reserve, img.length, len, globalDecls, kinds,
    globals, memory, segments, img.stable.imports]

theorem Image.entryStore (img : Image before.symbolic after.symbolic p)
    (init : TargetInit) (externals : ConcreteExternalImpl) :
    entryStore after init externals =
      p.reserve before.adapted.wasmModule.imports.length (entryStore before init externals) := by
  have dispatch : after.symbolic.closureDispatch = before.symbolic.closureDispatch := by
    rw [img.data]
  have descriptors : after.symbolic.closureDescriptors = before.symbolic.closureDescriptors := by
    rw [img.data]
  simp only [HostedSteps.entryStore, FirTalos.Concrete.initialStore,
    img.start before.adaptedFromSource after.adaptedFromSource, initialHost,
    img.declarations (adapt_source_valid before.adaptedFromSource),
    FirTalos.Concrete.closureDispatch, FirTalos.Concrete.closureDescriptors, dispatch, descriptors,
    Plan.reserve]

private theorem reserve_slot (p : Plan) (imports : Nat) (store : Wasm.Store Host)
    (index : Nat) (name : Name) (kind : AbiKind) (val : ConcreteValue) :
    initializeCacheSlot (p.reserve imports store) index name kind val =
      p.reserve imports (initializeCacheSlot store index name kind val) := by
  unfold initializeCacheSlot
  dsimp only [Plan.reserve]
  split
  · rfl
  · split <;> rfl

private theorem reserve_slots (p : Plan) (imports : Nat) (store : Wasm.Store Host)
    (index : Nat) (decls : List (Name × AbiKind)) (caches : List (Name × ConcreteValue)) :
    initializeCacheSlots (p.reserve imports store) decls caches index =
      p.reserve imports (initializeCacheSlots store decls caches index) := by
  induction decls generalizing index store with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨name, kind⟩ := pair
    rw [initializeCacheSlots, initializeCacheSlots]
    have same : (p.reserve imports store).host = store.host := rfl
    simp only [same]
    split
    · rfl
    · cases h : caches.lookup name with
      | none => exact ih _ _
      | some v => simp only [reserve_slot]; exact ih _ _

theorem Image.initialize (img : Image before.symbolic after.symbolic p)
    (init : TargetInit) (externals : ConcreteExternalImpl) :
    initializeInstance after init externals =
      p.reserve before.adapted.wasmModule.imports.length
        (initializeInstance before init externals) := by
  rw [initializeInstance, initializeInstance, img.entryStore,
    img.declarations (adapt_source_valid before.adaptedFromSource), reserve_slots]

theorem Image.read (img : Image before.symbolic after.symbolic p) (init : TargetInit) :
    readInstance after init = readInstance before init := by
  funext store
  simp only [readInstance, img.declarations (adapt_source_valid before.adaptedFromSource)]

end FirTalos.ExportRoutingRefinement
