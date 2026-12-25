import FirTalos.ExportRoutingRefinementLayout
import FirTalos.ExportRoutingRefinementExecution

/-!
# Executing the input when only the routed artifact has been adapted

The compiler does not apply Talos validation to the input before routing.
We run its translated rows, resolve its original imports and restore
its cache declarations. The public result uses the input projection.
-/

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.GenericTargetMachine FirTalos.HostedTrace

open private initializeCacheSlots readDeclaredCaches from FirTalos.HostedCacheState
open private reserve_slots from FirTalos.ExportRoutingRefinementStore

variable {m : Fir.Wasm.Module} {p : Plan} {pre : Wasm.Module} {after : HostedArtifact}

/-- Restore a caller-provided instance using the original symbolic declarations. -/
def restoreInput (m : Fir.Wasm.Module) (pre : Wasm.Module) (init : TargetInit)
    (externals : ConcreteExternalImpl) : Wasm.Store Host :=
  let s := FirTalos.Concrete.initialStore m pre externals
  let store := {s with host.runtime.heap := init.state.mem, host.runtime.world := init.world}
  initializeCacheSlots store (cacheDeclarations m) init.state.caches

def projectInput (m : Fir.Wasm.Module) (init : TargetInit) : CacheProjection :=
  fun store =>
    let ds := cacheDeclarations m
    readDeclaredCaches ds store ++
      init.state.caches.filter (fun c => decide (c.1 ∉ ds.map Prod.fst))

/-- Reserve the routing rows and restore the input before entering the
original module with the selected allocator. -/
def protocolInstanceFromIn (reuse : FirTalos.Concrete.Hosting) (p : Plan) (m : Fir.Wasm.Module) (pre : Wasm.Module)
    (index : Nat) (services : HostServices) (oracle : TargetOracle) (init : TargetInit)
    (raw : RawTargetBehavior) : Prop :=
  let store := p.reserve pre.imports.length (restoreInput m pre init (services.externals oracle))
  if store.host.failure?.isSome then raw = .goesWrong #[]
  else protocolRawFromIn reuse p m pre index services oracle init store (projectInput m init) raw

@[inherit_doc protocolInstanceFromIn] abbrev protocolInstanceFrom := protocolInstanceFromIn .frontier

/-- This is definitionally the protocol on an independently adapted input,
when such an artifact is supplied. -/
theorem from_adapted (p : Plan) (before : HostedArtifact) (i : Nat)
    (services : HostServices) (oracle : TargetOracle) (init : TargetInit) (raw : RawTargetBehavior) :
    protocolInstanceFrom p before.symbolic before.adapted.wasmModule i services oracle init raw ↔
      protocolInstanceRuns p before i services oracle init raw := Iff.rfl

theorem Image.restoreInput (img : Image m after.symbolic p)
    (valid : validateModule m = .ok ())
    (start : after.adapted.wasmModule.initialStore (α := Host) =
      p.reserve pre.imports.length pre.initialStore)
    (init : TargetInit) (externals : ConcreteExternalImpl) :
    initializeInstance after init externals =
      p.reserve pre.imports.length (restoreInput m pre init externals) := by
  have dispatch : after.symbolic.closureDispatch = m.closureDispatch := by rw [img.data]
  have descriptors : after.symbolic.closureDescriptors = m.closureDescriptors := by rw [img.data]
  have entry : HostedSteps.entryStore after init externals =
      p.reserve pre.imports.length
        (let s := FirTalos.Concrete.initialStore m pre externals
         {s with host.runtime.heap := init.state.mem, host.runtime.world := init.world}) := by
    simp only [HostedSteps.entryStore, FirTalos.Concrete.initialStore, start, initialHost,
      img.declarations valid, FirTalos.Concrete.closureDispatch,
      FirTalos.Concrete.closureDescriptors, dispatch, descriptors, Plan.reserve]
  rw [initializeInstance, entry, img.declarations valid, reserve_slots]
  rfl

theorem Dispatch.instanceFrom (d : Dispatch p pre after.adapted.wasmModule)
    (img : Image m after.symbolic p) (valid : validateModule m = .ok ())
    (start : after.adapted.wasmModule.initialStore (α := Host) =
      p.reserve pre.imports.length pre.initialStore)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (raw : RawTargetBehavior) :
    HostedSteps.instanceRuns services oracle after symbol init raw ↔
      protocolInstanceFrom p m pre symbol.sourceIndex services oracle init raw := by
  have read : readInstance after init = projectInput m init := by
    funext store
    simp only [readInstance, projectInput, img.declarations valid]
  simp only [HostedSteps.instanceRuns, HostedSteps.instanceRunsIn, protocolInstanceFrom, protocolInstanceFromIn, img.restoreInput valid start, read,
    show ∀ store read, rawAtIn .frontier services oracle after symbol init store read raw ↔
      protocolRawFromIn .frontier p m pre symbol.sourceIndex services oracle init store read raw from
        fun store read => d.rawFrom img valid services oracle symbol init store read raw]

end FirTalos.ExportRoutingRefinement
