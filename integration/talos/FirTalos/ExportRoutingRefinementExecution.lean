import FirTalos.ExportRoutingRefinementStore
import FirTalos.ExportRoutingRefinementMachine
import FirTalos.HostedModel

/-!
# From internal dispatch to the hosted boundary

The protocol supplies the entry and intercepts internal calls in the
original module. The original resolver still handles imports. Observation,
failure classification, the start world and the cache projection are
unchanged. There is no step renumbering or restriction on trap classifiers.
-/

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.GenericTargetMachine FirTalos.HostedTrace

variable {σ E R : Type} {p : Plan} {pre post : Wasm.Module}
  {before after : HostedArtifact} {m n : Fir.Wasm.Module}

/-- Equality of the original imports and all numerically dispatched rows.
The routing proof derives both fields from successful passes. -/
structure Dispatch (p : Plan) (pre post : Wasm.Module) : Prop where
  imports : post.imports = pre.imports
  lookup : ∀ i, post.funcs[i]? = p.lookup pre i

theorem Dispatch.steps (d : Dispatch p pre post) (env : Wasm.HostEnv σ)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (trap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness) :
    targetStepWithTerminal hostedAtomic trace terminal trap post env =
      protocolStep p pre env trace terminal trap :=
  step_eq d.imports d.lookup env trace terminal trap

/-- Run a protocol entry at a definition index. Missing definitions and
unresolved imports have exactly the hosted machine's failure behavior. -/
def protocolRawFromIn (reuse : FirTalos.Concrete.Hosting) (p : Plan) (m : Fir.Wasm.Module) (pre : Wasm.Module) (index : Nat)
    (services : HostServices) (oracle : TargetOracle) (init : TargetInit)
    (store : Wasm.Store Host) (read : CacheProjection) (raw : RawTargetBehavior) : Prop :=
  match FirTalos.Concrete.resolveHostsIn reuse m, p.lookup pre index with
  | .ok hosts, some f =>
    ∃ out, TraceRuns
      (protocolStep p pre hosts.env (fun s => s.host.runtime.trace) (readReturn read)
        (classifyHeapTrap (viewEvents id) (services.trap oracle)))
      hostedTrace hostedWorld (entryFrame store f init) out ∧
      raw = filterMapEvents (services.observe oracle) init.world out
  | _, _ => raw = .goesWrong #[]

@[inherit_doc protocolRawFromIn] abbrev protocolRawFrom := protocolRawFromIn .frontier

/-- Specialization when a separately adapted input artifact is available. -/
abbrev protocolRawAt (p : Plan) (art : HostedArtifact) :=
  protocolRawFrom p art.symbolic art.adapted.wasmModule

/-- The hosted protocol starts by reserving the new function identifiers in
the original initialized store. On failure it never starts evaluation. -/
def protocolInstanceRuns (p : Plan) (art : HostedArtifact) (index : Nat)
    (services : HostServices) (oracle : TargetOracle) (init : TargetInit)
    (raw : RawTargetBehavior) : Prop :=
  let store := p.reserve art.adapted.wasmModule.imports.length
    (initializeInstance art init (services.externals oracle))
  if store.host.failure?.isSome then raw = .goesWrong #[]
  else protocolRawAt p art index services oracle init store (readInstance art init) raw

theorem Dispatch.rawFrom (d : Dispatch p pre after.adapted.wasmModule)
    (img : Image m after.symbolic p) (valid : validateModule m = .ok ())
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (store : Wasm.Store Host) (read : CacheProjection) (raw : RawTargetBehavior) :
    rawAt services oracle after symbol init store read raw ↔
      protocolRawFrom p m pre symbol.sourceIndex services oracle init store read raw := by
  have resolve := img.resolverIn .frontier valid
    (adapt_source_valid after.adaptedFromSource)
  unfold HostedSteps.rawAt HostedSteps.rawAtIn protocolRawFrom protocolRawFromIn
  rw [resolve, d.lookup]
  cases FirTalos.Concrete.resolveHostsIn .frontier m <;>
    cases p.lookup pre symbol.sourceIndex <;> try rfl
  simp only [returnMachine, d.steps]

theorem Dispatch.rawAt (d : Dispatch p before.adapted.wasmModule after.adapted.wasmModule)
    (img : Image before.symbolic after.symbolic p)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (store : Wasm.Store Host) (read : CacheProjection) (raw : RawTargetBehavior) :
    rawAt services oracle after symbol init store read raw ↔
      protocolRawAt p before symbol.sourceIndex services oracle init store read raw :=
  d.rawFrom img (adapt_source_valid before.adaptedFromSource) services oracle symbol init store read raw

theorem Dispatch.instanceRuns (d : Dispatch p before.adapted.wasmModule after.adapted.wasmModule)
    (img : Image before.symbolic after.symbolic p)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (raw : RawTargetBehavior) :
    instanceRuns services oracle after symbol init raw ↔
      protocolInstanceRuns p before symbol.sourceIndex services oracle init raw := by
  simp only [HostedSteps.instanceRuns, HostedSteps.instanceRunsIn, protocolInstanceRuns, img.initialize, img.read, d.rawAt img]

theorem protocolRawAt_empty (art : HostedArtifact)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (store : Wasm.Store Host) (read : CacheProjection) (raw : RawTargetBehavior) :
    protocolRawAt (.empty art.symbolic) art symbol.sourceIndex services oracle init store read raw ↔
      rawAt services oracle art symbol init store read raw := by
  simp only [protocolRawAt, protocolRawFrom, protocolRawFromIn, rawAt, rawAtIn, Plan.lookup_empty, protocolStep_empty, returnMachine]
  cases FirTalos.Concrete.resolveHostsIn .frontier art.symbolic <;>
    cases art.adapted.wasmModule.funcs[symbol.sourceIndex]? <;> rfl

theorem protocolInstanceRuns_empty (art : HostedArtifact)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (raw : RawTargetBehavior) :
    protocolInstanceRuns (.empty art.symbolic) art symbol.sourceIndex services oracle init raw ↔
      instanceRuns services oracle art symbol init raw := by
  have same := Image.initialize (before := art) (after := art) (.empty art.symbolic)
    init (services.externals oracle)
  simp only [protocolInstanceRuns, instanceRuns, instanceRunsIn, ← same, protocolRawAt_empty]

end FirTalos.ExportRoutingRefinement
