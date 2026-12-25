import FirTalos.HostedCacheBinding
import FirTalos.HostedCacheRouting
import FirTalos.HostedReadResolver

/-!
# Cache guard execution at the hosted backend boundary

Use the export selected by the compiled artifact and the resolver's actual
environment. Determinism turns one finite execution into a characterization
of every behavior of this invocation, including the exclusion of exhaustion.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open Fir.Wasm.Emit.CachedExport

variable {mod : Spec.Module} {entry evaluator : Name} {decl : Spec.Decl}
  {body : Spec.Code} {count : Nat} {kind : AbiKind}
  {entries : Array Name} {services : HostServices} {target : TargetOracle}
  {art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
  {hosts : FirTalos.Concrete.ResolvedHosts} {init : TargetInit}
  {c : ConcreteValue} {cost : Nat} {out : Wasm.Store Host}

/-- Validation handles external declarations and their metadata. Only the
runtime operations in the actual artifact must have their physical hosts. -/
theorem cacheHosts
    (artifact : HostedArtifact)
    (runtime : ∀ op ∈ artifact.symbolic.runtimeOperations.toList,
      ConcreteRuntimeImportResolves op) :
    ∃ hosts, FirTalos.Concrete.resolveHosts artifact.symbolic = .ok hosts :=
  resolveHosts_ok_of_validated _ (adapt_source_valid artifact.adaptedFromSource) runtime

theorem CacheLoad.behaves
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (body : art.exportSymbol.symbolicFunction.body = loadBody entry 0 kind evaluator)
    (healthy : (initializeInstance art.artifact init (services.externals target)).host.failure? =
      none)
    (load : CacheLoad (readInstance art.artifact init) (services.trap target)
      art.artifact.adapted.wasmModule hosts.env art.artifact.symbolic entry evaluator 0 kind
      (initializeInstance art.artifact init (services.externals target)) out c cost)
    (trace : out.host.runtime.trace = #[]) (world : out.host.runtime.world = init.world)
    (heap : out.host.runtime.heap = init.state.mem)
    (project : readInstance art.artifact init out =
      (entry, c) :: init.state.caches.filter (fun p => decide (p.1 ≠ entry))) :
    ∀ b, (hostedModel services).Behaves target art.artifact art.exportSymbol init b ↔
      b = .terminates #[] init.world
        ⟨⟨{init.state with caches :=
          (entry,c) :: init.state.caches.filter (fun p => decide (p.1 ≠ entry))},c⟩,
          init.hostAddrs⟩ := by
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  have terminal := load.exportReturn (init := init) body translated
  let raw : RawTargetBehavior := .terminates #[] init.world
    ⟨{init.state with caches :=
      (entry,c) :: init.state.caches.filter (fun p => decide (p.1 ≠ entry))},c⟩
  have done : (hostedModel services).Runs target art.artifact art.exportSymbol init raw := by
    change instanceRuns services target art.artifact art.exportSymbol init raw
    have resolvedIn : FirTalos.Concrete.resolveHostsIn .frontier art.artifact.symbolic = .ok _ := resolved
    simp only [instanceRuns, instanceRunsIn, healthy, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      rawAtIn, resolvedIn, selected]
    refine ⟨_,.finite terminal,?_⟩
    simp [raw,filterMapEvents,trace,world,heap,project]
  intro b
  constructor
  · rintro ⟨_,other,rfl⟩
    rw [(hostedModel services).deterministic other done]
    rfl
  · rintro rfl
    exact ⟨raw,done,rfl⟩

end FirTalos.HostedSteps
