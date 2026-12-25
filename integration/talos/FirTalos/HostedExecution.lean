import FirTalos.HostedDirect
import FirTalos.HostedRuntimeLaws
import Fir.Compiler.ReuseBoundary

/-!
# Runs of a hosted export

The entry row and host environment are selected by the compiled export
and concrete resolver. A missing row or an unresolved import produces
a stuck target before the first event. For resolved exports the concrete
machine supplies both finite and infinite traces.

The external-call bridge is a parameter. Its obligations to implement
the target oracle and the compiler's public event policy are separate
from totality and determinism of the selected machine.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace
open Fir.Compiler.Primitives

/-- Host functions and their observation and failure policies. An observer
returns `none` for a silent import and `some` for a public call or report.
A trap can never manufacture a successful return. -/
structure HostServices where
  externals : TargetOracle → ConcreteExternalImpl
  observe : TargetOracle → ConcreteExternalEvent → Option Observed
  trap : TargetOracle → Nat → Wasm.Store Host → HostedOutcome
  failed : ∀ tgt n s tr world r, trap tgt n s ≠ .terminates tr world r

variable {services : HostServices} {oracle : TargetOracle}
  {art : HostedArtifact} {symbol : HostedExport} {init : TargetInit}
  {store : Wasm.Store Host} {read : CacheProjection} {x y : RawTargetBehavior}

/-- Maximal target behaviors before the contract restores caller addresses. -/
def rawAtIn (reuse : FirTalos.Concrete.Hosting) (services : HostServices) (oracle : TargetOracle)
    (art : HostedArtifact) (symbol : HostedExport) (init : TargetInit)
    (store : Wasm.Store Host) (read : CacheProjection) (raw : RawTargetBehavior) : Prop :=
  match FirTalos.Concrete.resolveHostsIn reuse art.symbolic,
      art.adapted.wasmModule.funcs[symbol.sourceIndex]? with
  | .ok hosts, some f =>
    ∃ out, TraceRuns (returnMachine read (services.trap oracle) art.adapted.wasmModule hosts.env)
      hostedTrace hostedWorld (entryFrame store f init) out ∧
      raw = filterMapEvents (services.observe oracle) init.world out
  | _, _ => raw = .goesWrong #[]

@[inherit_doc rawAtIn] abbrev rawAt := rawAtIn .frontier

theorem rawAtIn_total (reuse : FirTalos.Concrete.Hosting) (services : HostServices) (oracle : TargetOracle) (art : HostedArtifact)
    (symbol : HostedExport) (init : TargetInit) (store : Wasm.Store Host)
    (read : CacheProjection) :
    ∃ b, rawAtIn reuse services oracle art symbol init store read b := by
  unfold rawAtIn
  cases resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic with
  | error _ => exact ⟨_, rfl⟩
  | ok hosts =>
    cases art.adapted.wasmModule.funcs[symbol.sourceIndex]? with
    | none => exact ⟨_, rfl⟩
    | some f =>
      obtain ⟨out, run⟩ := HostedRuntimeLaws.resolvedHostedTraceRuns_total
        (terminal := readReturn read)
        (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap oracle))
        art.adaptedFromSource resolved (entryFrame store f init)
      exact ⟨_, out, run, rfl⟩

theorem rawAtIn_unique {reuse : FirTalos.Concrete.Hosting} (a : rawAtIn reuse services oracle art symbol init store read x)
    (b : rawAtIn reuse services oracle art symbol init store read y) : x = y := by
  unfold rawAtIn at a b
  cases resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic <;>
    cases selected : art.adapted.wasmModule.funcs[symbol.sourceIndex]? <;>
    simp only [resolved, selected] at a b
  all_goals try exact a.trans b.symm
  obtain ⟨u, first, rfl⟩ := a
  obtain ⟨v, second, rfl⟩ := b
  have eq := TraceRuns.unique
    (HostedRuntimeLaws.resolvedTargetTraceStepLaw art.adaptedFromSource resolved) first second
  exact congrArg (filterMapEvents (services.observe oracle) init.world) eq

theorem rawAt_total (services : HostServices) (oracle : TargetOracle) (art : HostedArtifact)
    (symbol : HostedExport) (init : TargetInit) (store : Wasm.Store Host)
    (read : CacheProjection) :
    ∃ b, rawAt services oracle art symbol init store read b :=
  rawAtIn_total .frontier services oracle art symbol init store read

theorem rawAt_unique (a : rawAt services oracle art symbol init store read x)
    (b : rawAt services oracle art symbol init store read y) : x = y := rawAtIn_unique a b

/-- A sufficient budget certificate based on the actual cursor, a source
meter for heap, frames and panic reports, and a frugal related host. The
witness must come from a compilation of this very program and entry. Its
export selection can differ, since routing preserves both closure tables. -/
def chargedBudgetIn (reuse : FirTalos.Concrete.Hosting) (oracle : TargetOracle) (m : Spec.Module) (entry : Name)
    (src : SourceInput) (init : TargetInit) : Prop :=
  WithinCharge init.state.mem src.rt.heap ∧
  ∃ (build : Σ entries, CompiledArtifact FirTalos.hostedBackend m.program entries entry), ∃ prims source,
    let tables := ClosureTables.ofModule build.2.artifact.symbolic
    Hosts m prims (hostHeapRel reuse tables) source oracle ∧
      Frugal m (hostHeapRel reuse tables) source oracle ∧ SmallRun m source entry src

@[inherit_doc chargedBudgetIn] abbrev chargedBudget := chargedBudgetIn .frontier

/-- When the initial frame has no cache operations to process, the
raw export semantics agrees with the direct read-only execution proof.
This uses the actual physical function row and the resolver's result. -/
theorem rawAt_iff_local
    {hosts : FirTalos.Concrete.ResolvedHosts} {f : Wasm.Function}
    (services : HostServices) (oracle : TargetOracle)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f)
    (init : TargetInit) (out : TargetBehavior) :
    (∃ b, rawAt services oracle art symbol init
        (entryStore art init (services.externals oracle)) (fun _ => init.state.caches) b ∧
        out = keepHost init b) ↔
      localBehaves (services.externals oracle) (services.trap oracle) (services.observe oracle)
        art symbol init out := by
  simp only [rawAt, rawAtIn, resolved, selected]
  constructor
  · rintro ⟨_,⟨b, run, rfl⟩,rfl⟩
    exact ⟨hosts,f,b,resolved,selected,run,rfl⟩
  · rintro ⟨hs,g,b,rh,sg,run,rfl⟩
    rw [resolved] at rh
    rw [selected] at sg
    cases rh
    cases sg
    exact ⟨_,⟨b,run,rfl⟩,rfl⟩

theorem chargedBudgetIn.roomy {reuse : FirTalos.Concrete.Hosting}
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    {prims : Primitives} {source : Spec.ExternalOracle .bits32} {input : SourceInput}
    {slots : List Name} (art : CompiledArtifact FirTalos.hostedBackend m.program entries entry)
    (hosts : Hosts m prims (hostHeapRel reuse (ClosureTables.ofModule art.artifact.symbolic)) source oracle)
    (frugal : Frugal m (hostHeapRel reuse (ClosureTables.ofModule art.artifact.symbolic)) source oracle)
    (legal : LegalInput m entry slots source (hostHeapRel reuse (ClosureTables.ofModule art.artifact.symbolic))
      HostedAbiMatches art.abi input)
    (small : SmallRun m source entry input) :
    ∃ init, RelatedStart (hostHeapRel reuse (ClosureTables.ofModule art.artifact.symbolic)) art input init ∧
      chargedBudgetIn reuse oracle m entry input init := by
  obtain ⟨start, related, budget⟩ := hostHeapRel.roomy art legal small
  exact ⟨start, related, budget, ⟨_, art⟩, _, _, hosts, frugal, small⟩

end FirTalos.HostedSteps
