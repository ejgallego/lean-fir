import FirTalos.ExportRoutingRefinementEntry
import FirTalos.ExportRoutingRefinementInputs
import FirTalos.ExportRoutingRefinementPhysical

/-!
# Behavioral correctness of cached-export routing

The right side of the main equivalences runs the input module with the
cache protocol computed from the input and the export requests. In
particular it does not fetch a function body from the routed artifact.

* `compiled_export` applies the result to the actual compiler and its lookup.
* `route_execution` recovers the input rows from a single adapted output.
* `route_traceRuns_iff` covers arbitrary machine states, hosts and observers.
* `route_rawAt_iff` covers the concrete resolver and a caller-supplied store.
* `route_instanceRuns_iff` includes cache restoration and initialization.
* `route_uncached` preserves the selected function itself. Internal calls
  still use dispatch, even from an uncached entry.
* `route_cached` derives the public guard, the evaluator and the persistence
  call needed by `Installed.hit`, `Installed.miss` and `Installed.publish`.
-/

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.GenericTargetMachine FirTalos.HostedTrace

variable {m n : Fir.Wasm.Module} {pre post : Wasm.Module} {entries : Array Name}
  {before after : HostedArtifact} {i slot : Nat} {name : Name}

/-- Lookup succeeds on both sides at the same unified and source indices
with identical physical signatures. A guard can have a different body. -/
theorem route_lookup_found (routed : route before.symbolic entries = .ok after.symbolic)
    (exported : name ∈ before.symbolic.exports)
    (found : before.symbolic.functions.findIdx? (·.name == name) = some i) :
    ∃ old new abi, hostedLookupExport before name = some (old,abi) ∧
      hostedLookupExport after name = some (new,abi) ∧
      new.functionIndex = old.functionIndex ∧ new.sourceIndex = i ∧ old.sourceIndex = i := by
  have img := (route_image (adapt_source_valid before.adaptedFromSource) routed).1
  have h := (selected found).1
  have h' := Nat.lt_of_lt_of_le h img.stable.size
  have eq := beq_iff_eq.mp (selected found).2.1
  have old := hostedLookupExport_of_adapted_function before.adaptedFromSource
    exported found (Array.getElem?_eq_some_getElem! _ _ h) eq
  have member : name ∈ after.symbolic.exports := by rw [img.data]; exact exported
  have new := hostedLookupExport_of_adapted_function after.adaptedFromSource
    member (img.stable.index found) (Array.getElem?_eq_some_getElem! _ _ h')
    ((img.stable.names _ h).trans eq)
  have same : symbolicFunctionAbi after.symbolic.functions[i]! =
      symbolicFunctionAbi before.symbolic.functions[i]! := by
    simp only [symbolicFunctionAbi, img.stable.params _ h, img.stable.results _ h]
  rw [same,img.stable.imports] at new
  exact ⟨_,_,_,old,new,rfl,rfl,rfl⟩

open private hostedLookupExport_source_fields adapted_export_lookup_source
  hostedCompile_lower_and_route from FirTalos.HostedBackend

/-- A successful public lookup in the output has an original source index.
The function at that index in the input determines the public ABI. -/
theorem route_lookup {symbol : HostedExport} {abi : HostedAbi}
    (valid : validateModule m = .ok ()) (routed : route m entries = .ok after.symbolic)
    (lookup : hostedLookupExport after name = some (symbol,abi)) :
    name ∈ m.exports ∧
    m.functions.findIdx? (·.name == name) = some symbol.sourceIndex ∧
    symbol.functionIndex = m.imports.size + symbol.sourceIndex ∧
    abi = symbolicFunctionAbi m.functions[symbol.sourceIndex]! := by
  have img := (route_image valid routed).1
  obtain ⟨_,find,_⟩ := hostedLookupExport_source_fields lookup
  obtain ⟨_,member,_⟩ := adapted_export_lookup_source after.adaptedFromSource find
  have exported : name ∈ m.exports := by rw [img.data] at member; exact member
  obtain ⟨i,found⟩ := valid_export valid exported
  have h := (selected found).1
  have h' := Nat.lt_of_lt_of_le h img.stable.size
  have new := hostedLookupExport_of_adapted_function after.adaptedFromSource
    member (img.stable.index found) (Array.getElem?_eq_some_getElem! _ _ h')
    ((img.stable.names _ h).trans (beq_iff_eq.mp (selected found).2.1))
  have eq := Option.some.inj (lookup.symm.trans new)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨exported,found,congrArg (·.size + i) img.stable.imports,?_⟩
  change symbolicFunctionAbi after.symbolic.functions[i]! = symbolicFunctionAbi m.functions[i]!
  simp only [symbolicFunctionAbi, img.stable.params _ h, img.stable.results _ h]

/-- Facts about a single translation of the input. The original function
table is shared across all external entries, stores, and observations. -/
structure Execution (m : Fir.Wasm.Module) (entries : Array Name)
    (after : HostedArtifact) (pre : Wasm.Module) : Prop where
  tables : Tables m pre
  original : ∀ a, adapt m Fir.Wasm.Symbol.spelling = .ok a → a.wasmModule = pre
  dispatch : Dispatch (plan m entries) pre after.adapted.wasmModule
  raw : ∀ services oracle symbol init store read out,
      rawAt services oracle after symbol init store read out ↔
      protocolRawFrom (plan m entries) m pre symbol.sourceIndex services oracle init store read out
  runs : ∀ services oracle symbol init out,
      instanceRuns services oracle after symbol init out ↔
      protocolInstanceFrom (plan m entries) m pre symbol.sourceIndex services oracle init out

/-- The interpreter dispatch table is determined by the pre-routing rows,
even at indices introduced for private evaluators. -/
theorem route_dispatch (routed : route m entries = .ok n)
    (start : Tables m pre) (finish : Tables n post) :
    Dispatch (plan m entries) pre post := by
  have img := (route_image start.valid routed).1
  exact ⟨img.imports start finish,img.lookup start finish⟩

/-- Obtain all the execution results without a second adapter success
premise. Under a successful lookup, `route_lookup` supplies the definition
index and the input signature used by this protocol. -/
theorem route_execution (valid : validateModule m = .ok ())
    (routed : route m entries = .ok after.symbolic) :
    ∃ pre, Execution m entries after pre := by
  have img := (route_image valid routed).1
  obtain ⟨pre,tables,eq,start⟩ := img.input valid after.adaptedFromSource
  have d := route_dispatch routed tables (Tables.of_adapt after.adaptedFromSource)
  exact ⟨pre,tables,eq,d,d.rawFrom img valid,d.instanceFrom img valid (start Host)⟩

/-- The actual hosted compiler supplies the symbolic validation, routing
and export lookup needed by the Wasm-to-Wasm result. The input is the
module after tail calls. No property of a source execution is assumed. -/
theorem compiled_export {program : Fir.LeanIR.ImpureProgram}
    (art : CompiledArtifact FirTalos.hostedBackend program entries name) :
    ∃ m pre, lowerWithTailCalls program = .ok m ∧
      route m entries = .ok art.artifact.symbolic ∧
      name ∈ m.exports ∧
      m.functions.findIdx? (·.name == name) = some art.exportSymbol.sourceIndex ∧
      art.exportSymbol.functionIndex = m.imports.size + art.exportSymbol.sourceIndex ∧
      art.abi = symbolicFunctionAbi m.functions[art.exportSymbol.sourceIndex]! ∧
      Execution m entries art.artifact pre := by
  obtain ⟨m,lowered,routed⟩ := hostedCompile_lower_and_route art.compiled
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success lowered
  obtain ⟨exported,found,index,abi⟩ := route_lookup (after := art.artifact) valid routed art.exported
  obtain ⟨pre,execution⟩ := route_execution (after := art.artifact) valid routed
  exact ⟨m,pre,lowered,routed,exported,found,index,abi,execution⟩

/-- Step equality gives the same finite or infinite observations, including
the visible world at each point and the exact trap time. -/
theorem route_traceRuns_iff {σ E R : Type}
    (routed : route m entries = .ok n)
    (start : Tables m pre) (finish : Tables n post) (env : Wasm.HostEnv σ)
    (events : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (trap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (trace : StructuredWasmState σ → Array E) (world : StructuredWasmState σ → Nat)
    (initial : StructuredWasmState σ) (out : Behavior E R ExhaustionWitness) :
    TraceRuns (targetStepWithTerminal hostedAtomic events terminal trap post env)
      trace world initial out ↔
    TraceRuns (protocolStep (plan m entries) pre env events terminal trap)
      trace world initial out := by
  rw [(route_dispatch routed start finish).steps]

theorem route_rawAt_iff
    (routed : route before.symbolic entries = .ok after.symbolic)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (store : Wasm.Store Host) (read : CacheProjection) (raw : RawTargetBehavior) :
    rawAt services oracle after symbol init store read raw ↔
      protocolRawAt (plan before.symbolic entries) before symbol.sourceIndex
        services oracle init store read raw := by
  have d := route_dispatch routed (Tables.of_adapt before.adaptedFromSource)
    (Tables.of_adapt after.adaptedFromSource)
  exact d.rawAt (route_image (adapt_source_valid before.adaptedFromSource) routed).1
    services oracle symbol init store read raw

theorem route_instanceRuns_iff
    (routed : route before.symbolic entries = .ok after.symbolic)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (raw : RawTargetBehavior) :
    instanceRuns services oracle after symbol init raw ↔
      protocolInstanceRuns (plan before.symbolic entries) before symbol.sourceIndex
        services oracle init raw := by
  have d := route_dispatch routed (Tables.of_adapt before.adaptedFromSource)
    (Tables.of_adapt after.adaptedFromSource)
  exact d.instanceRuns (route_image (adapt_source_valid before.adaptedFromSource) routed).1
    services oracle symbol init raw

/-- The body of an unselected function or a function without a cache slot
is literally unchanged, even when other functions have gained guards. -/
theorem route_uncached (routed : route m entries = .ok n)
    (start : Tables m pre) (finish : Tables n post)
    (hi : i < m.functions.size)
    (free : m.functions[i]!.name ∉ m.initializers ∨ m.functions[i]!.name ∉ entries) :
    post.funcs[i]? = pre.funcs[i]? := by
  rw [(route_dispatch routed start finish).lookup,Plan.lookup,plan_unchanged hi free]

/-- The guard is new exactly at a request that needs it. A recognized
guard stays the original function by `plan_original_iff`. -/
theorem route_cached (routed : route m entries = .ok n)
    (start : Tables m pre) (finish : Tables n post)
    (request : name ∈ entries)
    (init : m.initializers.findIdx? (· == name) = some slot)
    (found : m.functions.findIdx? (·.name == name) = some i)
    (fresh : ∀ kind, m.functions[i]!.results = #[kind] →
      hasGuard name slot kind m.functions[i]!.body = false) :
    ∃ s, Installed m n entries post i s ∧ s.name = name ∧ s.slot = slot :=
  (route_dispatch routed start finish).installed start routed request init found fresh

/-- If no selected name is a slot then there is no cache protocol to
interpret, even if the input has other lazy initializers. -/
theorem route_without_slots
    (routed : route before.symbolic entries = .ok after.symbolic)
    (free : ∀ x ∈ entries, x ∉ before.symbolic.initializers)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (raw : RawTargetBehavior) :
    instanceRuns services oracle after symbol init raw ↔
      instanceRuns services oracle before symbol init raw := by
  rw [route_instanceRuns_iff routed, plan_empty free]
  exact protocolInstanceRuns_empty before services oracle symbol init raw

end FirTalos.ExportRoutingRefinement
