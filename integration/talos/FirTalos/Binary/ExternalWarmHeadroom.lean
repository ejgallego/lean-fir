import FirTalos.Binary.ExternalHeadroom
import FirTalos.Binary.ExternalWarmParts
import FirTalos.Binary.ExternalWarmBound
import FirTalos.Binary.BoundConstants

/-!
# Headroom for a routed binary with a warm hosted instance

The accepted hosted artifact may already contain cache slots. External calls
are bounded relative to the concrete implementation installed for this run,
and every room operation preserves that implementation.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays (FloorLinked)
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement
open private compiled_code_entry from FirTalos.HostedVoidEntry

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {dsc : Fir.Wasm.Emit.ResidentPanicReport.Descriptor}
  {code : Linker.Code} {ρ : Nat → Nat}

set_option maxHeartbeats 1200000 in
/-- One start of a routed binary does not exhaust memory if a small run of the source is related to it. The
run belongs to `src`. `excludes` compares the binary with a bounded hosted run. The legal input can
belong to another source host, because a bounded run uses a cached value only through the heap. -/
theorem start_excludes_of_bounded {calls : CallGuard} [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]
    {Ext : Name → Prop} {inputSrc : Spec.ExternalOracle .bits32}
    (publicTarget : TargetOracle)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    {R : Fir.Wasm.Module}
    (parts : FirTalos.Linking.MixedParts artifact h R)
    (imports : SupportedExternalKeys Ext artifact.artifact.source)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (frugal : Frugal mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt))
    {input : SourceInput} {init : TargetInit}
    (valid : LegalInput mod entry (binarySlots artifact.artifact) inputSrc (binaryHeapRel artifact.artifact)
      HostedAbiMatches artifact.abi input)
    (start : RelatedStart (binaryHeapRel artifact.artifact) artifact input init)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (smallSrc : SmallRun mod src entry input)
    (noFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail tr world why))
    (excludes : ∀ {hosts rows decoded blocks f out},
      resolveHostsIn (.lists calls) h.artifact.symbolic = .ok hosts →
      Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded →
      RelatedStart (BinaryBlocks artifact.artifact blocks) artifact input init →
      let hostInput := binaryHostedInit artifact.artifact rows blocks init
      let initial := initializeInstance h.artifact hostInput (hostedServices.externals tgt)
      initial.host.failure? = none →
      h.artifact.adapted.wasmModule.imports[h.exportSymbol.functionIndex]? = none →
      h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some f →
      h.artifact.adapted.wasmModule.funcs[h.exportSymbol.functionIndex -
        h.artifact.adapted.wasmModule.imports.length]? = some f →
      init.args.size = f.numParams →
      (∀ i, Bounded (atTime (returnMachine (readInstance h.artifact hostInput) (hostedServices.trap tgt)
        h.artifact.adapted.wasmModule hosts.env) (hostedCall h.exportSymbol.functionIndex initial init) i)) →
      binaryRuns tgt artifact.artifact artifact.exportSymbol init out → ∀ tr w ev, out ≠ .exhausted tr w ev)
    {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness} :
    ¬ binaryModel.Behaves publicTarget artifact.artifact artifact.exportSymbol init (.exhausted tr w ev) := by
  intro behavior
  let art := artifact.artifact
  obtain ⟨out, run, matchOut⟩ := behavior
  cases out <;> cases matchOut
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists calls) resolve
  have importsH : SupportedExternalKeys Ext h.artifact.symbolic := by
    unfold SupportedExternalKeys
    intro imp mem
    rw [parts.imports] at mem
    exact imports imp mem
  have route : RoutedEntryGrowth h hosts tgt := by
    intro m n r mid order adapted calls resolution
    have resolvedN : resolveHostsIn (.lists calls) n = .ok hosts := by
      rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolution
    have importsN : SupportedExternalKeys Ext n := by
      obtain ⟨_, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq order.elim
      unfold SupportedExternalKeys at importsH
      rw [order.output, moduleEq] at importsH
      exact importsH
    intro c trap i s t fixed step
    exact growingAt_of_importedCallsGrowAt
      (importedCallsGrowAt_of_resolved_externalImports adapted resolvedN importsN grows) fixed step
  obtain ⟨live, target, localFn, offset, f, row, params, _⟩ :=
    requested_instance (code := fun t => [.call t]) (ρ := id) compiled d request parts.link artifact.exported
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let hostInput := binaryHostedInit art rows blocks init
  have startH := parts.start d ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have validH := parts.legal accepted valid startH
  have count : init.args.size = f.numParams :=
    args.1.trans ((binary_instance_arity compiled parts.link artifact.exported valid).trans params.symm)
  have body := entry_bounded_all (init := hostInput) (tgt := tgt) h accepted request
    validH startH resolved row count bound admissible oracleRel frugal smallSrc noFail route
  let initial := initializeInstance h.artifact hostInput (hostedServices.externals tgt)
  have ready := instance_start_clear h accepted validH startH (hostedServices.externals tgt)
  have realRow := offset.symm ▸ row
  have growth : GrowingAt h.artifact.adapted.wasmModule hosts.env (hostedServices.externals tgt) :=
    growingAt_of_importedCallsGrowAt (importedCallsGrowAt_of_resolved_externalImports
      h.artifact.adaptedFromSource resolved importsH grows)
  have fixedExternal : initial.host.externals = hostedServices.externals tgt :=
    initializeInstance_externals h.artifact hostInput (hostedServices.externals tgt)
  have initialGrowth : GrowingAt h.artifact.adapted.wasmModule hosts.env initial.host.externals := by
    intro c trap i s t fixed step
    rw [fixedExternal] at fixed
    exact growth fixed step
  have outer := hostedCall_bounded_external (hosted := h.artifact) (tgt := tgt)
    (a := initial) resolved localFn realRow count ready initialGrowth body
  exact excludes resolved d ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩ ready localFn row realRow count
    outer run tr w ev rfl

/-- One start of a routed binary does not exhaust memory if a small run of the source is related to it. The
run belongs to `src`. The legal input can belong to another source host, because a bounded run uses a
cached value only through the heap. -/
theorem routed_start_excludes {Ext : Name → Prop} {inputSrc : Spec.ExternalOracle .bits32}
    (publicTarget : TargetOracle)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    {R : Fir.Wasm.Module}
    (parts : FirTalos.Linking.MixedParts artifact h R)
    (imports : SupportedExternalKeys Ext artifact.artifact.source)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (frugal : Frugal mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt))
    (layout : Linker.Layout R artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ)
    {input : SourceInput} {init : TargetInit}
    (valid : LegalInput mod entry (binarySlots artifact.artifact) inputSrc (binaryHeapRel artifact.artifact)
      HostedAbiMatches artifact.abi input)
    (start : RelatedStart (binaryHeapRel artifact.artifact) artifact input init)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (smallSrc : SmallRun mod src entry input)
    (noFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail tr world why))
    (ops : ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded →
      PinnedRoomOperationsWarmAt R artifact.artifact h.artifact code ρ rows hosts tgt init
        (binarySlots artifact.artifact))
    {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness} :
    ¬ binaryModel.Behaves publicTarget artifact.artifact artifact.exportSymbol init (.exhausted tr w ev) := by
  refine start_excludes_of_bounded (calls := .strict) publicTarget artifact h accepted request parts imports admissible oracleRel frugal
    grows valid start bound smallSrc noFail ?_
  intro hosts rows decoded blocks f out resolved d ⟨_, _, state, _⟩ hostInput initial ready localFn _ row count outer run
  obtain ⟨compiled, _⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨live, target, _⟩ := requested_instance (code := code) (ρ := ρ) compiled d request parts.link artifact.exported
  exact compiled_pinned_binary_excludes_warm_kept (init := init) (tgt := tgt)
    compiled d parts.link layout linked parts.same parts.bare parts.constants resolved state.heap
    localFn row count ready (ops hosts resolved rows decoded d) live outer (target.symm ▸ run)

/-- A routed binary cannot exhaust while its warm hosted entry runs within the
headroom bound. The initial instance may contain cache values, and supported
external calls preserve the fixed concrete handler's cursor bound. The public
oracle supplies the small-run witness. The intermediate host may use a
stricter oracle on the same related calls. -/
theorem external_headroom_constants {Ext : Name → Prop} (publicTarget : TargetOracle)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    {R : Fir.Wasm.Module}
    (parts : FirTalos.Linking.MixedParts artifact h R)
    (imports : SupportedExternalKeys Ext artifact.artifact.source)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (frugal : Frugal mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt))
    (layout : Linker.Layout R artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∀ input, legal artifact.abi input → ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail tr world why)) →
    (∀ input init, legal artifact.abi input → starts input init →
      (∃ base : Nat, base + floorBytes < wordModulus ∧
        init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
      ∀ prims other, Hosts mod prims (binaryHostRel art) other publicTarget →
      Frugal mod (binaryHostRel art) other publicTarget →
      SmallRun mod other entry input → SmallRun mod src entry input) →
    (∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      PinnedRoomOperationsWarmAt R art h.artifact code ρ rows hosts tgt init (binarySlots art)) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art publicTarget mod entry) (binaryModel.Behaves publicTarget) := by
  intro art legal starts noFail transfer ops input init valid start room tr w ev behavior
  obtain ⟨bound, prims, oracle, host, cost, small⟩ := room
  exact routed_start_excludes publicTarget artifact h accepted request parts imports admissible oracleRel frugal
    grows layout linked valid start bound (transfer input init valid start bound prims oracle host cost small)
    (noFail input valid) (fun hosts resolved rows decoded d => ops hosts resolved rows decoded d input init valid start)
    behavior

end FirTalos.Linking.Headroom
