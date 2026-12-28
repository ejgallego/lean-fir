import FirTalos.Binary.ExternalEntry
import FirTalos.Binary.RuntimeHeadroomTail
import FirTalos.Binary.RuntimeHeadroomGrowth
import FirTalos.Binary.RuntimeHeadroomStore
import FirTalos.HostedVoidEntry

/-!
# Headroom for regular and simple ground entries

The small source execution controls every cursor in the actual compiled
host. The offset comes from the binary reservation and the source oracle
comes from headroom. The concrete lookup, caller roots, and argument and
result types come from the compiled artifacts and the original legal input.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement
open FirTalos.HostedSteps

open private ClosedSource.Quiet ClosedSource.Quiet.mk ClosedSource.atTime from FirTalos.Binary.ClosedSource

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
  {hosts : FirTalos.Concrete.ResolvedHosts} {input : SourceInput}
  {init : TargetInit} {src oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- No external requests are possible, so the fixed-host bound applies to
the source oracle of the budget witness, even if the legal input was
specified using a different oracle. -/
theorem entry_bounded {postFn : Wasm.Function}
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (decls : InternalDecls mod)
    (accepted : Accepted mod entry)
    (empty : art.artifact.symbolic.initializers = #[])
    (found : mod.program.findDecl? entry = some decl)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (legal : LegalInput mod entry slots src HeapRel HostedAbiMatches abi input)
    (noSlot : entry ∉ slots)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (small : SmallRun mod oracle entry input)
    (runtime : RuntimeOnly art.artifact.symbolic) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (entryStore art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  refine entry_bounded_with_externals (init := init) (tgt := tgt) art accepted empty
    found kind code repr legal noSlot start resolved row arity bound admissible
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim) small ?_ ?_
  · intro n tr world why failure
    have quiet : ClosedSource.Quiet input.rt.world (Spec.start mod entry input.args input.rt) :=
      ClosedSource.Quiet.mk legal.trace rfl trivial (accepted_start accepted).2
    have stop := ClosedSource.atTime (π := Spec.stickyRcPolicy .bits32) (oracle := oracle)
      decls quiet n
    rw [failure] at stop
    exact stop
  · intro m n r mid order adapted resolution
    have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
      rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolution
    have runtimeN : RuntimeOnly n := by
      obtain ⟨_, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq order.elim
      unfold RuntimeOnly at runtime
      rw [order.output, moduleEq] at runtime
      exact runtime
    intro c trap i s t _ step
    exact growing_of_runtime adapted resolvedN runtimeN step

end FirTalos.Linking.Headroom

namespace FirTalos.Linking

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open Fir.Wasm.Emit.BinaryNames (prepare)
open Headroom
open private compiled_code_entry from FirTalos.HostedVoidEntry

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {code : Linker.Code} {ρ : Nat → Nat}

set_option maxHeartbeats 800000 in
/-- Resource safety of all binary calls on a legal input within the binary
headroom allowance. The small run may use a different source oracle. Runtime
imports rule out external requests for either choice of oracle. -/
theorem runtime_headroom_uncached
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      RoomOperations art h.artifact code ρ rows hosts init) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art tgt mod entry) (binaryModel.Behaves tgt) := by
  intro art legal starts ops input init valid start room tr w ev behavior
  obtain ⟨out, run, matchOut⟩ := behavior
  cases out <;> cases matchOut
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨link, same, tables⟩ := EntryLink.compiled compiled h empty
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  have runtimeH : RuntimeOnly h.artifact.symbolic := same.symm ▸ runtime
  have decls := runtimeH.internal h
  have operations := ops same tables hosts resolved rows decoded d input init valid start
  obtain ⟨_, _, _, found, isCode, repr⟩ := compiled_code_entry h accepted.wide
  have requested := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨live, target, localFn, offset, f, row, params, _⟩ :=
    requested_entry (code := code) (ρ := ρ) compiled d requested link artifact.exported
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rows blocks init
  have startH := binaryHostedInit_related (blocks := blocks) (input := input) (init := init)
    artifact h same d ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have count : init.args.size = f.numParams :=
    args.1.trans ((binary_entry_arity compiled link artifact.exported valid).trans params.symm)
  obtain ⟨bound, _, oracle, host, _, small⟩ := room
  have body := entry_bounded (init := initial) (tgt := tgt) h decls accepted link.empty
    found kind isCode repr valid (by rw [binarySlots_empty empty]; simp) startH resolved row count
    bound host.admissible small runtimeH
  have realRow := offset.symm ▸ row
  have outer := hostedCall_bounded (hosted := h.artifact) resolved localFn realRow count
    (growing_of_runtime h.artifact.adaptedFromSource resolved runtimeH) body
  exact binary_excludes (init := init) (tgt := tgt) compiled d link layout resolved related
    localFn realRow count operations (binarySlots_empty empty) live outer (target.symm ▸ run) tr w ev rfl

end FirTalos.Linking
