import FirTalos.Binary.RuntimeHeadroomTail
import FirTalos.Binary.RuntimeHeadroomGrowth
import FirTalos.Binary.RuntimeHeadroomStore
import FirTalos.HostedVoidEntry

/-!
# Headroom for an initialized regular entry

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

open private routed_artN_facts routed_artN_cacheRows routed_artN_instanceImage
  routed_openStepObligations from FirTalos.HostedProtocolCold
open private regular_row from FirTalos.HostedProtocolRegular

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
  {hosts : FirTalos.Concrete.ResolvedHosts} {input : SourceInput}
  {init : TargetInit} {src oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- The initial offset can be smaller than the hosted heap base. In that
case a zero reservation still fits and bounds the actual start. -/
theorem reserve_of_base
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) :
    ∃ extra, WithinReserve extra init.state.mem input.rt ∧
      heapBase + floorBytes + extra < wordModulus := by
  obtain ⟨base, fits, cursor⟩ := bound
  have h : heapBase + floorBytes < wordModulus := by decide
  refine ⟨base - heapBase, ?_, by omega⟩
  unfold WithinReserve
  omega

set_option maxHeartbeats 1200000 in
theorem entry_bounded {postFn : Wasm.Function}
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (decls : InternalDecls mod)
    (accepted : Accepted mod entry)
    (empty : art.artifact.symbolic.initializers = #[])
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (legal : LegalInput mod entry slots src HeapRel HostedAbiMatches abi input)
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
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ :=
    adapt_routed_of_compiled art (accepted_start accepted).1 m n order.lowered order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  have uncached := CacheArity.regular_not_cached mod entry (accepted_start accepted).1 found regular
  obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
    regular_row art order adapted accepted uncached found code
  obtain ⟨_, tables, _, _, _, storeEq, cacheEq, _⟩ :=
    routed_artN_facts (reuse := .lists CallGuard.strict) art order layout adapted init
      (hostedServices.externals tgt)
  have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
    rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolved
  obtain ⟨world, am, rel, args⟩ := start
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have noSlots : cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq art.compiled, empty]
  have cache := rowsN.withSlotPolicy (by simp [noSlots])
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel true (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  let frame := GeneralFrameV2 mod before (cachedDeclarationNames mod.program) none
  have initialSimState : Nonempty (SimStateRel mod entry before
      (ClosureTables.ofModule before.symbolic) hosts hostedServices oracle tgt
      (cachedDeclarationNames mod.program) none frame True input init am
      (entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init)
      (.lists CallGuard.strict)) := by
    by_cases hVoid : ty = .void
    · subst ty
      exact mkInitialSimState_of_void_row (reuse := .lists CallGuard.strict)
        (art := before) (hosts := hosts) (services := hostedServices)
        (oracle := oracle) (tgt := tgt) (CustomFrame := frame) (budgetGuard := True)
        accepted found regular code repr mem lowered translated rfl
        legal.trace legal.args legal.owned world relN args cache imageN
    · exact mkInitialSimState_of_row (reuse := .lists CallGuard.strict)
        (art := before) (hosts := hosts) (services := hostedServices)
        (oracle := oracle) (tgt := tgt) (CustomFrame := frame) (budgetGuard := True)
        accepted found regular code repr hVoid mem lowered translated rfl
        legal.trace legal.args legal.owned world relN args cache imageN
  obtain ⟨st⟩ := initialSimState
  let steps := routed_openStepObligations (reuse := .lists CallGuard.strict) (budgetGuard := True)
    (init := init) (am0 := am) (entryFn := f) (tgt := tgt)
    art order order.lowered order.valid layout adapted accepted admissible resolvedN
    legal.args legal.owned (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
    (fun _ req _ _ _ _ _ wf => (decls.no_request req wf).elim)
  obtain ⟨extra, budget, room⟩ := reserve_of_base (init := init) (input := input) bound
  have runtimeN : RuntimeOnly n := by
    obtain ⟨_, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq order.elim
    unfold RuntimeOnly at runtime
    rw [order.output, moduleEq] at runtime
    exact runtime
  have beforeBound := fun i => cursor_bound decls accepted admissible resolvedN legal.trace
    legal.args legal.owned steps (growing_of_runtime adapted resolvedN runtimeN) budget room small i st
  change ∀ i, Bounded (GenericTargetMachine.atTime
    (returnMachine (readInstance before init) (hostedServices.trap tgt) mid.wasmModule hosts.env)
    (entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init) i) at beforeBound
  rw [cacheEq, storeEq, initializeInstance_empty empty] at beforeBound
  have post : AdaptedLayout r.module Fir.Wasm.Symbol.spelling art.artifact.adapted := by
    rw [← order.output]
    exact layout_of_adapt art.artifact.adaptedFromSource
  have rowsLayout := layout_of_adapt adapted
  have align := adapt_eliminateDirectSelfCalls_of_layout order.elim rowsLayout post
  have index := (List.getElem?_eq_some_iff.mp selected).1
  rw [align.funcsLengthSrc] at index
  have fn := Array.getElem?_eq_getElem index
  obtain ⟨_, _, old, new, params, _, _, ar, _⟩ := align.funcAligned _ _ fn
  cases Option.some.inj (old.symm.trans selected)
  cases Option.some.inj (new.symm.trans row)
  have sound : HostAritySound mid.wasmModule hosts.env :=
    resolvedHosts_aritySound_of_imports (Tables.of_adapt adapted).imports resolvedN
  have length : (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length =
      n.functions[art.exportSymbol.sourceIndex].params.size := by
    simp only [List.length_map, Array.length_toList, ← ar, params]
    exact arity
  exact tail_bounded order.elim rowsLayout post fn old new hosts.env sound _ tgt _ init length beforeBound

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
theorem runtime_headroom
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (regular : (mod.metaOf entry).initClass = .regular) :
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
  obtain ⟨_, _, _, found, isCode, repr⟩ := compiled_code_entry h accepted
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
    found regular isCode repr valid startH resolved row count bound host.admissible small runtimeH
  have realRow := offset.symm ▸ row
  have outer := hostedCall_bounded (hosted := h.artifact) resolved localFn realRow count
    (growing_of_runtime h.artifact.adaptedFromSource resolved runtimeH) body
  exact binary_excludes (init := init) (tgt := tgt) compiled d link layout resolved related
    localFn realRow count operations (binarySlots_empty empty) live outer (target.symm ▸ run) tr w ev rfl

end FirTalos.Linking
