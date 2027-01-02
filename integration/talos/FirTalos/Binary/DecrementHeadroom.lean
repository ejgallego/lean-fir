module

public import FirTalos.Binary.DecrementHeadroomImports
public import FirTalos.Binary.DecrementHeadroomPass
public import FirTalos.Binary.DecrementHeadroomTail
public import FirTalos.Binary.RuntimeHeadroomEntry
import all FirTalos.Binary.RuntimeDecrementBridge
import all FirTalos.Binary.HostedInstanceRuns
import all FirTalos.HostedVoidEntry
import all FirTalos.HostedBackend

/-!
# Binary headroom after checked-decrement specialization

Use the source simulation for the original function row. Specialization
can change the import indices and expose a new self-tail call. Transport
the bound first, then select the exported index and link using the rows of
the actual module after both passes.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Emit Fir.Wasm.Symbol Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.RuntimeDecrementBridge FirTalos.Renaming FirTalos.DecrementPass
open private srcFrontBase_eq_pass srcFrontBase_eq_self
  srcFrontBase_func_at requested_entry_at from FirTalos.Binary.RuntimeDecrementBridge
open private no_slots from FirTalos.Binary.HostedInstanceRuns
open private hostedLookupExport_source_fields from FirTalos.HostedBackend
open private compiled_code_entry from FirTalos.HostedVoidEntry

namespace Headroom

private theorem tail_row {m : Mod} {j : Nat} {f : Fir.Wasm.Function}
    (atF : m.functions[j]? = some f) (rewritten : Bool) :
    ∃ g, (tailModule m rewritten).functions[j]? = some g ∧
      g.name = f.name ∧ g.params = f.params ∧ g.results = f.results := by
  cases rewritten
  · exact ⟨f, atF, rfl, rfl, rfl⟩
  · have hdr := TailCall.rewriteFunction_preservesHeader f
    exact ⟨_, by simp [tailModule, Array.getElem?_map, atF], hdr.1, hdr.2.1, hdr.2.2.1⟩

private theorem post_rows {m : Mod} {j : Nat} {f : Fir.Wasm.Function}
    (policy : ResidentLinker.Policy) (rewritten : Bool) (atF : m.functions[j]? = some f) :
    (∃ g, (postBefore policy m rewritten).functions[j]? = some g ∧
      g.name = binaryName f.name ∧ g.params.map Prod.snd = f.params.map Prod.snd ∧ g.results = f.results) ∧
    (∃ g, (postSource policy m rewritten).functions[j]? = some g ∧
      g.params = f.params ∧ g.results = f.results) := by
  obtain ⟨b, row, name, params, results⟩ := srcFrontBase_func_at policy m atF
  have original : BinaryNames.reference m f.name = binaryName f.name :=
    reference_defined (List.mem_map.mpr ⟨f, by simpa using Array.mem_of_getElem? atF, rfl⟩)
  have renamed : (renMod (srcFrontBase policy m) (BinaryNames.reference m)).functions[j]? =
      some (renFun (BinaryNames.reference m) b) := by
    rw [renMod_eq]
    dsimp only
    rw [Array.getElem?_map, row]; rfl
  obtain ⟨g, atG, ng, pg, rg⟩ := tail_row renamed rewritten
  obtain ⟨u, atU, _, pu, ru⟩ := tail_row row rewritten
  have pg' : g.params.map Prod.snd = f.params.map Prod.snd := by
    rw [pg]
    simp [renFun, renLocalBind, Array.map_map, Function.comp_def, params]
  exact ⟨⟨g, atG, by rw [ng]; simp [renFun, name, original], pg', rg.trans results⟩,
    ⟨u, atU, pu.trans params, ru.trans results⟩⟩

private theorem resolve_front {m : Mod} {pre base : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (policy : ResidentLinker.Policy) (rewritten : Bool)
    (adapted : FirTalos.adapt m spelling = .ok pre)
    (adaptedBase : FirTalos.adapt (srcFrontBase policy m) spelling = .ok base)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) :
    ∃ postHosts, resolveHostsIn (.lists CallGuard.strict) (srcFrontBase policy m) = .ok postHosts ∧
      resolveHostsIn (.lists CallGuard.strict) (postSource policy m rewritten) = .ok postHosts := by
  have existsBase : ∃ h, resolveHostsIn (.lists CallGuard.strict) (srcFrontBase policy m) = .ok h := by
    cases active : policy.steps.contains .releases with
    | false =>
      rw [srcFrontBase_eq_self policy m active]
      exact resolveHosts_reuse resolved
    | true =>
      rw [srcFrontBase_eq_pass policy m active] at adaptedBase ⊢
      exact pass_resolves_in (g := id) (fun _ => rfl) adapted adaptedBase resolved
  obtain ⟨h, eq⟩ := existsBase
  refine ⟨h, eq, ?_⟩
  cases rewritten
  · exact eq
  · obtain ⟨res, elim, moduleEq, _⟩ :=
      eliminateDirectSelfCalls_of_valid (valid_of_adapt adaptedBase)
    have same : postSource policy m true = res.module := moduleEq.symm
    rw [same, TailCallRefinement.resolveHostsIn_eliminateDirectSelfCalls _ elim]
    exact eq

/-- The resolver may change at the decrement pass. A second tail pass
keeps it fixed. Both simulations use the original entry store. -/
private theorem front_bounded
    {policy : ResidentLinker.Policy} {rewritten : Bool}
    {m : Mod} {pre post : HostedArtifact} {base : AdaptedModule}
    {hosts next : FirTalos.Concrete.ResolvedHosts}
    {j : Nat} {f : Fir.Wasm.Function} {w w' : Wasm.Function}
    {init : TargetInit} {tgt : TargetOracle}
    (same : pre.symbolic = m)
    (after : post.symbolic = postSource policy m rewritten)
    (adaptedBase : FirTalos.adapt (srcFrontBase policy m) spelling = .ok base)
    (resolved : resolveHostsIn (.lists CallGuard.strict) pre.symbolic = .ok hosts)
    (resolvedBase : resolveHostsIn (.lists CallGuard.strict) (srcFrontBase policy m) = .ok next)
    (atF : pre.symbolic.functions[j]? = some f)
    (row : pre.adapted.wasmModule.funcs[j]? = some w)
    (row' : post.adapted.wasmModule.funcs[j]? = some w')
    (args : init.args.size = f.params.size)
    (tagged : policy.steps.contains .releases = true →
      TaggedKinds id pre.symbolic pre.adapted.wasmModule
        (returnMachine (readInstance pre init) (fun _ a => .goesWrong a.host.runtime.trace)
          pre.adapted.wasmModule hosts.env)
        (entryFrame (entryStore pre init (hostedServices.externals tgt)) w init) f)
    (bound : ∀ i, Bounded (atTime
      (returnMachine (readInstance pre init) (hostedServices.trap tgt) pre.adapted.wasmModule hosts.env)
      (entryFrame (entryStore pre init (hostedServices.externals tgt)) w init) i)) :
    ∀ i, Bounded (atTime
      (returnMachine (readInstance pre init) (hostedServices.trap tgt) post.adapted.wasmModule next.env)
      (entryFrame (entryStore pre init (hostedServices.externals tgt)) w' init) i) := by
  subst m
  obtain ⟨b, atB, _, params, _⟩ := srcFrontBase_func_at policy pre.symbolic atF
  obtain ⟨v, atV, _⟩ := (Linker.rows adaptedBase).row _ _ atB
  have baseBound : ∀ i, Bounded (atTime
      (returnMachine (readInstance pre init) (hostedServices.trap tgt) base.wasmModule next.env)
      (entryFrame (entryStore pre init (hostedServices.externals tgt)) v init) i) := by
    cases active : policy.steps.contains .releases with
    | false =>
      rw [srcFrontBase_eq_self policy pre.symbolic active] at adaptedBase resolvedBase
      cases Except.ok.inj (pre.adaptedFromSource.symm.trans adaptedBase)
      cases Except.ok.inj (resolved.symm.trans resolvedBase)
      cases Option.some.inj (row.symm.trans atV)
      exact bound
    | true =>
      rw [srcFrontBase_eq_pass policy pre.symbolic active] at adaptedBase resolvedBase
      exact decrement_bounded pre.adaptedFromSource adaptedBase resolved resolvedBase
        rfl atF row atV (tagged active) bound
  have adapted := post.adaptedFromSource
  rw [after] at adapted
  cases rewritten with
  | false =>
    have eq : post.adapted = base := Except.ok.inj (adapted.symm.trans adaptedBase)
    rw [eq] at row' ⊢
    cases Option.some.inj (atV.symm.trans row')
    exact baseBound
  | true =>
    exact tailCall_bounded_strict adaptedBase adapted resolvedBase atB atV row'
      (args.trans (congrArg Array.size params.symm)) baseBound

end Headroom

open Headroom

set_option maxHeartbeats 1500000 in
/-- No legal binary run within headroom runs out of memory. The two
adaptations and the tagged-local premise match the front refinement
theorem. This bound covers every regular result signature. -/
theorem runtime_headroom_front
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {d : ResidentPanicReport.Descriptor} {pMod s : Linker.Mod}
    {code : Linker.Code} {ρLoc : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (install : ResidentPanicReport.installFunctions
      { capacity := floorReportBytes }
      (BinaryNames.prepare artifact.artifact.source) = .ok (pMod, d))
    (front : Linker.Front (Linker.artifactFrontPolicy artifact.artifact entries) pMod s)
    (shape : ∀ f ∈ s.functions, Linker.Free f.name →
      code (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ artifact.artifact.linked.functions, g.name = f.name) →
        ∃ g ∈ artifact.artifact.linked.functions, Linker.Placed code ρLoc f g))
    (falls : ∀ op,
      (∃ i ∈ (Linker.frontUserBase (Linker.artifactFrontPolicy artifact.artifact entries) pMod
        (BinaryNames.prepare artifact.artifact.source)).imports, i.key = .runtime op) →
      Linker.Falls (code (.runtime op)) ∧ code (.runtime op) ≠ [])
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let policy := Linker.artifactFrontPolicy art entries
    let srcBase := srcFrontBase policy art.source
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∃ aBase, FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok aBase) →
    (∀ rewritten : Bool,
      ∃ a, FirTalos.adapt (postSource policy art.source rewritten) spelling = .ok a) →
    (policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          TaggedKinds id h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    (∀ (rewritten : Bool) (hosted : HostedArtifact) (hosts : FirTalos.Concrete.ResolvedHosts),
      hosted.symbolic = postSource policy art.source rewritten →
      Renaming.Tables hosted.symbolic (postBefore policy art.source rewritten) (BinaryNames.reference art.source) →
      resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
      ∀ input init, legal artifact.abi input → starts input init →
      RoomOperationsAt (postBefore policy art.source rewritten) art hosted code ρLoc rows hosts init) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art src tgt mod entry) (binaryModel.Behaves tgt) := by
  intro art policy base legal starts adaptBase adaptPost tagged operations
  obtain ⟨compiled, bytes⟩ :=
    Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled
  obtain ⟨link, same, _⟩ := EntryLink.compiled compiled h empty
  have valid : Fir.Wasm.validateModule art.source = .ok () := by
    rw [← same]
    exact valid_of_adapt h.artifact.adaptedFromSource
  obtain ⟨low, hLow, _, sep⟩ := compiled_separate compiled
  have eq : low = art.source := Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source compiled))
  subst low
  obtain ⟨_, _, _, rtP⟩ :=
    Linker.installed_of_runtimeOnly (Linker.prepare_runtimeOnly runtime) install
  obtain ⟨before, choice, _, _, layout⟩ :=
    Linker.layout_of_runtime_front_shape compiled empty runtime install front shape falls
  have rename : Linker.frontUserBase policy pMod (BinaryNames.prepare art.source) =
      renMod base (BinaryNames.reference art.source) := by
    rw [Renaming.prepare_eq]
    exact frontUserBase_eq_renMod_srcFrontBase rtP runtime sep valid
  rw [rename] at choice
  obtain ⟨rewritten, rfl⟩ : ∃ rewritten, before = postBefore policy art.source rewritten := by
    rcases choice with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  obtain ⟨aBase, baseOk⟩ := adaptBase
  obtain ⟨aPost, postOk⟩ := adaptPost rewritten
  let post : HostedArtifact := ⟨postSource policy art.source rewritten, aPost, postOk⟩
  have sepBase := separate_srcFrontBase (policy := policy) runtime sep valid
  have rtBase := srcFrontBase_runtimeOnly (policy := policy) runtime
  have rowsPost : Linker.Rows (postBefore policy art.source rewritten) post.adapted.wasmModule :=
    rows_postFront_of_src rtBase sepBase baseOk rewritten postOk
  have tables : Renaming.Tables post.symbolic (postBefore policy art.source rewritten)
      (BinaryNames.reference art.source) :=
    tables_postFront sepBase (valid_of_adapt baseOk) rewritten
  have rtPost : RuntimeOnly post.symbolic :=
    postSource_runtimeOnly (policy := policy) (rewritten := rewritten) runtime
  have rtPre : RuntimeOnly h.artifact.symbolic := same.symm ▸ runtime
  obtain ⟨frontier, resolved⟩ :=
    HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, strict⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolved
  have adapted := h.artifact.adaptedFromSource
  rw [same] at adapted resolved
  obtain ⟨next, resBase, resPost⟩ := resolve_front policy rewritten adapted baseOk resolved
  have metadata := postSource_metadata (policy := policy) (m := art.source) (rewritten := rewritten)
  have dispatch : closureDispatch h.artifact.symbolic = closureDispatch post.symbolic := by
    rw [same]
    exact metadata.2.1.symm
  have descriptors : closureDescriptors h.artifact.symbolic = closureDescriptors post.symbolic := by
    rw [same]
    exact metadata.2.2.symm
  obtain ⟨rows, decoded, dec⟩ := compileBinaryArtifact_decodes compiled
  have requested := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨_, _, atF, _, _, named⟩ := hostedLookupExport_source_fields h.exported
  have atSrc := atF
  rw [same] at atSrc
  obtain ⟨atBefore, atPost⟩ := post_rows policy rewritten atSrc
  rw [named] at atBefore
  obtain ⟨kept, target, localFn, offset, w', row', params', _⟩ :=
    requested_entry_at (hosted := post) (code := code) (ρ := ρLoc)
      (symFn := h.exportSymbol.symbolicFunction) compiled dec requested rowsPost
      atBefore atPost artifact.exported
  obtain ⟨_, _, _, _, w, row, params, _⟩ :=
    requested_entry (code := code) (ρ := ρLoc) compiled dec requested link artifact.exported
  obtain ⟨_, _, _, found, isCode, repr⟩ := compiled_code_entry h accepted
  intro input init ok start room tr world ev behavior
  obtain ⟨out, run, matchOut⟩ := behavior
  cases out <;> cases matchOut
  have ops := operations rewritten post next rfl tables resPost rows decoded dec input init ok start
  have original := start
  obtain ⟨worldEq, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rows blocks init
  have blockStart : RelatedStart (BinaryBlocks art blocks) artifact input init :=
    ⟨worldEq, am, ⟨related, state.caches, state.host⟩, args⟩
  have hostStart := binaryHostedInit_related (blocks := blocks) (input := input) (init := init)
    artifact h same dec blockStart
  have arity := args.1.trans (binary_entry_arity compiled link artifact.exported ok)
  obtain ⟨bound, small⟩ := room
  have body := entry_bounded (init := initial) (tgt := tgt) h (rtPre.internal h)
    accepted link.empty found (.inl regular) isCode repr ok
    (by rw [binarySlots_empty empty]; simp) hostStart strict row
    (arity.trans params.symm) bound small rtPre
  have transformed := front_bounded (pre := h.artifact) (post := post)
    (policy := policy) (rewritten := rewritten) (init := initial) (tgt := tgt)
    same rfl baseOk strict resBase atF row row' arity
    (fun active => tagged active hosts strict rows decoded dec input init ok original
      blocks blockStart _ _ atF row) body
  have realRow := offset.symm ▸ row'
  have count := arity.trans params'.symm
  have outer := hostedCall_bounded (hosted := post) resPost localFn realRow count
    (growing_of_runtime post.adaptedFromSource resPost rtPost) transformed
  exact binary_excludes_at (origin := h.artifact) (hosted := post) (init := init) (tgt := tgt)
    compiled dec rowsPost layout resPost related
    (no_slots link) dispatch descriptors localFn realRow count ops
    (binarySlots_empty empty) kept outer (target.symm ▸ run) tr world ev rfl

end FirTalos.Linking
