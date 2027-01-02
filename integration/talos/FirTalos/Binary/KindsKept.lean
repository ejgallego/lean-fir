module

public import FirTalos.Binary.SlotsWarm
public import FirTalos.Binary.CompiledAbi
public import FirTalos.Binary.BinaryNamesProgram
import all Fir.Wasm.Emit.CachedExport

/-!
# A kept constant has the same kind on both sides

The warm start asks that a live global of the hosted module starts with the value at its place in the binary. The hosted
module has the constants of the source and no other globals, so its globals are the flags and the values of the
constants, and they start at zero: the flag at the zero of `uint32` and the value at the zero of the result kind of the
constant. The binary has the same for the constants that the linker keeps, under their prepared names. The linker keeps
the header of every function of the source (`linked_type`), so the two kinds are the same (`compiled_function_results`),
and the premise on the globals holds for every compiled binary (`compiled_hosted_globals`).

On the hosted side the hypothesis is `ConstantsKept`: each constant that the linker keeps is a function of the source, and
the hosted module has a function with that name and the same results. Export routing keeps the header of each old name
(`ConstantsKept.of_route`). A constant that the linker drops is not asked for, since it can be an import that is called in
dead code only. When all imports of the source are runtime operations, every constant is a function
(`runtime_constants_defined`).

The last section states closed calls and headroom on a warm instance with this premise discharged.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledTransport FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (FloorLinked valid_declarations compiled_valid compiled_slot_constant initial_cache_global)
open Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Symbol (binaryName)
open private functionShape from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (functionShapeAt)

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
  {dsc : ResidentPanicReport.Descriptor} {code : Linker.Code} {ρ : Nat → Nat}

/-! ## The kind of a kept constant -/

/-- **The linker keeps the results of every function of the source.** A function of the binary with the prepared name of a
function of the source has its results. -/
theorem compiled_function_results (success : compileBinaryArtifact program entries = .ok art)
    (valid : validateModule art.linked = .ok ()) {f g : Fir.Wasm.Function} (hf : f ∈ art.source.functions)
    (hg : g ∈ art.linked.functions) (named : g.name = reference art.source f.name) : g.results = f.results := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  obtain ⟨k, inside, atF⟩ := Array.mem_iff_getElem.mp hf
  obtain ⟨p, atP, pName, _, pResults⟩ := Binary.CompiledAbi.prepare_at (m := art.source) (f := f)
    (by rw [← atF]; exact Array.getElem?_eq_getElem inside)
  have listed : f.name ∈ art.source.functions.toList.map Function.name :=
    List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr hf, rfl⟩
  have ref : reference art.source f.name = binaryName f.name := by
    simp only [BinaryNames.reference, listed, ↓reduceIte]
  have apart := binaryName_ne_replaced f.name
  have header := Binary.CompiledAbi.linked_type rfl rfl link valid (Array.mem_of_getElem? atP) hg
    (named.trans (ref.trans pName.symm)) (pName ▸ apart.1) (pName ▸ apart.2)
  exact header.results.trans pResults

/-- What the warm start needs of the constants on the two sides. Each constant that the linker keeps is a function of
the source, and the hosted module has a function with that name and the same results. A constant that the linker drops
is not asked for: it can be an import that is called in dead code only. Export routing keeps the header of each old
name (`ConstantsKept.of_route`). -/
def ConstantsKept (art : BinaryArtifact) (hosted : HostedArtifact) : Prop :=
  ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, ∃ h ∈ hosted.symbolic.functions,
    f.name = n ∧ h.name = n ∧ h.results = f.results

/-- **Every constant of a source whose imports are runtime operations is one of its functions.** Validation gives each
constant a signature, and no import declares a name. -/
theorem runtime_constants_defined (success : compileBinaryArtifact program entries = .ok art)
    (runtime : RuntimeOnly art.source) :
    ∀ n ∈ art.source.initializers, ∃ f ∈ art.source.functions, f.name = n := by
  intro n mem
  obtain ⟨s, sig⟩ := FirTalos.Renaming.initializers_known (compiled_valid success).1 n (Array.mem_toList_iff.mpr mem)
  simp only [Module.callSignature?] at sig
  cases imported : art.source.imports.find? (·.declaration? == some n) with
  | some i =>
    obtain ⟨op, key⟩ := runtime i (Array.mem_of_find?_eq_some imported)
    have declares := Array.find?_some imported
    simp [Import.declaration?, key] at declares
  | none =>
    rw [imported] at sig
    cases found : art.source.functions.find? (·.name == n) with
    | none => simp [found] at sig
    | some f => exact ⟨f, Array.mem_of_find?_eq_some found, by simpa using Array.find?_some found⟩

/-- The same for the slots of the binary: they are constants of the source. -/
theorem runtime_slots_defined (success : compileBinaryArtifact program entries = .ok art)
    (runtime : RuntimeOnly art.source) : ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n := by
  intro n slot
  have declared := binarySlots_declared slot
  rw [valid_declarations (compiled_valid success).1] at declared
  exact runtime_constants_defined success runtime n (Array.mem_toList_iff.mp declared)

/-- A hosted module that is the source keeps the constants, when the kept ones are functions. -/
theorem ConstantsKept.same {hosted : HostedArtifact} (same : hosted.symbolic = art.source)
    (defined : ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n) : ConstantsKept art hosted :=
  fun n mem => by
    obtain ⟨f, hf, named⟩ := defined n mem
    exact ⟨f, hf, f, same ▸ hf, named, named, rfl⟩

/-- The same when each function of the source is at its index in the hosted module with its header. -/
theorem ConstantsKept.of_headers {hosted : HostedArtifact}
    (defined : ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n)
    (headers : ∀ (i : Nat) (f : Fir.Wasm.Function), art.source.functions[i]? = some f →
      ∃ h, hosted.symbolic.functions[i]? = some h ∧ Binary.CompiledAbi.SameHeader f h) : ConstantsKept art hosted :=
  fun n mem => by
    obtain ⟨f, hf, named⟩ := defined n mem
    obtain ⟨i, inside, at_⟩ := Array.mem_iff_getElem.mp hf
    obtain ⟨h, atH, header⟩ := headers i f (by rw [← at_]; exact Array.getElem?_eq_getElem inside)
    exact ⟨f, hf, h, Array.mem_of_getElem? atH, named, header.name.trans named, header.results⟩

/-- **A hosted module that is the routed source keeps the constants**, when the kept ones are functions. Export routing
keeps the name, the parameters and the results of the function at each index of the source
(`route_preserves_functionShape`). -/
theorem ConstantsKept.of_route {hosted : HostedArtifact} {names : Array Name}
    (routed : CachedExport.route art.source names = .ok hosted.symbolic)
    (defined : ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n) : ConstantsKept art hosted := by
  refine .of_headers defined fun i f at_ => ?_
  obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp at_
  have shape := CachedExport.route_preserves_functionShape art.source names i hosted.symbolic routed inside
  unfold functionShapeAt at shape
  rw [at_] at shape
  cases found : hosted.symbolic.functions[i]? with
  | none => simp [found] at shape
  | some h =>
    simp only [found, Option.map_some, Option.some.injEq, functionShape, Prod.mk.injEq] at shape
    exact ⟨h, rfl, shape.1, shape.2.1, shape.2.2⟩

/-- The routed source of a binary whose imports are runtime operations keeps the constants. -/
theorem ConstantsKept.of_runtime_route {hosted : HostedArtifact} {names : Array Name}
    (success : compileBinaryArtifact program entries = .ok art) (runtime : RuntimeOnly art.source)
    (routed : CachedExport.route art.source names = .ok hosted.symbolic) : ConstantsKept art hosted :=
  .of_route routed (runtime_slots_defined success runtime)

/-- **A live global of the hosted module starts with the value at its place in every compiled binary.** The hosted
module has the constants of the source and no other globals. A constant that the linker keeps has its flag and its
value at the globals of its slot, the flag starts at 0 on both sides, and the value at the zero of the result kind,
which is the same kind on both sides (`compiled_function_results`). -/
theorem compiled_hosted_globals {hosted : HostedArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted) (before : Fir.Wasm.Module) :
    let T := Linker.table before art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    ∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v := by
  intro T gs i v alive at_
  have validH := FirTalos.Correctness.adapt_source_valid hosted.adaptedFromSource
  have places := compiled_slotPlaces success linked before
  have gsEq : gs = hosted.symbolic.cacheGlobalKinds.toList.map zeroValue := by
    obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    show (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals = _
    rw [layout]
    simp [Wasm.Module.initialStore, globalDecls, bare]
  rw [gsEq, List.getElem?_map, Array.getElem?_toList] at at_
  have ltK : i < hosted.symbolic.cacheGlobalKinds.size := by
    cases found : hosted.symbolic.cacheGlobalKinds[i]? with
    | none => rw [found] at at_; cases at_
    | some _ => exact (Array.getElem?_eq_some_iff.mp found).1
  rw [cacheGlobalKinds_size validH, same] at ltK
  have inside : i / 2 < art.source.initializers.toList.length := by
    rw [Array.length_toList]
    omega
  obtain ⟨p, atP, gp⟩ := places.lane alive inside
  have atS : art.source.initializers[i / 2]? = some art.source.initializers.toList[i / 2] := by
    rw [← Array.getElem?_toList]
    exact List.getElem?_eq_getElem inside
  generalize art.source.initializers.toList[i / 2] = name at atP atS
  obtain ⟨kindH, sigH, flagH, valueH⟩ :=
    (FirTalos.Concrete.lazyCacheValidatorSound validH).layout.slot (same ▸ atS)
  obtain ⟨kindB, sigB, flagB, valueB⟩ :=
    (FirTalos.Concrete.lazyCacheValidatorSound d.valid).layout.slot (compiled_slot_constant success atP)
  show ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v
  rw [gp]
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · rw [show 2 * (i / 2) = i by omega] at flagH
    rw [flagH] at at_
    rw [even, Nat.add_zero, initial_cache_global _ _ flagB]
    exact at_
  · rw [show 2 * (i / 2) + 1 = i by omega] at valueH
    rw [valueH] at at_
    rw [odd, initial_cache_global _ _ valueB]
    -- The two kinds are the first result of one function of the source.
    obtain ⟨f, hf, h, hh, fName, hName, results⟩ :=
      constants name (List.mem_of_getElem? atP)
    rw [← hName, FirTalos.Renaming.signature_defined validH hh] at sigH
    have sigB' := sigB
    simp only [Module.callSignature?, d.closed] at sigB'
    cases found : art.linked.functions.find? (·.name == reference art.source name) with
    | none => simp [found] at sigB'
    | some g =>
      have named : g.name = reference art.source f.name := by
        rw [fName]
        simpa using Array.find?_some found
      have kept := compiled_function_results success d.valid hf (Array.mem_of_find?_eq_some found) named
      simp only [found, Array.find?_empty, Option.map_some, Option.bind_some, Function.signature, kept] at sigB'
      simp only [Option.bind_some, Function.signature, results] at sigH
      rw [sigB'] at sigH
      cases sigH
      exact at_

/-! ## Closed calls and headroom on a warm instance, with the globals discharged -/

/-- **Closed calls on a warm instance of every compiled binary, with the start of the globals proved.**
`compiled_binaryArtifactRefines_of_hosted_warm` without its premise on the globals: `constants` gives it
(`compiled_hosted_globals`). What is left is the operations of the hosted module (`InstanceOperations`) and the
simulation of the hosted instance. -/
theorem compiled_binaryArtifactRefines_warm {mod : Fir.LeanIR.Spec.Module}
    {before : Fir.Wasm.Module}
    {src : Fir.LeanIR.Spec.ExternalOracle .bits32} {entry : Name} {hosted : HostedArtifact} {sym : HostedExport}
    {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (link : InstanceLinkAt before artifact.artifact entry hosted sym)
    (layout : Linker.Layout before artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ)
    (same : hosted.symbolic.initializers = artifact.artifact.source.initializers)
    (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept artifact.artifact hosted)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      InstanceOperationsAt before art hosted code ρ rows hosts tgt init) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial b →
        ∃ u, source input u ∧ (ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  exact compiled_binaryArtifactRefines_of_hosted_warm artifact link layout linked same bare resolved
    (fun _ _ d => compiled_hosted_globals compiled d linked same bare constants before) ops simulation

namespace Headroom

/-- **A bounded run of the warm hosted instance excludes exhaustion of every compiled binary, with the start of the
globals proved.** `compiled_binary_excludes_warm` without its premise on the globals. What is left is the operations
with room (`RoomOperationsWarmAt`) and the bound on the run of the hosted instance. -/
theorem compiled_binary_excludes_warm_kept {hosted : HostedArtifact} {sym : HostedExport} {entry : Name}
    {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {tgt : TargetOracle} {init : TargetInit}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {blocks : ReleasedBlockIndex} {heap : Fir.LeanIR.Spec.Heap .bits32} {am : AddrMap}
    {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLinkAt before art entry hosted sym)
    (layout : Linker.Layout before art.linked code ρ)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[sym.functionIndex]? = none)
    (row : hosted.adapted.wasmModule.funcs[sym.functionIndex -
      hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    (ops : RoomOperationsWarmAt before art hosted code ρ rows hosts init) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    T.kept sym.functionIndex →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall sym.functionIndex initial init) i)) →
    binaryRuns tgt art (T.func sym.functionIndex) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro m T input initial kept
  exact compiled_binary_excludes_warm (init := init) (tgt := tgt) compiled d link layout linked same bare resolved related
    localFn row args ready ops kept
    (compiled_hosted_globals compiled d linked same bare constants before)

end Headroom

/-! ## The link at a routed module -/

/-- **The link at the routed prepared module.** `R` is the prepared source after export routing, and the hosted module
has its rows. Routing keeps the header of the function at each index of the prepared source
(`route_preserves_functionShape`), and the names of `R` are distinct, so the row of the selected export in `R` is the
entry of the prepared source with the same parameters. `defined` says that the entry is a function of the source. -/
theorem InstanceLinkAt.of_route {hosted : HostedArtifact} {sym : HostedExport} {entry : Name}
    {R : Fir.Wasm.Module} {names : Array Name}
    (routed : CachedExport.route (prepare art.source) names = .ok R)
    (rows : Linker.Rows R hosted.adapted.wasmModule)
    (selected : ∃ name abi, hostedLookupExport hosted name = some (sym, abi))
    (row : ∃ f, R.functions[sym.sourceIndex]? = some f ∧
      f.name = binaryName entry ∧ f.params.map Prod.snd = sym.symbolicFunction.params.map Prod.snd ∧
      f.results = sym.symbolicFunction.results)
    (defined : entry ∈ art.source.functions.toList.map Function.name) :
    InstanceLinkAt R art entry hosted sym := by
  obtain ⟨f, atF, fName, fParams, fResults⟩ := row
  obtain ⟨f0, mem0, name0⟩ := List.mem_map.mp defined
  obtain ⟨k, inside, atK⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem0)
  obtain ⟨g, atG, gName, _, _⟩ := Binary.CompiledAbi.prepare_at (m := art.source) (f := f0)
    (by rw [← atK]; exact Array.getElem?_eq_getElem inside)
  have below : k < (prepare art.source).functions.size := (Array.getElem?_eq_some_iff.mp atG).1
  have shape := CachedExport.route_preserves_functionShape _ names k R routed below
  unfold functionShapeAt at shape
  rw [atG] at shape
  cases found : R.functions[k]? with
  | none => simp [found] at shape
  | some h =>
    simp only [found, Option.map_some, Option.some.injEq, functionShape, Prod.mk.injEq] at shape
    have unique := (List.nodup_append.mp (FirTalos.Concrete.declarationNames_nodup_of_validateModule rows.valid)).2.1
    have eq : h = f := List.inj_on_of_nodup_map unique (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? atF)) (by rw [shape.1, gName, name0, fName])
    subst eq
    exact ⟨rows, selected, ⟨h, atF, fName, fParams, fResults⟩, g, Array.mem_of_getElem? atG, by rw [gName, name0],
      by rw [← congrArg (Array.map Prod.snd) shape.2.1, fParams]⟩

end FirTalos.Linking
