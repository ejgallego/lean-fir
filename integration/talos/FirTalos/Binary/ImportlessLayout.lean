module

public import FirTalos.Binary.HostedInstanceRuns
public import FirTalos.Binary.ImportlessCaches
public import FirTalos.HostedProtocolLazy
public import Fir.Compiler.CacheArity
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.TailCall
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.HostedScalarModule

/-!
# Linking programs with internal calls

When the program before linking has no imports, every call that the
adapter accepts resolves to another definition. This rules out runtime
decrements and the need for any operation implementations, while still
permitting calls between functions and recursive control flow.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Wasm (CallTarget Function)
open FirTalos.Binary FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompiledAbi
open FirTalos.HostedSteps (boundOk)
open private route_empty from FirTalos.HostedScalarModule
open private boundsFunctions_all_helper from FirTalos.Binary.BinaryPureBridge
open private installPanic_of_no_panic from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall)

theorem prepared_free {m : Mod} {f : Fn} (mem : f ∈ (BinaryNames.prepare m).functions) :
    Free f.name := by
  have names : f.name ∈ (BinaryNames.prepare m).functions.toList.map Fir.Wasm.Function.name :=
    List.mem_map.mpr ⟨f, by simpa using mem, rfl⟩
  rw [BinaryNames.prepare_definitions] at names
  obtain ⟨n, _, eq⟩ := List.mem_map.mp names
  rw [← eq]
  obtain ⟨a, b⟩ := CompiledDecode.binaryName_ne_replaced n
  refine ⟨a, b, fun g inside same => CompiledEntry.binaryName_not_helper n ?_⟩
  rw [← same]
  exact boundsFunctions_all_helper g inside

private theorem no_runtime (p : List Ins)
    (internal : ∀ op, CallTarget.runtime op ∉ targets p) : NoRuntimeCall p := by
  cases p with
  | nil => exact fun i h => nomatch h
  | cons i p =>
    rw [targets] at internal
    have tail := no_runtime p fun op mem => internal op (List.mem_append_right _ mem)
    have head : ∀ op, CallTarget.runtime op ∉ targetsOne i :=
      fun op mem => internal op (List.mem_append_left _ mem)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | rest
    · cases j with
      | call t =>
        cases t with
        | declaration => simp [NoRuntimeCallInst]
        | runtime op => exact (head op (by simp [targetsOne])).elim
      | block _ b | loop _ b =>
        simp only [NoRuntimeCallInst]
        exact no_runtime b (by simpa only [targetsOne] using head)
      | ifElse a b =>
        rw [targetsOne] at head
        simp only [NoRuntimeCallInst]
        exact ⟨no_runtime a fun op hm => head op (List.mem_append_left _ hm),
          no_runtime b fun op hm => head op (List.mem_append_right _ hm)⟩
      | _ => simp [NoRuntimeCallInst]
    · exact tail _ rest
termination_by sizeOf p

theorem Rows.noRuntime {m : Mod} {w : Wasm.Module} (rows : Rows m w)
    (bare : m.imports = #[]) {f : Fn} (mem : f ∈ m.functions) : NoRuntimeCall f.body := by
  obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem mem
  obtain ⟨_, _, compiled⟩ := rows.row _ _ (Array.getElem?_eq_getElem lt)
  unfold function at compiled
  obtain ⟨p, code, _⟩ := bind_ok compiled
  apply no_runtime
  intro op hit
  obtain ⟨k, index⟩ := targets_found _ [] p code _ hit
  obtain ⟨_, _, wrong, _⟩ := defined_target index (by simp [bare])
  cases wrong

private theorem installed {m p : Mod} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config} (bare : m.imports = #[])
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    p.initializers = m.initializers ∧ ∀ f ∈ m.functions, f ∈ p.functions := by
  have same : installPanic m = .ok m :=
    installPanic_of_no_panic (by simp [bare])
  unfold ResidentPanicReport.installFunctions at ok
  rw [same] at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := CompiledAbi.output_same (by assumption)
  cases ‹(Except.ok m : Except ResidentPanicReport.Error _) = .ok _›
  exact ⟨rfl, fun f mem => Array.mem_append_left _ mem⟩

private theorem tail_fixed {f g : Fn} (k : Kept keep f g) (stable : TailStable f) :
    (TailCall.rewriteFunction g).1 = g := by
  have h : containsDirectSelfTailCall g g.body = false := by
    rw [k.body, subst_keep, HelperStays.tail_congr k.name k.results]
    exact stable
  simp [TailCall.rewriteFunction, h]

/-- The module that the front routes its input to. Routing is a function, so there is one. -/
def RoutedOf (policy : ResidentLinker.Policy) (p routed : Mod) : Prop :=
  match policy.publicExports with
  | none => routed = p
  | some exports => CachedExport.route p exports = .ok routed

theorem RoutedOf.unique {policy : ResidentLinker.Policy} {p a b : Mod} (ha : RoutedOf policy p a)
    (hb : RoutedOf policy p b) : a = b := by
  unfold RoutedOf at ha hb
  cases pub : policy.publicExports with
  | none => rw [pub] at ha hb; exact ha.trans hb.symm
  | some exports => rw [pub] at ha hb; exact Except.ok.inj (ha.symm.trans hb)

theorem RoutedOf.of_empty {policy : ResidentLinker.Policy} {p routed : Mod}
    (h : RoutedOf policy p routed) (empty : p.initializers = #[]) : routed = p := by
  unfold RoutedOf at h
  cases pub : policy.publicExports with
  | none => simpa only [pub] using h
  | some exports =>
    rw [pub] at h
    exact Except.ok.inj (h.symm.trans (route_empty empty exports))

/-- Every tail-stable function of the routed module whose refined copy is unchanged by
checked-decrement specialization survives the front end up to `Kept keep`. -/
theorem Front.routed_unchanged {policy : ResidentLinker.Policy} {p s : Mod} (front : Front policy p s) :
    ∃ routed, RoutedOf policy p routed ∧ ∀ f ∈ routed.functions, TailStable f →
      ResidentRelease.specializeCheckedDecrementFunction
          (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f) =
        ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f →
      ∃ g ∈ s.functions, Kept keep f g := by
  obtain ⟨routed, route, tail, _⟩ := front
  refine ⟨routed, route, fun f mem stable unchanged => ?_⟩
  suffices h : ∃ g ∈ (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed).functions,
      Kept keep f g by
    obtain ⟨g, atG, kept⟩ := h
    rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
    · exact ⟨g, atG, kept⟩
    · exact ⟨_, Array.mem_map.mpr ⟨g, atG, rfl⟩, by rw [tail_fixed kept stable]; exact kept⟩
  have base : ∃ g ∈ (typed policy routed).functions, Kept keep f g :=
    ⟨_, Array.mem_map.mpr ⟨f, mem, rfl⟩, refineLocals_keeps _ f⟩
  split
  · have gAt : ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f ∈
        (typed policy routed).functions := Array.mem_map.mpr ⟨f, mem, rfl⟩
    exact ⟨_, Array.mem_map.mpr ⟨_, gAt, unchanged⟩, refineLocals_keeps _ f⟩
  · exact base

theorem compiled_link {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art) :
    let m := BinaryNames.prepare art.source
    let policy := ResidentLinker.closedApplicationAvailablePolicy m (entries.map binaryName)
    ∃ d, ResidentPanicReport.link { capacity := floorReportBytes } policy m = .ok (art.linked, d) := by
  unfold compileBinaryArtifact at ok
  obtain ⟨m, _, ok⟩ := boundOk ok
  dsimp only at ok
  obtain ⟨⟨linked, d⟩, link, ok⟩ := boundOk ok
  refine ⟨d, ?_⟩
  dsimp only at ok
  peel ok
  cases ok
  exact mapError_ok link

/-- With no imported calls or lazy slots, the linker supplies the entire
layout. The compiler ensures that the instructions are supported and
that the second tail pass is inert. Pruning need only preserve retained functions. -/
theorem compiled_importless_layout {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {w : Wasm.Module}
    (ok : compileBinaryArtifact p entries = .ok art)
    (rows : Rows (BinaryNames.prepare art.source) w)
    (empty : art.source.initializers = #[])
    (bare : art.source.imports = #[]) :
    ∃ c ρ, Layout (BinaryNames.prepare art.source) art.linked c ρ := by
  obtain ⟨d, linked⟩ := compiled_link ok
  obtain ⟨pMod, s, install, front, c, ρ, shape⟩ := link_shape rfl linked
  obtain ⟨_, _, _, _, imports, _, init, _⟩ := prepare_preserves_metadata art.source
  have none := imports bare
  obtain ⟨unchanged, sub⟩ := installed none install
  obtain ⟨routed, routedOf, through⟩ := front.routed_unchanged
  cases routedOf.of_empty (unchanged.trans (init empty))
  refine ⟨c, ρ, layout_of_kept (fun f mem => ?_) shape
    (fun _ mem => prepared_free mem)
    (fun _ mem => Stability.prepared_emitted (compileBinaryArtifact_source ok) mem)
    (fun _ _ _ _ _ _ lt => by simp [none] at lt)
    (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩
  exact through f (sub f mem)
    (Stability.prepared_stable (compileBinaryArtifact_source ok) bare mem)
    (specializeCheckedDecrementFunction_of_noRuntime _
      (by rw [(refineLocals_keeps _ f).body, subst_keep]; exact rows.noRuntime none mem))

end FirTalos.Linker

namespace FirTalos.Linking
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract FirTalos.Concrete
open FirTalos.HostedSteps FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode

/-- For import-free code we need neither a layout witness nor any
hypothesis about the behavior of resident operations. The proof still
uses the actual compiler and quantifies over all related starts. -/
theorem binaryArtifactRefines_internal
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (bare : artifact.artifact.source.imports = #[]) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    let T := hostedModelIn (.lists CallGuard.strict) hostedServices
    ArtifactRefines h Eq (ResultRel mod src (T.HeapRel h.artifact))
      (T.ValidCut tgt h.artifact h.exportSymbol)
      (LegalInput mod entry (T.slots h.artifact) src (T.HeapRel h.artifact) T.AbiMatches)
      (RelatedStart (T.HeapRel h.artifact)) source (T.Behaves tgt) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal source T sim
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have empty := Linker.no_slots_of_compilation accepted ok bare
  obtain ⟨link, same, _⟩ := EntryLink.compiled ok h empty
  obtain ⟨c, ρ, layout⟩ := Linker.compiled_importless_layout ok link.rows empty bare
  refine binaryArtifactRefines_of_hostedRefinement artifact h accepted empty layout
    ?_ (fun ne => (ne bare).elim) sim
  intro _ _ hosts _ rows _ _ input init _ _
  have noImports : h.artifact.adapted.wasmModule.imports = [] := by
    rw [link.rows.imports, (Binary.BinaryPureBridge.prepare_preserves_metadata _).2.2.2.2.1 bare]
    rfl
  intro g _ _ _ _ j k imp q _ hit
  simp [noImports] at hit

open Lean.Compiler
open Fir.Wasm.Concrete.SpecHeap
/-- All source externals have import rows. Hence no well-formed request
exists in an import-free program, even for a target oracle unrelated to
the source oracle. -/
theorem no_request_internal {mod : Spec.Module} {entry : Name} {entries : Array Name}
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (bare : h.artifact.symbolic.imports = #[]) (req : Spec.Request .bits32) :
    ¬ req.wellFormed mod := by
  rintro ⟨_, decl, found, extern, _⟩
  obtain ⟨_, _, at_, _⟩ := ExternalImportMap.of_compiled h _ _ _ found extern
  simp [bare] at at_

/-- Derive a nonempty public result vector independently of self-tail
rewriting or the presence of cache slots in other declarations. -/
theorem hosted_regular_result
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .void) :
    0 < h.exportSymbol.symbolicFunction.results.size := by
  have uncached := CacheArity.regular_not_cached mod entry (accepted_start accepted).1 found regular
  obtain ⟨_, _, f, lookup, made, eq⟩ := hostedCompiled_origin h (accepted_start accepted).1
  cases Option.some.inj (lookup.symm.trans found)
  obtain ⟨_, results, _⟩ := lowerDeclWithClosureCandidates_resultKind_sound_not_void
    isCode repr kept (closureCands := none) (fn := f) made
  rw [eq uncached, (Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape f).2.2.1, results]
  simp

/-- The regular entry of a module unchanged by the tail pass needs no
separate hosted simulation, source behavior assumption or oracle relation.
The source oracle is admissible as in the compiler contract. -/
theorem binaryArtifactRefines_internal_regular
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (bare : artifact.artifact.source.imports = #[])
    (lower : Fir.Wasm.lower mod.program = .ok artifact.artifact.source)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .void) :
    let art := artifact.artifact
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol)
      (LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches)
      (RelatedStart (binaryHeapRel art))
      (SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry) (binaryModel.Behaves tgt) := by
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have empty := Linker.no_slots_of_compilation accepted ok bare
  obtain ⟨_, same, _⟩ := EntryLink.compiled ok h empty
  have raw : Fir.Wasm.lowerWithClosureTargetFilter mod.program none = .ok h.artifact.symbolic := by
    rw [same]
    exact lower
  apply binaryArtifactRefines_internal artifact h accepted bare
  exact (generalFrameV2_compiled_meetsContract (reuse := .lists CallGuard.strict)
    h raw accepted (closuresReady_of_compile h) admissible found regular isCode repr kept tgt
    (fun req _ _ _ _ _ wf => (no_request_internal h (same ▸ bare) req wf).elim)).1

end FirTalos.Linking
