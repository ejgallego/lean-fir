import FirTalos.Binary.HostedInstanceRuns
import FirTalos.Binary.HelperStays
import FirTalos.HostedGeneralEntry
import Fir.Compiler.CacheArity

/-!
# Linking programs with internal calls

When the program before linking has no imports, every call that the
adapter accepts resolves to another definition. This rules out runtime
decrements and the need for any operation implementations, while still
permitting calls between functions and recursive control flow.
-/

set_option autoImplicit false
namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Wasm (CallTarget Function)
open FirTalos.Binary FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompiledAbi
open private boundOk from FirTalos.HostedAdapterCoverage
open private route_empty from FirTalos.HostedScalarModule
open private boundsFunctions_all_helper from FirTalos.Binary.BinaryPureBridge
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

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
  have same : installPanic m = .ok m := by
    simp [installPanic, bare, pure, Except.pure]
  unfold ResidentPanicReport.installFunctions at ok
  rw [same] at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := CompiledAbi.output_same (by assumption)
  cases ‹(Except.ok m : Except ResidentPanicReport.Error _) = .ok _›
  exact ⟨rfl, fun f mem => Array.mem_append_left _ mem⟩

/-- The second tail call pass has no direct self call left to rewrite. -/
def TailStable (f : Fn) : Prop := containsDirectSelfTailCall f f.body = false

private theorem tail_fixed {f g : Fn} (k : Kept keep f g) (stable : TailStable f) :
    (TailCall.rewriteFunction g).1 = g := by
  have h : containsDirectSelfTailCall g g.body = false := by
    rw [k.body, subst_keep, HelperStays.tail_congr k.name k.results]
    exact stable
  simp [TailCall.rewriteFunction, h]

theorem Front.internal {policy : ResidentLinker.Policy} {m s : Mod}
    (front : Front policy m s) (empty : m.initializers = #[])
    {f : Fn} (mem : f ∈ m.functions) (internal : NoRuntimeCall f.body) (stable : TailStable f) :
    ∃ g ∈ s.functions, Kept keep f g := by
  obtain ⟨routed, route, tail, _⟩ := front
  have eq : routed = m := by
    cases exp : policy.publicExports with
    | none => simpa only [exp] using route
    | some names =>
      rw [exp] at route
      exact Except.ok.inj (route.symm.trans (route_empty empty names))
  subst routed
  suffices h : ∃ g ∈ (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (typed policy m) else typed policy m).functions,
      Kept keep f g by
    obtain ⟨g, atG, kept⟩ := h
    rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
    · exact ⟨g, atG, kept⟩
    · exact ⟨_, Array.mem_map.mpr ⟨g, atG, rfl⟩, by rw [tail_fixed kept stable]; exact kept⟩
  have base : ∃ g ∈ (typed policy m).functions, Kept keep f g :=
    ⟨_, Array.mem_map.mpr ⟨f, mem, rfl⟩, refineLocals_keeps _ f⟩
  split
  · obtain ⟨g, atG, kept⟩ := base
    have same := specializeCheckedDecrementFunction_of_noRuntime g
      (by rw [kept.body, subst_keep]; exact internal)
    exact ⟨g, Array.mem_map.mpr ⟨g, atG, same⟩, kept⟩
  · exact base

theorem Placed.afterKeep {f g h : Fn} {c : Code} {ρ : Nat → Nat}
    (placed : Placed c ρ g h) (k : Kept keep f g) : Placed c ρ f h := by
  obtain ⟨xs, before⟩ := k.locals
  obtain ⟨ys, after⟩ := placed.locals
  exact ⟨placed.name.trans k.name, placed.params.trans k.params, placed.results.trans k.results,
    ⟨xs ++ ys, by rw [after, before, List.append_assoc]⟩,
    by rw [placed.body, k.body, subst_keep], k.name ▸ placed.stays⟩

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
layout on the emitted instruction fragment stable under the second tail
pass. Pruning need only preserve the functions the linker keeps. -/
theorem compiled_importless_layout {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {w : Wasm.Module}
    (ok : compileBinaryArtifact p entries = .ok art)
    (rows : Rows (BinaryNames.prepare art.source) w)
    (empty : art.source.initializers = #[])
    (bare : art.source.imports = #[])
    (program : ∀ f ∈ (BinaryNames.prepare art.source).functions,
      emitted f.body = true ∧ TailStable f) :
    ∃ c ρ, Layout (BinaryNames.prepare art.source) art.linked c ρ := by
  obtain ⟨d, linked⟩ := compiled_link ok
  obtain ⟨p, s, install, front, c, ρ, shape⟩ := link_shape rfl linked
  obtain ⟨_, _, _, _, imports, _, init, _⟩ := prepare_preserves_metadata art.source
  have none := imports bare
  obtain ⟨unchanged, sub⟩ := installed none install
  have step (f : Fn) (mem : f ∈ (BinaryNames.prepare art.source).functions) :
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) →
        ∃ g ∈ art.linked.functions, Placed c ρ f g) := by
    obtain ⟨g, atG, k⟩ := front.internal (unchanged.trans (init empty))
      (sub f mem) (rows.noRuntime none mem) (program f mem).2
    obtain ⟨stays, kept⟩ := shape g atG (by rw [k.name]; exact prepared_free mem)
    rw [k.name] at stays kept
    refine ⟨stays, fun found => ?_⟩
    obtain ⟨h, atH, placed⟩ := kept found
    exact ⟨h, atH, placed.afterKeep k⟩
  exact ⟨c, ρ, fun f mem => (step f mem).2, fun f mem => (step f mem).1,
    fun f mem => (program f mem).1, fun _ _ _ lt => by simp [none] at lt,
    (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩

end FirTalos.Linker

namespace FirTalos.Linking
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract FirTalos.Concrete
open Fir.Wasm.Emit.BinaryNames (prepare)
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
    (empty : artifact.artifact.source.initializers = #[])
    (bare : artifact.artifact.source.imports = #[])
    (program : ∀ f ∈ (prepare artifact.artifact.source).functions,
      Linker.emitted f.body = true ∧ Linker.TailStable f)
    (nonvoid : 0 < h.exportSymbol.symbolicFunction.results.size) :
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
  obtain ⟨link, same, _⟩ := EntryLink.compiled ok h empty
  obtain ⟨c, ρ, layout⟩ := Linker.compiled_importless_layout ok link.rows empty bare program
  refine binaryArtifactRefines_of_hostedRefinement artifact h accepted empty layout nonvoid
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
    (empty : artifact.artifact.source.initializers = #[])
    (bare : artifact.artifact.source.imports = #[])
    (program : ∀ f ∈ (prepare artifact.artifact.source).functions,
      Linker.emitted f.body = true ∧ Linker.TailStable f)
    (lower : Fir.Wasm.lower mod.program = .ok artifact.artifact.source)
    (noGround : NoSimpleGround mod)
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
  obtain ⟨_, same, _⟩ := EntryLink.compiled ok h empty
  have raw : Fir.Wasm.lowerWithClosureTargetFilter mod.program none = .ok h.artifact.symbolic := by
    rw [same]
    exact lower
  apply binaryArtifactRefines_internal artifact h accepted empty bare program
    (hosted_regular_result h accepted found regular isCode repr kept)
  exact (generalFrameV2_compiled_meetsContract (reuse := .lists CallGuard.strict)
    h raw accepted noGround admissible found regular isCode repr kept tgt
    (fun req _ _ _ _ _ wf => (no_request_internal h (same ▸ bare) req wf).elim)).1

end FirTalos.Linking
