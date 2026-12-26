import FirTalos.Binary.ExternalWordContract
import FirTalos.Binary.ExternalWordBounds
import FirTalos.Binary.ExternalWordOperation
import FirTalos.Binary.LinkerFixedWidth

/-!
# Binary contracts for private fixed-width declarations

The selected declarations come from the source program. The helper proof
uses the full-width family so arbitrary arguments at the operation boundary
are covered. Smaller arguments need additional range facts.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalWords
open FirTalos.Binary.LinkerFixedWidth FirTalos.Binary.ExternalOracleBridge
open private applyStep isTailCallStep from Fir.Wasm.Emit.ResidentLinker

private def Emits (n : Name) (f : Function) : Prop := emittedHelper n = some f

private theorem step_slots {n t : Name} {s : ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (plain : isTailCallStep s = false) (ok : applyStep false s m = .ok out)
    (slots : ∀ (i : Nat) f, m.functions[i]? = some f → Cells f →
      ∃ g, out.functions[i]? = some g ∧ ∀ (j : Nat) l,
        f.body[j]? = some (.block l [.call (.declaration n)]) →
        g.body[j]? = some (.block l [.call (.declaration t)])) :
    Slots n t m.functions out.functions := by
  intro i f at_
  obtain ⟨g, there, link⟩ := step_track (W := fun _ => False) plain
    (fun _ h => h.elim) m out ok i f at_
  refine ⟨g, there, fun cells => ⟨(link.cells cells).cells, ?_⟩⟩
  obtain ⟨g', there', hit⟩ := slots i f at_ cells
  cases there.symm.trans there'
  exact hit

private theorem fixed_installs (s : ResidentLinker.Step) (nc : s ≠ .cacheSets)
    (plain : isTailCallStep s = false) {n : Name} (full : SupportedWidth n) :
    Installs Emits n s := by
  intro m out ok
  obtain ⟨p, one, slots⟩ := fixedWidth_known s nc plain n full.1 m out ok
  rcases one with rfl | ⟨f, ⟨pure, made, rfl⟩, root, _⟩
  · exact .inl (step_slots plain ok slots)
  · exact .inr ⟨f, made, root, emittedHelper_silent pure made, step_slots plain ok slots⟩

private theorem fixed_helpers {m : Spec.Module} {art : BinaryArtifact}
    {hosted : FirTalos.HostedArtifact}
    (privateImports : PrivateScalarImports m)
    (full : ∀ n, ExternalDecl m n → SupportedWidth n)
    (matchesImport : ∀ n, ExternalDecl m n → ∀ f, emittedHelper n = some f →
      FixedWidthImportMatches art.source n f) :
    HelperFacts Emits (ExternalDecl m) art hosted (guardedTarget (boundedArgs narrowLimit) (scalarExternalTarget m)) where
  free n _ ext made := emittedHelper_free (full n ext).1 made
  still n _ ext made := emittedHelper_still (full n ext).1 made
  operation n f ext made k _ := by
    have private_ : (m.metaOf n).publicIO = false := by
      obtain ⟨d, found, attr, val⟩ := ext
      exact privateImports n d found attr val
    exact @guarded_fixedWidth_operation art hosted m n k f
      (full n ext).1 made private_ (matchesImport n ext f made)

end FirTalos.Binary.ExternalSlots

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.LinkerFixedWidth FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays
open Headroom

open FirTalos.Routed (RoutedLink)
open FirTalos.Binary.NonAllocatingCoreContract

/-- Instantiation on the routed image. The actual import table is preserved
by lazy export routing, including on a warm instance. -/
theorem binaryMeetsContract_fixedWidth_of_imports
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (typed : TypedWords mod)
    (ops : WordRuntimeImports artifact.artifact.source) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨R, link⟩ := RoutedLink.compiled (entry := entry) compiled h
  have imports := WarmImports.compiled compiled h.compiled link
  have full : ∀ n, ExternalDecl mod n → SupportedWidth n := by
    rintro n ⟨d, found, attr, external⟩
    exact (typed n d found attr external).1
  have matchesImport : ∀ n, ExternalDecl mod n → ∀ f, emittedHelper n = some f →
      FixedWidthImportMatches h.artifact.symbolic n f := by
    rintro n ⟨d, found, attr, ext⟩ f made
    intro i mem key
    rw [imports.same] at mem
    exact typed.matchesImport accepted compiled n d attr f found ext made i mem key
  exact binaryMeetsContract_words_of_bounds
    artifact h accepted noGround privateImports typed.declarations typed.bounds ops
    (fixed_helpers privateImports full matchesImport)
    (fun s nc plain n ext => fixed_installs s nc plain (full n ext))

end FirTalos.Linking
