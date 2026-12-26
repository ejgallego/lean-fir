import FirTalos.Binary.ExternalWarmLayout
import FirTalos.Binary.ExternalWarmCompiled
import FirTalos.Binary.ExternalWarmParts

/-!
# One routed table for the reporting and bounded runs

The table is selected before decoding, resolving hosts or choosing an
initial state. The source declarations imply that every external name
is hierarchical and distinct from the prepared function names.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Compiler.Contract FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Linker (HeapStart)
open Headroom

open Fir.Compiler Fir.Compiler.Primitives Fir.Wasm.Emit
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge
open FirTalos.Routed (RoutedLink)
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

variable {mod : Spec.Module} {art : BinaryArtifact} {entries : Array Name} {entry : Name}
  {hosted : HostedArtifact} {before : Fir.Wasm.Module} {F : Name → Fir.Wasm.Function → Prop}

theorem warm_word_placement
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (typed : WordDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (scalarExternalTarget mod))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s)
    (unchanged : WarmUnchanged artifact.artifact entries) :
    let a := artifact.artifact
    let b := h.artifact
    SupportedExternalKeys (ExternalDecl mod) a.source ∧
    ∃ R c ρ d, MixedParts artifact h R ∧ Linker.Layout R a.linked c ρ ∧
      FloorLinked (prepare a.source) a.linked d c ρ ∧
      ∀ {rows decoded hosts}, Decoded a.linked a.bytes rows decoded →
        resolveHostsIn (.lists CallGuard.strict) b.symbolic = .ok hosts →
        ∀ init slots,
          PinnedInstanceOperationsAt R a b c ρ rows hosts (scalarExternalTarget mod) init slots ∧
          PinnedRoomOperationsWarmAt R a b c ρ rows hosts (scalarExternalTarget mod) init slots := by
  intro a b
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨R, link⟩ := RoutedLink.compiled (entry := entry) compiled h
  have imports := WarmImports.compiled compiled h.compiled link
  have families := warm_word_families compiled accepted ops
  constructor
  · intro i mem
    rcases families i mem with ⟨op, key, _⟩ | ext
    · exact .inl ⟨op, key⟩
    · exact .inr ext
  have hier : ∀ n ∈ Renaming.externals a.source, ¬Binary.ExternalNames.Flat n := by
    intro n mem
    obtain ⟨i, atI, decl⟩ := Renaming.mem_externals.mp mem
    have key : i.key = .external n := by
      cases eq : i.key <;> simp [Fir.Wasm.Import.declaration?, eq] at decl ⊢
      exact decl
    obtain ⟨d, found, attr, ext⟩ := families.external atI key
    obtain ⟨_, _, _, row, _⟩ := typed n d found attr ext
    exact row.not_flat
  have fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ a.source.functions,
      n ≠ BinaryNames.reference a.source f.name := by
    rintro n ⟨d, found, attr, external⟩
    exact external_fresh (mod := mod) compiled n d attr found external
  obtain ⟨p, s, d, c, ρ, g, placed, decl, operations⟩ :=
    warm_word_operations compiled accepted typed imports ops facts steps
  obtain ⟨layout, clean⟩ := imports.layout compiled families hier fresh link.routed unchanged placed decl
  exact ⟨R, c, ρ, d, MixedParts.of_link artifact h link (.of_words compiled h.compiled accepted typed),
    layout, placed.floor, fun dec resolved => operations dec resolved clean⟩

end FirTalos.Linking
