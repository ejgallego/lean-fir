import FirTalos.Binary.ExternalCheckedPass
import FirTalos.Binary.ExternalWarmWordContract

/-!
# Scalar binary contracts from a single import classification

A checked decrement import needs a separate pass proof. When none occurs,
the import classification already suffices, including through cached export
routing and changes to local kinds. The same helper laws apply to direct
and routed entries. In the simple-ground case the initializer table has to
be empty, so the two source images coincide.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays Headroom
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

/-- The actual raw imports give both the operation family and the absence
of a checked operation. Unchecked releases are allowed. -/
def WordRuntimeImports (m : Fir.Wasm.Module) : Prop :=
  ∀ i ∈ m.imports, ∀ op, i.key = .runtime op →
    ((NonAllocatingOps op ∨ AllocatingOps op) ∨ (m.initializers ≠ #[] ∧ IsCacheSet op)) ∧
    (∀ a o, op ≠ .dec a true o)

theorem WordRuntimeImports.absent {m : Fir.Wasm.Module} (ops : WordRuntimeImports m) :
    NoCheckedImports m := by
  intro i mem a o key
  exact (ops i mem _ key).2 a o rfl

/-- The ordinary primitive semantics supplies its own admissibility and
interpretation proofs. Only the source declarations, the installation
and behavior of their helpers, and the compiled artifacts are needed. -/
theorem binaryMeetsContract_words_of_imports
    {F : Name → Fir.Wasm.Function → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (ground : (mod.metaOf entry).initClass = .simpleGround → artifact.artifact.source.initializers = #[])
    (privateImports : PrivateScalarImports mod)
    (typed : WordDeclarations mod)
    (ops : WordRuntimeImports artifact.artifact.source)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (scalarExternalTarget mod))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have agrees : Interprets mod scalarPrimitives scalarPrimitives.meaning := fun _ _ _ _ _ => rfl
  by_cases simple : (mod.metaOf entry).initClass = .simpleGround
  · have empty := ground simple
    have same := (EntryLink.compiled compiled h empty).2.1
    rw [same] at facts
    refine binaryMeetsContract_regular_or_ground_words artifact h accepted empty (.inr simple)
      privateImports (scalarPrimitives.admissible mod) agrees typed ?_ facts steps
      (ops.absent.cold compiled)
    intro i mem op key
    exact (ops i mem op key).1.resolve_right (fun cache => cache.1 empty)
  · have request := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
    refine binaryMeetsContract_constants_words artifact h accepted request noGround simple
      privateImports (scalarPrimitives.admissible mod) agrees typed ?_ facts steps
      (ops.absent.warm compiled)
    intro i mem op key
    exact (ops i mem op key).1.imp_right And.right

end FirTalos.Linking
