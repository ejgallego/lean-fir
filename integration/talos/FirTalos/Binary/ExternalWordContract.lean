module

public import FirTalos.Binary.ExternalNameSteps
public import FirTalos.Binary.ExternalCombined
public import FirTalos.Binary.ExternalEmbeddingProgress
public import FirTalos.Binary.ExternalWordSource
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.LeanIR.Spec.PanicCore

/-!
# Private unary and binary words in a mixed binary contract

The source declarations fix the primitive operation and all input and
output tags. The linker steps supply a local rewriting law for each
helper. Compilation supplies the import witnesses and one placement for
the emitted helpers and both runtime families. The validated linker front
and the actual installation steps exclude name collisions.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.LeanIR

/-- Select exactly the source external declarations found by lookup. -/
def ExternalDecl (m : Spec.Module) (n : Name) : Prop :=
  ∃ d, m.program.findDecl? n = some d ∧ ∃ attr, d.value = .extern attr

end FirTalos.Binary.ExternalSlots

namespace FirTalos.Binary.ExternalWords

open Lean Fir.LeanIR Fir.Compiler.Contract FirTalos.Binary.ExternalSlots

/-- Every name in the word interface has at least two components. Neither
the validated front nor the helper installers can define one of them. -/
theorem WordDeclarations.absent {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    (typed : WordDeclarations mod) (compiled : compileBinaryArtifact mod.program entries = .ok art) :
    ∀ n, ExternalDecl mod n → ∀ f ∈ art.linked.functions, f.name ≠ n := by
  rintro n ⟨d, found, attr, ext⟩
  obtain ⟨hOrd, _, _, row, _⟩ := typed n d found attr ext
  exact ExternalNames.hierarchical_absent (m := mod) compiled
    (ExternalNames.closed_steps _ _) found ext row.not_flat hOrd

end FirTalos.Binary.ExternalWords

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays
open Headroom

open Fir.Wasm.Emit.ResidentLinker (isTailCallStep)

/-- The scalar declarations of the source and the emitted helper laws
suffice for private calls. No run, reply or witness oracle is supplied. -/
theorem binaryMeetsContract_regular_or_ground_words
    {F : Name → Fir.Wasm.Function → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : WordDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      NonAllocatingOps op ∨ AllocatingOps op)
    (facts : HelperFacts F (ExternalDecl mod) artifact.artifact h.artifact (scalarExternalTarget mod))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s)
    (unchanged : Unchanged artifact.artifact entries) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  have imports : ExternalImports (ExternalDecl mod) artifact.artifact.source := by
    intro i mem
    cases key : i.key with
    | runtime op => exact .inl ⟨op, rfl, ops i mem op key⟩
    | external n =>
      obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
      exact .inr ⟨n, rfl, d, found, attr, ext⟩
  have fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ artifact.artifact.source.functions,
      n ≠ BinaryNames.reference artifact.artifact.source f.name := by
    rintro n ⟨d, found, attr, external⟩
    exact external_fresh (mod := mod) compiled n d attr found external
  have nonallocating : ScalarExternalNoLeaf (ExternalDecl mod) := by
    rintro n ⟨d, found, attr, ext⟩
    obtain ⟨_, _, _, row, _⟩ := typed n d found attr ext
    exact row.noLeaf
  have noPanic : ¬ ExternalDecl mod ResidentPanicReport.panicFunction.name := by
    rintro ⟨d, found, attr, ext⟩
    have ordinary := (typed _ d found attr ext).1
    have name : ResidentPanicReport.panicFunction.name = `panicCore := by rfl
    rw [name] at ordinary
    simp [Spec.isPanicCore] at ordinary
  exact binaryMeetsContract_regular_or_ground_of_transfer (Ext := ExternalDecl mod)
    artifact h accepted empty kind privateImports admissible agrees
    (fun _ d found attr external => ⟨d, found, attr, external⟩)
    nonallocating imports noPanic fresh
    (mixed_of_installs compiled facts (typed.absent compiled) unchanged steps)
    (fun input _ => typed.handled accepted src input)

end FirTalos.Linking
