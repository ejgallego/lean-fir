import FirTalos.Binary.ContractConstants
import FirTalos.Binary.ExternalWarmRows
import FirTalos.Binary.RoutedPlaced

/-!
# The contract of a compiled binary with constants, with its operations proved

`binaryMeetsContract_constants_of_operations` has the layout of the linker over the routed module and the two families of
operations as premises. For a source whose runtime imports are core or cache operations, the linker gives one code and
one placing (`compiled_core_caches`); `RoutedLink.layout` is the layout for them, `RoutedLink.getTagCallersClean` says
that the callers of `getTag` keep the scratch locals apart, and `WarmImports.operations` proves both families of
operations. So the contract holds with these premises left: the facts on the imports and the closure tables after
routing (`WarmImports`), that the checked decrements of the prepared source are unchanged, and `noGround`.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Symbol (binaryName)
open FirTalos.Routed (RoutedLink)

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- **The contract of every compiled binary with constants whose runtime imports are core or cache operations.** This
is `binaryMeetsContract_regular_placed` without the premise that the source has no constants, for every entry that is
not a ground constant: regular entries and lazy ones. Open premises: `imports`, for the routed prepared module of the
link; `unchanged`, as in `binaryMeetsContract_regular_placed`; and `noGround`. -/
theorem binaryMeetsContract_constants
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (notGround : (mod.metaOf entry).initClass ≠ .simpleGround)
    (imports : ∀ R sym, RoutedLink artifact.artifact entries entry h.artifact sym R →
      WarmImports artifact.artifact h.artifact R) :
    MeetsContract binaryModel artifact src tgt := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨R, link⟩ := RoutedLink.compiled (entry := entry) compiled h
  obtain ⟨p, s, dsc, c, ρ, g, placed⟩ := compiled_core_caches (entries := entries) compiled
  have runtime : RuntimeOnly artifact.artifact.source := fun i mem =>
    let ⟨op, key, _⟩ := ops i mem
    ⟨op, key⟩
  have warm := imports R h.exportSymbol link
  have clean := link.getTagCallersClean compiled ops
  exact binaryMeetsContract_constants_of_operations artifact h accepted request runtime noGround notGround
    link.routed (link.layout compiled placed ops unchanged) placed.floor
    (fun _ resolved _ _ d init => (warm.operations compiled d placed resolved clean ops tgt init).1)
    (fun _ resolved _ _ d init => (warm.operations compiled d placed resolved clean ops tgt init).2)

/-- The contract for regular entries. -/
theorem binaryMeetsContract_regular_constants
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (regular : (mod.metaOf entry).initClass = .regular)
    (imports : ∀ R sym, RoutedLink artifact.artifact entries entry h.artifact sym R →
      WarmImports artifact.artifact h.artifact R) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_constants artifact h accepted request ops unchanged noGround (by rw [regular]; simp) imports

end FirTalos.Linking
