module

public import FirTalos.Binary.ExternalWarmKept
public import FirTalos.Binary.ExternalWarmFalls
public import FirTalos.Binary.ExternalWordContract
public import FirTalos.Binary.KindsKept
import all FirTalos.HostedBackend

/-!
# Private word imports on an instance with stored constants

A kept initializer must be a function in the lowered module. A name that
came from a word import would still be hierarchical and absent from the
linked function table, contradicting validation of the closed binary.
The scalar helper laws are applied to the hosted import rows. Their code,
marker and global positions come from the same linker run as the cache
operations.
-/

@[expose] public section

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
open private hostedCompile_lower_and_route from FirTalos.HostedBackend
open Fir.Wasm.Emit.ResidentLinker (isTailCallStep)

variable {mod : Spec.Module} {art : BinaryArtifact} {entries : Array Name} {entry : Name}
  {hosted : HostedArtifact} {before : Fir.Wasm.Module} {F : Name → Fir.Wasm.Function → Prop}

theorem ConstantsKept.of_words (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (h : FirTalos.hostedBackend.compile mod.program entries = .ok hosted)
    (accepted : Accepted mod entry) (typed : WordDeclarations mod) :
    ConstantsKept art hosted := by
  obtain ⟨source, lower, routed⟩ := hostedCompile_lower_and_route h
  cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans lower)
  refine .of_route routed (external_slots_defined compiled ?_)
  intro i mem n key _
  obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
  exact typed.absent compiled n ⟨d, found, attr, ext⟩

theorem warm_word_families
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (accepted : Accepted mod entry)
    (ops : ∀ i ∈ art.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) :
    WarmFamilies (ExternalDecl mod) art.source := by
  intro i mem
  cases key : i.key with
  | runtime op => exact .inl ⟨op, rfl, ops i mem op key⟩
  | external n =>
    obtain ⟨d, attr, found, val, _⟩ := sourceExternal_of_key accepted compiled mem key
    exact .inr ⟨n, rfl, d, found, attr, val⟩

/-- For each accepted word program there is one table supporting the
reporting and bounded operations for every initialization, including
every selection of slots observed on return. -/
theorem warm_word_operations {tgt : TargetOracle}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (accepted : Accepted mod entry) (typed : WordDeclarations mod)
    (imports : WarmImports art hosted before)
    (ops : ∀ i ∈ art.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (facts : HelperFacts F (ExternalDecl mod) { art with source := hosted.symbolic }
      hosted tgt)
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s) :
    ∃ p s d, ∃ (c : Linker.Code) (ρ : Nat → Nat) (g : Nat),
      CoreCachePlaced entries art p s d c ρ g ∧
      ExtPlaced (ExternalDecl mod) { art with source := hosted.symbolic } hosted c ρ tgt ∧
      ∀ {rows decoded hosts}, Decoded art.linked art.bytes rows decoded →
        resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts →
        Linker.GetTagCallersClean before → ∀ init slots,
          PinnedInstanceOperationsAt before art hosted c ρ rows hosts tgt init slots ∧
          PinnedRoomOperationsWarmAt before art hosted c ρ rows hosts tgt init slots := by
  obtain ⟨p, s, d, c, ρ, g, placed, decl⟩ := compiled_core_caches_with facts.free steps compiled
  have ext := DeclResolved.placed (art := { art with source := hosted.symbolic }) decl facts
    (typed.absent (art := art) compiled)
  refine ⟨p, s, d, c, ρ, g, placed, ext, ?_⟩
  intro rows decoded hosts dec resolved clean
  refine imports.mixed compiled dec placed ext resolved clean ?_
  exact warm_word_families compiled accepted ops

end FirTalos.Linking
