import FirTalos.Binary.ClosedOracle
import FirTalos.HostedVoidEntry

/-!
# Regular entries with arbitrary result arity

Use the hosted protocol for both ordinary and void returns. Empty initializer
tables rule out simple-ground slots, and runtime-only imports exclude requests.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract FirTalos.HostedSteps
open FirTalos.Concrete

/-- The regular hosted input to both binary proofs. The module itself
ensures there are neither host requests nor source caches to account for
in the initial slot layout. Both oracles are unrestricted. -/
theorem InternalDecls.regular_entry_contract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (decls : InternalDecls mod)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (empty : h.artifact.symbolic.initializers = #[])
    (regular : (mod.metaOf entry).initClass = .regular) :
    MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices) h src tgt := by
  have slots : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq h.compiled, empty]
  have noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program,
      (mod.metaOf n).initClass ≠ .simpleGround := by simp [slots]
  apply decls.arbitrary_oracle
  intro oracle admissible
  exact compiled_meetsContract_of_protocol h oracle tgt accepted noGround admissible
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
    (.inl regular)

end FirTalos.Linking
