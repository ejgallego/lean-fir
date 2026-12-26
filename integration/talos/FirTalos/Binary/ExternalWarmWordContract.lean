import FirTalos.Binary.ExternalWarmPlaced
import FirTalos.Binary.ExternalWarmRefines
import FirTalos.Binary.ExternalWarmHeadroom
import FirTalos.HostedSimpleGround
import FirTalos.Binary.ExternalGuardTransport
import FirTalos.Binary.ExternalLiveGuard

/-!
# Binary contract for private word operations with stored constants

The source declaration types determine the external replies and the
transfer of a bounded execution between the two source oracles. Both
binary executions use the same routed layout, including every cache slot
that survives linking. The helper hypotheses concern the implementation
and installation of each designated scalar operation.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays Headroom
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

/-- Factor the simulation through a hosted oracle that respects related
requests. The headroom transfer still uses the public scalar oracle. -/
theorem binaryMeetsContract_constants_words_via
    {F : Name → Fir.Wasm.Function → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : WordDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    {tgt : TargetOracle}
    (keepsRel : ∀ {o}, OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (scalarExternalTarget mod) →
      OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o tgt)
    (keepsCost : ∀ {o}, Frugal mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (scalarExternalTarget mod) →
      Frugal mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o tgt)
    (keepsGrowth : ExternalCallCursorGrow (ExternalDecl mod)
        (hostedServices.externals (scalarExternalTarget mod)) →
      ExternalCallCursorGrow (ExternalDecl mod) (hostedServices.externals tgt))
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact tgt)
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s)
    (unchanged : WarmUnchanged artifact.artifact entries) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  obtain ⟨keys, R, c, ρ, d, parts, layout, linked, operations⟩ :=
    warm_word_placement artifact h accepted typed ops facts steps unchanged
  have nonallocating : ScalarExternalNoLeaf (ExternalDecl mod) := by
    rintro n ⟨decl, found, attr, ext⟩
    obtain ⟨_, _, _, row, _⟩ := typed n decl found attr ext
    exact row.noLeaf
  have noLeaf : ModuleScalarNoLeaf mod := by
    intro req wf
    obtain ⟨_, decl, found, external, _⟩ := wf
    exact nonallocating req.name ⟨decl, found, _, external⟩
  have calls : ∀ input, ClosedSource.PrivatePureScalarCallsFrom mod
      (Spec.stickyRcPolicy .bits32) src entry input := by
    intro input n st atState f xs call decl attr found value _
    exact (typed.handled accepted src input).invoke privateImports agrees atState call found value accepted
  have related : OracleRel mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt :=
    keepsRel (privateScalarLeaf_oracleRel privateImports noLeaf agrees)
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src tgt :=
    compiled_meetsContract_of_noInternalGround h src tgt accepted request
      noGround admissible related
  refine ⟨binaryArtifactRefines_constants_pinned (tgt := tgt) artifact h accepted parts layout linked
      (fun _ resolved _ _ dec _ init _ _ => (operations dec resolved init _).1) ?_ hosted.1,
    external_headroom_constants (scalarExternalTarget mod) artifact h accepted request noGround parts keys admissible
      related (keepsCost (privateScalarLeaf_frugal privateImports agrees))
      (keepsGrowth (hostedScalar_cursorGrow (mod := mod) nonallocating)) layout linked ?_
      (fun input init legal start bound prims other hosts cost =>
        typed.transfer (artifact := artifact) accepted privateImports admissible agrees
          input init legal start bound prims other hosts cost)
      (fun _ resolved _ _ dec _ init _ _ => (operations dec resolved init _).2),
    binaryModel_validCutIsReal artifact src (scalarExternalTarget mod)⟩
  · intro input _ u run
    exact ClosedSource.outcome_privateScalar (accepted_start accepted).2 privateImports (calls input) run
  · intro input legal
    exact ClosedSource.noDefinedFailAtTime (accepted_start accepted).2 legal.trace privateImports (calls input)

/-- A bound on the argument words can be checked before a call. -/
theorem binaryMeetsContract_constants_guarded_words
    {F : Name → Fir.Wasm.Function → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : WordDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    {check : ArgumentGuard} (valid : ValidGuard mod check)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (guardedTarget check (scalarExternalTarget mod)))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s)
    (unchanged : WarmUnchanged artifact.artifact entries) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  exact binaryMeetsContract_constants_words_via artifact h accepted request noGround
    privateImports admissible agrees typed ops
    (fun rel => valid.oracleRel.mp rel) (fun cost => valid.frugal.mp cost)
    (guarded_cursorGrow check) facts steps unchanged

/-- An operation proof may reason about the actual live arguments of
every successful call, including calls made during a warm invocation. -/
theorem binaryMeetsContract_constants_live_words
    {F : Name → Fir.Wasm.Function → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : WordDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (liveTarget mod (ClosureTables.ofModule h.artifact.symbolic) (scalarExternalTarget mod)))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s)
    (unchanged : WarmUnchanged artifact.artifact entries) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  exact binaryMeetsContract_constants_words_via artifact h accepted request noGround
    privateImports admissible agrees typed ops
    (fun rel => live_oracleRel rel) (fun cost => live_frugal cost)
    live_cursorGrow facts steps unchanged

/-- All requested entry classes, including ground exports in a module with
other cached constants. Only names with a cache slot have to be non-ground. -/
theorem binaryMeetsContract_constants_words
    {F : Name → Fir.Wasm.Function → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : WordDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (scalarExternalTarget mod))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n → Installs F n s)
    (unchanged : WarmUnchanged artifact.artifact entries) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  exact binaryMeetsContract_constants_guarded_words artifact h accepted request noGround
    privateImports admissible agrees typed ops (check := fun _ _ => true)
    (fun _ _ _ _ _ => rfl) facts steps unchanged

end FirTalos.Linking
