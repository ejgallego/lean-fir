import FirTalos.HostedProtocolRegular

/-!
# Oracle independence for internal modules

Oracle admissibility includes equivariance even for requests the module
can never make. Transfer the contract itself along source-step equality,
including earlier evaluations certifying the caller's genuine caches.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract FirTalos.HostedSteps

/-- A declaration lookup never resolves to an external. -/
def InternalDecls (m : Spec.Module) : Prop :=
  ∀ f d, m.program.findDecl? f = some d → ∀ a, d.value ≠ .extern a

namespace InternalDecls

variable {m : Spec.Module} {π : Spec.ExclusivityPolicy .bits32}
  {src dst : Spec.ExternalOracle .bits32}

private theorem invoke_eq (decls : InternalDecls m) (st : Spec.State .bits32)
    (f : Name) (xs : Array (Spec.Value .bits32)) :
    Spec.invoke m src st f xs = Spec.invoke m dst st f xs := by
  unfold Spec.invoke
  cases found : m.program.findDecl? f with
  | none => rfl
  | some d =>
    have get (k : Spec.Decl → Spec.Exec (Spec.State .bits32)) :
        (Spec.need (some d) >>= k) = k d := rfl
    cases value : d.value with
    | extern a => exact (decls _ _ found a value).elim
    | code body => simp only [get, value]

theorem step_eq (decls : InternalDecls m) :
    Spec.step m π src = Spec.step m π dst := by
  funext st
  unfold Spec.step Spec.advance
  simp only [invoke_eq (src := src) (dst := dst) decls]

theorem atTime_eq (decls : InternalDecls m) (st : Spec.State .bits32) :
    Spec.atTime m π src st = Spec.atTime m π dst st := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Spec.atTime, Spec.atTime, ih, step_eq (src := src) (dst := dst) decls]

private theorem replay (decls : InternalDecls m) {st : Spec.State .bits32} {b : Spec.Outcome .bits32}
    (run : Spec.Runs m π src st b) : Spec.Runs m π dst st b := by
  have path {states} (p : Spec.Path m π src st states) : Spec.Path m π dst st states := by
    refine ⟨p.start, ?_⟩
    rw [step_eq (src := dst) (dst := src) decls]
    exact p.follows
  cases run with
  | finite h => rw [atTime_eq (dst := dst) decls] at h; exact .finite h
  | silent p stays => exact .silent (path p) stays
  | reactive p emits => exact .reactive (path p) emits

theorem source_eq (decls : InternalDecls m) (entry : Name) :
    SourceBehaves m π src entry = SourceBehaves m π dst entry := by
  funext input b
  have runs (st : Spec.State .bits32) : Spec.Runs m π src st = Spec.Runs m π dst st := by
    funext out
    exact propext ⟨replay decls, replay decls⟩
  simp only [SourceBehaves, runs, atTime_eq (src := src) (dst := dst) decls,
    step_eq (src := src) (dst := dst) decls]

private theorem genuine (decls : InternalDecls m) {h n v} (g : Genuine m src h n v) :
    Genuine m dst h n v := by
  induction g with
  | run empty wf _ run same ih =>
    rw [source_eq (dst := dst) decls] at run
    exact .run empty wf ih run same

theorem caches_eq (decls : InternalDecls m) : GenuineCaches m src = GenuineCaches m dst := by
  funext rt
  exact propext ⟨fun gs g mem => genuine decls (gs g mem), fun gs g mem => genuine decls (gs g mem)⟩

private theorem legal (decls : InternalDecls m) {entry slots H} {Abi : Type}
    {M : Abi → Spec.Module → Name → Prop} {abi input}
    (ok : LegalInput m entry slots src H M abi input) :
    LegalInput m entry slots dst H M abi input :=
  ⟨ok.abi, ok.trace, ok.args, ok.owned,
   (caches_eq (dst := dst) decls ▸ ok.caches), ok.entrySlot, ok.representable⟩

/-- The oracles can disagree arbitrarily, including on ill-formed requests. -/
theorem contract_eq (decls : InternalDecls m) {backend : TargetBackend .bits32}
    {entries : Array Name} {entry : Name} (T : TargetModel backend)
    (art : CompiledArtifact backend m.program entries entry) (tgt : TargetOracle) :
    MeetsContract T art src tgt = MeetsContract T art dst tgt := by
  have valid :
      LegalInput m entry (T.slots art.artifact) src (T.HeapRel art.artifact) T.AbiMatches =
      LegalInput m entry (T.slots art.artifact) dst (T.HeapRel art.artifact) T.AbiMatches := by
    funext abi input
    exact propext ⟨legal decls, legal decls⟩
  have rel : ResultRel m src (T.HeapRel art.artifact) = ResultRel m dst (T.HeapRel art.artifact) := by
    funext t s
    simp only [ResultRel, caches_eq (src := src) (dst := dst) decls]
  simp only [MeetsContract, valid, rel, source_eq (src := src) (dst := dst) decls]

/-- Use the compiler proof at one admissible oracle, then return to the
caller's oracle for every legal input, result, and headroom judgment. -/
theorem arbitrary_oracle (decls : InternalDecls m) {backend : TargetBackend .bits32}
    {entries : Array Name} {entry : Name} {T : TargetModel backend}
    {art : CompiledArtifact backend m.program entries entry} {tgt : TargetOracle}
    (proof : ∀ oracle, Spec.ExternalOracle.Admissible m oracle → MeetsContract T art oracle tgt) :
    MeetsContract T art src tgt := by
  let deny : Spec.ExternalOracle .bits32 := fun _ _ _ => .refuse ""
  rw [contract_eq (dst := deny) decls T art tgt]
  apply proof
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ eq; cases eq
  · intro _ _ _ _ _ _ _ _; rfl

end InternalDecls

open Lean.Compiler Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

/-- Check the import keys of the same module that gets linked. -/
def RuntimeOnly (s : Fir.Wasm.Module) : Prop :=
  ∀ i ∈ s.imports, ∃ op, i.key = .runtime op

theorem RuntimeOnly.internal {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (runtime : RuntimeOnly h.artifact.symbolic) : InternalDecls mod := by
  intro f d found a ext
  obtain ⟨_, i, at_, key, _⟩ := ExternalImportMap.of_compiled h _ _ _ found ext
  obtain ⟨_, rt⟩ := runtime i (Array.mem_of_getElem? at_)
  rw [key] at rt
  cases rt

theorem InternalDecls.no_request {mod : Spec.Module} (decls : InternalDecls mod)
    (req : Spec.Request .bits32) : ¬ req.wellFormed mod := by
  rintro ⟨_, decl, found, extern, _⟩
  exact decls _ decl found _ extern

/-- The regular hosted input to both binary proofs. The module itself
ensures there are neither host requests nor source caches to account for
in the initial slot layout. Both oracles are unrestricted. -/
theorem InternalDecls.regular_contract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {d : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (decls : InternalDecls mod)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (empty : h.artifact.symbolic.initializers = #[])
    (found : mod.program.findDecl? entry = some d)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : d.value = .code body)
    (repr : ImpureType.ofExpr? d.type = some ty)
    (kept : ty ≠ .void)
    (adaptable : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      Fir.Wasm.Emit.CachedExport.route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid) :
    MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices) h src tgt := by
  have slots : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq h.compiled, empty]
  have noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program,
      (mod.metaOf n).initClass ≠ .simpleGround := by simp [slots]
  apply decls.arbitrary_oracle
  intro oracle admissible
  exact compiled_meetsContract_of_regular_protocol h oracle tgt accepted noGround admissible
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
    found regular isCode repr kept adaptable

end FirTalos.Linking
