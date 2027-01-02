module

public import FirTalos.HostedProtocolRegular

/-!
# Oracle independence for internal modules

Oracle admissibility includes equivariance even for requests the module
can never make. Transfer the contract itself along source-step equality,
including earlier evaluations certifying the caller's genuine caches.
-/

@[expose] public section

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

/-- No declaration is external, so there is no request to a host. -/
theorem no_request (decls : InternalDecls m) (req : Spec.Request .bits32) : ¬ req.wellFormed m := by
  rintro ⟨_, decl, found, extern, _⟩
  exact decls _ decl found _ extern

theorem smallRun (decls : InternalDecls m) {entry input} (small : SmallRun m src entry input) :
    SmallRun m dst entry input := by
  unfold SmallRun at small ⊢
  rwa [atTime_eq (src := src) (dst := dst) decls] at small

/-- The host that refuses everything is admissible. -/
private theorem refuses : Spec.ExternalOracle.Admissible m (fun _ _ _ => .refuse "" : Spec.ExternalOracle .bits32) := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ eq; cases eq
  · intro _ _ _ _ _ _ _ _; rfl

/-- A small run never asks its host, so it is also one for an admissible host. -/
theorem admissible_smallRun (decls : InternalDecls m) {entry input} (small : SmallRun m src entry input) :
    ∃ dst, Spec.ExternalOracle.Admissible m dst ∧ SmallRun m dst entry input :=
  ⟨_, refuses, decls.smallRun small⟩

/-- The oracles can disagree arbitrarily, including on ill-formed requests. The certificate of enough memory sees the
source oracle, so it has to carry over. -/
theorem contract_of (decls : InternalDecls m) {backend : TargetBackend .bits32}
    {entries : Array Name} {entry : Name} (T : TargetModel backend)
    (art : CompiledArtifact backend m.program entries entry) (tgt : TargetOracle)
    (fits : ∀ input init, T.FitsHeadroom art.artifact src tgt m entry input init →
      T.FitsHeadroom art.artifact dst tgt m entry input init)
    (done : MeetsContract T art dst tgt) : MeetsContract T art src tgt := by
  have valid :
      LegalInput m entry (T.slots art.artifact) src (T.HeapRel art.artifact) T.AbiMatches =
      LegalInput m entry (T.slots art.artifact) dst (T.HeapRel art.artifact) T.AbiMatches := by
    funext abi input
    exact propext ⟨legal decls, legal decls⟩
  have rel : ResultRel m src (T.HeapRel art.artifact) = ResultRel m dst (T.HeapRel art.artifact) := by
    funext t s
    simp only [ResultRel, caches_eq (src := src) (dst := dst) decls]
  obtain ⟨refines, room, cut⟩ := done
  unfold MeetsContract
  simp only [valid, rel, source_eq (src := src) (dst := dst) decls]
  exact ⟨refines, fun input init legal start enough => room input init legal start (fits input init enough), cut⟩

/-- Use the compiler proof at one admissible oracle, then return to the
caller's oracle for every legal input, result, and headroom judgment. -/
theorem arbitrary_oracle (decls : InternalDecls m) {reuse : FirTalos.Concrete.Hosting} {services : HostServices}
    {entries : Array Name} {entry : Name}
    {art : CompiledArtifact FirTalos.hostedBackend m.program entries entry} {tgt : TargetOracle}
    (proof : ∀ oracle, Spec.ExternalOracle.Admissible m oracle →
      MeetsContract (hostedModelIn reuse services) art oracle tgt) :
    MeetsContract (hostedModelIn reuse services) art src tgt := by
  refine decls.contract_of _ art tgt ?_ (proof _ refuses)
  rintro input init ⟨within, prims, _, _, small⟩
  exact ⟨within, prims, ⟨refuses, fun req _ _ wf => (decls.no_request req wf).elim,
    fun req _ _ _ _ _ wf => (decls.no_request req wf).elim⟩,
    fun req _ _ _ _ _ wf => (decls.no_request req wf).elim, decls.smallRun small⟩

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
    (kept : ty ≠ .void) :
    MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices) h src tgt := by
  apply decls.arbitrary_oracle
  intro oracle admissible
  exact compiled_meetsContract_of_regular_protocol h oracle tgt accepted (closuresReady_of_compile h) admissible
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
    found regular isCode repr kept

end FirTalos.Linking
