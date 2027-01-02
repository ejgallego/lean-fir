module

public import Fir.Compiler.PrimitiveHost
public import FirTalos.HostedSimpleGround
import all FirTalos.HostedVoidEntry

/-!
# Hosted contracts for private scalar externals

Private external requests interpreted by `scalarPrimitives` are served by the
same leaf table in the hosted machine.  This connects that concrete target
oracle to the hosted regular and ground contract theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalOracleBridge

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives
open Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete
open FirTalos.HostedSteps

variable {mod : Spec.Module} {entries : Array Name} {entry : Name} {tables : ClosureTables}

/-- Every external declaration in the module is private. -/
def PrivateScalarImports (m : Spec.Module) : Prop :=
  ∀ f d, m.program.findDecl? f = some d → ∀ attr, d.value = .extern attr →
    (m.metaOf f).publicIO = false

/-- Declared private scalar tables return only immediate or scalar contents.
Coverage by the chosen external family supplies this for every request. -/
def ModuleScalarNoLeaf (m : Spec.Module) : Prop :=
  ∀ (q : Spec.Request .bits32), q.wellFormed m → ∀ (args : List Content) (c : Content),
    scalarTable q.name args = some c →
    ∀ o, c ≠ .leaf o

/-- A well-formed request for a private external cannot be observed. -/
theorem privateScalarImports_request_private
    (privateImports : PrivateScalarImports mod) {q : Spec.Request .bits32}
    (wf : q.wellFormed mod) : q.publicIO = false := by
  obtain ⟨_, d, found, external, _, _, publicEq, _, _⟩ := wf
  rw [← publicEq]
  exact privateImports q.name d found q.attr external

theorem PrivateScalarImports.name (priv : PrivateScalarImports mod) {q : Spec.Request .bits32}
    (wf : q.wellFormed mod) : (mod.metaOf q.name).publicIO = false :=
  let ⟨_, d, found, ext, _⟩ := wf
  priv _ d found _ ext

/-- Every external declaration except `panicCore` is private. For a binary without imports this follows from
`PublicImported`, whatever the program declares. -/
def PrivatePrimitives (m : Spec.Module) : Prop :=
  ∀ f d, m.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Spec.isPanicCore f attr = false →
    (m.metaOf f).publicIO = false

theorem PrivateScalarImports.primitives (priv : PrivateScalarImports mod) : PrivatePrimitives mod :=
  fun f d found attr ext _ => priv f d found attr ext

theorem request_private_of_name {q : Spec.Request .bits32} (wf : q.wellFormed mod)
    (io : (mod.metaOf q.name).publicIO = false) : q.publicIO = false :=
  let ⟨_, _, _, _, _, _, same, _⟩ := wf
  same.symm.trans io

/-- Concrete target implementation for private scalar primitives. -/
def scalarExternalTarget (m : Spec.Module) : TargetOracle :=
  withPublicHost m scalarTable (fun _ _ _ _ => .refuse "no public host")

/-- The scalar primitive table and the host table are the same function. -/
private theorem scalarMeaning_eq_table (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (w : Nat) :
    scalarPrimitives.meaning q h w = (leafPrimitives scalarTable).meaning q h w := rfl

private theorem meaning_nonleaf_of_table
    (noLeaf : ModuleScalarNoLeaf mod) {q : Spec.Request .bits32}
    (wf : q.wellFormed mod) {h : Spec.Heap .bits32} {w : Nat} {c : Content}
    (ok : (leafPrimitives scalarTable).meaning q h w = .ok (build h c).2 (build h c).1 w) :
    ∀ o, c ≠ .leaf o := by
  obtain ⟨_, _, ⟨args, tableValue, contentsEq, tableEq, fine, typed, valueEq, heapEq, _, _⟩⟩ :=
    leafMeaning_ok ok
  change ∀ (q : Spec.Request .bits32), q.wellFormed mod → ∀ (args : List Content) (c : Content),
    scalarTable q.name args = some c → ∀ o, c ≠ .leaf o at noLeaf
  intro o is
  subst c
  have sizeEq := congrArg Array.size heapEq
  cases tableValue with
  | erased => simp [build, Spec.alloc] at sizeEq
  | scalar x => simp [build, Spec.alloc] at sizeEq
  | tagged n p => simp [build, Spec.alloc] at sizeEq
  | leaf other => exact (noLeaf q wf args (.leaf other) tableEq other rfl).elim

private theorem scalarExternalTarget_eq_leafHost
    {q : Spec.Request .bits32} (io : (mod.metaOf q.name).publicIO = false) (args : Array ConcreteValue)
    (mem : MemoryState) (w : Nat) :
    scalarExternalTarget mod q.name args mem w = leafHost mod scalarTable q.name args mem w := by
  simp [scalarExternalTarget, withPublicHost, io]

/-- The ordinary frontier allocation used by `leafHost` preserves both parts
of `MemRel true`, including the released-block invariant. -/
private theorem answer_related_memRel
    {h : Spec.Heap .bits32} {mem : MemoryState} {am : AddrMap}
    (rel : MemRel true tables h mem am) (w : Nat) {c : Content}
    (fine : answerable c = true) (noLeaf : ∀ o, c ≠ .leaf o) :
    (∃ e, answer mem w c = .exhausted e) ∨
      ∃ x nextMem nextMap, answer mem w c = .ok x nextMem w none ∧
        h.size ≤ (build h c).1.size ∧ am.Extends nextMap ∧
        MemRel true tables (build h c).1 nextMem nextMap ∧
        SpecValueRel nextMap x (build h c).2 := by
  cases c with
  | erased =>
    refine .inr ⟨.word32 .zero, mem, am, rfl, ?_, .refl _, rel, .erased⟩
    simp [build]
  | scalar x =>
    refine .inr ⟨lane x, mem, am, rfl, ?_, .refl _, rel, lane_rel x⟩
    simp [build]
  | tagged n p =>
    refine .inr ⟨.word32 (.encodeImmediate n p), mem, am, rfl, ?_, .refl _, rel, .tagged n p⟩
    simp [build]
  | leaf o => exact (noLeaf o rfl).elim

/-- `leafHost` implements every private scalar request admitted by the source
oracle, with the heap relation used by the hosted machine. -/
theorem privateScalarLeaf_oracleRel
    (privateImports : PrivateScalarImports mod)
    (noLeaf : ModuleScalarNoLeaf mod)
    {src : Spec.ExternalOracle .bits32}
    (agrees : Interprets mod scalarPrimitives src) :
    OracleRel mod (MemRel true tables) src (scalarExternalTarget mod) := by
  intro q h mem am args w wf typed live rel vals
  have isPrivate := privateScalarImports_request_private privateImports wf
  have srcEq : src q h w = (leafPrimitives scalarTable).meaning q h w := by
    calc
      src q h w = scalarPrimitives.meaning q h w := agrees q h w wf isPrivate
      _ = (leafPrimitives scalarTable).meaning q h w := scalarMeaning_eq_table q h w
  have targetEq := scalarExternalTarget_eq_leafHost (privateImports.name wf) args mem w
  rcases leafHost_agrees (tables := tables) mod scalarTable w wf live rel.heap vals with
    ⟨reason, source, target⟩ | ⟨c, fine, source, target⟩
  · rw [srcEq, source, targetEq, target]
  · have contentNoLeaf := meaning_nonleaf_of_table (mod := mod) noLeaf wf source
    rcases answer_related_memRel (tables := tables) rel w fine contentNoLeaf with
      ⟨witness, exhausted⟩ | ⟨x, nextMem, nextMap, answerEq, size, mapExt, nextRel, valueRel⟩
    · rw [srcEq, source]
      exact .inl ⟨witness, by rw [targetEq, target, exhausted]⟩
    · rw [srcEq, source]
      exact .inr ⟨x, nextMem, nextMap, none, by rw [targetEq, target, answerEq],
        size, mapExt, nextRel, valueRel, by simp [isPrivate]⟩

/-- The concrete leaf host is frugal at every `MemRel` reuse setting. -/
theorem privateScalarLeaf_frugal
    (privateImports : PrivateScalarImports mod)
    {src : Spec.ExternalOracle .bits32}
    (agrees : Interprets mod scalarPrimitives src) :
    Frugal mod (MemRel true tables) src (scalarExternalTarget mod) := by
  intro q h mem am args w wf typed live rel vals
  have isPrivate := privateScalarImports_request_private privateImports wf
  have srcEq : src q h w = (withPublic scalarPrimitives
      (fun _ _ _ => .refuse "no public host")) q h w := by
    calc
      src q h w = scalarPrimitives.meaning q h w := agrees q h w wf isPrivate
      _ = (withPublic scalarPrimitives (fun _ _ _ => .refuse "no public host")) q h w := by
        simp [withPublic, isPrivate]
  have hosted := scalar_frugal (tables := tables) mod
  have hostedAt := hosted q h mem am args w wf typed live rel.heap vals
  refine ⟨?_, ?_⟩
  · intro v h' w' report ok room e
    have fixedOk := ok
    rw [srcEq] at fixedOk
    exact hostedAt.1 v h' w' report fixedOk room e
  · intro v h' w' report x mem' z event ok target
    have fixedOk := ok
    rw [srcEq] at fixedOk
    exact hostedAt.2 v h' w' report x mem' z event fixedOk target

/-- The host package consumed by the regular hosted protocol. -/
theorem privateScalarLeaf_hosts
    (privateImports : PrivateScalarImports mod)
    (noLeaf : ModuleScalarNoLeaf mod)
    {src : Spec.ExternalOracle .bits32}
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src) :
    Hosts mod scalarPrimitives (MemRel true tables) src (scalarExternalTarget mod) := by
  refine ⟨admissible, agrees, privateScalarLeaf_oracleRel
    (tables := tables) privateImports noLeaf agrees⟩

/-- Full hosted contract for every accepted regular entry, void or valued,
when all imports are private scalar externals interpreted by the leaf table. -/
theorem hostedMeetsContract_regular_with_externals
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32)
    (accepted : Accepted mod entry)
    (_empty : art.artifact.symbolic.initializers = #[])
    (privateImports : PrivateScalarImports mod)
    (noLeaf : ModuleScalarNoLeaf mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (regular : (mod.metaOf entry).initClass = .regular) :
    MeetsContract (hostedModelIn (.lists FirTalos.Concrete.CallGuard.strict) hostedServices)
      art src (scalarExternalTarget mod) := by
  exact compiled_meetsContract_of_protocol art src (scalarExternalTarget mod) accepted (closuresReady_of_compile art) admissible
    (privateScalarLeaf_oracleRel
      (tables := ClosureTables.ofModule art.artifact.symbolic) privateImports noLeaf agrees).paid
    (.inl regular)

open private compiled_code_entry from FirTalos.HostedVoidEntry

/-- Empty slots and a ground entry select the hosted ground protocol.
The parameter list must be empty under the accepted metadata. -/
theorem hostedMeetsContract_ground_with_externals
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32)
    (accepted : Accepted mod entry)
    (empty : art.artifact.symbolic.initializers = #[])
    (privateImports : PrivateScalarImports mod)
    (noLeaf : ModuleScalarNoLeaf mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (ground : (mod.metaOf entry).initClass = .simpleGround) :
    MeetsContract (hostedModelIn (.lists FirTalos.Concrete.CallGuard.strict) hostedServices)
      art src (scalarExternalTarget mod) := by
  have unslotted : entry ∉ instanceSlots art.artifact := by
    unfold instanceSlots
    rw [cacheDeclarationNames art.artifact, empty]
    simp
  obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
  have nullary : d.params = #[] := by
    cases emptyParams : d.params.isEmpty with
    | true => simpa using emptyParams
    | false =>
      have reg := regular_of_nonempty_params accepted found emptyParams
      rw [ground] at reg
      cases reg
  exact compiled_meetsContract_of_simpleGround art src (scalarExternalTarget mod) accepted (closuresReady_of_compile art)
    admissible (privateScalarLeaf_oracleRel privateImports noLeaf agrees)
    (.inr unslotted) found nullary ground code repr

end FirTalos.Binary.ExternalOracleBridge
