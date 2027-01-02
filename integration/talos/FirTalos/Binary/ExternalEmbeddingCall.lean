module

public import FirTalos.Binary.ExternalEmbeddingHeap
public import Fir.LeanIR.Spec.Proofs.ArgsLive
public import FirTalos.Binary.ExternalWordEffect

/-!
# Dispatch of scalar calls in two related source runs

A scalar response agrees on the returned bits, world and report. Its heap
can be larger on the witness side. The relation only uses preservation of
the old prefix there.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.BinaryModel

variable {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
  {ρ : Renaming} {q : Request .bits32} {k : H} {z : Nat}

/-- Each typed right dispatch fixes a result for every left heap, and may append
unobservable cells on the right. The host is not asked about another one. -/
structure Answer (src other : Spec.ExternalOracle .bits32)
    (q : Request .bits32) (k : H) (z : Nat) : Prop where
  normal : isPanicCore q.name q.attr = false
  args : ∀ v ∈ q.args, ∃ x, v = .scalar x
  equal : q.typed k = true → ∃ (x : ScalarValue .bits32) (k' : H), q.result = .scalar x.type ∧
    (∀ h, src q h z = .ok (.scalar x) h z none) ∧
    other q k z = .ok (.scalar x) k' z none ∧ k.size ≤ k'.size ∧
    ∀ i, i < k.size → k'[i]? = k[i]?

theorem witness_answer {entry f : Name} {ys : Array Val} {art : BinaryArtifact}
    {now : Runtime .bits32} {r : Roots} {p : OpenSlots} {prims : Primitives}
    (typed : WordDeclarations m) (accepted : Accepted m entry)
    (priv : PrivateScalarImports m) (agrees : Interprets m scalarPrimitives src)
    (hosts : Hosts m prims (binaryHostRel art) other (scalarExternalTarget m))
    (atCall : Ownership m now r p) (dispatch : Dispatched m f ys q) :
    Answer src other q now.heap now.world := by
  obtain ⟨wf, scalars, x, ty, result⟩ := typed.dispatch accepted dispatch
  refine ⟨wf.1, scalars, fun asks => ?_⟩
  obtain ⟨y, same, next, reply⟩ := typed.witness accepted priv hosts dispatch
    ((Request.typed_scalars scalars _ _).trans asks) atCall
  have eq : x = y := Value.scalar.inj (Reply.ok.inj
    ((result now.heap now.world).symm.trans same)).1
  subst y
  refine ⟨x, next, ty, ?_, reply, scalar_frame hosts.admissible atCall wf scalars reply⟩
  intro h
  rw [agrees q _ _ wf (privateScalarImports_request_private priv wf)]
  exact result _ _

theorem Answer.same_args {xs : Array Val} (a : Answer src other q k z)
    (vs : Vs ρ xs q.args) : xs = q.args := by
  apply Array.ext vs.1
  intro i left right
  obtain ⟨x, eq⟩ := a.args q.args[i] (Array.getElem_mem right)
  have rel := vs.2 i left right
  rw [eq] at rel ⊢
  generalize xs[i] = u at rel ⊢
  cases rel
  rfl

private theorem observe_eq {args : Array Val}
    (scalars : ∀ v ∈ args, ∃ x, v = .scalar x) (h k : H) :
    args.mapM (observe h) = args.mapM (observe k) := by
  have each : ∀ xs : List Val, (∀ v ∈ xs, ∃ x, v = .scalar x) →
      xs.mapM (observe h) = xs.mapM (observe k) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons v vs ih =>
      intro all
      obtain ⟨x, rfl⟩ := all v (by simp)
      simp [observe, observeAt, ih fun u mem => all u (by simp [mem])]
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, each _ (by simpa using scalars)]

private theorem checked (x : ScalarValue .bits32) :
    checkedValue (.scalar x) (.scalar x.type) = .ok (.scalar x) := by
  cases x <;> rfl

private theorem respond {a : Runtime .bits32} {x : ScalarValue .bits32}
    {h : H} {xs : Array (ObservableValue .bits32)}
    (typed : q.typed a.heap = true) (alive : q.argsLive a.heap = true) (normal : isPanicCore q.name q.attr = false) (ty : q.result = .scalar x.type)
    (ok : src q a.heap a.world = .ok (.scalar x) h a.world none)
    (le : a.heap.size ≤ h.size) (obs : q.args.mapM (observe a.heap) = .ok xs) :
    external src q a = .ok
      ({ a with heap := h, trace := a.trace.push ⟨q.name, xs, .scalar x, a.world, none⟩ },
        .scalar x) := by
  rw [external_ask typed alive]
  cases io : q.publicIO <;>
    simp [ask, normal, ok, ty, io, checked, ensure, le, obs, observe, observeAt,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Scalar calls are insensitive to extra cells. The only heap obligation is
that appending an untouched suffix on the right preserves the relation. -/
theorem Answer.external {a b : Runtime .bits32}
    (ans : Answer src other q b.heap b.world)
    (rt : Runtimes ρ a b) :
    Both (fun u v => Runtimes ρ u.1 v.1 ∧ V ρ u.2 v.2)
      (Spec.external src q a) (Spec.external other q b) := by
  have types := Request.typed_scalars ans.args a.heap b.heap
  cases typed : q.typed b.heap with
  | false =>
    rw [external_untyped typed, external_untyped (types.trans typed)]
    exact .error .invalid
  | true =>
  obtain ⟨x, h, tag, left, right, le, frame⟩ := ans.equal typed
  obtain ⟨xs, obs⟩ := observe_scalars ans.args b.heap
  have obs' := (observe_eq ans.args a.heap b.heap).trans obs
  have ok : src q a.heap a.world = .ok (.scalar x) a.heap a.world none := by
    rw [rt.world]
    exact left _
  rw [respond (types.trans typed) (Request.argsLive_scalars ans.args _) ans.normal tag ok (Nat.le_refl _) obs', respond typed (Request.argsLive_scalars ans.args _) ans.normal tag right le obs]
  exact .ok ⟨⟨rt.heap.appendRight le frame, rt.globals, rt.world, by simp only [rt.trace, rt.world]⟩,
    .scalar x⟩

end FirTalos.Binary.ExternalEmbedding
