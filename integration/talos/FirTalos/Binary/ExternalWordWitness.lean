module

public import FirTalos.Binary.ExternalWordArgs
public import FirTalos.Binary.ExternalWordLanes
public import FirTalos.Binary.ExternalWordHost
public import FirTalos.Binary.ExternalWordHandled

/-!
# Results of private word calls in a binary headroom witness

Use the empty heap to read back a primitive table's answer. The arguments
are words, so the answer is the same on every heap with consistent ownership. The witness need not use
the source oracle used for refinement, nor does the current heap have to be
representable.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.CompiledDecode FirTalos.Linking

variable {m : Spec.Module} {entry : Name} {entries : Array Name}
  {q : Spec.Request .bits32} {x : Spec.ScalarValue .bits32}
  {prims : Primitives} {other : Spec.ExternalOracle .bits32}

/-- Ownership of the current state is enough at a scalar request: it takes no
share and reaches no object. -/
theorem scalar_callState {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    (scalars : ∀ v ∈ q.args, ∃ x, v = .scalar x) (own : Spec.Ownership m rt roots o) :
    Spec.CallState m rt roots q o := by
  obtain ⟨closed, sameRoots, _⟩ := scalar_arguments scalars (fun _ => none)
  have own' : Spec.Ownership m rt (Spec.requestRoots roots q) o := by rw [sameRoots]; exact own
  exact ⟨own', fun l hit => (closed _ l hit).elim, own'.callerBacked (by rw [sameRoots])⟩

/-- Read the reply on one heap from the host relation and the actual
scalar service. The input heap supplies both ownership and representation. -/
private theorem initial_answer {art : BinaryArtifact}
    {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    {mem : MemoryState} {am : AddrMap} {args : Array ConcreteValue}
    (hosts : Hosts m prims (binaryHostRel art) other (scalarExternalTarget m))
    (wf : q.wellFormed m) (asks : q.typed rt.heap = true) (typed : q.result = .scalar x.type)
    (scalars : ∀ v ∈ q.args, ∃ x, v = .scalar x)
    (owned : Spec.Ownership m rt roots o)
    (closed : ∀ l, ¬ Spec.Reachable rt.heap q.args l)
    (rel : binaryHostRel art rt.heap mem am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (target : scalarExternalTarget m q.name args mem rt.world = .ok (lane x) mem rt.world none) :
    ∃ a, other q rt.heap rt.world = .ok (.scalar x) a rt.world none := by
  have resp := hosts.related q rt.heap mem am args rt.world wf asks
    (fun l hit => (closed l hit).elim) rel vals
  rw [target] at resp
  cases ok : other q rt.heap rt.world with
  | refuse | panic => rw [ok] at resp; contradiction
  | ok v a w report =>
    rw [ok] at resp
    rcases resp with ⟨_, no⟩ | ⟨_, _, _, _, eq, _, _, _, value, event⟩
    · contradiction
    cases eq
    have post := hosts.admissible.preserves rt roots q o wf
      (scalar_callState scalars owned) v a _ report ok
    have valueType := post.typed
    rw [typed] at valueType
    have result := scalar_of_lane valueType value
    subst v
    cases report with
    | none => exact ⟨a, rfl⟩
    | some r =>
      obtain ⟨xs, obs⟩ := observe_scalars scalars rt.heap
      have ret : Spec.observe a (.scalar x) = .ok (.scalar x) := by
        simp [Spec.observe, Spec.observeAt]
      simp only [Option.isSome_some, Bool.or_true, ↓reduceIte] at event
      cases event _ _ obs ret

/-- Heap-independent part of a witness answer, on every state with
consistent ownership. -/
theorem WordDeclarations.witness {art : BinaryArtifact}
    {n : Name}
    {xs : Array (Spec.Value .bits32)}
    (typed : WordDeclarations m) (accepted : Accepted m entry)
    (priv : PrivateScalarImports m)
    (hosts : Hosts m prims (binaryHostRel art) other (scalarExternalTarget m))
    (dispatch : Spec.Dispatched m n xs q) (asks : q.typed #[] = true)
    {now : Spec.Runtime .bits32} {r : Spec.Roots} {p : Spec.OpenSlots}
    (atCall : Spec.Ownership m now r p) :
    ∃ x : Spec.ScalarValue .bits32,
      scalarPrimitives.meaning q now.heap now.world = .ok (.scalar x) now.heap now.world none ∧
      ∃ k', other q now.heap now.world = .ok (.scalar x) k' now.world none := by
  obtain ⟨wf, scalars, y, tag, ok⟩ := typed.dispatch accepted dispatch
  have own : Spec.Ownership m ({} : Spec.Runtime .bits32) {} Spec.noSlots :=
    ⟨by simp, by simp, by simp, fun _ _ e => by simp at e, by simp [Spec.noSlots],
      ⟨fun _ => 0, fun _ _ _ _ _ e => by simp at e⟩⟩
  obtain ⟨mem, am, rel⟩ := binaryHostRel_represents (art := art) own (by decide) (by simp)
  obtain ⟨closed, _, ⟨args, vals⟩, same⟩ := scalar_arguments scalars am
  have target := scalar_target (priv.name wf) wf (fun l hit => (closed #[] l hit).elim)
    rel.heap vals (ok #[] 0)
  obtain ⟨a, ans⟩ := initial_answer (rt := {}) hosts wf asks tag scalars own (closed #[]) rel vals target
  exact ⟨y, ok _ _, reply_of_same hosts wf (privateScalarImports_request_private priv wf)
    (scalar_callState scalars own) (scalar_callState scalars atCall) (same #[] now.heap) ans⟩

end FirTalos.Binary.ExternalWords
