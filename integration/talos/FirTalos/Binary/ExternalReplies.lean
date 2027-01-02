module

public import FirTalos.Binary.ExternalRequests
public import FirTalos.Binary.ExternalArity
public import FirTalos.Binary.ExternalOracleBridge
public import FirTalos.Binary.ClosedSource
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedResetReuseExec

/-!
# Replies to private calls on a source execution

Only requests dispatched along this run need to be handled. Invalid
arguments may stop the source before dispatch. A successful scalar
primitive has no public report and leaves the world unchanged.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.ExternalOracleBridge
open private NoFail noFail_need noFail_ensure noFail_checkedValue noFail_arrayMapM
  from FirTalos.HostedBalancedRC
open private noFail_bindParams from FirTalos.HostedResetReuseExec
open private noFail_observe from FirTalos.HostedGeneralExternalCall

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
  {entry : Name} {input : SourceInput}

/-- Requests dispatched along this run are ordinary private primitives,
including those with heap arguments. Only success is required. The table
determines the result and acceptance supplies request well-formedness. -/
def ScalarHandled (m : Spec.Module) (src : Spec.ExternalOracle .bits32)
    (entry : Name) (input : SourceInput) : Prop :=
  ∀ n st, Spec.atTime m (Spec.stickyRcPolicy .bits32) src
    (Spec.start m entry input.args input.rt) n = .inr st →
    ∀ f args, st.control = .call f args →
      ∀ q, Spec.Dispatched m f args q → Spec.isPanicCore q.name q.attr = false ∧
        ∃ v h w r, scalarPrimitives.meaning q st.rt.heap st.rt.world = .ok v h w r

private def Checked {α : Type} (p : α → Prop) (x : Spec.Exec α) : Prop :=
  x = .error .invalid ∨ ∃ y, x = .ok y ∧ p y

private theorem proceed {α β : Type} {x : Spec.Exec α} {k : α → Spec.Exec β} {p : β → Prop}
    (ok : NoFail x) (next : ∀ a, x = .ok a → Checked p (k a)) :
    Checked p (x >>= k) := by
  cases x with
  | ok a => exact next a rfl
  | error e =>
    cases e with
    | invalid => exact .inl rfl
    | failure err => exact (ok err rfl).elim

private theorem onReply {q : Spec.Request .bits32} {rt : Spec.Runtime .bits32}
    (priv : PrivateScalarImports m)
    (agrees : Interprets m scalarPrimitives src)
    (wf : q.wellFormed m)
    (handled : ∃ v h w r, scalarPrimitives.meaning q rt.heap rt.world = .ok v h w r) :
    Checked (fun out => out.1.world = rt.world ∧
      Spec.publicTrace m out.1.trace = Spec.publicTrace m rt.trace) (Spec.external src q rt) := by
  have hidden := privateScalarImports_request_private priv wf
  obtain ⟨v, h, w, r, reply⟩ := handled
  have source := (agrees q rt.heap rt.world wf hidden).trans reply
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := leafMeaning_ok
    (run := scalarTable q.name) (q := q) (h := rt.heap) (w := rt.world) reply
  obtain ⟨ordinary, d, found, actual, _⟩ := wf
  unfold Spec.external
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  unfold Spec.ask
  rw [ite_eq_right (by simp [ordinary]), source]
  change Checked _ (do
    let x ← Spec.checkedValue v q.result
    Spec.ensure .fir (decide (rt.heap.size ≤ h.size))
    if !q.publicIO then Spec.ensure .fir (rt.world == rt.world)
    let event := Spec.Event.mk q.name (← q.args.mapM (Spec.observe rt.heap))
      (← Spec.observe h x) rt.world none
    return ({rt with heap := h, world := rt.world, trace := rt.trace.push event}, x))
  refine proceed (noFail_checkedValue _ _) ?_
  intro x _
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  simp only [hidden, Bool.not_false, ↓reduceIte]
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  refine proceed (noFail_arrayMapM (noFail_observe _) _) ?_
  intro xs _
  refine proceed (noFail_observe _ _) ?_
  intro y _
  refine .inr ⟨_, rfl, rfl, ?_⟩
  simp [Spec.publicTrace, Spec.isPublic, found, actual, ordinary,
    priv _ _ found _ actual]

private theorem regularCall {st : Spec.State .bits32} {f : Name} {args : Array (Spec.Value .bits32)}
    {d : Spec.Decl} {attr : ExternAttrData}
    (found : m.program.findDecl? f = some d) (value : d.value = .extern attr)
    (accepted : Accepted m entry)
    (priv : PrivateScalarImports m) (agrees : Interprets m scalarPrimitives src)
    (handled : ∀ q, Spec.Dispatched m f args q → Spec.isPanicCore q.name q.attr = false ∧
      ∃ v h w r, scalarPrimitives.meaning q st.rt.heap st.rt.world = .ok v h w r) :
    Checked (fun next => (∃ v mode, next.control = .ret v mode) ∧
      next.rt.world = st.rt.world ∧ Spec.publicTrace m next.rt.trace = Spec.publicTrace m st.rt.trace ∧
      next.frames = st.frames) (Spec.invoke m src st f args) := by
  unfold Spec.invoke
  rw [found]
  have get (k : Spec.Decl → Spec.Exec (Spec.State .bits32)) :
      (Spec.need (some d) >>= k) = k d := rfl
  rw [get]
  refine proceed noFail_bindParams ?_
  intro env bound
  refine proceed (noFail_need _) ?_
  intro result typeAt
  have regular := regular_of_scalar_dispatch (rt := st.rt) accepted found value bound
    (Spec.need_ok typeAt) (fun q sent => (handled q sent).2)
  simp only [regular, value]
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  refine proceed (noFail_arrayMapM (fun _ => noFail_need _) _) ?_
  intro xs canon
  let q : Spec.Request .bits32 :=
    ⟨f, d.params, result, xs, (m.metaOf f).publicIO, attr, (m.metaOf f).resultMode⟩
  have dispatch : Spec.Dispatched m f args q :=
    ⟨rfl, d, found, value, rfl, Spec.need_ok typeAt, rfl, rfl, env, bound, canon⟩
  obtain ⟨ordinary, success⟩ := handled q dispatch
  have wf := dispatched_wellFormed_of_accepted accepted dispatch ordinary
  rcases onReply (rt := st.rt) priv agrees wf success with invalid | ⟨⟨rt, v⟩, ok, world, trace⟩
  · dsimp [q] at invalid
    rw [invalid]
    exact .inl rfl
  · dsimp [q] at ok
    rw [ok]
    exact .inr ⟨_, rfl, ⟨_, _, rfl⟩, world, trace, rfl⟩

/-- Derive preservation of the public trace, world and caller stack
for a dispatched private external. Ill-formed arguments can stop the
machine before it reaches the oracle. -/
theorem ScalarHandled.invoke (handled : ScalarHandled m src entry input)
    (priv : PrivateScalarImports m) (agrees : Interprets m scalarPrimitives src)
    {n : Nat} {st : Spec.State .bits32} {f : Name} {args : Array (Spec.Value .bits32)}
    (atState : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr st)
    (call : st.control = .call f args)
    {d : Spec.Decl} {attr : ExternAttrData}
    (found : m.program.findDecl? f = some d) (value : d.value = .extern attr)
    (accepted : Accepted m entry) :
    Spec.invoke m src st f args = .error .invalid ∨
      ∃ next, Spec.invoke m src st f args = .ok next ∧
        (∃ v mode, next.control = .ret v mode) ∧
        next.rt.world = st.rt.world ∧
        Spec.publicTrace m next.rt.trace = Spec.publicTrace m st.rt.trace ∧
        next.frames = st.frames :=
  regularCall found value accepted priv agrees (handled n st atState f args call)

end FirTalos.Linking
