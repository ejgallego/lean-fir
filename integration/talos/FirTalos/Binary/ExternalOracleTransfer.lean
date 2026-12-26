import Fir.Compiler.Contract

/-!
# Transfer small source runs between equal private replies

The binary headroom result is about the source module.  A smallness witness
for another oracle can be transferred when the two oracles agree on private
requests made at every state reached by that witness.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ExternalOracleTransfer

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
  {entry : Name} {input : SourceInput}

private theorem external_eq_of_reply_eq
    {q : Spec.Request .bits32} {rt : Spec.Runtime .bits32}
    (replyEq : src q rt.heap rt.world = other q rt.heap rt.world) :
    Spec.external src q rt = Spec.external other q rt := by
  by_cases panic : Spec.isPanicCore q.name q.attr
  · simp [Spec.external, Spec.ask, panic]
  · simp [Spec.external, Spec.ask, panic, replyEq]

private theorem dispatched_private
    (privateExternal : ∀ name d, m.program.findDecl? name = some d → ∀ attr,
      d.value = .extern attr → (m.metaOf name).publicIO = false)
    {callee : Name} {xs : Array (Spec.Value .bits32)} {q : Spec.Request .bits32}
    (dispatch : Spec.Dispatched m callee xs q) : q.publicIO = false := by
  rcases dispatch with ⟨name, d, found, ext, _, _, io, _, _, _, _⟩
  rw [← io]
  exact privateExternal callee d found q.attr ext

private theorem sameBind {α β : Type} {x : Spec.Exec α}
    {f g : α → Spec.Exec β}
    (same : ∀ a, x = .ok a → f a = g a) :
    (x >>= f) = (x >>= g) := by
  cases x with
  | error error => rfl
  | ok a => exact same a rfl

private theorem invoke_eq_of_dispatchedReplies
    {st : Spec.State .bits32} {f : Name} {args : Array (Spec.Value .bits32)}
    (privateExternal : ∀ name d, m.program.findDecl? name = some d → ∀ attr,
      d.value = .extern attr → (m.metaOf name).publicIO = false)
    (replyEq : ∀ q, Spec.Dispatched m f args q → q.publicIO = false →
      src q st.rt.heap st.rt.world = other q st.rt.heap st.rt.world) :
    Spec.invoke m src st f args = Spec.invoke m other st f args := by
  unfold Spec.invoke
  refine sameBind ?_
  intro d found
  refine sameBind ?_
  intro env bound
  refine sameBind ?_
  intro result resultAt
  dsimp only
  cases valueEq : d.value with
  | code body => rfl
  | extern attr =>
      cases (m.metaOf f).initClass
      repeat' first | rfl | (refine sameBind ?_; intro extArgs argsAt) | split
      all_goals
        let q : Spec.Request .bits32 :=
          ⟨f, d.params, result, extArgs, (m.metaOf f).publicIO, attr,
            (m.metaOf f).resultMode⟩
        have declFound : m.program.findDecl? f = some d := Spec.need_ok found
        have resultType : ImpureType.ofExpr? d.type = some result := Spec.need_ok resultAt
        have dispatch : Spec.Dispatched m f args q := by
          refine ⟨rfl, d, declFound, valueEq, rfl, resultType, rfl, rfl,
            env, bound, argsAt⟩
        have privateIo := dispatched_private privateExternal dispatch
        have sameReply := replyEq q dispatch privateIo
        rw [external_eq_of_reply_eq sameReply]

private theorem step_eq_of_dispatchedReplies
    {st : Spec.State .bits32}
    (privateExternal : ∀ name d, m.program.findDecl? name = some d → ∀ attr,
      d.value = .extern attr → (m.metaOf name).publicIO = false)
    (replyEq : ∀ f xs q, st.control = .call f xs →
      Spec.Dispatched m f xs q → q.publicIO = false →
      src q st.rt.heap st.rt.world = other q st.rt.heap st.rt.world) :
    Spec.step m (Spec.stickyRcPolicy .bits32) src st =
      Spec.step m (Spec.stickyRcPolicy .bits32) other st := by
  cases st with
  | mk control frames rt =>
    cases control <;> try rfl
    case call f args =>
        have invokes : Spec.invoke m src ⟨.call f args, frames, rt⟩ f args =
            Spec.invoke m other ⟨.call f args, frames, rt⟩ f args := by
          apply invoke_eq_of_dispatchedReplies privateExternal
          intro q dispatch privateIo
          exact replyEq f args q rfl dispatch privateIo
        simp [Spec.step, Spec.advance, invokes]

/-- A bounded, safe `SmallRun` transfers to another oracle when their replies
agree on the exact private requests dispatched by every state reached by the
other run. The premise only ranges over `Dispatched` requests: malformed
requests and unrelated imports require no agreement. -/
theorem smallRun_of_reachableDispatchedReplies
    (privateExternal : ∀ name d, m.program.findDecl? name = some d → ∀ attr,
      d.value = .extern attr → (m.metaOf name).publicIO = false)
    (replyEq : ∀ n s,
      Spec.atTime m (Spec.stickyRcPolicy .bits32) other
        (Spec.start m entry input.args input.rt) n = .inr s →
      ∀ f xs q, s.control = .call f xs → Spec.Dispatched m f xs q →
        q.publicIO = false → src q s.rt.heap s.rt.world = other q s.rt.heap s.rt.world)
    (small : SmallRun m other entry input) :
    SmallRun m src entry input := by
  have equalAt : ∀ n,
      Spec.atTime m (Spec.stickyRcPolicy .bits32) src
        (Spec.start m entry input.args input.rt) n =
      Spec.atTime m (Spec.stickyRcPolicy .bits32) other
        (Spec.start m entry input.args input.rt) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [Spec.atTime, ih]
        cases reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) other
          (Spec.start m entry input.args input.rt) n with
        | inl result => rfl
        | inr state =>
            apply step_eq_of_dispatchedReplies privateExternal
            intro f xs q call dispatch privateIo
            exact replyEq n state reached f xs q call dispatch privateIo
  refine ⟨?_, ?_⟩
  · intro n trace wrong
    apply small.1 n trace
    exact (equalAt n).symm.trans wrong
  · intro n state reached
    apply small.2 n state
    rw [← equalAt n]
    exact reached

end FirTalos.Binary.ExternalOracleTransfer
