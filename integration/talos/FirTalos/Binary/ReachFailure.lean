module

public import FirTalos.Binary.ExternalOutcome

/-!
# Invariants at reached external calls

`AtDispatch` quantifies over the requests for which evaluation has reached
a call and bound the arguments. `AtDispatch.kept` applies a proof about
one such request at the corresponding step of the source execution.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler.Contract

/-- Only bound requests at a call in this run have to satisfy `P`. -/
def AtDispatch (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput)
    (P : Spec.Request .bits32 → Prop) : Prop :=
  ∀ {n f xs fr now q}, Spec.atTime m π src (Spec.start m entry input.args input.rt) n =
    .inr ⟨.call f xs, fr, now⟩ → Spec.Dispatched m f xs q → P q

/-- Preservation on a successful call to a particular external declaration. -/
def PreservesAt (m : Spec.Module) (I : Array (Spec.Event .bits32) → Nat → Prop)
    (b : Spec.ExternalOracle .bits32) (q : Spec.Request .bits32) : Prop :=
  ∀ d, m.program.findDecl? q.name = some d → d.value = .extern q.attr →
    q.publicIO = (m.metaOf q.name).publicIO → ∀ {rt rt' : Spec.Runtime .bits32} {v},
    Spec.external b q rt = .ok (rt', v) → I rt.trace rt.world → I rt'.trace rt'.world

/-- Preservation for the actual call about to run, including argument binding. -/
def OnCall (m : Spec.Module) (I : Array (Spec.Event .bits32) → Nat → Prop)
    (b : Spec.ExternalOracle .bits32) (s : Spec.State .bits32) : Prop :=
  ∀ {f xs}, s.control = .call f xs → ∀ {q rt' v}, Spec.Dispatched m f xs q →
    Spec.external b q s.rt = .ok (rt', v) →
    I s.rt.trace s.rt.world → I rt'.trace rt'.world

/-- Only executed calls have to preserve the trace and the world. -/
def ReachedKept (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (b : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput)
    (I : Array (Spec.Event .bits32) → Nat → Prop) : Prop :=
  ∀ {n s}, Spec.atTime m π b (Spec.start m entry input.args input.rt) n = .inr s →
    OnCall m I b s

theorem AtDispatch.kept {m : Spec.Module} {π : Spec.ExclusivityPolicy .bits32}
    {src : Spec.ExternalOracle .bits32} {entry : Name} {input : SourceInput}
    {P : Spec.Request .bits32 → Prop} {I : Array (Spec.Event .bits32) → Nat → Prop}
    (calls : AtDispatch m π src entry input P)
    (preserves : ∀ q, P q → PreservesAt m I src q) :
    ReachedKept m π src entry input I := by
  intro n st run f xs ctl q rt' v sent ok same
  rcases st with ⟨c, fr, now⟩
  change c = .call f xs at ctl
  subst c
  have keep := preserves q (calls run sent)
  obtain ⟨name, d, found, ext, _, _, io, _⟩ := sent
  subst f
  exact keep d found ext io.symm ok same

end FirTalos.Linking.SourceFailure
