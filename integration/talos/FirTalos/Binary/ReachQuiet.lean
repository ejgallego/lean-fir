module

public import FirTalos.Binary.SourceFailure
public import FirTalos.Binary.ExternalWarmRuns

/-!
# Privacy of the requests in a run

A private request preserves the caller's world. Under a strict oracle,
it also keeps the public trace empty. Both proofs concern one request
and apply to all the calls reached by the source execution.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {π : Spec.ExclusivityPolicy .bits32}
  {entry : Name} {input : SourceInput}

/-! ## 1. The strict host -/

/-- `src` where it answers without a report. Every other call is refused with the reason `reason`. -/
def strict (reason : String) (src : Spec.ExternalOracle .bits32) : Spec.ExternalOracle .bits32 := fun q h w =>
  match src q h w with
  | .ok v h' w' none => .ok v h' w' none
  | _ => .refuse reason

theorem strict_ok {reason : String} {q : Spec.Request .bits32} {h h' : Spec.Heap .bits32} {w w' : Nat}
    {v : Spec.Value .bits32} {r : Option String} :
    strict reason src q h w = .ok v h' w' r ↔ src q h w = .ok v h' w' r ∧ r = none := by
  unfold strict
  rcases src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;> simp <;> aesop

theorem strict_admissible {reason : String} (ok : Spec.ExternalOracle.Admissible m src) :
    Spec.ExternalOracle.Admissible m (strict reason src) where
  preserves := fun rt caller q o wf call v h w r reply =>
    ok.preserves rt caller q o wf call v h w r (strict_ok.mp reply).1
  equivariant := by
    intro ρ q args h k w heaps vals
    have same := ok.equivariant ρ q args h k w heaps vals
    unfold strict
    rcases left : src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;>
      rcases right : src { q with args } k w with ⟨_, _, _, _ | _⟩ | _ | _ <;>
        rw [left, right] at same <;> simp_all [Spec.Renaming.reply]

theorem strict_follows (reason : String) : Follows True src (strict reason src) := by
  intro q h w
  unfold strict
  rcases reply : src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;> simp

theorem strict_follows_strict {r s : String} (ne : s ≠ r) : Follows False (strict s src) (strict r src) := by
  intro q h w
  unfold strict
  rcases reply : src q h w with ⟨_, _, _, _ | _⟩ | _ | _ <;> simp [ne]

theorem follows_self : Follows True src src := by
  intro q h w
  cases src q h w <;> simp

/-! ## 2. The trace and the world -/

/-- An ordinary private request is outside the panic path and has no public I/O. -/
def OrdinaryPrivate (q : Spec.Request .bits32) : Prop :=
  Spec.isPanicCore q.name q.attr = false ∧ q.publicIO = false

/-- Only bound external calls of this run have to be ordinary and private. -/
def PrivateRun (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput) : Prop :=
  AtDispatch m π src entry input OrdinaryPrivate

private theorem external_ok {q : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (ordinary : Spec.isPanicCore q.name q.attr = false) (priv : q.publicIO = false)
    (ok : Spec.external src q rt = .ok (rt', v)) :
    ∃ u h w r xs y, src q rt.heap rt.world = .ok u h w r ∧ w = rt.world ∧ rt'.world = rt.world ∧
      rt'.trace = rt.trace.push ⟨q.name, xs, y, w, r⟩ := by
  unfold Spec.external at ok
  obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
  unfold Spec.ask at ok
  simp only [ordinary, priv, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_false] at ok
  cases reply : src q rt.heap rt.world with
  | refuse => rw [reply] at ok; cases ok
  | panic => rw [reply] at ok; cases ok
  | ok u h w r =>
    rw [reply] at ok
    obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
    obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
    obtain ⟨_, same, ok⟩ := Spec.bind_ok ok
    obtain ⟨xs, _, ok⟩ := Spec.bind_ok ok
    obtain ⟨y, _, ok⟩ := Spec.bind_ok ok
    cases ok
    have same := Spec.ensure_ok same
    exact ⟨u, h, w, r, xs, y, rfl, by simpa using same, by simpa using same, rfl⟩

/-- The world is the one of the caller, and it was so after each event. -/
def InWorld (w₀ : Nat) (tr : Array (Spec.Event .bits32)) (w : Nat) : Prop :=
  w = w₀ ∧ ∀ e ∈ tr, e.worldAfter = w₀

theorem world_of_private (w₀ : Nat) (q : Spec.Request .bits32) (privateCall : OrdinaryPrivate q) :
    PreservesAt m (InWorld w₀) src q := by
  intro _ _ _ _ rt rt' v ok same
  obtain ⟨ordinary, priv⟩ := privateCall
  obtain ⟨_, _, _, _, _, _, _, after, world, trace⟩ := external_ok ordinary priv ok
  change rt'.world = w₀ ∧ ∀ e ∈ rt'.trace, e.worldAfter = w₀
  refine ⟨world.trans same.1, fun e mem => ?_⟩
  rw [trace, Array.mem_push] at mem
  rcases mem with mem | rfl
  · exact same.2 e mem
  · exact after.trans same.1

/-- The trace has no public event, and the world is the one of the caller. -/
def Quiet (m : Spec.Module) (w₀ : Nat) (tr : Array (Spec.Event .bits32)) (w : Nat) : Prop :=
  Spec.publicTrace m tr = #[] ∧ w = w₀

/-- A successful strict private request leaves the public trace and world unchanged. -/
theorem private_public_eq {q : Spec.Request .bits32} {d : Spec.Decl} {reason : String}
    (privateCall : OrdinaryPrivate q)
    (found : m.program.findDecl? q.name = some d) (ext : d.value = .extern q.attr)
    (io : q.publicIO = (m.metaOf q.name).publicIO)
    {rt rt' : Spec.Runtime .bits32} {v}
    (ok : Spec.external (strict reason src) q rt = .ok (rt', v)) :
    Spec.publicTrace m rt'.trace = Spec.publicTrace m rt.trace ∧ rt'.world = rt.world := by
  obtain ⟨ordinary, priv⟩ := privateCall
  obtain ⟨u, h, w, r, xs, y, reply, _, world, trace⟩ := external_ok ordinary priv ok
  obtain ⟨_, rfl⟩ := strict_ok.mp reply
  refine ⟨?_, world⟩
  have hidden : Spec.isPublic m (⟨q.name, xs, y, w, none⟩ : Spec.Event .bits32) = false := by
    simp [Spec.isPublic, found, ext, ordinary, io.symm.trans priv]
  rw [trace, Spec.publicTrace, Array.filter_push, hidden]
  rfl

theorem quiet_of_private (reason : String) (w₀ : Nat)
    (q : Spec.Request .bits32) (privateCall : OrdinaryPrivate q) :
    PreservesAt m (Quiet m w₀) (strict reason src) q := by
  intro d found ext io rt rt' v ok same
  obtain ⟨trace, world⟩ := private_public_eq privateCall found ext io ok
  exact ⟨trace.trans same.1, world.trans same.2⟩

theorem kept_quiet_at (reason : String)
    (calls : PrivateRun m π (strict reason src) entry input) (w₀ : Nat) :
    ReachedKept m π (strict reason src) entry input (Quiet m w₀) := by
  intro n st run
  exact AtDispatch.kept calls (quiet_of_private reason w₀) run

end FirTalos.Linking.SourceFailure
