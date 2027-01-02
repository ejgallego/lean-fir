module

public import FirTalos.Binary.ExternalEmbeddingCall
public import FirTalos.Binary.ExternalEmbeddingEnv

/-! # Calls of source definitions and scalar externals under heap extension -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

variable {m : Spec.Module} {src other : ExternalOracle .bits32}
  {ρ : Renaming} {s t : St} {f : Name} {xs ys : Array Val}

theorem Both.with_eq {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Exec α} {y : Exec β} (ok : Both R x y) {f : α → Exec γ} {g : β → Exec δ}
    (step : ∀ a b, R a b → x = .ok a → y = .ok b → Both S (f a) (g b)) :
    Both S (x >>= f) (y >>= g) := by
  cases ok with
  | ok rel => exact step _ _ rel rfl rfl
  | error e => exact .error e

private theorem finish_call {d : Spec.Decl} {e g : Spec.Env .bits32} {r : ImpureType}
    {a b : List (Frame .bits32)}
    (st : States ρ s t) (frames : Pairs (Frames ρ) a b)
    (found : m.program.findDecl? f = some d) (env : Envs ρ e g)
    (bound : bindParams [] d.params ys = .ok g)
    (result : ImpureType.ofExpr? d.type = some r)
    (answers : ∀ q, Dispatched m f ys q → Answer src other q t.rt.heap t.rt.world)
    (canon : Both (Vs ρ) (d.params.mapM fun p => need (e.lookup p.fvarId))
      (d.params.mapM fun p => need (g.lookup p.fvarId))) :
    let dispatch := fun (oracle : ExternalOracle .bits32) (rt : Runtime .bits32)
        (env : Spec.Env .bits32) (fs : List (Frame .bits32)) => (do
      match d.value with
      | .code body =>
        return { control := .code { env, result := some r } body, frames := fs, rt }
      | .extern attr =>
        let args ← d.params.mapM fun p => need (env.lookup p.fvarId)
        let q := Request.mk f d.params r args (m.metaOf f).publicIO attr (m.metaOf f).resultMode
        let (rt, v) ← external oracle q rt
        return ⟨.ret v (m.metaOf f).resultMode, fs, rt⟩ : Exec St)
    Both (States ρ) (dispatch src s.rt e a) (dispatch other t.rt g b) := by
  dsimp only
  cases ext : d.value with
  | code body =>
    exact .ok ⟨.code body ⟨env, .nil, rfl⟩, frames, st.rt⟩
  | extern attr =>
    refine canon.with_eq ?_
    intro l u vs _ mapped
    let q : Request .bits32 :=
      ⟨f, d.params, r, u, (m.metaOf f).publicIO, attr, (m.metaOf f).resultMode⟩
    have ans := answers q ⟨rfl, d, found, ext, rfl, result, rfl, rfl, g, bound, mapped⟩
    have eq : l = u := ans.same_args vs
    subst l
    refine (ans.external st.rt).bind ?_
    rintro ⟨left, v⟩ ⟨right, w⟩ ⟨rt, vals⟩
    exact .ok ⟨.ret _ vals, frames, rt⟩

set_option maxHeartbeats 1500000 in
theorem invoke_both (st : States ρ s t) (vals : Vs ρ xs ys)
    (answers : ∀ q, Dispatched m f ys q → Answer src other q t.rt.heap t.rt.world) :
    Both (States ρ) (invoke m src s f xs) (invoke m other t f ys) := by
  have cached : (s.rt.globals.lookup f = none ∧ t.rt.globals.lookup f = none) ∨
      ∃ v w, s.rt.globals.lookup f = some v ∧ t.rt.globals.lookup f = some w ∧ V ρ v w := by
    have both := st.rt.globals.lookup f
    cases l : s.rt.globals.lookup f <;> cases r : t.rt.globals.lookup f <;>
      rw [l,r] at both
    · exact .inl ⟨rfl,rfl⟩
    · exact False.elim both
    · exact False.elim both
    · exact .inr ⟨_,_,rfl,rfl,both⟩
  unfold invoke
  refine (Both.refl _).with_eq ?_
  rintro d _ rfl found _
  refine (bind_related (ps := d.params) .nil vals).with_eq ?_
  intro e g env _ bound
  refine (Both.refl _).with_eq ?_
  rintro r _ rfl result _
  have finish := fun {a b} (frames : Pairs (Frames ρ) a b) =>
    finish_call st frames (need_ok found) env bound (need_ok result) answers
      (env_args env _)
  have empty : xs.isEmpty = ys.isEmpty := by simp [Array.isEmpty, vals.1]
  dsimp only
  rw [empty]
  cases cls : (m.metaOf f).initClass with
  | simpleGround =>
    refine (Both.refl _).bind ?_
    intro _ _ _
    rcases cached with ⟨miss, miss'⟩ | ⟨v, w, hit, hit', vw⟩
    · rw [miss, miss']
      exact finish (.cons (.cache f) st.frames)
    · rw [hit, hit']
      exact .ok ⟨.ret _ vw, st.frames, st.rt⟩
  | initEffect | moduleInit =>
    simp only
    refine Both.bind (R := Eq) ?_ ?_
    · have rel := st.frames
      generalize s.frames = u, t.frames = v at rel ⊢
      cases rel with
      | nil => exact Both.refl _
      | cons first _ => cases first <;> exact Both.refl _
    intro _ _ _
    exact finish st.frames
  | regular =>
    refine (Both.refl _).bind ?_
    intro _ _ _
    exact finish st.frames
  | closedLazy | ioInit =>
    refine (Both.refl _).bind ?_
    intro _ _ _
    rcases cached with ⟨miss, miss'⟩ | ⟨v, w, hit, hit', vw⟩
    · rw [miss, miss']
      first
      | exact .error .invalid
      | simp only [show (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false by rfl,
          Bool.false_eq_true, ↓reduceIte]
        refine Both.bind (R := Eq) ?_ ?_
        · have rel := st.frames
          generalize s.frames = u, t.frames = v at rel ⊢
          cases rel with
          | nil => exact Both.refl _
          | cons first _ => cases first <;> exact Both.refl _
        intro _ _ _
        exact finish (.cons (.cache f) st.frames)
    · rw [hit, hit']
      exact .ok ⟨.ret _ vw, st.frames, st.rt⟩

end FirTalos.Binary.ExternalEmbedding
