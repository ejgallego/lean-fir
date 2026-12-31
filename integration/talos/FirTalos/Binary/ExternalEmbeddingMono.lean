module

public import FirTalos.Binary.ExternalEmbedding

/-!
# Monotonicity under extension of a heap correspondence

Every relation in `ExternalEmbedding` only observes pairs already present in
the correspondence. Enlarging the pair relation therefore preserves it.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Lean (Name FVarId)

theorem Extends.refl (ρ : Renaming) : Extends ρ ρ := by
  intro i j pair
  exact pair

theorem Extends.trans {ρ σ τ : Renaming} (first : Extends ρ σ) (second : Extends σ τ) :
    Extends ρ τ := by
  intro i j pair
  exact second (first pair)

theorem V.mono {ρ σ : Renaming} {v w : Val} (rel : V ρ v w) (ext : Extends ρ σ) :
    V σ v w := by
  cases rel with
  | erased => exact .erased
  | scalar x => exact .scalar x
  | tagged n bound => exact .tagged n bound
  | heap pair => exact .heap (ext pair)

theorem Vs.mono {ρ σ : Renaming} {xs ys : Array Val} (rel : Vs ρ xs ys)
    (ext : Extends ρ σ) : Vs σ xs ys := by
  rcases rel with ⟨size, pointwise⟩
  refine ⟨size, ?_⟩
  intro i left right
  exact V.mono (pointwise i left right) ext

theorem Ctor.mono {ρ σ : Renaming} {c d : Constructor .bits32}
    (rel : Ctor ρ c d) (ext : Extends ρ σ) : Ctor σ c d := by
  exact ⟨rel.tag, Vs.mono rel.fields ext, rel.usize, rel.bytes⟩

theorem ObjRel.mono {ρ σ : Renaming} {c d : Obj} (rel : ObjRel ρ c d)
    (ext : Extends ρ σ) : ObjRel σ c d := by
  cases rel with
  | ctor fields => exact .ctor (Ctor.mono fields ext)
  | closure f n fields => exact .closure f n (Vs.mono fields ext)
  | array fields => exact .array (Vs.mono fields ext)
  | boxed s => exact .boxed s
  | string s => exact .string s
  | natural n => exact .natural n
  | integer i => exact .integer i
  | byteArray b => exact .byteArray b
  | opaque_ n => exact .opaque_ n

theorem CellRel.mono {ρ σ : Renaming} {c d : Cell} (rel : CellRel ρ c d)
    (ext : Extends ρ σ) : CellRel σ c d := by
  refine ⟨rel.rc, rel.live, rel.persistent, rel.frozen, rel.charge, ?_⟩
  intro live
  exact ObjRel.mono (rel.obj live) ext

theorem Pairs.mono {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (step : ∀ x y, R x y → S x y) (rel : Pairs R xs ys) : Pairs S xs ys := by
  induction rel with
  | nil => exact .nil
  | cons head tail ih => exact .cons (step _ _ head) ih

theorem Envs.mono {ρ σ : Renaming} {xs ys : List (FVarId × Val)}
    (rel : Envs ρ xs ys) (ext : Extends ρ σ) : Envs σ xs ys :=
  Pairs.mono (fun _ _ pair => ⟨pair.1, V.mono pair.2 ext⟩) rel

theorem Globals.mono {ρ σ : Renaming} {xs ys : List (Name × Val)}
    (rel : Globals ρ xs ys) (ext : Extends ρ σ) : Globals σ xs ys :=
  Pairs.mono (fun _ _ pair => ⟨pair.1, V.mono pair.2 ext⟩) rel

theorem Joins.mono {ρ σ : Renaming}
    {xs ys : List (FVarId × Join .bits32)} (rel : Joins ρ xs ys)
    (ext : Extends ρ σ) : Joins σ xs ys := by
  cases rel with
  | nil => exact .nil
  | cons env inner outer =>
      exact .cons (Envs.mono env ext) (Joins.mono inner ext) (Joins.mono outer ext)

theorem Scopes.mono {ρ σ : Renaming} {s t : Sc} (rel : Scopes ρ s t)
    (ext : Extends ρ σ) : Scopes σ s t :=
  ⟨Envs.mono rel.env ext, Joins.mono rel.joins ext, rel.result⟩

theorem Frames.mono {ρ σ : Renaming} {s t : Frame .bits32} (rel : Frames ρ s t)
    (ext : Extends ρ σ) : Frames σ s t := by
  cases rel with
  | bind x ty b scopes => exact .bind x ty b (Scopes.mono scopes ext)
  | apply values => exact .apply (Vs.mono values ext)
  | cache n => exact .cache n
  | init n k rest e values => exact .init n k rest e (Vs.mono values ext)

theorem Frames.pairs_mono {ρ σ : Renaming} {xs ys : List (Frame .bits32)}
    (rel : Pairs (Frames ρ) xs ys) (ext : Extends ρ σ) : Pairs (Frames σ) xs ys :=
  Pairs.mono (fun _ _ frame => Frames.mono frame ext) rel

theorem Controls.mono {ρ σ : Renaming} {s t : Control .bits32}
    (rel : Controls ρ s t) (ext : Extends ρ σ) : Controls σ s t := by
  cases rel with
  | «initialize» names e values => exact .initialize names e (Vs.mono values ext)
  | call f values => exact .call f (Vs.mono values ext)
  | apply value values => exact .apply (V.mono value ext) (Vs.mono values ext)
  | code body scopes => exact .code body (Scopes.mono scopes ext)
  | ret mode value => exact .ret mode (V.mono value ext)

end FirTalos.Binary.ExternalEmbedding
