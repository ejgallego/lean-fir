module

public import Fir.Compiler.Contract

/-!
# Comparing a source run with a run containing additional heap cells

A scalar host may extend the heap even when its returned value contains
no address. Each allocation in the smaller run has a distinct counterpart
in the larger one. All access goes through this partial correspondence.
Dead objects retain their size charge, without a constraint on their fields.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

abbrev Val := Value .bits32
abbrev Obj := HeapObject .bits32
abbrev Cell := HeapCell .bits32
abbrev H := Heap .bits32
abbrev St := State .bits32
abbrev Sc := Scope .bits32

def Extends (ρ σ : Renaming) := ∀ ⦃i j⦄, ρ.pairs i j → σ.pairs i j

inductive V (ρ : Renaming) : Val → Val → Prop where
  | erased : V ρ .erased .erased
  | scalar (x) : V ρ (.scalar x) (.scalar x)
  | tagged (n) (bound) : V ρ (.object (.tagged n bound)) (.object (.tagged n bound))
  | heap {i j} (pair : ρ.pairs i j) : V ρ (.object (.heap i)) (.object (.heap j))

abbrev Vs (ρ : Renaming) := TraceRel (V ρ)

structure Ctor (ρ : Renaming) (c d : Constructor .bits32) : Prop where
  tag : c.tag = d.tag
  fields : Vs ρ c.objectFields d.objectFields
  usize : c.usizeFields = d.usizeFields
  bytes : c.scalarBytes = d.scalarBytes

inductive ObjRel (ρ : Renaming) : Obj → Obj → Prop where
  | ctor {c d} : Ctor ρ c d → ObjRel ρ (.ctor c) (.ctor d)
  | closure {xs ys} (f n) : Vs ρ xs ys → ObjRel ρ (.closure f n xs) (.closure f n ys)
  | array {xs ys} : Vs ρ xs ys → ObjRel ρ (.array xs) (.array ys)
  | boxed (s) : ObjRel ρ (.boxed s) (.boxed s)
  | string (s) : ObjRel ρ (.string s) (.string s)
  | natural (n) : ObjRel ρ (.natural n) (.natural n)
  | integer (i) : ObjRel ρ (.integer i) (.integer i)
  | byteArray (b) : ObjRel ρ (.byteArray b) (.byteArray b)
  | opaque_ (n) : ObjRel ρ (.opaque n) (.opaque n)

structure CellRel (ρ : Renaming) (c d : Cell) : Prop where
  rc : c.rc = d.rc
  live : c.live = d.live
  persistent : c.persistent = d.persistent
  frozen : c.frozen = d.frozen
  charge : objectBytes c.object = objectBytes d.object
  obj : c.live = true → ObjRel ρ c.object d.object

structure Heaps (ρ : Renaming) (h k : H) : Prop where
  size : h.size ≤ k.size
  bytes : heapBytes h ≤ heapBytes k
  total : ∀ i, i < h.size → ∃ j, ρ.pairs i j
  atPair : ∀ ⦃i j⦄, ρ.pairs i j → ∃ c d, h[i]? = some c ∧ k[j]? = some d ∧ CellRel ρ c d

inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairs R [] []
  | cons {x y xs ys} : R x y → Pairs R xs ys → Pairs R (x :: xs) (y :: ys)

/-- Pointwise lookup tables, used for environments and globals. -/
abbrev Bindings {α β : Type} (R : β → β → Prop) :=
  Pairs (fun x y : α × β => x.1 = y.1 ∧ R x.2 y.2)

abbrev Envs (ρ : Renaming) := Bindings (α := FVarId) (V ρ)
abbrev Globals (ρ : Renaming) := Bindings (α := Name) (V ρ)

inductive Joins (ρ : Renaming) : List (FVarId × Join .bits32) → List (FVarId × Join .bits32) → Prop where
  | nil : Joins ρ [] []
  | cons {x d e f i j u v} : Envs ρ e f → Joins ρ i j → Joins ρ u v →
      Joins ρ ((x, ⟨d, e, i⟩) :: u) ((x, ⟨d, f, j⟩) :: v)

structure Scopes (ρ : Renaming) (s t : Sc) : Prop where
  env : Envs ρ s.env t.env
  joins : Joins ρ s.joins t.joins
  result : s.result = t.result

inductive Frames (ρ : Renaming) : Frame .bits32 → Frame .bits32 → Prop where
  | bind {s t} (x ty b) : Scopes ρ s t → Frames ρ (.bind s x ty b) (.bind t x ty b)
  | apply {xs ys} : Vs ρ xs ys → Frames ρ (.apply xs) (.apply ys)
  | cache (n) : Frames ρ (.cache n) (.cache n)
  | init {xs ys} (n k rest e) : Vs ρ xs ys → Frames ρ (.init n k rest e xs) (.init n k rest e ys)

inductive Controls (ρ : Renaming) : Control .bits32 → Control .bits32 → Prop where
  | initialize {xs ys} (ns e) : Vs ρ xs ys → Controls ρ (.initialize ns e xs) (.initialize ns e ys)
  | call {xs ys} (f) : Vs ρ xs ys → Controls ρ (.call f xs) (.call f ys)
  | apply {v w xs ys} : V ρ v w → Vs ρ xs ys → Controls ρ (.apply v xs) (.apply w ys)
  | code {s t} (b) : Scopes ρ s t → Controls ρ (.code s b) (.code t b)
  | ret {v w} (mode) : V ρ v w → Controls ρ (.ret v mode) (.ret w mode)

structure Runtimes (ρ : Renaming) (a b : Runtime .bits32) : Prop where
  heap : Heaps ρ a.heap b.heap
  globals : Globals ρ a.globals b.globals
  world : a.world = b.world
  trace : a.trace = b.trace

structure States (ρ : Renaming) (s t : St) : Prop where
  control : Controls ρ s.control t.control
  frames : Pairs (Frames ρ) s.frames t.frames
  rt : Runtimes ρ s.rt t.rt

def Next (s t : St) := ∃ ρ, States ρ s t

inductive Both {α β : Type} (R : α → β → Prop) : Exec α → Exec β → Prop where
  | ok {x y} (rel : R x y) : Both R (.ok x) (.ok y)
  | error (e) : Both R (.error e) (.error e)

theorem Both.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Exec α} {y : Exec β} (ok : Both R x y) {f : α → Exec γ} {g : β → Exec δ}
    (step : ∀ a b, R a b → Both S (f a) (g b)) :
    Both S (x >>= f) (y >>= g) := by
  cases ok with
  | ok rel => exact step _ _ rel
  | error e => exact .error e

theorem Both.refl {α : Type} (x : Exec α) : Both Eq x x := by
  cases x with
  | ok _ => exact .ok rfl
  | error e => exact .error e

end FirTalos.Binary.ExternalEmbedding
