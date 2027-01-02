module

public import FirTalos.Binary.OperationCode
import all FirTalos.HostedBackend

/-!
# Declaration calls in the linker probe

Each imported declaration has a block in the probe. Record the change to
that block only. Other blocks can be rewritten to unrelated sequences.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.ResidentLinker (applyStep)

/-- The call at a probe slot changes its target from `n` to `t`. -/
def Slot (n t : Name) (f g : Function) : Prop :=
  Cells f → Cells g ∧ ∀ (j : Nat) l,
    f.body[j]? = some (.block l [.call (.declaration n)]) →
    g.body[j]? = some (.block l [.call (.declaration t)])

/-- A rewrite of all probe slots for one declaration, preserving function indices. -/
def Slots (n t : Name) (a b : Array Function) : Prop :=
  ∀ (i : Nat) f, a[i]? = some f → ∃ g, b[i]? = some g ∧ Slot n t f g

/-- How one step treats a declaration. A direct replacement must install
the actual self-contained helper in that step's output. -/
def Installs (F : Name → Function → Prop) (n : Name) (s : ResidentLinker.Step) : Prop :=
  ∀ m out, applyStep false s m = .ok out →
    Slots n n m.functions out.functions ∨
    ∃ f, F n f ∧ Rooted out.functions f ∧ Calls (fun _ => False) f.body ∧
      Slots n f.name m.functions out.functions

variable {n t u : Name} {a b c : Array Function} {f g h : Function}

theorem Slot.refl (n : Name) (f : Function) : Slot n n f f :=
  fun cells => ⟨cells, fun _ _ e => e⟩

theorem Slot.trans (x : Slot n t f g) (y : Slot t u g h) : Slot n u f h := by
  intro cells
  obtain ⟨mid, one⟩ := x cells
  obtain ⟨last, two⟩ := y mid
  exact ⟨last, fun j l e => two j l (one j l e)⟩

theorem Slots.refl (n : Name) (a : Array Function) : Slots n n a a :=
  fun _ f at_ => ⟨f, at_, .refl _ _⟩

theorem Slots.trans (x : Slots n t a b) (y : Slots t u b c) : Slots n u a c := by
  intro i f at_
  obtain ⟨g, mid, one⟩ := x i f at_
  obtain ⟨h, last, two⟩ := y i g mid
  exact ⟨h, last, one.trans two⟩

/-- A proof about a probe cell needs just the block and its one call. -/
theorem Slot.map {φ : Instruction → Instruction}
    (block : ∀ l body, φ (.block l body) = .block l (body.map φ))
    (call : φ (.call (.declaration n)) = .call (.declaration t)) (f : Function) :
    Slot n t f { f with body := f.body.map φ } := by
  intro cells
  refine ⟨⟨cells.name, ?_⟩, ?_⟩
  · intro i mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, body, rfl⟩ := cells.blocks j hj
    exact ⟨l, body.map φ, block l body⟩
  · intro j l at_
    rw [List.getElem?_map, at_]
    simp only [Option.map_some, block, List.map_cons, List.map_nil, call]

theorem Slots.append (more : Array Function) (x : Slots n t a b) : Slots n t a (b ++ more) := by
  intro i f at_
  obtain ⟨g, found, slot⟩ := x i f at_
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp found).1]; exact found, slot⟩

theorem Slots.push (g : Function) (x : Slots n t a b) : Slots n t a (b.push g) := by
  rw [Array.push_eq_append]
  exact x.append _

theorem Slots.map {φ : Function → Function} (each : ∀ f, Slot n t f (φ f)) :
    Slots n t a (a.map φ) :=
  fun i f at_ => ⟨φ f, by rw [Array.getElem?_map, at_]; rfl, each f⟩

theorem Slots.mapBody {φ : Instruction → Instruction}
    (block : ∀ l body, φ (.block l body) = .block l (body.map φ))
    (call : φ (.call (.declaration n)) = .call (.declaration t)) (fs : Array Function) :
    Slots n t fs (fs.map fun f => { f with body := f.body.map φ }) :=
  Slots.map (Slot.map block call)

open private list_mapM_getElem? from FirTalos.HostedBackend in
theorem Slots.mapM {ε : Type} {φ : Function → Except ε Function}
    (each : ∀ f g, φ f = .ok g → Slot n t f g) (ok : a.mapM φ = .ok b) :
    Slots n t a b := by
  intro i f at_
  obtain ⟨g, found, eq⟩ := list_mapM_getElem? (CompiledAbi.mapM_at ok)
    (index := i) (x := f) (by simpa using at_)
  exact ⟨g, by simpa using found, each f g eq⟩

end FirTalos.Binary.ExternalSlots
