import FirTalos.Binary.OperationCode

/-!
# Declaration calls in the linker probe

Each imported declaration has a block in the probe. Record the change to
that block only. Other blocks can be rewritten to unrelated sequences.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open private applyStep from Fir.Wasm.Emit.ResidentLinker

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

end FirTalos.Binary.ExternalSlots
