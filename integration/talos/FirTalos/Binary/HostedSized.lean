module

public import FirTalos.Binary.HostedCache
public import FirTalos.Binary.HostedStoreRuns
public import FirTalos.Binary.HostedStoreRel

/-!
# A relation that also fixes the number of globals

No instruction adds or removes a global. With this fact, a global of the linked module that is neither the frontier nor the image of a
global of the program is `Floating`: the cache operations may move it. The floor of the persistent objects is such a global.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open Fir.Compiler.Primitives

/-- `R`, for stores with `count` globals in the program and `count'` in the linked module. -/
structure Sized (R : Store Host → Store Unit → Prop) (count count' : Nat) (a : Store Host) (b : Store Unit) : Prop where
  rel : R a b
  size : a.globals.globals.length = count
  size' : b.globals.globals.length = count'

variable {R : Store Host → Store Unit → Prop} {count count' start g : Nat} {ends : Store Host → Prop}

theorem Reading.sized (reading : Reading R ends start g) : Reading (Sized R count count') ends start g where
  store r := reading.store r.rel
  clear r := ⟨reading.clear r.rel, r.size, r.size'⟩
  refusal := reading.refusal

theorem Writing.sized (writing : Writing R ends start g) : Writing (Sized R count count') ends start g where
  toReading := writing.toReading.sized
  base := writing.base
  replace r quiet view := ⟨writing.replace r.rel quiet view, r.size, r.size'⟩

theorem Allocating.sized {V : Type} {n : Wasm.Module} {view : Store Unit → V} {full : Store Unit → Prop}
    (alloc : Allocating n R view full ends start g) : Allocating n (Sized R count count') view full ends start g where
  store r := alloc.store r.rel
  startBase := alloc.startBase
  startLe r := alloc.startLe r.rel
  releasedAbove r := alloc.releasedAbove r.rel
  frontier r := alloc.frontier r.rel
  pageAlign r := alloc.pageAlign r.rel
  zeroTail r := alloc.zeroTail r.rel
  cap r := alloc.cap r.rel
  clear r := ⟨alloc.clear r.rel, r.size, r.size'⟩
  keep r view low above valid pages tail cap same length other bytes :=
    ⟨alloc.keep r.rel view low above valid pages tail cap same length other bytes, r.size, length.trans r.size'⟩
  oom r := alloc.oom r.rel
  endsIsOom := alloc.endsIsOom

theorem Recording.sized (recording : Recording R) : Recording (Sized R count count') :=
  fun record r => ⟨recording record r.rel, r.size, r.size'⟩

variable {n : Wasm.Module} {T : Table} {world0 : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
  {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}

/-- A global that belongs to the linked module alone is free. -/
theorem hostedStoreRel_floating {floor : Option Nat} (inside : ∀ x, floor = some x → x < count') (front : ∀ x, floor = some x → x ≠ g)
    (own : ∀ x, floor = some x → ∀ i, T.live i → i < count → T.global i ≠ x) :
    Floating (Sized (HostedStoreRel n T start g world0 dispatch descriptors lowInv) count count') floor := by
  refine ⟨fun x is a b r => ⟨_, List.getElem?_eq_getElem (r.size' ▸ inside x is)⟩, fun {a b} v r => ?_⟩
  cases floor with
  | none => exact r
  | some x =>
    have rel := r.rel
    refine ⟨{ rel with
      store := ⟨rel.store.memory, rel.store.lists, ?_⟩
      globals := fun i w alive at_ => ?_ }, r.size, by simp only [withFloor, List.length_set]; exact r.size'⟩
    · show (b.globals.globals.set x _)[g]? = _
      rw [List.getElem?_set_ne (front x rfl)]; exact rel.store.frontier
    · show (b.globals.globals.set x _)[T.global i]? = _
      rw [List.getElem?_set_ne (own x rfl i alive (r.size ▸ (List.getElem?_eq_some_iff.mp at_).1)).symm]; exact rel.globals i w alive at_

end FirTalos.Linking
