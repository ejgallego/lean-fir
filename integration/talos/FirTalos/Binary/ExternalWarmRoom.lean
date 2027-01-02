module

public import FirTalos.Binary.CacheCore
public import FirTalos.Binary.RuntimeHeadroomStore

/-!
# Warm room-store facts for the general operation contract

The warm room relation retains the same record and floating-global freedoms as
the hosted relation. It also carries the room capacity through the cache's
floor update. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirTalos.Linking.Headroom

theorem roomStore_recording {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable} :
    Recording (RoomStore n T start g world0 dispatch descriptors) := by
  intro a b record rel
  exact ⟨hostedStoreRel_recording record rel.1, rel.2⟩

theorem roomStore_floating {n : Wasm.Module} {T : Table} {start g world0 count count' : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable} {floor : Option Nat}
    (inside : ∀ x, floor = some x → x < count')
    (front : ∀ x, floor = some x → x ≠ g)
    (own : ∀ x, floor = some x → ∀ i, T.live i → i < count → T.global i ≠ x) :
    Floating (Sized (RoomStore n T start g world0 dispatch descriptors) count count') floor := by
  have floating := hostedStoreRel_floating (n := n) (T := T) (start := start) (g := g)
    (world0 := world0) (dispatch := dispatch) (descriptors := descriptors)
    (lowInv := RoomLowInv n) (inside := inside) (front := front) (own := own)
  refine ⟨?_, ?_⟩
  · intro x is a b rel
    exact floating.1 x is ⟨rel.rel.1, rel.size, rel.size'⟩
  · intro a b v rel
    rcases rel.rel with ⟨hosted, cap⟩
    have moved := floating.2 v ⟨hosted, rel.size, rel.size'⟩
    refine ⟨⟨moved.rel, ?_⟩, rel.size, ?_⟩
    · cases floor <;> simpa [withFloor, Wasm.Store.memoryCap] using cap
    · simpa [withFloor] using moved.size'

theorem Writing.forCache {R : Store Host → Store Unit → Prop} {start g : Nat}
    (writing : Writing R (fun _ : Store Host => False) start g) :
    Writing R HostedExhausted start g := by
  refine { toReading := ?_, base := writing.base, replace := writing.replace }
  exact {
    store := writing.store
    clear := writing.clear
    refusal := hostedExhausted_not_refused
  }

theorem Operation.forRoom {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {z : Shape} {k : Nat} {imp : ImportDecl} {q : Program}
    (impAt : m.imports[k]? = some imp)
    (operation : Operation m n env R view (fun _ : Store Unit => False)
      HostedExhausted z k q) :
    Operation m n (Headroom.boundedEnv env) R view (fun _ : Store Unit => False)
      (fun _ : Store Host => False) z k q := by
  have noEnds : Operation m n env R view (fun _ : Store Unit => False)
      (fun _ : Store Host => False) z k q := {
    returns := operation.returns
    traps := by intro a a' b s t fuel msg related more done impossible; exact impossible.elim
  }
  exact Headroom.bounded_operation impAt noEnds

end FirTalos.Linking
