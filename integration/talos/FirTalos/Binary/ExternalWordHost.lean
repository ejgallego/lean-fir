module

public import FirTalos.Binary.ExternalContract
import all FirTalos.Binary.ExternalOracleBridge

/-!
# Scalar replies from a represented heap

The scalar target answers on the same memory and produces no public event.
The host relation can therefore be used in reverse on this one heap. Purity
then determines the value, world and absence of a report on every heap.
It leaves the source heap effect of another primitive table unspecified.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.ExternalOracleBridge
open private scalarExternalTarget_eq_leafHost from FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {q : Spec.Request .bits32} {x : Spec.ScalarValue .bits32}
  {prims : Primitives} {other : Spec.ExternalOracle .bits32} {R : HeapRelation}

/-- For scalar results a successful source answer rules out exhaustion. -/
theorem scalar_target {tables : ClosureTables} {h : Spec.Heap .bits32} {w : Nat}
    {mem : MemoryState} {am : AddrMap} {args : Array ConcreteValue}
    (io : (m.metaOf q.name).publicIO = false) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h mem am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : scalarPrimitives.meaning q h w = .ok (.scalar x) h w) :
    scalarExternalTarget m q.name args mem w = .ok (lane x) mem w none := by
  rw [scalarExternalTarget_eq_leafHost io]
  change (leafPrimitives scalarTable).meaning q h w = _ at ok
  rcases leafHost_agrees m scalarTable w wf live rel vals with
    ⟨_, refused, _⟩ | ⟨c, _, source, target⟩
  · rw [ok] at refused
    contradiction
  · have value := (Spec.Reply.ok.inj (source.symm.trans ok)).1
    cases c with
    | scalar y =>
      have same : y = x := Spec.Value.scalar.inj value
      subst y
      exact target
    | _ => contradiction

/-- A primitive table is pure in its value, report and world even if it
introduces additional source cells not observable through its result. Both
states are calls of the machine. -/
theorem reply_of_same {rt now : Spec.Runtime .bits32} {h' : Spec.Heap .bits32}
    {roots roots' : Spec.Roots} {o o' : Spec.OpenSlots}
    (hosts : Hosts m prims R other (scalarExternalTarget m))
    (wf : q.wellFormed m) (private_ : q.publicIO = false)
    (call : Spec.CallState m rt roots q o) (call' : Spec.CallState m now roots' q o')
    (same : TraceRel (Same rt.heap now.heap) q.args q.args)
    (ok : other q rt.heap rt.world = .ok (.scalar x) h' rt.world none) :
    ∃ k', other q now.heap now.world = .ok (.scalar x) k' now.world none := by
  rw [hosts.interprets q _ _ wf private_] at ok
  rw [hosts.interprets q _ _ wf private_]
  have pure := prims.pure m q q.args wf wf call call' same
  change (match prims.meaning q rt.heap rt.world, prims.meaning q now.heap now.world with
    | .ok v a u r, .ok y b t s => Same a b v y ∧ r = s ∧ u = rt.world ∧ t = now.world
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False) at pure
  rw [ok] at pure
  cases result : prims.meaning q now.heap now.world with
  | ok v b t s =>
    rw [result] at pure
    obtain ⟨eq, rfl, _, rfl⟩ := pure
    cases eq
    exact ⟨_, rfl⟩
  | _ => rw [result] at pure; contradiction

end FirTalos.Binary.ExternalWords
