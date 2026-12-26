import FirTalos.Binary.ExternalContract

/-!
# Scalar replies from a represented heap

The scalar target answers on the same memory and produces no public event.
The host relation can therefore be used in reverse on this one heap. Purity
then determines the value, world and absence of a report on every heap.
It leaves the source heap effect of another primitive table unspecified.
-/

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
    (priv : PrivateScalarImports m) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h mem am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : scalarPrimitives.meaning q h w = .ok (.scalar x) h w) :
    scalarExternalTarget m q.name args mem w = .ok (lane x) mem w none := by
  rw [scalarExternalTarget_eq_leafHost priv wf]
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
introduces additional source cells not observable through its result. -/
theorem reply_of_same {h k h' : Spec.Heap .bits32} {w z : Nat}
    (hosts : Hosts m prims R other (scalarExternalTarget m))
    (wf : q.wellFormed m) (private_ : q.publicIO = false)
    (same : TraceRel (Same h k) q.args q.args)
    (ok : other q h w = .ok (.scalar x) h' w none) :
    ∃ k', other q k z = .ok (.scalar x) k' z none := by
  rw [hosts.interprets q h w wf private_] at ok
  rw [hosts.interprets q k z wf private_]
  have pure := prims.pure q q.args h k w z same
  change (match prims.meaning q h w, prims.meaning q k z with
    | .ok v a u r, .ok y b t s => Same a b v y ∧ r = s ∧ u = w ∧ t = z
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False) at pure
  rw [ok] at pure
  cases result : prims.meaning q k z with
  | ok v b t s =>
    rw [result] at pure
    obtain ⟨eq, rfl, _, rfl⟩ := pure
    cases eq
    exact ⟨_, rfl⟩
  | _ => rw [result] at pure; contradiction

end FirTalos.Binary.ExternalWords
