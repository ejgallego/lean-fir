import FirTalos.Binary.DecrementRegistry
import Fir.Wasm.Concrete.SpecBridge

/-!
# Declared types

A value that the source checks against the type `tagged` is a small word in the
target. This is how the simulation of a compiler gives `SmallRun`.
-/

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps
open Fir.LeanIR Fir.LeanIR.Spec

theorem matches_small {addresses : AddrMap} {c : ConcreteValue} {v : Spec.Value .bits32} (rel : SpecValueRel addresses c v)
    (type : v.matchesType .tagged = true) : Shape.small.Fits (physicalOfLane c.toLaneValue) := by
  cases rel <;> try (cases type; done)
  · next payload bound =>
    refine ⟨_, rfl, .inr ?_⟩
    have bound : payload ≤ 2147483647 := bound
    have : (UInt32.ofNat (Word32.encodeImmediate payload bound).value).toNat = payload * 2 + 1 :=
      UInt32.toNat_ofNat_of_lt' (by simp only [Word32.encodeImmediate, UInt32.size]; omega)
    rw [this]
    omega
  · exact ⟨_, rfl, .inl rfl⟩

/-- A bind at type `tagged` stores a small word. -/
theorem checked_small {addresses : AddrMap} {c : ConcreteValue} {u v : Spec.Value .bits32}
    (checked : checkedValue u .tagged = .ok v) (rel : SpecValueRel addresses c v) :
    Shape.small.Fits (physicalOfLane c.toLaneValue) := by
  refine matches_small rel ?_
  unfold checkedValue at checked
  rw [ite_eq_right (by decide)] at checked
  cases t : u.matchesType .tagged with
  | true => rw [t] at checked; cases checked; exact t
  | false => rw [t] at checked; cases checked

end FirTalos.DecrementPass
