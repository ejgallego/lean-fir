module

public import FirTalos.Binary.DecrementRegistry
public import Fir.Wasm.Concrete.SpecBridge

/-!
# Declared types

A value that the source checks against the type `tagged` is a small word in the
target. This is how the simulation of a compiler gives `SmallRun`.
-/

@[expose] public section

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

end FirTalos.DecrementPass
