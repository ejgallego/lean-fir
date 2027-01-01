module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.ClosureReuseHeap
import all Fir.Compiler.HeapClosureCall

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete
open private retain_away from Fir.Compiler.HeapClosureCall

/-- A retained closure leaves its child live at the same heap location. -/
theorem closureRetain_live {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {l : Spec.Location} {cell : Spec.HeapCell .bits32}
    (away : v.loc? ≠ some l)
    (alive : Spec.live h l = .ok cell)
    (step : Spec.retains h v = .ok h') : Spec.live h' l = .ok cell := by
  obtain ⟨same, _⟩ := retain_away away step
  rw [spec_live_iff, same]
  exact spec_live_iff.mp alive

/-- Free-list membership, the retained closure's unchanged body, and the
released-list domain persist through every counted header write. -/
theorem closureRetain_stable {tables : ClosureTables} {m : AddrMap}
    {s₀ : MemoryState} {hdr : Header} {l : Spec.Location} {a : Word32}
    (mapped : m l = some a) :
    CountStable tables m
      (fun h s =>
        Fir.Wasm.Concrete.SpecHeap.Free s.released h s m ∧
        Fir.Wasm.Concrete.SpecHeap.Untouched s₀ hdr l a h s ∧
        s.released = s₀.released) := by
  intro h s i c address old next new t rel atCell alive map read post counted wrote inv
  rcases inv with ⟨free, untouched, released⟩
  have fixedFree : Fir.Wasm.Concrete.SpecHeap.Free s₀.released h s m := by
    simpa [released] using free
  have fixedFree' : Fir.Wasm.Concrete.SpecHeap.Free s₀.released
      (h.setIfInBounds i next) t m :=
    Fir.Wasm.Concrete.SpecHeap.Free.stable rel atCell alive map read post counted wrote fixedFree
  have untouched' : Fir.Wasm.Concrete.SpecHeap.Untouched s₀ hdr l a
      (h.setIfInBounds i next) t :=
    Fir.Wasm.Concrete.SpecHeap.Untouched.stable (s₀ := s₀) (hdr₀ := hdr) mapped
      rel atCell alive map read post counted wrote untouched
  have released' : t.released = s₀.released := by
    have unchanged : t.released = s.released := by
      unfold writeLiveHeader at wrote
      cases written : liftMemory (Header.write s.memory address new) with
      | error => simp [written, bind, Except.bind] at wrote
      | ok memory =>
        simp only [written, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at wrote
        cases wrote
        rfl
    exact unchanged.trans released
  refine ⟨?_, untouched', released'⟩
  simpa [released'] using fixedFree'

end FirTalos.Linking
