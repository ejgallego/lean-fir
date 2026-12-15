import FirBlueprint.Targets.ObjectCalleeRun
import FirBlueprint.Targets.ObjectHostPath
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

variable (captured : Wasm.Value)

/-- Import slots visited when a fresh one-capture closure is saturated. -/
def liveSlots : List Nat :=
  [0, 1, if s.taggedBinder then 3 else 2, if s.taggedBinder then 4 else 3]

open private physical_imports_length from FirBlueprint.Targets.ObjectCalleeRun

private theorem liveSlot_lt_imports_length {idx : Nat} (hLive : idx ∈ s.liveSlots) :
    idx < (s.physical s.symbolic).imports.length := by
  rw [physical_imports_length s, s.symbolic_imports_size]
  rcases s with ⟨_, tb⟩
  cases tb <;>
    simp only [liveSlots, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hLive ⊢ <;>
    omega

/-- Any two host environments agreeing on `s.liveSlots` produce identical
`Wasm.run` results in `s.physical s.symbolic` at all four live indices, for
every fuel, store, and argument stack. -/
theorem run_liveSlots_eq {env₁ env₂ : Wasm.HostEnv Host}
    (hAgree : ∀ idx ∈ s.liveSlots, env₁.funcs[idx]? = env₂.funcs[idx]?)
    {idx : Nat} (hLive : idx ∈ s.liveSlots)
    (fuel : Nat) (st : Wasm.Store Host) (args : List Wasm.Value) :
    Wasm.run fuel (s.physical s.symbolic) idx st args env₁ =
      Wasm.run fuel (s.physical s.symbolic) idx st args env₂ := by
  have hLt : idx < (s.physical s.symbolic).imports.length := s.liveSlot_lt_imports_length hLive
  have hImp : (s.physical s.symbolic).imports[idx]? = some (s.physical s.symbolic).imports[idx] :=
    List.getElem?_eq_getElem hLt
  simp only [Wasm.run, hImp, hAgree idx hLive]

/-- Agreement on the four slots preserves this particular execution path.
Resolution and module validation still check every import. -/
theorem transfer_calls {env₁ env₂ : Wasm.HostEnv Host} {start live final : Wasm.Store Host}
    {addr x : Wasm.Value} (path : s.Calls captured env₁ start live final addr x)
    (agree : ∀ i ∈ s.liveSlots, env₂.funcs[i]? = env₁.funcs[i]?) :
    s.Calls captured env₂ start live final addr x := by
  constructor
  · intro f
    rw [s.run_liveSlots_eq agree (by simp [liveSlots])]
    exact path.capture f
  · intro f
    rw [s.run_liveSlots_eq agree (by simp [liveSlots])]
    exact path.miss f
  · intro f
    rw [s.run_liveSlots_eq agree (by simp [liveSlots])]
    exact path.hit f
  · intro f
    rw [s.run_liveSlots_eq agree (by simp [liveSlots])]
    exact path.field f

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
