import FirBlueprint.Targets.PapPhysicalHost

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Calling any import slot `idx` of a physical Wasm module `m` depends on the
host environment only at slot `idx`. -/
theorem run_import_slot_env_congr
    {α : Type} {m : Wasm.Module} {idx : Nat}
    {env₁ env₂ : Wasm.HostEnv α}
    (fuel : Nat) (st : Wasm.Store α) (stack : List Wasm.Value)
    (hImp : idx < m.imports.length)
    (hSlot : env₁.funcs[idx]? = env₂.funcs[idx]?) :
    Wasm.run fuel m idx st stack env₁ = Wasm.run fuel m idx st stack env₂ := by
  have hAt : m.imports[idx]? = some m.imports[idx] := List.getElem?_eq_getElem hImp
  rw [Wasm.run, Wasm.run]
  simp only [hAt, hSlot]


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
