import FirBlueprint.Targets.NatAddExecutable

/-! Talos fuel is a nesting bound. One positive unit suffices for
the compiled entry with its sole host import. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.NatAddRun

theorem kernel {sym target} {env : Wasm.HostEnv Host} {primitive : Wasm.HostFn Host}
    (lower : lowerSupported natAddProgram = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (installed : env.funcs[0]? = some primitive)
    (st : Wasm.Store Host) (left right : Wasm.Value) (fuel : Nat) :
    Wasm.run (fuel + 1) target.wasmModule 1 st [right, left] env =
      Wasm.run 1 target.wasmModule 1 st [right, left] env := by
  rw [natAddAdaptedModuleShape lower abiKind?_tobject adapt]
  simp only [Wasm.run, Wasm.exec, Wasm.execOne.eq_def, Wasm.Function.numParams, Wasm.Function.toLocals,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
    Nat.reduceSub, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, installed,
    Nat.reduceLT, ↓reduceIte]
  cases called : primitive.invoke st [left, right] with
  | Return values last =>
    cases values with
    | nil => rfl
    | cons hd tl => cases tl <;> rfl
  | Trap | Throw => rfl


variable {sym target hosts} {gas a b n : Nat}

theorem fuelEq
    (lower : lowerSupported natAddProgram = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts) (gas a b : Nat) :
    run? sym target hosts gas a b =
      if gas = 0 then none else run? sym target hosts 1 a b := by
  have found : target.wasmModule.findExport (``sourceNatAdd).toString = some 1 := by
    rw [natAddAdaptedModuleShape lower abiKind?_tobject adapt, natAddCaptureSignatures.2.1]
    simp [Wasm.Module.findExport]
  have installed := natAddResolvedHostOfCanonicalAbi lower abiKind?_tobject resolve
  simp only [run?, found]
  split
  · simp
  split
  · simp
  cases gas with
  | zero =>
    rw [natAddAdaptedModuleShape lower abiKind?_tobject adapt]
    simp [Wasm.run, Wasm.exec, Wasm.execOne.eq_def]
  | succ k =>
    rw [kernel lower adapt installed _ _ _ k]
    simp only [Nat.succ_ne_zero, ite_false]

theorem executable :
    ∃ sym target hosts,
      lowerSupported natAddProgram = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ gas a b n, run? sym target hosts gas a b = some n ↔
        0 < gas ∧ required a b ≤ wordModulus ∧ n = a + b := by
  obtain ⟨_, sym, target, hosts, _, _, lower, valid, adapt, resolve, _⟩ := packageExists
  refine ⟨_, _, _, lower, valid, adapt, resolve, ?_⟩
  intro gas a b n
  constructor
  · intro run
    have result := sound lower adapt resolve run
    rw [fuelEq lower adapt resolve] at run
    split at run
    · contradiction
    exact ⟨by omega, result⟩
  · rintro ⟨positive, fits, rfl⟩
    obtain ⟨threshold, successes⟩ := complete lower adapt resolve fits
    have done := successes (threshold + 1) (by omega)
    rw [fuelEq lower adapt resolve, ite_eq_right (by omega)] at done
    rw [fuelEq lower adapt resolve, ite_eq_right (by omega)]
    exact done


/-- Closed requests crossing each representation boundary. All use
the same generated package at a single Talos fuel unit. -/
theorem examples :
    ∃ sym target hosts,
      lowerSupported natAddProgram = .ok sym ∧ FirTalos.adapt sym = .ok target ∧
      resolveHosts sym = .ok hosts ∧
      run? sym target hosts 1 20 22 = some 42 ∧
      run? sym target hosts 1 2147483647 1 = some 2147483648 ∧
      run? sym target hosts 1 (2^64 - 1) 1 = some (2^64) := by
  obtain ⟨_, _, _, lower, _, adapt, resolve, runs⟩ := executable
  refine ⟨_, _, _, lower, adapt, resolve,
    (runs ..).mpr ⟨by decide, ?_, by decide⟩,
    (runs ..).mpr ⟨by decide, ?_, by decide⟩,
    (runs ..).mpr ⟨by decide, ?_, by decide⟩⟩
  · decide
  · decide
  · have one := naturalLimbs_length_eq_of_pow_bounds (value := 2^64 - 1) (width := 1)
      (by decide) (by decide) (by decide)
    have two := naturalLimbs_length_eq_of_pow_bounds (value := 2^64 - 1 + 1) (width := 2)
      (by decide) (by decide) (by decide)
    have bytes : required (2^64 - 1) 1 = 1112 := by
      unfold required naturalAllocationBytes
      rw [one, two]
      decide
    rw [bytes]
    decide

end FirBlueprint.Targets.NatAddRun
