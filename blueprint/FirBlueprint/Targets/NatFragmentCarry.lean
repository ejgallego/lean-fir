import FirBlueprint.Targets.NatFragmentDouble

/-! The two possibly paid naturals are the input and its double. At
the last affordable size a carry into a further limb determines success. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Double

theorem cost (n : Nat) :
    (formula prog `twice).required n 0 =
      heapBase + naturalAllocationBytes n + naturalAllocationBytes (n + n) ∧
    (formula prog `twice).answer.atPair n 0 = n + n := by
  have shape : formula prog `twice = ⟨⟨2, 0, 0⟩, [⟨2, 0, 0⟩]⟩ := rfl
  simp [shape, Formula.required, inputEnd, Formula.bytes, Form.atPair, Nat.two_mul,
    show naturalAllocationBytes 0 = 0 by rfl]

theorem fits (n : Nat) : (formula prog `twice).required n 0 ≤ wordModulus ↔
    (naturalLimbs (n + n)).length ≤ 268435388 := by
  have mono := width_mono (Nat.le_add_right n n)
  have carry := NatAddRun.sumWidth n n
  rw [Nat.max_self] at carry
  have small {k} (h : k ≤ maxImmediatePayload) : (naturalLimbs k).length ≤ 1 :=
    (width_bound (by decide)).mpr (h.trans_lt (by decide))
  rw [(cost n).1, price_eq, price_eq, show heapBase = 1024 by rfl,
    show wordModulus = 4294967296 by rfl]
  split
  · rename_i h
    have := small h
    split <;> omega
  · split
    · rename_i h
      have := small h
      omega
    · omega

theorem invocation :
    ∃ sym target hosts,
      lowerSupported prog = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ gas n ignored result, read? sym target hosts gas n ignored = some result ↔
        0 < gas ∧ (naturalLimbs (n + n)).length ≤ 268435388 ∧ result = n + n := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨_, _, sym, target, hosts, lower, valid, adapt, resolve, _, exactAnswer⟩ :=
    natFragmentExecutable source canonical
  refine ⟨_, _, _, lower, valid, adapt, resolve, ?_⟩
  intro gas n ignored result
  rw [same p lower adapt, exactAnswer, fits, (cost n).2]

end Double

end FirBlueprint.Targets.NatFragment
