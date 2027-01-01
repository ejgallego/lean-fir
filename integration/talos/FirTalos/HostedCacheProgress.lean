module

public import FirTalos.HostedCacheReturn
import all FirTalos.HostedScalarPrefix

/-!
# Source progress for calls of cached scalar declarations

Every literal binding takes one step and the return guard enforces the
declared scalar type. The cache and bind frames are left to the caller.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private scalar_progress from FirTalos.HostedScalarPrefix

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {rt : Spec.Runtime .bits32} {frames : List (Spec.Frame .bits32)}
  {body : Spec.Code} {ty : ScalarType} {n count : Nat}

/-- Progress under any stack of suspended source frames, including a
cold cache frame inside a local let. -/
theorem ScalarBody.evaluateScalar
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (entered : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body,frames,rt⟩)
    (result : sc.result = some (.scalar ty)) :
    ∃ s : Spec.ScalarValue .bits32, s.type = ty ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + count + 1) =
          .inr ⟨.ret (.scalar s),frames,rt⟩ := by
  induction chain generalizing n sc with
  | done x =>
    obtain ⟨_,v,step,_⟩ := scalar_return evidence entered rfl result
    have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.return x),frames,rt⟩ = .ok (.inr ⟨.ret v,frames,rt⟩) := by
      unfold Spec.step at step
      split at step <;> cases step
      assumption
    simp only [Spec.advance, Spec.runCode] at run
    obtain ⟨_,code,output⟩ := Spec.bind_ok run
    cases output
    obtain ⟨_,_,ret⟩ := Spec.bind_ok code
    rw [result] at ret
    obtain ⟨_,check,done⟩ := Spec.bind_ok ret
    obtain ⟨s,rfl,type⟩ := checkedScalar_type check
    cases done
    refine ⟨s,type,?_⟩
    rw [Nat.add_zero, Spec.atTime, entered]
    exact step
  | @bind d lit tail count rhs scalar _ ih =>
    obtain ⟨next,step⟩ := scalar_progress evidence entered rfl rhs scalar
    have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.let d tail),frames,rt⟩ = .ok (.inr next) := by
      unfold Spec.step at step
      split at step <;> cases step
      assumption
    have pureLit : ∃ v, Spec.literal rt.heap lit = .ok (rt.heap,v) := by
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ => exact ⟨_,rfl⟩
    obtain ⟨v,val⟩ := pureLit
    simp only [Spec.advance, Spec.runCode, Spec.evalLet, rhs] at run
    obtain ⟨_,code,done⟩ := Spec.bind_ok run
    cases done
    obtain ⟨_,_,code⟩ := Spec.bind_ok code
    simp only [val, Bind.bind, Except.bind, Spec.continueLet] at code
    obtain ⟨z,_,done⟩ := Spec.bind_ok code
    cases done
    rw [show n + (count + 1) = n + 1 + count by omega]
    apply ih (sc := Spec.boundScope sc d.fvarId z) _ result
    rw [Spec.atTime, entered]
    exact step

end FirTalos.HostedSteps
