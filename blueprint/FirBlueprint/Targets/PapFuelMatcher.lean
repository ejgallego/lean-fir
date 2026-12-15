import FirTalos.ConcreteClosureDispatch

/-!
# Fuel-independent matcher `Wasm.run` lemmas for `ClosureCandidateCase`

Direct fuel-indexed `Wasm.run` evaluation of a resolved `ClosureCandidateCase`
matcher import under `Wasm.HostEnv.Satisfies`, together with the zero-match
store-preservation lemma via `closureMatchesStep_zero_store`.
-/

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Calling a resolved `ClosureCandidateCase`'s matcher import via `Wasm.run`
succeeds at every fuel level (including zero) and every operand-stack tail,
returning `c.matched` and updating the store to `c.nextStore`. -/
theorem closureCandidate_run_matcher
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {hostEnv : Wasm.HostEnv Host}
    (c : ClosureCandidateCase sourceModule sourceFunction labels module spec
      initial closureId closureIndex address)
    (hostSatisfies : hostEnv.Satisfies module spec)
    (fuel : Nat) (tail : List Wasm.Value) :
    Wasm.run fuel module c.matcherIndex initial
        (.i32 (UInt32.ofNat address.value) :: tail) hostEnv =
      .Success (.i32 c.matched :: tail) c.nextStore := by
  obtain ⟨hf, hEnv, hContract⟩ :=
    hostSatisfies.lookup_contract c.importInBounds c.contractFound
  have hInvoke :
      hf.invoke initial [.i32 (UInt32.ofNat address.value)] =
        .Return [.i32 c.matched] c.nextStore := by
    have hStep := hContract initial [.i32 (UInt32.ofNat address.value)]
    exact hStep.trans c.operation
  simp only [Wasm.run, c.importFound, hEnv, c.parameterCount, c.resultCount,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.drop_succ_cons, List.drop_zero, hInvoke,
    List.cons_append]

/-- When a `ClosureCandidateCase` returns `0` and the initial store has no
pending host failure, its post-store is unchanged (`c.nextStore = initial`). -/
theorem closureCandidate_nextStore_eq_of_matched_zero
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    (c : ClosureCandidateCase sourceModule sourceFunction labels module spec
      initial closureId closureIndex address)
    (hMatched : c.matched = (0 : UInt32))
    (failureClear : clearFailure initial = initial) :
    c.nextStore = initial := by
  have hOp :
      closureMatchesStep c.function c.arity c.fixed initial
          [.i32 (UInt32.ofNat address.value)] =
        .Return [.i32 0] c.nextStore := by
    simpa [hMatched] using c.operation
  exact (closureMatchesStep_zero_store hOp).trans failureClear

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
