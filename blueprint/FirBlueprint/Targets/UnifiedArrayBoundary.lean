import FirBlueprint.Targets.UnifiedCapacityRejection
import FirBlueprint.Targets.UnifiedNaturalAllocation
import FirBlueprint.Targets.NumericBodyDepth

/-! Exact success criterion for the entire compiled Array export,
including the enclosing function and all immediate inputs. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets.NumericBody
open private compiled compiled_ok compiledTarget compiledFunction compiledExportExact
  compiledTargetImportCount compiledTargetFunctionAt zeroPayloadWord
  from FirBlueprint.Targets.UnifiedCapacityRejection

namespace FirBlueprint.Targets.UnifiedFragment.Capacity

def runImmediate (gas n : Nat) (fits : n ≤ maxImmediatePayload) :
    Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation program).toOption
  let idx ← c.target.wasmModule.findExport entry.toString
  let st := initialStore c.symbolic c.target.wasmModule unifiedProvider
  return Wasm.run gas c.target.wasmModule idx st
    [physicalOfLane (.word32 (Word32.encodeImmediate n fits))] c.hosts.env

theorem runImmediate_eq {c idx}
    (checked : checkUnifiedCompilation program = .ok c)
    (exported : c.target.wasmModule.findExport entry.toString = some idx)
    (gas n : Nat) (fits : n ≤ maxImmediatePayload) :
    runImmediate gas n fits = some (Wasm.run gas c.target.wasmModule idx
      (initialStore c.symbolic c.target.wasmModule unifiedProvider)
      [physicalOfLane (.word32 (Word32.encodeImmediate n fits))] c.hosts.env) := by
  simp only [runImmediate, checked, Except.toOption, Bind.bind, Option.bind, exported, Pure.pure]

theorem immediate_depth (gas n : Nat) (fits : n ≤ maxImmediatePayload) :
    runImmediate gas n fits =
      if gas = 0 then some .OutOfFuel else runImmediate 1 n fits := by
  have absent : compiledTarget.wasmModule.imports[3]? = none := by
    apply List.getElem?_eq_none
    rw [compiledTargetImportCount]
  have fn : compiledTarget.wasmModule.funcs[3 - compiledTarget.wasmModule.imports.length]? =
      some compiledFunction := by rw [compiledTargetImportCount]; exact compiledTargetFunctionAt
  have depth : singleDepth compiledTarget.wasmModule compiledFunction.body = true := by
    have row (i : Nat) (lt : i < 3) : compiledTarget.wasmModule.imports[i]?.isSome = true := by
      simp [compiledTargetImportCount, lt]
    simp [singleDepth, compiledFunction, simple, row 0 (by decide), row 1 (by decide), row 2 (by decide)]
  rw [runImmediate_eq compiled_ok compiledExportExact, runImmediate_eq compiled_ok compiledExportExact]
  cases gas with
  | zero => exact congrArg some (singleDepth_run absent fn depth _ _ _ 0).2
  | succ k => exact congrArg some (singleDepth_run absent fn depth _ _ _ k).1

theorem positive_immediate {gas n : Nat} (fits : n ≤ maxImmediatePayload)
    (enough : 0 < gas) (positive : 0 < n) (room : n ≤ 536870780) :
    ∃ vs last, runImmediate gas n fits = some (.Success vs last) ∧
      RefinedReturnPost (final (UInt64.ofNat n)) (.object (.tagged 1)) .tobject [] last vs := by
  obtain ⟨sym, target, hosts, lowered, _, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := decl) (body := body) (paramKinds := #[.tobject])
      (resultKind := .tobject) admitted rfl rfl (by decide) (by cbv) (by cbv)
  have checked : checkUnifiedCompilation program = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  let cap := UInt64.ofNat n
  have val : cap.toNat = n := by
    change n % UInt64.size = n
    exact Nat.mod_eq_of_lt (by change n < 18446744073709551616; omega)
  have fit : cap.toNat ≤ maxImmediatePayload := val.symm ▸ fits
  have space : heapBase + residentArrayAllocationBytes cap.toNat ≤ wordModulus :=
    ((budget_iff _).mpr (val.symm ▸ room)).2
  obtain ⟨_, idx, exported, limit, run⟩ := agree (args := args cap)
    (physical := [physicalOfLane (.word32 (Word32.encodeImmediate cap.toNat fit))])
    (fresh sym target.wasmModule space)
    rfl (.cons (.word32 (.tobject (.tagged (.immediate cap fit)))) .nil)
    (onePush (by rwa [val]))
  obtain ⟨vs, last, ran, w, word, rel, clean, repr, value⟩ := run (limit+1) (Nat.le_succ _)
  refine ⟨vs, last, ?_, w, word, rel, clean, repr, value⟩
  have actual : runImmediate (limit+1) cap.toNat fit = some (.Success vs last) := by
    rw [runImmediate_eq checked exported, ran]
  rw [immediate_depth, ite_eq_right (Nat.succ_ne_zero _)] at actual
  rw [immediate_depth, ite_eq_right (Nat.ne_of_gt enough)]
  simpa [val] using actual


theorem immediate_success_iff (gas n : Nat) (fits : n ≤ maxImmediatePayload) :
    (∃ vs last, runImmediate gas n fits = some (.Success vs last)) ↔
      0 < gas ∧ 0 < n ∧ n ≤ 536870780 := by
  constructor
  · rintro ⟨vs, last, ran⟩
    have enough : 0 < gas := by
      by_contra h
      rw [immediate_depth, ite_eq_left (by omega)] at ran
      cases ran
    have high : runImmediate 64 n fits = some (.Success vs last) := by
      rw [immediate_depth, ite_eq_right (by decide : (64 : Nat) ≠ 0)]
      rwa [immediate_depth, ite_eq_right (Nat.ne_of_gt enough)] at ran
    refine ⟨enough, ?_, ?_⟩
    · by_contra h
      obtain rfl : n = 0 := by omega
      obtain ⟨_, _, after, msg, checked, exported, trap, _⟩ := zeroCapacityCompiledExportTraps
      rw [runImmediate_eq checked exported] at high
      change Wasm.run 64 _ _ _ [physicalOfLane (.word32 (Word32.encodeImmediate 0 fits))] _ =
        .Trap after msg at trap
      rw [trap] at high
      cases high
    · by_contra h
      obtain ⟨_, _, _, _, checked, exported, trap, _⟩ :=
        everyAddressSpaceExhaustingImmediateCompiledExportTraps n fits
          (by unfold firstTooLargeCapacity; omega)
      rw [runImmediate_eq checked exported, trap] at high
      cases high
  · rintro ⟨enough, positive, room⟩
    obtain ⟨vs, last, ran, _⟩ := positive_immediate fits enough positive room
    exact ⟨vs, last, ran⟩

end FirBlueprint.Targets.UnifiedFragment.Capacity
