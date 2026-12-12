import FirBlueprint.Targets.UnifiedScalarFlowCrossing
import FirBlueprint.Targets.UnifiedScalarFlowInstances

/-! The boxed-return example uses the same prefix proof as a chain that
unboxes its result. Its terminal continuation is unreachable on failure. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open private chains from FirBlueprint.Targets.UnifiedScalarFlowInstances
open private resultKind from FirBlueprint.Targets.UnifiedIncrementSequence

namespace FirBlueprint.Targets.UnifiedFragment.IncrementSequence

open ScalarFlow Increment

theorem trapped (paid : List Nat) (n : Nat) (rest : List Nat)
    (room : 1 + paid.sum < UInt32.size) (bad : UInt32.size ≤ 1 + paid.sum + n) :
    ∃ c, checkUnifiedCompilation (program (paid ++ n :: rest)) = .ok c ∧
      ∀ a : UInt64, ConcreteExportTrapsWith c.hosts.env c.target.wasmModule
        entry.toString (initialStore c.symbolic c.target.wasmModule unifiedProvider)
        [.i64 a] (faultPost (finalRuntime a paid.sum) (1 + paid.sum + n)) := by
  let ns := paid ++ n :: rest
  have src := admitted ns
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly src
  have checked : checkUnifiedCompilation (program ns) = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  refine ⟨_, checked, fun a => ?_⟩
  have args : declarationParameterKinds? (program ns) (declaration ns) = some #[.uint64] := by
    cbv
  have packed : UnifiedLetExecution (program ns) {} (initialEnv a) boxDecl
      (Family.held {} (.uint64 a) 0) pointer 40 :=
    .box (id := ⟨`input⟩) (type := LCNF.ImpureType.uint64) rfl rfl
      (UnboxFrame.Entry.prepare {} (.uint64 a)).1
  refine Overflow.compiled (decl := declaration ns) (body := body ns)
    (env := initialEnv a) (inputs := initialArgs a) (physical := [.i64 a])
    src lowered adapted resolved rfl rfl args rfl (.cons (.word64 .uint64) .nil)
    (fresh sym target.wasmModule (reserve := 40) (by decide)) ?_
  rw [body, (chains ns _).1]
  exact .letBind (used := 40) (cost := 0) packed
    (Family.crossing (rt := {}) a paid n rest (lookup_bind_self ..) room bad)


/-- The scan predicts actual success for each payload even when neither
a return value nor a refinement witness is specified. -/
theorem success_iff (ns : List Nat) (a : UInt64) :
    (∃ c idx gas values last, checkUnifiedCompilation (program ns) = .ok c ∧
        c.target.wasmModule.findExport entry.toString = some idx ∧
        Wasm.run gas c.target.wasmModule idx
          (initialStore c.symbolic c.target.wasmModule unifiedProvider)
          [.i64 a] c.hosts.env = .Success values last) ↔
      checkEntry (declaration ns).params #[.uint64] (body ns) = true := by
  rw [sequence_iff, (chains ns (.return ⟨`boxed⟩)).2]
  constructor
  · rintro ⟨c, idx, gas, values, last, checked, exported, result⟩
    by_contra fail
    obtain ⟨paid, n, rest, rfl, safe, cross⟩ :=
      Family.split_increments ns 1 (by decide) (Nat.le_of_not_gt fail)
    obtain ⟨d, eq, traps⟩ := trapped paid n rest safe cross
    rw [checked] at eq
    cases eq
    exact Family.excludes_success (c := c) (traps a) exported result
  · intro small
    rw [← (chains ns (.return ⟨`boxed⟩)).2] at small
    obtain ⟨sym, target, hosts, lowered, _, adapted, resolved, executions⟩ :=
      unifiedNamedExecution (decl := declaration ns) (body := body ns)
        (paramKinds := #[.uint64]) (resultKind := .tobject)
        (admitted ns) rfl rfl (by simp [declaration]) (by cbv) (resultKind ns)
    have checked : checkUnifiedCompilation (program ns) = .ok ⟨sym, target, hosts⟩ := by
      simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
      rfl
    have bound : bindParams (declaration ns).params (initialArgs a) = .ok (initialEnv a) := rfl
    obtain ⟨_, idx, exported, limit, runs⟩ :=
      executions (physical := [.i64 a])
        (fresh sym target.wasmModule (reserve := 40) (by decide))
        bound (.cons (.word64 .uint64) .nil) (execution ns a small)
    obtain ⟨_, _, ran, _⟩ := runs limit (Nat.le_refl _)
    exact ⟨_, _, _, _, _, checked, exported, ran⟩

end FirBlueprint.Targets.UnifiedFragment.IncrementSequence
