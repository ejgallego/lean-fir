import FirBlueprint.Targets.CheckedUnderapplicationReturn
import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PipelineStack
import Fir.LeanIR.InterpreterExamples

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ClosureExportNames

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ShortCall

/-- Supply two out of three arguments. The caller accepts independent
inputs so that the second operand can name either the input or the PAP. -/
def program (steps : List (Bool × Nat)) (arg : FVarId) (body : LCNF.Code .impure)
    (first input last : Expr) : Fir.LeanIR.ImpureProgram :=
  let ty := LCNF.ImpureType.tobject
  let target := decl `triple #[param x first, param y ty, param z last] last (.code body)
  let entry := decl `main #[param u input, param p ty] ty (.code <|
    .let (letDecl c ty (.pap target.name #[.fvar u])) <|
    rcPrefix c steps <|
      .let (letDecl r ty (.fvar c #[.fvar arg])) <|
      .return r)
  { decls := #[target, entry] }

/-- Pass the closure as its own argument, optionally keeping a second owner. -/
def selfProgram (keep : Bool) : Fir.LeanIR.ImpureProgram :=
  let ty := LCNF.ImpureType.tobject
  program (if keep then [(true, 1)] else []) c (.unreach ty) ty ty ty

/-- The parent has two owners when passed as its own argument. -/
def shared : Fir.LeanIR.ImpureProgram := selfProgram true

private theorem triplePrinted : (`triple : Name).toString = "triple" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

attribute [local cbv_eval] triplePrinted mainPrinted
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- The callback body cannot return. For every admissible pair of
immediates the named export returns a closure containing the first input
and the parent address. The next matcher accepts the returned word
even if the first take released that parent. -/
theorem self_return (keep : Bool) :
    ∃ compiled, checkUnifiedCompilation (selfProgram keep) = .ok compiled ∧
      ∀ (provider : ConcreteExternalImpl) (a b : UInt64),
        a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
        let actuals : Array Value := #[.object (.tagged a), .object (.tagged b)]
        let inputs : List Wasm.Value :=
          [.i32 (UInt32.ofNat (b.toNat * 2 + 1)), .i32 (UInt32.ofNat (a.toNat * 2 + 1))]
        ∃ (final : RuntimeState) (next : Wasm.Store Host) (word : Wasm.Value)
            (following : Wasm.Store Host),
          findCell? final.heap 1 = some (semanticClosureCell `triple 3
            #[.object (.tagged a), .object (.heap 0)]) ∧
          (keep = true ↔ ∃ cell, findCell? final.heap 0 = some cell ∧ cell.live = true) ∧
          (∀ externals fuel obs,
            runProgram fuel externals (selfProgram keep) `main actuals = .done obs ↔
              (if keep then 8 else 7) ≤ fuel ∧ obs = ReturnedObservation final (.object (.heap 1))) ∧
          (∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
            "main" (initialStore compiled.symbolic compiled.target.wasmModule provider)
            (inputs ++ tail) (ExactReturnPost next word tail)) ∧
          (∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
            "main" (initialStore compiled.symbolic compiled.target.wasmModule provider)
            (inputs ++ tail) (RefinedReturnPost final (.object (.heap 1)) .tobject tail)) ∧
          (closureMatchesFn `triple 3 2).invoke next [word] = .Return [.i32 1] following := by
  have verified : (match checkUnifiedCompilation (selfProgram keep) with
    | .ok result => decide (result.symbolic.imports.size ≤ UInt32.size)
    | .error _ => false) = true := by cases keep <;> cbv
  cases checked : checkUnifiedCompilation (selfProgram keep) with
  | error _ =>
    rw [checked] at verified
    contradiction
  | ok compiled =>
    rw [checked] at verified
    have size : compiled.symbolic.imports.size ≤ UInt32.size := of_decide_eq_true verified
    refine ⟨compiled, rfl, ?_⟩
    intro provider a b ha hb actuals inputs
    let ty := LCNF.ImpureType.tobject
    obtain ⟨_, pos, _, related, entry, first, _, _⟩ := projection_two_inputs compiled.symbolic
      (p₁ := param u ty) (p₂ := param p ty) (by decide) a b ha hb
    obtain ⟨env, captures, values, bound, _, fixed, added, final, next, _, word,
      cell, _, ⟨_, _, live, matchNext⟩, _, _, _, threshold, exported, refined⟩ :=
      checked_underapplication_return (entryKind := .tobject) (entry := (selfProgram keep).decls[1]'(by change 1 < 2; decide))
        (target := (selfProgram keep).decls[0]'(by change 0 < 2; decide))
        (pap := letDecl c ty (.pap `triple #[.fvar u]))
        (decl := letDecl r ty (.fvar c #[.fvar c]))
        (fixed := #[.fvar u]) (args := #[.fvar c]) (steps := if keep then [(true, 1)] else [])
        (owners := if keep then 2 else 1)
        (provider := provider) (reserve := 0) (actuals := actuals) (inputs := inputs)
        (inputKinds := #[.tobject, .tobject])
        checked (by cases keep <;> decide +kernel)
        (entryFound := rfl) (entryCode := rfl) (entryResult := rfl)
        (producer := rfl) (call := rfl) (papType := rfl) (callType := rfl)
        (targetFound := rfl) (typed := object_call_row_fits (by
          intro arg h
          change arg ∈ #[param x ty, param y ty] at h
          simp at h
          rcases h with rfl | rfl <;> cbv) (by simp) (by simp) (by change 1 + 1 ≤ 3; decide))
        (nonempty := rfl) (under := by change 1 + 1 < 3; decide)
        (known := by cases keep <;> cbv) pos related
        (balance := by cases keep <;> rfl) (arityFits := by change 3 < UInt32.size; decide) size (fits := by decide)
    obtain ⟨_, following, _, _, _, matched, _⟩ := matchNext (by cases keep <;> decide +kernel)
    have inputsEq := Except.ok.inj (bound.symm.trans entry)
    subst env
    have capturesEq := Except.ok.inj (fixed.symm.trans first)
    have valueEq : values = #[.object (.heap 0)] := by
      apply Except.ok.inj (ε := RuntimeFault)
      rw [← added]
      simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, letDecl]
    rw [capturesEq, valueEq] at cell live
    refine ⟨final, next, word, following, cell, ?_, ?_, ?_, ?_, ?_⟩
    · have iff : keep = true ↔
          (0 < binderUses c #[.fvar c] → 1 < (if keep then 2 else 1)) := by
        cases keep <;> decide +kernel
      simpa [letDecl] using iff.trans live
    · cases keep <;> exact threshold
    · rw [← mainPrinted]
      exact exported
    · rw [← mainPrinted]
      exact fun tail => (refined tail).mpr (by intro e; cases e)
    · rw [Array.size_append, evalArgs_size_of_ok fixed, evalArgs_size_of_ok added] at matched
      exact matched

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ShortCall
