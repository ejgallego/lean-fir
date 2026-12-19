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

/-- The parent has two owners when passed as its own argument. -/
def shared : Fir.LeanIR.ImpureProgram :=
  let ty := LCNF.ImpureType.tobject
  program [(true, 1)] c (.unreach ty) ty ty ty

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
and its shared parent. The next matcher accepts the returned word. -/
theorem shared_return :
    ∃ compiled, checkUnifiedCompilation shared = .ok compiled ∧
      ∀ (provider : ConcreteExternalImpl) (a b : UInt64),
        a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
        let actuals : Array Value := #[.object (.tagged a), .object (.tagged b)]
        let inputs : List Wasm.Value :=
          [.i32 (UInt32.ofNat (b.toNat * 2 + 1)), .i32 (UInt32.ofNat (a.toNat * 2 + 1))]
        ∃ (final : RuntimeState) (next : Wasm.Store Host) (word : Wasm.Value)
            (following : Wasm.Store Host),
          findCell? final.heap 1 = some (semanticClosureCell `triple 3
            #[.object (.tagged a), .object (.heap 0)]) ∧
          (∀ externals fuel obs,
            runProgram fuel externals shared `main actuals = .done obs ↔
              8 ≤ fuel ∧ obs = ReturnedObservation final (.object (.heap 1))) ∧
          (∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
            "main" (initialStore compiled.symbolic compiled.target.wasmModule provider)
            (inputs ++ tail) (ExactReturnPost next word tail)) ∧
          (∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
            "main" (initialStore compiled.symbolic compiled.target.wasmModule provider)
            (inputs ++ tail) (RefinedReturnPost final (.object (.heap 1)) .tobject tail)) ∧
          (closureMatchesFn `triple 3 2).invoke next [word] = .Return [.i32 1] following := by
  have verified : (match checkUnifiedCompilation shared with
    | .ok result => decide (result.symbolic.imports.size ≤ UInt32.size)
    | .error _ => false) = true := by cbv
  cases checked : checkUnifiedCompilation shared with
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
      cell, _, ⟨_, _, matchNext⟩, _, _, _, threshold, exported, refined⟩ :=
      checked_underapplication_return (entryKind := .tobject) (entry := shared.decls[1]) (target := shared.decls[0])
        (pap := letDecl c ty (.pap `triple #[.fvar u]))
        (decl := letDecl r ty (.fvar c #[.fvar c]))
        (fixed := #[.fvar u]) (args := #[.fvar c]) (steps := [(true, 1)]) (owners := 2)
        (provider := provider) (reserve := 0) (actuals := actuals) (inputs := inputs)
        (inputKinds := #[.tobject, .tobject])
        checked (by decide +kernel)
        (entryFound := rfl) (entryCode := rfl) (entryResult := rfl)
        (producer := rfl) (call := rfl) (papType := rfl) (callType := rfl)
        (targetFound := rfl) (typed := object_call_row_fits (by
          intro arg h
          change arg ∈ #[param x ty, param y ty] at h
          simp at h
          rcases h with rfl | rfl <;> cbv) (by simp) (by simp) (by decide))
        (nonempty := rfl) (under := by decide)
        (known := by cbv) pos related
        (balance := rfl) (arityFits := by decide) size (fits := by decide)
    obtain ⟨_, _, following, _, _, _, matched, _⟩ := matchNext (by decide +kernel)
    refine ⟨final, next, word, following, ?_, threshold, ?_, ?_, ?_⟩
    · have inputsEq := Except.ok.inj (bound.symm.trans entry)
      subst env
      have capturesEq := Except.ok.inj (fixed.symm.trans first)
      have valueEq : values = #[.object (.heap 0)] := by
        apply Except.ok.inj (ε := RuntimeFault)
        rw [← added]
        simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, letDecl]
      rw [capturesEq, valueEq] at cell
      exact cell
    · rw [← mainPrinted]
      exact exported
    · rw [← mainPrinted]
      exact fun tail => (refined tail).mpr (by intro e; cases e)
    · rw [Array.size_append, evalArgs_size_of_ok fixed, evalArgs_size_of_ok added] at matched
      exact matched

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ShortCall
