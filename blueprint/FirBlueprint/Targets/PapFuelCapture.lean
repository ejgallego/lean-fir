import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Instruction-shape characterization for adapted fixed closure-capture prefixes.

Under the static compiler/adapter/resolver hypotheses of
`ClosureCaptureRows.structuredFlatProgram_of_adapted`, every instruction in the
adapted fixed-capture prefix is either an erased-zero constant `.const 0`, a
local read `.localGet j`, or a call `.call j` to an import slot
`j < targetModule.wasmModule.imports.length`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem localGet_runtimeCall_mem_capture_instruction
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction targetModule hosts)
    {labels : LabelContext} {fvarId : Lean.FVarId}
    {operation : RuntimeOp} {targetField : Wasm.Program}
    (fieldAdapted :
      instructions sourceModule sourceFunction labels
          [.localGet fvarId, .call (.runtime operation)] =
        .ok targetField) :
    ∀ i ∈ targetField,
      i = .const 0 ∨ (∃ j, i = .localGet j) ∨
        ∃ j, i = .call j ∧ j < targetModule.wasmModule.imports.length := by
  cases hLocal :
      findFVar?
        (sourceFunction.params.toList ++ sourceFunction.locals.toList)
        fvarId with
  | none =>
      simp only [instructions, instruction, hLocal, Bind.bind, Except.bind]
        at fieldAdapted
      cases fieldAdapted
  | some localIdx =>
      cases hCall : callIndex? sourceModule (.runtime operation) with
      | none =>
          simp only [instructions, instruction, hLocal, hCall, Bind.bind,
            Except.bind, pure, Except.pure] at fieldAdapted
          cases fieldAdapted
      | some callIdx =>
          have targetEq : targetField = [.localGet localIdx, .call callIdx] := by
            simp only [instructions, instruction, hLocal, hCall, Bind.bind,
              Except.bind, pure, Except.pure, Except.ok.injEq] at fieldAdapted
            exact fieldAdapted.symm
          obtain ⟨_imp, _imported, inBounds, _⟩ := spec.runtimeCallsAligned hCall
          subst targetEq
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact Or.inr (Or.inl ⟨localIdx, rfl⟩)
          · exact Or.inr (Or.inr ⟨callIdx, rfl, inBounds⟩)

private theorem fixedClosureField_mem_capture_instruction
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction targetModule hosts)
    {labels : LabelContext}
    {closureId : Lean.FVarId} {function : Lean.Name}
    {arity fixed index : Nat}
    {parameterKinds : Array AbiKind} {expectedKind : AbiKind}
    {target : Lean.Compiler.LCNF.Decl .impure}
    {targetField : Wasm.Program}
    (expectedAt : parameterKinds[index]? = some expectedKind)
    (targetName : target.name = function)
    (fieldAdapted :
      instructions sourceModule sourceFunction labels
        (Fir.Wasm.compileFixedClosureField closureId target arity fixed
          parameterKinds index) = .ok targetField) :
    ∀ i ∈ targetField,
      i = .const 0 ∨ (∃ j, i = .localGet j) ∨
        ∃ j, i = .call j ∧ j < targetModule.wasmModule.imports.length := by
  by_cases expectedErased : expectedKind = .erased
  · subst expectedErased
    have fieldSource :
        Fir.Wasm.compileFixedClosureField closureId target arity fixed
            parameterKinds index = [.i32Const .erased 0] := by
      simp [Fir.Wasm.compileFixedClosureField, expectedAt]
    rw [fieldSource] at fieldAdapted
    have targetFieldEq : targetField = [.const 0] := by
      simp only [instructions, instruction, Bind.bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at fieldAdapted
      exact fieldAdapted.symm
    subst targetFieldEq
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact Or.inl hi
  · have fieldSource :
        Fir.Wasm.compileFixedClosureField closureId target arity fixed
            parameterKinds index = [
          .localGet closureId,
          .call (.runtime
            (.closureProj function arity fixed index
              (Fir.Wasm.closureProjectionKind expectedKind)))] := by
      simp [Fir.Wasm.compileFixedClosureField, expectedAt, targetName]
    rw [fieldSource] at fieldAdapted
    exact localGet_runtimeCall_mem_capture_instruction spec fieldAdapted

/-- Every instruction in an adapted fixed-capture row prefix is either the
erased-zero constant `.const 0`, a local read `.localGet j`, or a call
`.call j` whose target lies in the adapted module's import table. -/
theorem closureCaptureRows_adapted_mem_capture_instruction
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction targetModule hosts)
    {labels : LabelContext}
    {closureId : Lean.FVarId} {function : Lean.Name}
    {arity fixed : Nat}
    {captures : Array Value} {captureKinds parameterKinds : Array AbiKind}
    {target : Lean.Compiler.LCNF.Decl .impure}
    {indices : List Nat} {expectedKinds : List AbiKind}
    {semanticValues : List Value} {targetCode : Wasm.Program}
    (rows : ClosureCaptureRows parameterKinds captureKinds captures indices
      expectedKinds semanticValues)
    (targetName : target.name = function)
    (adapted : instructions sourceModule sourceFunction labels
      (indices.flatMap
        (Fir.Wasm.compileFixedClosureField closureId target arity fixed
          parameterKinds)) = .ok targetCode) :
    ∀ i ∈ targetCode,
      i = .const 0 ∨ (∃ j, i = .localGet j) ∨
        ∃ j, i = .call j ∧ j < targetModule.wasmModule.imports.length := by
  induction rows generalizing targetCode with
  | nil =>
      simp only [List.flatMap_nil, instructions, pure, Except.pure,
        Except.ok.injEq] at adapted
      subst adapted
      intro i hi
      cases hi
  | @cons index expectedKind actualKind value indices expectedKinds
      semanticValues expectedAt actualAt valueAt kindRefines rest ih =>
      obtain ⟨targetField, targetRest, fieldAdapted, restAdapted, targetEq⟩ :=
        instructions_append_eq_ok (by simpa [List.flatMap_cons] using adapted)
      subst targetEq
      intro i hi
      rcases List.mem_append.mp hi with hField | hRest
      · exact fixedClosureField_mem_capture_instruction spec expectedAt
          targetName fieldAdapted i hField
      · exact ih restAdapted i hRest
  | @snoc indices expectedKinds semanticValues index expectedKind actualKind
      value rest expectedAt actualAt valueAt kindRefines ih =>
      obtain ⟨targetPrefix, targetField, prefixAdapted, fieldAdapted,
          targetEq⟩ :=
        instructions_append_eq_ok
          (by simpa [List.flatMap_append] using adapted)
      subst targetEq
      intro i hi
      rcases List.mem_append.mp hi with hPrefix | hField
      · exact ih prefixAdapted i hPrefix
      · exact fixedClosureField_mem_capture_instruction spec expectedAt
          targetName fieldAdapted i hField

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
