import FirTalos.HostedScalarValidator
import FirTalos.HostedScalarPrefix
import FirTalos.HostedReturnCoverage
import Fir.Wasm.LowerInversion
import Fir.Compiler.HeapLiterals

/-!
# Physical scalar literal chains

Successful ordinary lowering and adaptation preserve the numeric instruction
sequence for a scalar literal chain. The local table and result signature are
the ones emitted by the same declaration lowering.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Coverage Fir.Wasm Fir.Wasm.Concrete.SpecHeap FirTalos FirTalos.Correctness
open private returnIndex compatibleLanes from FirTalos.HostedReturnCoverage
open private literal_compiled from Fir.Compiler.HeapLiterals
open private collectEffectiveLocalKindUpdates_scalarLiteralLetChain from Fir.Compiler.Coverage

private theorem compiled_ends_ret
    {context : Fir.Wasm.Context} {code : Spec.Code} {count : Nat}
    (chain : ScalarBody code count) {body : List Fir.Wasm.Instruction}
    (compiled : compileCode context code = .ok body) :
    ∃ pre, body = pre ++ [.ret] := by
  induction chain generalizing body with
  | done x =>
      obtain ⟨_, _, exactBody⟩ := compileCode_return_success_fields compiled
      exact ⟨[.localGet x], by simpa using exactBody⟩
  | @bind d lit tail count value scalar rest ih =>
      obtain ⟨valueBody, restBody, valueOk, restOk, exactBody⟩ :=
        compileCode_let_inv compiled
      obtain ⟨pre, restEq⟩ := ih restOk
      refine ⟨valueBody ++ [.localSet d.fvarId] ++ pre, ?_⟩
      rw [exactBody, restEq]
      simp [List.append_assoc]

private theorem terminal_empty_of_compiled_ends_ret
    {sourceModule : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (ends : ∃ pre, fn.body = pre ++ [Fir.Wasm.Instruction.ret]) :
    FirTalos.functionTerminal sourceModule fn = [] := by
  rcases ends with ⟨pre, bodyEq⟩
  have last : fn.body.getLast? = some Fir.Wasm.Instruction.ret := by
    rw [bodyEq]
    simp
  unfold FirTalos.functionTerminal
  dsimp only
  cases h : Fir.Wasm.checkInstructions
      { module := sourceModule, function := fn,
        locals := (fn.params ++ fn.locals).toList } (some []) fn.body with
  | error err => rfl
  | ok flow =>
      by_cases fallthrough : flow.fallthrough.isNone
      · simp [fallthrough, last]
      · simp [fallthrough]

private theorem translatedLocal
    {fn : Fir.Wasm.Function} {sourceModule : Fir.Wasm.Module} {f : Wasm.Function}
    (adapted : FirTalos.function sourceModule fn = .ok f)
    {x : FVarId} {kind : AbiKind}
    (found : findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some kind) :
    ∃ i, FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) x = some i ∧
      (f.params ++ f.locals)[i]? = some (FirTalos.abiKind kind) := by
  obtain ⟨i, index, read⟩ := returnIndex found
  obtain ⟨params, locals, _results⟩ := function_preserves_signature adapted
  refine ⟨i, index, ?_⟩
  simpa [params, locals, List.map_append, Function.comp_def] using read

private theorem adapted_singleton
    {sourceModule : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {instruction : Fir.Wasm.Instruction} {target : Wasm.Instruction}
    (adapted : FirTalos.instruction sourceModule fn [] instruction = .ok target) :
    FirTalos.instructions sourceModule fn [] [instruction] = .ok [target] := by
  simp [FirTalos.instructions, adapted, Bind.bind, Except.bind, pure, Except.pure]

private theorem adapted_numeric_literal
    {sourceModule : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {literal : LCNF.LitValue} {kind : AbiKind} {valueCode : List Instruction}
    {x : FVarId} {index : Nat} {locals results : List Wasm.ValueType}
    {tailCode : Wasm.Program}
    (value : valueCode = compileLiteral kind literal)
    (accepted : kind.acceptsLiteral literal = true)
    (scalar : ¬∃ payload, RuntimeLiteral literal payload)
    (localIndex : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) x = some index)
    (slot : locals[index]? = some (FirTalos.abiKind kind))
    (tail : PhysicalScalar locals results tailCode) :
    ∃ headCode,
      instructions sourceModule fn [] (valueCode ++ [.localSet x]) = .ok headCode ∧
      PhysicalScalar locals results (headCode ++ tailCode) := by
  cases literal with
  | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
  | str s => exact False.elim (scalar ⟨_, .str s⟩)
  | uint8 n =>
      have kindEq : kind = .uint8 := by
        cases kind <;> simp [AbiKind.acceptsLiteral, literalKind] at accepted ⊢
      subst kind
      refine ⟨[.const (UInt32.ofNat n.toNat), .localSet index], ?_, ?_⟩
      · have valueAdapted : instructions sourceModule fn [] valueCode =
            .ok [.const (UInt32.ofNat n.toNat)] := by
          rw [value]
          simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind,
            pure, Except.pure]
        simpa using instructions_append_of_success valueAdapted
          (adapted_singleton (instruction_localSet localIndex))
      · have slot32 : locals[index]? = some .i32 := by
          simpa [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using slot
        exact .set32 (UInt32.ofNat n.toNat) index slot32 tail
  | uint16 n =>
      have kindEq : kind = .uint16 := by
        cases kind <;> simp [AbiKind.acceptsLiteral, literalKind] at accepted ⊢
      subst kind
      refine ⟨[.const (UInt32.ofNat n.toNat), .localSet index], ?_, ?_⟩
      · have valueAdapted : instructions sourceModule fn [] valueCode =
            .ok [.const (UInt32.ofNat n.toNat)] := by
          rw [value]
          simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind,
            pure, Except.pure]
        simpa using instructions_append_of_success valueAdapted
          (adapted_singleton (instruction_localSet localIndex))
      · have slot32 : locals[index]? = some .i32 := by
          simpa [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using slot
        exact .set32 (UInt32.ofNat n.toNat) index slot32 tail
  | uint32 n =>
      have kindEq : kind = .uint32 := by
        cases kind <;> simp [AbiKind.acceptsLiteral, literalKind] at accepted ⊢
      subst kind
      refine ⟨[.const n, .localSet index], ?_, ?_⟩
      · have valueAdapted : instructions sourceModule fn [] valueCode = .ok [.const n] := by
          rw [value]
          simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind,
            pure, Except.pure]
        simpa using instructions_append_of_success valueAdapted
          (adapted_singleton (instruction_localSet localIndex))
      · have slot32 : locals[index]? = some .i32 := by
          simpa [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using slot
        exact .set32 n index slot32 tail
  | uint64 n =>
      have kindEq : kind = .uint64 := by
        cases kind <;> simp [AbiKind.acceptsLiteral, literalKind] at accepted ⊢
      subst kind
      refine ⟨[.constI64 n, .localSet index], ?_, ?_⟩
      · have valueAdapted : instructions sourceModule fn [] valueCode = .ok [.constI64 n] := by
          rw [value]
          simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind,
            pure, Except.pure]
        simpa using instructions_append_of_success valueAdapted
          (adapted_singleton (instruction_localSet localIndex))
      · have slot64 : locals[index]? = some .i64 := by
          simpa [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using slot
        exact .set64 n index slot64 tail
  | usize n =>
      have kindEq : kind = .usize := by
        cases kind <;> simp [AbiKind.acceptsLiteral, literalKind] at accepted ⊢
      subst kind
      refine ⟨[.const (UInt32.ofNat n.toNat), .localSet index], ?_, ?_⟩
      · have valueAdapted : instructions sourceModule fn [] valueCode =
            .ok [.const (UInt32.ofNat n.toNat)] := by
          rw [value]
          simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind,
            pure, Except.pure]
        simpa using instructions_append_of_success valueAdapted
          (adapted_singleton (instruction_localSet localIndex))
      · have slot32 : locals[index]? = some .i32 := by
          simpa [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using slot
        exact .set32 (UInt32.ofNat n.toNat) index slot32 tail

private theorem translated_scalar_chain
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {fn : Fir.Wasm.Function} {sourceModule : Fir.Wasm.Module}
    {f : Wasm.Function} {lets : List (LCNF.LetDecl .impure)}
    {returnId : FVarId} {actual result : AbiKind} {count : Nat}
    {context : Fir.Wasm.Context}
    (contextLocals : context.localKinds = fn.params.toList ++ fn.locals.toList)
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (lowered : lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn))
    (adapted : FirTalos.function sourceModule fn = .ok f)
    (chain : ScalarBody (scalarLiteralLetChainCode lets returnId) count)
    (literalFacts : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind valueInstructions,
        sourceDecl.value = .lit literal ∧
        letValueKind sourceDecl = .ok kind ∧
        kind.isScalar = true ∧
        compileLetValue context sourceDecl = .ok valueInstructions)
    (returnCompiled : getLocal context returnId = .ok (.localGet returnId, actual))
    (returnCompatible : actual.leanCompatible result = true)
    (functionResult : fn.results = #[result])
    (compiled : compileCode context (scalarLiteralLetChainCode lets returnId) =
      .ok fn.body) :
    PhysicalScalar (f.params ++ f.locals) f.results f.body := by
  let sourceLocals := fn.params.toList ++ fn.locals.toList
  have literalKinds : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind,
        sourceDecl.value = .lit literal ∧ letValueKind sourceDecl = .ok kind := by
    intro sourceDecl sourceMember
    obtain ⟨literal, kind, _valueInstructions, value, kindOk, _scalar, _compiled⟩ :=
      literalFacts sourceDecl sourceMember
    exact ⟨literal, kind, value, kindOk⟩
  obtain ⟨updates, effectiveOk, updatesMember⟩ :=
    collectEffectiveLocalKindUpdates_scalarLiteralLetChain
      program lets returnId literalKinds
  have updatesFacts : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind,
        sourceDecl.value = .lit literal ∧ letValueKind sourceDecl = .ok kind ∧
        (sourceDecl.fvarId, kind) ∈ updates := updatesMember
  have translate : ∀ (ls : List (LCNF.LetDecl .impure)) (n : Nat),
      (facts : ∀ sourceDecl, sourceDecl ∈ ls →
        ∃ literal kind,
          sourceDecl.value = .lit literal ∧ letValueKind sourceDecl = .ok kind ∧
          (sourceDecl.fvarId, kind) ∈ updates) →
      ScalarBody (scalarLiteralLetChainCode ls returnId) n →
      ∀ {code : List Instruction},
        compileCode context (scalarLiteralLetChainCode ls returnId) = .ok code →
        ∃ targetCode, instructions sourceModule fn [] code = .ok targetCode ∧
          PhysicalScalar (f.params ++ f.locals) f.results targetCode := by
    intro ls
    induction ls with
    | nil =>
        intro n facts body code codeOk
        cases body with
        | done =>
            obtain ⟨kind, localOk, exactCode⟩ := compileCode_return_success_fields codeOk
            have kindEq : kind = actual :=
              congrArg Prod.snd (Except.ok.inj (localOk.symm.trans returnCompiled))
            subst kind
            have found : findLocalKind? sourceLocals returnId = some actual := by
              have foundContext : findLocalKind? context.localKinds returnId = some actual := by
                unfold getLocal at returnCompiled
                cases h : findLocalKind? context.localKinds returnId with
                | none => simp [h] at returnCompiled
                | some foundKind =>
                    simp [h] at returnCompiled
                    have eq : foundKind = actual := returnCompiled
                    simp [eq]
              simpa [sourceLocals, contextLocals] using foundContext
            obtain ⟨index, indexOk, slot⟩ := translatedLocal adapted found
            obtain ⟨_params, _locals, resultKinds⟩ := function_preserves_signature adapted
            have resultEq : f.results = [FirTalos.abiKind actual] := by
              rw [resultKinds, functionResult]
              simp [compatibleLanes returnCompatible]
            refine ⟨[.localGet index, .ret], ?_, ?_⟩
            · have getAdapted : instructions sourceModule fn [] [.localGet returnId] =
                  .ok [.localGet index] :=
                adapted_singleton (instruction_localGet indexOk)
              have retAdapted : instructions sourceModule fn [] [.ret] = .ok [.ret] :=
                adapted_singleton (by simp [instruction, pure, Except.pure])
              rw [exactCode]
              simpa using instructions_append_of_success getAdapted retAdapted
            · exact .done index actual slot resultEq
    | cons first rest ih =>
        intro n facts body code codeOk
        cases body with
        | bind value scalar restBody =>
            obtain ⟨valueCode, restCode, valueOk, restOk, exactCode⟩ :=
              compileCode_let_inv codeOk
            obtain ⟨_updateLiteral, updateKind, _updateValue, updateKindOk, updateMember⟩ :=
              facts first (by simp)
            obtain ⟨emittedKind, checkedKind, accepted, valueShape⟩ :=
              literal_compiled value valueOk
            have emittedKindOk : letValueKind first = .ok emittedKind := by
              unfold letValueKind
              rw [value]
              exact checkedKind
            have kindEq : updateKind = emittedKind :=
              Except.ok.inj (updateKindOk.symm.trans emittedKindOk)
            subst updateKind
            have sourceLookup := lowerDecl_supported_code_findLocalKind_of_update_mem
              supported member isChain lowered effectiveOk updateMember
            obtain ⟨index, indexOk, slot⟩ := translatedLocal adapted sourceLookup
            have restFacts : ∀ sourceDecl, sourceDecl ∈ rest →
                ∃ literal kind,
                  sourceDecl.value = .lit literal ∧ letValueKind sourceDecl = .ok kind ∧
                  (sourceDecl.fvarId, kind) ∈ updates := by
              intro sourceDecl sourceMember
              exact facts sourceDecl (by simp [sourceMember])
            obtain ⟨tailCode, tailAdapted, tailPhysical⟩ :=
              ih _ restFacts restBody restOk
            obtain ⟨headCode, headAdapted, headPhysical⟩ :=
              adapted_numeric_literal (sourceModule := sourceModule)
                valueShape accepted scalar indexOk slot tailPhysical
            refine ⟨headCode ++ tailCode, ?_, ?_⟩
            · rw [exactCode]
              exact instructions_append_of_success headAdapted tailAdapted
            · exact headPhysical
  obtain ⟨targetCode, targetCodeOk, physical⟩ :=
    translate lets count updatesFacts chain compiled
  obtain ⟨sourceCode, sourceCodeOk, adaptedBody⟩ := function_preserves_body adapted
  have targetEq : sourceCode = targetCode :=
    Except.ok.inj (sourceCodeOk.symm.trans targetCodeOk)
  have ends : ∃ pre, fn.body = pre ++ [.ret] := compiled_ends_ret chain compiled
  have noTerminal : functionTerminal sourceModule fn = [] :=
    terminal_empty_of_compiled_ends_ret ends
  rw [targetEq, noTerminal, List.append_nil] at adaptedBody
  rw [adaptedBody]
  exact physical

/-- The real symbolic lowerer and adapter preserve every scalar literal
assignment as a numeric constant plus a store, followed by a direct local
return. -/
theorem translatedScalar
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {fn : Fir.Wasm.Function}
    {sourceModule : Fir.Wasm.Module} {f : Wasm.Function}
    {lets : List (LCNF.LetDecl .impure)}
    {returnId : FVarId} {actual result : AbiKind} {count : Nat}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (lowered : lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn))
    (returnLocalCompiled : getLocal
      (Context.mk program (fn.params.toList ++ fn.locals.toList) [] #[] none) returnId =
        .ok (.localGet returnId, actual))
    (returnCompatible : actual.leanCompatible result = true)
    (functionResult : fn.results = #[result])
    (literalFacts : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind valueInstructions,
        sourceDecl.value = .lit literal ∧ letValueKind sourceDecl = .ok kind ∧
        kind.isScalar = true ∧
        compileLetValue
          (Context.mk program (fn.params.toList ++ fn.locals.toList) [] #[] none)
          sourceDecl = .ok valueInstructions)
    (chain : ScalarBody (scalarLiteralLetChainCode lets returnId) count)
    (adapted : FirTalos.function sourceModule fn = .ok f) :
    PhysicalScalar (f.params ++ f.locals) f.results f.body := by
  let context := Context.mk program (fn.params.toList ++ fn.locals.toList) [] #[] none
  have compiled : compileCode context (scalarLiteralLetChainCode lets returnId) =
      .ok fn.body := by
    obtain ⟨params, collected, refined, body, results, paramsOk, collectedOk,
        refinedOk, bodyOk, resultShape, functionName, functionParams,
        functionResults, functionLocals, functionBody⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_fields isChain lowered
    have functionRows : fn.params.toList ++ fn.locals.toList =
        params.reverse ++ refined.reverse := by
      simp [functionParams, functionLocals]
    simpa [context, functionRows, functionBody] using bodyOk
  exact translated_scalar_chain rfl supported member isChain lowered adapted chain
    literalFacts returnLocalCompiled returnCompatible functionResult compiled

/-- The same production facts discharge the symbolic validator before the
physical translation result is consumed. -/
theorem translatedScalar_checked
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {fn : Fir.Wasm.Function} {symbolic : Fir.Wasm.Module}
    {sourceModule : Fir.Wasm.Module} {f : Wasm.Function}
    {lets : List (LCNF.LetDecl .impure)}
    {returnId : FVarId} {actual result : AbiKind} {count : Nat}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (lowered : lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn))
    (returnLocalCompiled : getLocal
      (Context.mk program (fn.params.toList ++ fn.locals.toList) [] #[] none) returnId =
        .ok (.localGet returnId, actual))
    (returnCompatible : actual.leanCompatible result = true)
    (functionResult : fn.results = #[result])
    (literalFacts : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind valueInstructions,
        sourceDecl.value = .lit literal ∧ letValueKind sourceDecl = .ok kind ∧
        kind.isScalar = true ∧
        compileLetValue
          (Context.mk program (fn.params.toList ++ fn.locals.toList) [] #[] none)
          sourceDecl = .ok valueInstructions)
    (chain : ScalarBody (scalarLiteralLetChainCode lets returnId) count)
    (adapted : FirTalos.function sourceModule fn = .ok f) :
    validateFunction symbolic fn = .ok () ∧
      PhysicalScalar (f.params ++ f.locals) f.results f.body := by
  refine ⟨?_, translatedScalar supported member isChain lowered returnLocalCompiled
    returnCompatible functionResult literalFacts chain adapted⟩
  exact Fir.Compiler.Coverage.validateFunction_loweredScalarLiteralLetChain_fromTables
    supported member isChain lowered returnLocalCompiled returnCompatible functionResult
    literalFacts

end FirTalos.HostedSteps
