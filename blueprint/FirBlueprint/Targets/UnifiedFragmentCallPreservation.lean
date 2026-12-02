import FirBlueprint.Targets.UnifiedFragmentExecution

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

open private checkOperands operandKind? from FirBlueprint.Contracts.UnifiedFragment
open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering

private theorem argumentKinds {program scope target ps args expected actual normalized}
    (rows : DeclarationArgumentsSupported program scope target ps args expected actual normalized)
    (typed : ∀ p ∈ ps, (unifiedAbi? p.type).isSome)
    (safe : ∀ pair ∈ args.zip expected, (operandKind? scope pair.1).any (·.refines pair.2) = true) :
    actual = normalized ∧ (actual.zip expected).all (fun p => p.1.refines p.2) = true := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | @erased p _ _ _ _ _ _ _ _ noAbi _ _ _ _ _ =>
    have h := typed p (.head _)
    cases ha : unifiedAbi? p.type with
    | none => simp [ha] at h
    | some k => simp [abiValueKind?, abiOfUnified ha] at noAbi
  | @value p _ _ arg a _ _ _ _ _ abi param actualKind compatible rows ih =>
    obtain ⟨eq, rest⟩ := ih (fun q mem => typed q (List.mem_cons_of_mem _ mem))
      (fun q mem => safe q (List.mem_cons_of_mem _ mem))
    have head := safe _ (List.mem_cons_self ..)
    cases arg with
    | erased => simp [operandKind?] at head
    | type _ h => nomatch h
    | fvar id =>
      simp only [supportedArgKind?] at actualKind
      simp only [operandKind?, actualKind, Option.any_some] at head
      exact ⟨congrArg (a :: ·) eq, by simp [head, rest]⟩

/-- Invert a compiled named call and recover its source-order physical
arguments at the callee's effective parameter kinds. -/
theorem namedCallArguments {program entry ctx scope decl targetDecl args declared kind symbolic fn labels
    tape targetValue runtime env st ls w values}
    (src : UnifiedProgram program entry) (ctxProg : ctx.program = program)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (member : targetDecl ∈ program.decls.toList) (found : program.findDecl? targetDecl.name = some targetDecl)
    (binder : decl.value = .fap targetDecl.name args) (ann : unifiedAbi? decl.type = some declared)
    (admit : checkLet program scope declared decl.value = true)
    (chosen : supportedLetDeclKind? program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok tape) (adapted : instructions symbolic fn labels tape = .ok targetValue)
    (evaluated : evalArgs env args = .ok values) (rel : FirTalos.Concrete.StateRelated fn runtime env st ls w) :
    ∃ (ps : Array AbiKind), ∃ argCode idx physicals, declarationParameterKinds? program targetDecl = some ps ∧
      effectiveDeclarationResultKind? targetDecl = some kind ∧ callIndex? symbolic (.declaration targetDecl.name) = some idx ∧
      targetValue = argCode ++ [.call idx] ∧ ConstructorArgsReady ls argCode physicals ∧
      ConstructorArgumentsRelated w ps.toList physicals values.toList := by
  subst program
  have abi := abiOfUnified ann
  have raw : letValueKind decl = .ok declared := by
    simp [letValueKind, binder, checkedAbiKind, Fir.Wasm.abiKind, abi, Bind.bind, Except.bind, pure, Except.pure]
  simp only [binder, checkLet, Bool.and_eq_true, Bool.not_eq_true', found, Option.any_some] at admit
  cases psEq : declarationParameterKinds? ctx.program targetDecl with
  | none => simp [psEq] at admit
  | some ps =>
    have argCheck : checkOperands scope ps args = true := by simpa [psEq] using admit.2
    have chk := chosen
    simp only [supportedLetDeclKind?, abiValueKind?, abi, binder] at chk
    cases normEq : supportedDeclarationArgumentKinds? ctx.program scope targetDecl args with
    | none =>
      cases val : targetDecl.value <;> cases res : effectiveDeclarationResultKind? targetDecl <;>
        simp [supportedNamedCall, found, val, res, normEq] at chk
    | some normal =>
      obtain ⟨rawKinds, knownRaw, rows⟩ := DeclarationArgumentsSupported.ofValidation psEq normEq
      have typed : ∀ p ∈ targetDecl.params.toList, (unifiedAbi? p.type).isSome := by
        have h := src.declarations _ member
        rw [checkUnifiedDecl, Bool.and_eq_true] at h
        exact fun p m => Array.all_eq_true'.mp h.1 p (Array.mem_toList_iff.mp m)
      have argsTyped := argCheck
      simp only [checkOperands, Bool.and_eq_true, Array.all_eq_true'] at argsTyped
      have ⟨same, fits⟩ := argumentKinds rows typed (fun pair mem =>
        argsTyped.2 pair (Array.mem_toList_iff.mp (by simpa only [Array.toList_zip] using mem)))
      have eq : rawKinds = normal := by simpa using congrArg List.toArray same
      subst normal
      have kinds : kindsRefine rawKinds ps = true := by
        have len := rows.normalizedLength
        simp only [kindsRefine, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true']
        exact ⟨by simpa using len, fun pair mem =>
          List.all_eq_true.mp fits pair (by simpa only [← Array.toList_zip] using Array.mem_toList_iff.mpr mem)⟩
      obtain ⟨rawTape, rawCompiled⟩ := ConcreteStructuredValidationLocalsAgree.compileArgs_of_supported align knownRaw
      obtain ⟨argsTape, argsCompiled⟩ := rows.compileDeclarationArguments align
      have val : tape = argsTape ++ [.call (.declaration targetDecl.name)] := by
        simpa [compileLetValue, raw, binder, admit.1, found, argsCompiled,
          Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
      subst tape
      obtain ⟨argCode, i, pre, called, eq⟩ := instructions_append_declaration_call_eq adapted
      obtain ⟨argsPhys, ready, _, prs⟩ := constructorArgsReady_of_compileDeclarationArguments layout
        rawCompiled argsCompiled pre evaluated rel
      have result : effectiveDeclarationResultKind? targetDecl = some kind := by
        cases ok : supportedNamedCall ctx.program scope declared targetDecl.name args <;>
          simp [ok, found] at chk
        exact chk
      exact ⟨ps, argCode, i, argsPhys, rfl, result, called, eq, ready, prs.ofKindsRefine kinds⟩

end FirBlueprint.Targets.UnifiedFragment
