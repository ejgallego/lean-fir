import FirTalos.ConcreteStructuredValidation

namespace FirTalos.Concrete

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness

/-- A successful nullary named-call check exposes the declaration and exact
effective result lane, and proves that the selected source declaration is
itself nullary.  This is a direct inversion of production validation, not a
separate call-site certificate. -/
theorem supportedNamedCall_nullary_facts
    {program : Fir.LeanIR.ImpureProgram}
    {locals : Fir.Wasm.LocalKinds}
    {declared : AbiKind} {name : Lean.Name}
    (supported : Fir.Wasm.supportedNamedCall program locals declared name #[] =
      true) :
    ∃ target resultKind,
      program.findDecl? name = some target ∧
        Fir.Wasm.effectiveDeclarationResultKind? target = some resultKind ∧
        target.params.isEmpty = true := by
  unfold Fir.Wasm.supportedNamedCall at supported
  cases targetEq : program.findDecl? name with
  | none => simp [targetEq] at supported
  | some target =>
      cases bodyEq : target.value
      all_goals
        cases resultEq : Fir.Wasm.effectiveDeclarationResultKind? target <;>
          try simp [targetEq, bodyEq, resultEq] at supported
        cases argumentsEq :
            Fir.Wasm.supportedDeclarationArgumentKinds? program locals target
              #[] <;> try simp [argumentsEq] at supported
        rename_i resultKind argumentKinds
        have targetSize : target.params.size = 0 := by
          by_cases equal : target.params.size = 0
          · exact equal
          · have mismatch :
                ((#[] : Array (Lean.Compiler.LCNF.Arg .impure)).size !=
                  target.params.size) = true := by
              change (0 != target.params.size) = true
              exact bne_iff_ne.mpr (fun reversed => equal reversed.symm)
            simp [Fir.Wasm.supportedDeclarationArgumentKinds?, mismatch] at argumentsEq
            exact argumentsEq.1.symm
        refine ⟨target, resultKind, rfl, resultEq, ?_⟩
        rw [Array.isEmpty_iff_size_eq_zero]
        exact targetSize

/-- Residual validation constructs the complete static lazy-cache call site
for a nullary named-call `let`.  The theorem client supplies only the syntactic
head equation that selects this compiler family; all ABI and declaration
facts are recovered from the production validator. -/
theorem ConcreteStructuredAlignedValidationState.lazyCacheCallCompilerSite
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionResult : AbiKind}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {declaration : Lean.Name}
    (validated : ConcreteStructuredAlignedValidationState program context
      functionResult (.let decl continuation))
    (contextProgram : context.program = program)
    (valueEq : decl.value = .fap declaration #[]) :
    ∃ sourceDeclaration resultKind declaredResultKind,
      LazyCacheCallCompilerSite context decl declaration sourceDeclaration
        resultKind declaredResultKind := by
  subst program
  obtain ⟨_joins, locals, _facts, _sharing, focus, _agrees,
      _localAlignment⟩ := validated
  obtain ⟨_selectedKind, supported, _continuation⟩ := focus.let_eq
  cases declaredEq : Fir.Wasm.abiValueKind? decl.type with
  | none =>
      simp [Fir.Wasm.supportedLetDeclKind?, declaredEq] at supported
  | some declaredResultKind =>
      have callEq : Fir.Wasm.supportedNamedCall context.program locals
          declaredResultKind declaration #[] = true := by
        by_contra rejected
        have callFalse := Bool.eq_false_of_not_eq_true rejected
        simp [Fir.Wasm.supportedLetDeclKind?, declaredEq, valueEq,
          callFalse] at supported
      obtain ⟨sourceDeclaration, resultKind, targetEq, targetResultEq,
          paramsEq⟩ := supportedNamedCall_nullary_facts callEq
      exact ⟨sourceDeclaration, resultKind, declaredResultKind,
        ⟨valueEq, declaredEq, targetEq, targetResultEq, paramsEq⟩⟩

/-- The real supported-function package constructs the module-wide generated
lazy-cache environment at its exact compiler context. -/
theorem ConcreteSupportedFunction.lazyCacheGeneratedEnvironment
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts)
    (contextCaches :
      context.cachedDeclarations = Fir.Wasm.cachedDeclarationNames program) :
    LazyCacheGeneratedEnvironment context sourceModule :=
  LazyCacheGeneratedEnvironment.ofSupportedPipeline spec.contextProgram
    spec.programNamesUnique spec.lowered spec.adapted contextCaches

/-- Residual compiler alignment already contains the destination-kind evidence
needed to retain validation after a let. No operation-specific execution or
client-supplied local-kind equation is needed for this static fact. -/
theorem ConcreteStructuredAlignedValidationState.afterLet
    {program : Fir.LeanIR.ImpureProgram} {context : Context} {result : AbiKind}
    {decl : Lean.Compiler.LCNF.LetDecl .impure} {continuation : Lean.Compiler.LCNF.Code .impure}
    (validated : ConcreteStructuredAlignedValidationState program context result
      (.let decl continuation)) :
    ConcreteStructuredAlignedValidationState program context result continuation := by
  have alignment : ConcreteResidualLocalAlignment context program (.let decl continuation) := by
    rcases validated with ⟨_, _, _, _, _, _, aligned⟩
    exact aligned
  obtain ⟨_, _, _, _, next⟩ := validated.letContinuation (fun supported =>
    alignment.letHead (supportedLetDeclKind?_effectiveLetValueKind supported))
  exact next

/-- Identify the validator-selected lazy call with a known source declaration
and its effective result kind. Compatibility, destination compilation and
nullary parameters are recovered from validation, not separate admission inputs. -/
theorem ConcreteStructuredAlignedValidationState.lazyCall_of_selected
    {program : Fir.LeanIR.ImpureProgram} {context : Context} {result kind : AbiKind}
    {decl : Lean.Compiler.LCNF.LetDecl .impure} {continuation : Lean.Compiler.LCNF.Code .impure}
    {name : Name} {declaration : Lean.Compiler.LCNF.Decl .impure}
    (validated : ConcreteStructuredAlignedValidationState program context result
      (.let decl continuation))
    (contextProgram : context.program = program)
    (valueEq : decl.value = .fap name #[])
    (found : program.findDecl? name = some declaration)
    (selected : effectiveDeclarationResultKind? declaration = some kind) :
    LazyCacheCallSupported context decl name declaration kind := by
  obtain ⟨actual, actualKind, declaredKind, site⟩ :=
    validated.lazyCacheCallCompilerSite contextProgram valueEq
  have declarationEq : actual = declaration := by
    have h := site.targetEq
    rw [contextProgram, found] at h
    exact (Option.some.inj h).symm
  subst actual
  have kindEq : actualKind = kind := Option.some.inj (site.targetResultEq.symm.trans selected)
  subst actualKind
  exact validated.lazyCacheCallSupported contextProgram site

end FirTalos.Concrete
