import Fir.Compiler.Coverage
import Fir.Compiler.HeapLiterals
import Fir.Compiler.ScalarLocals
import Fir.Wasm.Validate

open Fir.Wasm
namespace Fir.Compiler.Coverage

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Wasm
open Fir.Wasm.Concrete.SpecHeap

private theorem checkedAbiKind_of_abiValueKind?_some
    (type : Lean.Expr) (kind : AbiKind)
    (found : abiValueKind? type = some kind) :
    checkedAbiKind type = .ok kind := by
  unfold abiValueKind? at found
  cases abi : abiKind? type with
  | error error => simp [abi] at found
  | ok kind? =>
      cases kind? with
      | none => simp [abi] at found
      | some actual =>
          have same : actual = kind := by simpa [abi] using found
          subst actual
          unfold checkedAbiKind abiKind
          rw [abi]
          rfl

private theorem supportedLiteral_parts
    {program : ImpureProgram} {locals : Fir.Wasm.LocalKinds}
    {decl : LCNF.LetDecl .impure} {literal : LCNF.LitValue} {kind : AbiKind}
    (value : decl.value = .lit literal)
    (supported : supportedLetDeclKind? program locals decl = some kind) :
    ∃ declared,
      abiValueKind? decl.type = some declared ∧
      declared.acceptsLiteralInvariant literal = true ∧ declared = kind := by
  unfold supportedLetDeclKind? at supported
  rw [value] at supported
  cases declaredResult : abiValueKind? decl.type with
  | none => simp [declaredResult] at supported
  | some declared =>
      by_cases accepted : declared.acceptsLiteralInvariant literal = true
      · simp [declaredResult, accepted] at supported
        exact ⟨declared, rfl, accepted, supported⟩
      · simp [declaredResult, accepted] at supported

private theorem kind_eq_of_uint8_accepts {kind : AbiKind} {value : UInt8}
    (accepted : kind.acceptsLiteralInvariant (.uint8 value) = true) :
    kind = .uint8 := by
  cases kind <;> simp [AbiKind.acceptsLiteralInvariant, AbiKind.acceptsLiteral,
    literalKind] at accepted ⊢

private theorem kind_eq_of_uint16_accepts {kind : AbiKind} {value : UInt16}
    (accepted : kind.acceptsLiteralInvariant (.uint16 value) = true) :
    kind = .uint16 := by
  cases kind <;> simp [AbiKind.acceptsLiteralInvariant, AbiKind.acceptsLiteral,
    literalKind] at accepted ⊢

private theorem kind_eq_of_uint32_accepts {kind : AbiKind} {value : UInt32}
    (accepted : kind.acceptsLiteralInvariant (.uint32 value) = true) :
    kind = .uint32 := by
  cases kind <;> simp [AbiKind.acceptsLiteralInvariant, AbiKind.acceptsLiteral,
    literalKind] at accepted ⊢

private theorem kind_eq_of_uint64_accepts {kind : AbiKind} {value : UInt64}
    (accepted : kind.acceptsLiteralInvariant (.uint64 value) = true) :
    kind = .uint64 := by
  cases kind <;> simp [AbiKind.acceptsLiteralInvariant, AbiKind.acceptsLiteral,
    literalKind] at accepted ⊢

private theorem kind_eq_of_usize_accepts {kind : AbiKind} {value : UInt64}
    (accepted : kind.acceptsLiteralInvariant (.usize value) = true) :
    kind = .usize := by
  cases kind <;> simp [AbiKind.acceptsLiteralInvariant, AbiKind.acceptsLiteral,
    literalKind] at accepted ⊢

private theorem scalarKind_of_supportedLiteral
    {program : ImpureProgram} {locals : Fir.Wasm.LocalKinds}
    {decl : LCNF.LetDecl .impure} {literal : LCNF.LitValue} {kind : AbiKind}
    (valueEq : decl.value = .lit literal)
    (notRuntime : ¬ ∃ payload, RuntimeLiteral literal payload)
    (supported : supportedLetDeclKind? program locals decl = some kind) :
    letValueKind decl = .ok kind ∧ kind.isScalar = true ∧
      (∀ context, compileLetValue context decl = .ok (compileLiteral kind literal)) := by
  cases literal with
  | nat n => exact False.elim (notRuntime ⟨_, RuntimeLiteral.nat n⟩)
  | str text => exact False.elim (notRuntime ⟨_, RuntimeLiteral.str text⟩)
  | uint8 number =>
      obtain ⟨actual, declared, accepted, same⟩ := supportedLiteral_parts valueEq supported
      have kindEq : kind = .uint8 := by rw [← same]; exact kind_eq_of_uint8_accepts accepted
      have actualEq := kind_eq_of_uint8_accepts accepted
      subst actual
      subst kind
      have kindOk := checkedAbiKind_of_abiValueKind?_some decl.type .uint8 declared
      refine ⟨?_, rfl, ?_⟩
      · simp [letValueKind, valueEq, kindOk]
      · intro context
        simp [compileLetValue, letValueKind, valueEq, kindOk,
          AbiKind.acceptsLiteral, literalKind, Bind.bind, Except.bind, pure, Except.pure]
  | uint16 number =>
      obtain ⟨actual, declared, accepted, same⟩ := supportedLiteral_parts valueEq supported
      have kindEq : kind = .uint16 := by rw [← same]; exact kind_eq_of_uint16_accepts accepted
      have actualEq := kind_eq_of_uint16_accepts accepted
      subst actual
      subst kind
      have kindOk := checkedAbiKind_of_abiValueKind?_some decl.type .uint16 declared
      refine ⟨?_, rfl, ?_⟩
      · simp [letValueKind, valueEq, kindOk]
      · intro context
        simp [compileLetValue, letValueKind, valueEq, kindOk,
          AbiKind.acceptsLiteral, literalKind, Bind.bind, Except.bind, pure, Except.pure]
  | uint32 number =>
      obtain ⟨actual, declared, accepted, same⟩ := supportedLiteral_parts valueEq supported
      have kindEq : kind = .uint32 := by rw [← same]; exact kind_eq_of_uint32_accepts accepted
      have actualEq := kind_eq_of_uint32_accepts accepted
      subst actual
      subst kind
      have kindOk := checkedAbiKind_of_abiValueKind?_some decl.type .uint32 declared
      refine ⟨?_, rfl, ?_⟩
      · simp [letValueKind, valueEq, kindOk]
      · intro context
        simp [compileLetValue, letValueKind, valueEq, kindOk,
          AbiKind.acceptsLiteral, literalKind, Bind.bind, Except.bind, pure, Except.pure]
  | uint64 number =>
      obtain ⟨actual, declared, accepted, same⟩ := supportedLiteral_parts valueEq supported
      have kindEq : kind = .uint64 := by rw [← same]; exact kind_eq_of_uint64_accepts accepted
      have actualEq := kind_eq_of_uint64_accepts accepted
      subst actual
      subst kind
      have kindOk := checkedAbiKind_of_abiValueKind?_some decl.type .uint64 declared
      refine ⟨?_, rfl, ?_⟩
      · simp [letValueKind, valueEq, kindOk]
      · intro context
        simp [compileLetValue, letValueKind, valueEq, kindOk,
          AbiKind.acceptsLiteral, literalKind, Bind.bind, Except.bind, pure, Except.pure]
  | usize number =>
      obtain ⟨actual, declared, accepted, same⟩ := supportedLiteral_parts valueEq supported
      have kindEq : kind = .usize := by rw [← same]; exact kind_eq_of_usize_accepts accepted
      have actualEq := kind_eq_of_usize_accepts accepted
      subst actual
      subst kind
      have kindOk := checkedAbiKind_of_abiValueKind?_some decl.type .usize declared
      refine ⟨?_, rfl, ?_⟩
      · simp [letValueKind, valueEq, kindOk]
      · intro context
        simp [compileLetValue, letValueKind, valueEq, kindOk,
          AbiKind.acceptsLiteral, literalKind, Bind.bind, Except.bind, pure, Except.pure]

private def scalarSupportedParamStep (program : ImpureProgram)
    (decl : LCNF.Decl .impure) (locals : Fir.Wasm.LocalKinds)
    (param : LCNF.Param .impure) : Option Fir.Wasm.LocalKinds := do
  if !abiTypeKnown param.type then none
  let kind ← declarationParamKind? program decl param
  return Fir.Wasm.insertLocal locals param.fvarId kind

private theorem scalarCheckedDeclarationParamKind_of_known
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (param : LCNF.Param .impure)
    (known : abiTypeKnown param.type = true) :
    ∃ kind,
      declarationParamKind? program decl param = some kind ∧
      checkedDeclarationParamKind program decl param = .ok kind := by
  unfold abiTypeKnown at known
  cases abiResult : abiKind? param.type with
  | error error => simp [abiResult] at known
  | ok kind? =>
      cases kind? with
      | none =>
          have checked : checkedDeclarationParamKind program decl param = .ok .erased := by
            unfold checkedDeclarationParamKind checkedAbiKind?
            rw [abiResult]
            rfl
          exact ⟨.erased, by simp [declarationParamKind?, abiResult], checked⟩
      | some kind =>
          by_cases erased : erasedOnlyParameter program decl param = true
          · have checked : checkedDeclarationParamKind program decl param = .ok .erased := by
              simp [checkedDeclarationParamKind, checkedAbiKind?, abiResult, erased,
                pure, Except.pure, Bind.bind, Except.bind]
            exact ⟨.erased, by simp [declarationParamKind?, abiResult, erased], checked⟩
          · have checked : checkedDeclarationParamKind program decl param = .ok kind := by
              have erasedFalse : erasedOnlyParameter program decl param = false :=
                Bool.eq_false_iff.mpr erased
              simp [checkedDeclarationParamKind, checkedAbiKind?, abiResult,
                erasedFalse, pure, Except.pure, Bind.bind, Except.bind]
            exact ⟨kind, by simp [declarationParamKind?, abiResult, erased], checked⟩

private theorem scalarSupportedParamStep_to_checked
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (locals : Fir.Wasm.LocalKinds) (param : LCNF.Param .impure)
    (known : abiTypeKnown param.type = true) {result : Fir.Wasm.LocalKinds}
    (supported : scalarSupportedParamStep program decl locals param = some result) :
    (do
      let kind ← checkedDeclarationParamKind program decl param
      pure (Fir.Wasm.insertLocal locals param.fvarId kind)) = .ok result := by
  cases kindResult : declarationParamKind? program decl param with
  | none => simp [scalarSupportedParamStep, known, kindResult] at supported
  | some kind =>
      obtain ⟨supportedKind, supportedKindResult, checkedKind⟩ :=
        scalarCheckedDeclarationParamKind_of_known program decl param known
      have supportedKindEq : supportedKind = kind := by
        have same : some supportedKind = some kind := by
          rw [← supportedKindResult, kindResult]
        exact Option.some.inj same
      subst supportedKind
      have expected : scalarSupportedParamStep program decl locals param =
          some (Fir.Wasm.insertLocal locals param.fvarId kind) := by
        simp [scalarSupportedParamStep, known, kindResult]
      rw [expected] at supported
      cases supported
      simp [checkedKind, pure, Except.pure, Bind.bind, Except.bind]

private theorem scalarListFoldM_option_to_except
    {α σ ε : Type} (optionStep : σ → α → Option σ)
    (exceptStep : σ → α → Except ε σ) (params : List α) (initial : σ)
    {result : σ} (stepMatches : ∀ param ∈ params, ∀ state next,
      optionStep state param = some next → exceptStep state param = .ok next)
    (supported : params.foldlM optionStep initial = some result) :
    params.foldlM exceptStep initial = .ok result := by
  induction params generalizing initial result with
  | nil =>
      change some initial = some result at supported
      cases supported
      rfl
  | cons param rest ih =>
      have headMatches := stepMatches param (by simp) initial
      have tailMatches : ∀ item ∈ rest, ∀ state next,
          optionStep state item = some next → exceptStep state item = .ok next := by
        intro item member state next result
        exact stepMatches item (by simp [member]) state next result
      simp only [List.foldlM_cons] at supported ⊢
      cases headResult : optionStep initial param with
      | none => simp [headResult] at supported
      | some next =>
          have checkedHead := headMatches next headResult
          have tailSupported : rest.foldlM optionStep next = some result := by
            simpa [headResult] using supported
          have tailChecked := ih next tailMatches tailSupported
          simp only [checkedHead]
          exact tailChecked

private theorem scalarSupportedParamFold_known
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (params : List (LCNF.Param .impure)) (initial : Fir.Wasm.LocalKinds)
    {result : Fir.Wasm.LocalKinds}
    (supported : params.foldlM (scalarSupportedParamStep program decl)
      initial = some result) :
    ∀ param ∈ params, abiTypeKnown param.type = true := by
  induction params generalizing initial result with
  | nil => intro param member; simp at member
  | cons param rest ih =>
      simp only [List.foldlM_cons] at supported
      cases headResult : scalarSupportedParamStep program decl initial param with
      | none => simp [headResult] at supported
      | some next =>
          have headKnown : abiTypeKnown param.type = true := by
            by_cases known : abiTypeKnown param.type = true
            · exact known
            · have unknown : abiTypeKnown param.type = false := Bool.eq_false_iff.mpr known
              simp [scalarSupportedParamStep, unknown] at headResult
          have tailSupported : rest.foldlM (scalarSupportedParamStep program decl)
              next = some result := by
            simpa [headResult] using supported
          intro item member
          rcases List.mem_cons.mp member with same | tail
          · cases same
            exact headKnown
          · exact ih next tailSupported item tail

private theorem scalarSupportedParamFold_to_checked
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (params : List (LCNF.Param .impure)) (initial : Fir.Wasm.LocalKinds)
    {result : Fir.Wasm.LocalKinds}
    (supported : params.foldlM (scalarSupportedParamStep program decl)
      initial = some result) :
    params.foldlM (fun locals param => do
      let kind ← checkedDeclarationParamKind program decl param
      pure (Fir.Wasm.insertLocal locals param.fvarId kind)) initial = .ok result := by
  have known := scalarSupportedParamFold_known program decl params initial supported
  exact scalarListFoldM_option_to_except
    (scalarSupportedParamStep program decl)
    (fun locals param => do
      let kind ← checkedDeclarationParamKind program decl param
      pure (Fir.Wasm.insertLocal locals param.fvarId kind))
    params initial
    (fun param member locals next step =>
      scalarSupportedParamStep_to_checked program decl locals param
        (known param member) step)
    supported

private theorem scalarAddSupportedParams_to_checked
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    {params : Fir.Wasm.LocalKinds}
    (supported : Fir.Wasm.addSupportedDeclarationParams? program decl = some params) :
    Fir.Wasm.addDeclarationParams program decl = .ok params := by
  have foldSupported : decl.params.toList.foldlM
      (scalarSupportedParamStep program decl) [] = some params := by
    have h := supported
    unfold Fir.Wasm.addSupportedDeclarationParams? at h
    rw [← Array.foldlM_toList] at h
    change decl.params.toList.foldlM (scalarSupportedParamStep program decl) [] = some params
      at h
    exact h
  unfold Fir.Wasm.addDeclarationParams
  rw [← Array.foldlM_toList]
  exact scalarSupportedParamFold_to_checked program decl decl.params.toList [] foldSupported

private theorem scalarSupportedCode_chain_cons
    (program : ImpureProgram) (locals : Fir.Wasm.LocalKinds)
    (expected : Option AbiKind) (head : LCNF.LetDecl .impure)
    (rest : List (LCNF.LetDecl .impure)) (returnId : FVarId)
    {literal : LCNF.LitValue} (value : head.value = .lit literal)
    (supported : Fir.Wasm.supportedCode program locals expected
      (scalarLiteralLetChainCode (head :: rest) returnId) = true) :
    ∃ kind,
      supportedLetDeclKind? program locals head = some kind ∧
      Fir.Wasm.supportedCode program (Fir.Wasm.insertLocal locals head.fvarId kind)
        expected (scalarLiteralLetChainCode rest returnId) = true := by
  cases headSupport : supportedLetDeclKind? program locals head with
  | none =>
      simp [Fir.Wasm.supportedCode, Fir.Wasm.supportedCodeWithJoins,
        scalarLiteralLetChainCode, headSupport] at supported
  | some kind =>
      simp [Fir.Wasm.supportedCode, Fir.Wasm.supportedCodeWithJoins,
        scalarLiteralLetChainCode, headSupport, value] at supported
      exact ⟨kind, rfl, supported⟩

theorem supportedScalarLiteralLetChain_literalFacts
    {program : ImpureProgram} {locals : Fir.Wasm.LocalKinds}
    {expected : Option AbiKind} {lets : List (LCNF.LetDecl .impure)}
    {returnId : FVarId}
    (supported : Fir.Wasm.supportedCode program locals expected
      (scalarLiteralLetChainCode lets returnId) = true)
    (literalShape : ∀ decl, decl ∈ lets →
      ∃ literal, decl.value = .lit literal ∧
        ¬ ∃ payload, RuntimeLiteral literal payload) :
    ∀ decl, decl ∈ lets →
      ∃ literal kind,
        decl.value = .lit literal ∧
        Fir.Wasm.letValueKind decl = .ok kind ∧ kind.isScalar = true ∧
        (∀ context, Fir.Wasm.compileLetValue context decl =
          .ok (Fir.Wasm.compileLiteral kind literal)) := by
  induction lets generalizing locals with
  | nil =>
      intro decl member
      simp at member
  | cons head rest ih =>
      obtain ⟨headLiteral, headValue, headNotRuntime⟩ := literalShape head (by simp)
      obtain ⟨headKind, headSupported, restSupported⟩ :=
        scalarSupportedCode_chain_cons program locals expected head rest returnId
          headValue supported
      obtain ⟨headKindOk, headScalar, headCompiled⟩ := scalarKind_of_supportedLiteral
        headValue headNotRuntime headSupported
      have restShape : ∀ decl, decl ∈ rest →
          ∃ literal, decl.value = .lit literal ∧
            ¬ ∃ payload, RuntimeLiteral literal payload := by
        intro decl member
        exact literalShape decl (by simp [member])
      intro decl member
      rcases List.mem_cons.mp member with same | tailMember
      · cases same
        exact ⟨headLiteral, headKind, headValue, headKindOk, headScalar, headCompiled⟩
      · exact ih restSupported restShape decl tailMember

/-- Supported literal chains determine the actual raw and effective local
rows. The terminal return lookup is derived from the same source environment
that feeds those rows. -/
theorem supportedScalarLiteralLetChain_tables
    {program : ImpureProgram} {locals : Fir.Wasm.LocalKinds}
    {expected : Option AbiKind} {lets : List (LCNF.LetDecl .impure)}
    {returnId : FVarId}
    (supported : Fir.Wasm.supportedCode program locals expected
      (scalarLiteralLetChainCode lets returnId) = true)
    (literalShape : ∀ decl, decl ∈ lets →
      ∃ literal, decl.value = .lit literal ∧
        ¬ ∃ payload, RuntimeLiteral literal payload) :
    ∃ rows actual result,
      Fir.Wasm.collectLocalKindInsertions
        (scalarLiteralLetChainCode lets returnId) = .ok rows ∧
      Fir.Wasm.collectEffectiveLocalKindUpdates program
        (scalarLiteralLetChainCode lets returnId) = .ok rows ∧
      expected = some result ∧
      Fir.Wasm.findLocalKind? (Fir.Wasm.applyLocalKindInsertions locals rows) returnId =
        some actual ∧
      actual.leanCompatible result = true ∧
      ∀ decl, decl ∈ lets →
        ∃ literal kind,
          decl.value = .lit literal ∧
          Fir.Wasm.letValueKind decl = .ok kind ∧
          kind.isScalar = true ∧
          (∀ context, Fir.Wasm.compileLetValue context decl =
            .ok (Fir.Wasm.compileLiteral kind literal)) ∧
          (decl.fvarId, kind) ∈ rows := by
  induction lets generalizing locals with
  | nil =>
      unfold Fir.Wasm.supportedCode at supported
      cases resultEq : expected with
      | none =>
          simp [Fir.Wasm.supportedCodeWithJoins,
            scalarLiteralLetChainCode, resultEq] at supported
      | some result =>
          cases localEq : Fir.Wasm.findLocalKind? locals returnId with
          | none =>
              simp [Fir.Wasm.supportedCodeWithJoins,
                scalarLiteralLetChainCode, resultEq, localEq] at supported
          | some actual =>
              have compatible : actual.leanCompatible result = true := by
                simpa [Fir.Wasm.supportedCodeWithJoins,
                  scalarLiteralLetChainCode, resultEq, localEq] using supported
              refine ⟨[], actual, result, ?_, ?_, rfl, ?_, compatible, ?_⟩
              · simp [Fir.Wasm.collectLocalKindInsertions, scalarLiteralLetChainCode]
              · simp [Fir.Wasm.collectEffectiveLocalKindUpdates, scalarLiteralLetChainCode]
              · simpa [Fir.Wasm.applyLocalKindInsertions] using localEq
              · intro decl member
                simp at member
  | cons head rest ih =>
      obtain ⟨headLiteral, headValue, headNotRuntime⟩ := literalShape head (by simp)
      obtain ⟨headKind, headSupported, restSupported⟩ :=
        scalarSupportedCode_chain_cons program locals expected head rest returnId
          headValue supported
      obtain ⟨headKindOk, headScalar, headCompiled⟩ := scalarKind_of_supportedLiteral
        headValue headNotRuntime headSupported
      have headEffective : Fir.Wasm.effectiveLetValueKind program head = .ok headKind := by
        simp [Fir.Wasm.effectiveLetValueKind, headValue, headKindOk,
          Bind.bind, Except.bind, pure, Except.pure]
      have restShape : ∀ decl, decl ∈ rest →
          ∃ literal, decl.value = .lit literal ∧
            ¬ ∃ payload, RuntimeLiteral literal payload := by
        intro decl member
        exact literalShape decl (by simp [member])
      obtain ⟨restRows, actual, result, rawRest, effectiveRest,
          resultSome, returnFound, compatible, restFacts⟩ :=
        ih restSupported restShape
      refine ⟨(head.fvarId, headKind) :: restRows, actual, result, ?_, ?_,
        resultSome, ?_, compatible, ?_⟩
      · simp [Fir.Wasm.collectLocalKindInsertions, scalarLiteralLetChainCode,
          headKindOk, rawRest, Bind.bind, Except.bind, pure, Except.pure]
      · simp [Fir.Wasm.collectEffectiveLocalKindUpdates, scalarLiteralLetChainCode,
          headEffective, effectiveRest, Bind.bind, Except.bind, pure, Except.pure]
      · simpa [Fir.Wasm.applyLocalKindInsertions] using returnFound
      · intro decl member
        rcases List.mem_cons.mp member with same | tail
        · cases same
          exact ⟨headLiteral, headKind, headValue, headKindOk, headScalar,
            headCompiled, by simp⟩
        · obtain ⟨literal, kind, value, kindOk, scalar, compiled, rowMember⟩ :=
            restFacts decl tail
          exact ⟨literal, kind, value, kindOk, scalar, compiled, by simp [rowMember]⟩

private theorem scalarSupportedDecl_chain_parts
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId)) :
    ∃ params,
      Fir.Wasm.addSupportedDeclarationParams? program decl = some params ∧
      Fir.Wasm.supportedCode program params (effectiveDeclarationResultKind? decl)
        (scalarLiteralLetChainCode lets returnId) = true := by
  have declSupported := WasmSupported.supportedDecl_of_mem supported member
  simp only [Fir.Wasm.supportedDecl, Bool.and_eq_true] at declSupported
  have codeSupported := declSupported.2.2
  cases valueResult : decl.value with
  | extern externAttrs => simp [valueResult] at isChain
  | code code =>
      have codeEq : code = scalarLiteralLetChainCode lets returnId := by
        simpa [valueResult] using isChain
      subst code
      cases paramsResult : Fir.Wasm.addSupportedDeclarationParams? program decl with
      | none => simp [paramsResult, valueResult] at codeSupported
      | some params =>
          refine ⟨params, rfl, ?_⟩
          simpa [paramsResult, valueResult] using codeSupported

private theorem scalarCompileCode_chain_success
    {context : Fir.Wasm.Context} {lets : List (LCNF.LetDecl .impure)}
    {returnId : FVarId} {actual : AbiKind}
    (returnLocal : Fir.Wasm.getLocal context returnId =
      .ok (.localGet returnId, actual))
    (literalFacts : ∀ decl, decl ∈ lets →
      ∃ literal kind valueInstructions,
        decl.value = .lit literal ∧
        Fir.Wasm.letValueKind decl = .ok kind ∧ kind.isScalar = true ∧
        Fir.Wasm.compileLetValue context decl = .ok valueInstructions) :
    ∃ body, Fir.Wasm.compileCode context
      (scalarLiteralLetChainCode lets returnId) = .ok body := by
  induction lets generalizing context with
  | nil =>
      refine ⟨[.localGet returnId, .ret], ?_⟩
      exact Fir.Wasm.compileCode_return returnLocal
  | cons head rest ih =>
      obtain ⟨literal, kind, valueInstructions, value, kindOk, scalar,
          valueCompiled⟩ := literalFacts head (by simp)
      have restFacts : ∀ decl, decl ∈ rest →
          ∃ literal kind valueInstructions,
            decl.value = .lit literal ∧
            Fir.Wasm.letValueKind decl = .ok kind ∧ kind.isScalar = true ∧
            Fir.Wasm.compileLetValue context decl = .ok valueInstructions := by
        intro decl member
        exact literalFacts decl (by simp [member])
      obtain ⟨restInstructions, restCompiled⟩ := ih returnLocal restFacts
      refine ⟨valueInstructions ++ [.localSet head.fvarId] ++ restInstructions, ?_⟩
      simpa [scalarLiteralLetChainCode] using
        Fir.Wasm.compileCode_let valueCompiled restCompiled

/-- Every WasmSupported declaration whose body is an inline scalar literal
chain ending in a represented return succeeds through the actual declaration
lowerer. Parameter ABI checks, raw/effective row production, local resolution,
body compilation and singleton result selection all use the production
definitions. -/
theorem lowerDecl_supportedScalarLiteralLetChain_success
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (literalShape : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal, sourceDecl.value = .lit literal ∧
        ¬ ∃ payload, RuntimeLiteral literal payload) :
    ∃ function : Fir.Wasm.Function,
      Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
        closureCandidates? decl = .ok (some function) := by
  obtain ⟨params, paramsSupported, codeSupported⟩ :=
    scalarSupportedDecl_chain_parts supported member isChain
  obtain ⟨rows, actual, result, raw, effective, resultSome, returnSource,
      compatible, literalFacts⟩ :=
    supportedScalarLiteralLetChain_tables codeSupported literalShape
  have paramsChecked := scalarAddSupportedParams_to_checked program decl paramsSupported
  let collected : Fir.Wasm.LocalKinds := Fir.Wasm.applyLocalKindInsertions [] rows
  let refined : Fir.Wasm.LocalKinds := Fir.Wasm.applyEffectiveLocalKindUpdates collected rows
  have collectedOk : Fir.Wasm.collectLocals []
      (scalarLiteralLetChainCode lets returnId) = .ok collected := by
    simp [collected, Fir.Wasm.collectLocals, raw,
      Bind.bind, Except.bind, pure, Except.pure]
  have refinedOk : Fir.Wasm.refineNamedCallLocalKinds program collected
      (scalarLiteralLetChainCode lets returnId) = .ok refined := by
    simp [refined, Fir.Wasm.refineNamedCallLocalKinds, effective,
      Bind.bind, Except.bind, pure, Except.pure]
  have returnPhysical := scalarLocalLookup supported member isChain paramsSupported
    raw effective returnSource
  have returnPhysical' : Fir.Wasm.findLocalKind?
      (params.reverse ++ refined.reverse) returnId = some actual := by
    simpa [refined] using returnPhysical
  let compileContext : Fir.Wasm.Context := Fir.Wasm.Context.mk program
    (params.reverse ++ refined.reverse) [] cachedDeclarations closureCandidates?
  have returnLocal : Fir.Wasm.getLocal compileContext returnId =
      .ok (.localGet returnId, actual) := by
    simp [compileContext, Fir.Wasm.getLocal, returnPhysical']
  have compileFacts : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind instructions,
        sourceDecl.value = .lit literal ∧
        Fir.Wasm.letValueKind sourceDecl = .ok kind ∧ kind.isScalar = true ∧
        Fir.Wasm.compileLetValue compileContext sourceDecl = .ok instructions := by
    intro sourceDecl sourceMember
    obtain ⟨literal, kind, value, kindOk, scalar, compiled, _⟩ :=
      literalFacts sourceDecl sourceMember
    exact ⟨literal, kind, Fir.Wasm.compileLiteral kind literal,
      value, kindOk, scalar, compiled compileContext⟩
  obtain ⟨body, bodyCompiled⟩ :=
    scalarCompileCode_chain_success returnLocal compileFacts
  let function : Fir.Wasm.Function := {
    name := decl.name
    params := params.reverse.toArray
    results := #[result]
    locals := refined.reverse.toArray
    body := body }
  refine ⟨function, ?_⟩
  unfold Fir.Wasm.lowerDeclWithClosureCandidates
  rw [isChain]
  simp only [paramsChecked, collectedOk, refinedOk, resultSome,
    Bind.bind, Except.bind, pure, Except.pure]
  have bodyCompiled' : Fir.Wasm.compileCode
      (Fir.Wasm.Context.mk program (params.reverse ++ refined.reverse) []
        cachedDeclarations closureCandidates?)
      (scalarLiteralLetChainCode lets returnId) = .ok body := by
    simpa [compileContext] using bodyCompiled
  rw [bodyCompiled']

/-- Successful scalar-chain lowering exposes the exact physical facts needed
by consumers of the emitted row: the return lookup, compatible return kind,
singleton result, and each compiled scalar literal binder. -/
theorem lowerDecl_supportedScalarLiteralLetChain_row
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (literalShape : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal, sourceDecl.value = .lit literal ∧
        ¬ ∃ payload, RuntimeLiteral literal payload) :
    ∃ (function : Fir.Wasm.Function) (actual result : AbiKind),
      Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
        closureCandidates? decl = .ok (some function) ∧
      Fir.Wasm.getLocal
        (Fir.Wasm.Context.mk program
          (function.params.toList ++ function.locals.toList) []
          cachedDeclarations closureCandidates?) returnId =
        .ok (.localGet returnId, actual) ∧
      actual.leanCompatible result = true ∧
      function.results = #[result] ∧
      ∀ sourceDecl, sourceDecl ∈ lets →
        ∃ literal kind valueInstructions,
          sourceDecl.value = .lit literal ∧
          Fir.Wasm.letValueKind sourceDecl = .ok kind ∧
          kind.isScalar = true ∧
          Fir.Wasm.compileLetValue
            (Fir.Wasm.Context.mk program
              (function.params.toList ++ function.locals.toList) []
              cachedDeclarations closureCandidates?) sourceDecl = .ok valueInstructions := by
  obtain ⟨function, lowered⟩ := lowerDecl_supportedScalarLiteralLetChain_success
    (cachedDeclarations := cachedDeclarations) (closureCandidates? := closureCandidates?)
    supported member isChain literalShape
  obtain ⟨params, collectedField, refinedField, body, results, paramsFieldOk,
      collectedFieldOk, refinedFieldOk, bodyOk, resultShape,
      functionName, functionParams, functionResults, functionLocals, functionBody⟩ :=
    lowerDecl_code_success_fields isChain lowered
  obtain ⟨sourceParams, paramsSupported, codeSupported⟩ :=
    scalarSupportedDecl_chain_parts supported member isChain
  obtain ⟨rows, actual, result, raw, effective, resultSome, returnSource,
      compatible, literalFacts⟩ :=
    supportedScalarLiteralLetChain_tables codeSupported literalShape
  have paramsChecked := scalarAddSupportedParams_to_checked program decl paramsSupported
  let collected := Fir.Wasm.applyLocalKindInsertions [] rows
  let refined := Fir.Wasm.applyEffectiveLocalKindUpdates collected rows
  have collectedOk : Fir.Wasm.collectLocals []
      (scalarLiteralLetChainCode lets returnId) = .ok collected := by
    simp [collected, Fir.Wasm.collectLocals, raw,
      Bind.bind, Except.bind, pure, Except.pure]
  have refinedOk : Fir.Wasm.refineNamedCallLocalKinds program collected
      (scalarLiteralLetChainCode lets returnId) = .ok refined := by
    simp [refined, Fir.Wasm.refineNamedCallLocalKinds, effective,
      Bind.bind, Except.bind, pure, Except.pure]
  have paramsEq : sourceParams = params :=
    (Except.ok.inj (paramsFieldOk.symm.trans paramsChecked)).symm
  have collectedEq : collectedField = collected :=
    Except.ok.inj (collectedFieldOk.symm.trans collectedOk)
  have refinedEq : refinedField = refined := by
    subst collectedField
    exact Except.ok.inj (refinedFieldOk.symm.trans refinedOk)
  subst params
  subst collectedField
  subst refinedField
  have functionRows : function.params.toList ++ function.locals.toList =
      sourceParams.reverse ++ refined.reverse := by
    simp [functionParams, functionLocals]
  have returnPhysical := scalarLocalLookup supported member isChain paramsSupported
    raw effective returnSource
  have returnFind : Fir.Wasm.findLocalKind?
      (function.params.toList ++ function.locals.toList) returnId = some actual := by
    rw [functionRows]
    simpa [refined] using returnPhysical
  have returnLocal : Fir.Wasm.getLocal
      (Fir.Wasm.Context.mk program
        (function.params.toList ++ function.locals.toList) []
        cachedDeclarations closureCandidates?) returnId =
          .ok (.localGet returnId, actual) := by
    simp [Fir.Wasm.getLocal, returnFind]
  have resultEq : results = #[result] := by
    rw [resultSome] at resultShape
    exact resultShape
  have functionResult : function.results = #[result] :=
    functionResults.trans resultEq
  have literalPremise : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind valueInstructions,
        sourceDecl.value = .lit literal ∧
        Fir.Wasm.letValueKind sourceDecl = .ok kind ∧
        kind.isScalar = true ∧
        Fir.Wasm.compileLetValue
          (Fir.Wasm.Context.mk program
            (function.params.toList ++ function.locals.toList) []
            cachedDeclarations closureCandidates?) sourceDecl = .ok valueInstructions := by
    intro sourceDecl sourceMember
    obtain ⟨literal, kind, value, kindOk, scalar, compiled, _⟩ :=
      literalFacts sourceDecl sourceMember
    exact ⟨literal, kind, Fir.Wasm.compileLiteral kind literal,
      value, kindOk, scalar, compiled _⟩
  exact ⟨function, actual, result, lowered, returnLocal, compatible,
    functionResult, literalPremise⟩

/-- A row with the exposed production facts validates under every module
context by the scalar-chain instruction checker theorem. -/
theorem lowerDecl_supportedScalarLiteralLetChain_validated
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (literalShape : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal, sourceDecl.value = .lit literal ∧
        ¬ ∃ payload, RuntimeLiteral literal payload) :
    ∃ function : Fir.Wasm.Function,
      Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
        closureCandidates? decl = .ok (some function) ∧
      ∀ module : Fir.Wasm.Module, Fir.Wasm.validateFunction module function = .ok () := by
  obtain ⟨function, actual, result, lowered, returnLocal, compatible,
      functionResult, literalFacts⟩ :=
    lowerDecl_supportedScalarLiteralLetChain_row
      (cachedDeclarations := cachedDeclarations)
      (closureCandidates? := closureCandidates?)
      supported member isChain literalShape
  refine ⟨function, lowered, ?_⟩
  intro module
  exact validateFunction_loweredScalarLiteralLetChain_fromTables
    (module := module) supported member isChain lowered returnLocal
    compatible functionResult literalFacts

end Fir.Compiler.Coverage
