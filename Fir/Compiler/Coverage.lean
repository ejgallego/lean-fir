import Fir.Compiler.Contract

/-!
# Coverage obligations for the Tier 1 and compiler-v2 backends

This file records general source-level facts used by the concrete lowering
and export coverage proofs.  In particular, the public ownership checker
retains the upstream unique-declaration-name invariant, and the Wasm
admission predicate discharges the preliminary supported-declaration scan.
-/

namespace Fir.Compiler.Coverage

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler.Contract Fir.Wasm

theorem accepted_program_names_unique {m : Spec.Module} {entry : Name}
    (accepted : Accepted m entry) : m.program.NamesUnique := by
  have moduleChecked : Spec.checkModule .bits32 m = true := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    cases h : Spec.checkModule .bits32 m with
    | false => simp [h] at accepted
    | true => rfl
  exact (Spec.checkModule_sound moduleChecked).typed.names

theorem validateSupportedDecl_succeeds
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (supported : supportedDecl program decl = true)
    (reuseSafe : match decl.value with
      | .extern _ => True
      | .code code => reuseCapacitySafeCode [] code = true) :
    validateSupportedDecl program decl = .ok () := by
  cases valueEq : decl.value with
  | extern attr =>
      simp [validateSupportedDecl, valueEq, supported]
      rfl
  | code code =>
      have safeCode : reuseCapacitySafeCode [] code = true := by
        simpa [valueEq] using reuseSafe
      simp [validateSupportedDecl, valueEq, supported, safeCode]
      rfl

theorem validateSupported_succeeds
    (program : ImpureProgram) (supported : WasmSupported program) :
    validateSupported program = .ok () := by
  have supportFacts : supportedProgram program = true := supported
  simp only [supportedProgram, Bool.and_eq_true] at supportFacts
  have declarationsSupported :
      ∀ decl ∈ program.decls, supportedDecl program decl = true :=
    Array.all_eq_true'.mp supportFacts.1.1
  have declarationsReuseSafe :
      ∀ decl ∈ program.decls,
        match decl.value with
        | .extern _ => True
        | .code code => reuseCapacitySafeCode [] code = true := by
    intro decl member
    cases valueEq : decl.value with
    | extern _ => trivial
    | code code =>
        exact reuseCapacitySafeProgram_code program decl code
          supportFacts.2 member valueEq
  have listValidation (decls : List (LCNF.Decl .impure))
      (supports : ∀ decl ∈ decls, supportedDecl program decl = true)
      (reuseSafe : ∀ decl ∈ decls,
        match decl.value with
        | .extern _ => True
        | .code code => reuseCapacitySafeCode [] code = true) :
      decls.forM (validateSupportedDecl program) = .ok () := by
    induction decls with
    | nil => rfl
    | cons decl rest ih =>
        have headSupported := supports decl (by simp)
        have headReuseSafe := reuseSafe decl (by simp)
        have tailSupported : ∀ item ∈ rest, supportedDecl program item = true := by
          intro item member
          exact supports item (by simp [member])
        have tailReuseSafe : ∀ item ∈ rest,
            match item.value with
            | .extern _ => True
            | .code code => reuseCapacitySafeCode [] code = true := by
          intro item member
          exact reuseSafe item (by simp [member])
        change ForM.forM (decl :: rest) (validateSupportedDecl program) = .ok ()
        rw [List.forM_cons]
        rw [validateSupportedDecl_succeeds program decl headSupported headReuseSafe]
        change rest.forM (validateSupportedDecl program) = .ok ()
        exact ih tailSupported tailReuseSafe
  unfold validateSupported
  rw [← Array.toArray_toList (xs := program.decls)]
  simp only [Array.forM_eq_forM]
  rw [List.forM_toArray]
  apply listValidation
  · intro decl member
    exact declarationsSupported decl (by simpa using member)
  · intro decl member
    exact declarationsReuseSafe decl (by simpa using member)

theorem supportedDecl_resultKinds_succeeds
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (supported : supportedDecl program decl = true) :
    ∃ results, resultKinds decl.type = .ok results := by
  have typeKnown : abiTypeKnown decl.type = true := by
    have facts := supported
    simp only [supportedDecl, Bool.and_eq_true] at facts
    exact facts.2.1.2
  unfold abiTypeKnown at typeKnown
  cases kindEq : abiKind? decl.type with
  | error error => simp [kindEq] at typeKnown
  | ok kind? =>
      cases kind? with
      | none =>
          refine ⟨#[], ?_⟩
          unfold resultKinds
          rw [kindEq]
          rfl
      | some kind =>
          refine ⟨#[kind], ?_⟩
          unfold resultKinds
          rw [kindEq]
          rfl

theorem lowerSupported_eq_lower
    (program : ImpureProgram) (supported : WasmSupported program) :
    lowerSupported program = (lower program).mapError .lowering := by
  unfold lowerSupported
  rw [validateSupported_succeeds program supported]
  cases lower program <;> rfl

/-- Production lowering derives the public export list from the generated
function table and carries its initializer and runtime metadata from those
same generated functions. -/
theorem lower_success_field_equations {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module) :
    module.exports = module.functions.map (·.name) ∧
      module.initializers = cachedDeclarationNames program ∧
      module.runtimeOperations = collectRuntimeOps module.functions ∧
      module.closureDispatch = collectClosureDispatch module.runtimeOperations ∧
      module.closureDescriptors = collectClosureDescriptors module.runtimeOperations := by
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter at success
  simp only [Option.map, Bind.bind, Except.bind] at success
  split at success
  · contradiction
  · split at success
    · split at success
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at success
        cases success
        simp
    · contradiction

theorem tailCall_rewrite_preserves_shape (function : Fir.Wasm.Function) :
    let rewritten := (Fir.Wasm.Emit.TailCall.rewriteFunction function).1
    rewritten.name = function.name ∧
      rewritten.params = function.params ∧
      rewritten.results = function.results ∧
      rewritten.locals = function.locals := by
  unfold Fir.Wasm.Emit.TailCall.rewriteFunction
  split <;> simp

/-- The checked pass folds each rewritten function onto the output table in
source order, with one output row for every input function. -/
theorem tailCall_fold_function_table (functions : Array Fir.Wasm.Function) :
    (functions.foldl (init := (#[], 0)) fun (output, count) function =>
      let (rewritten, rewrittenCount) :=
        Fir.Wasm.Emit.TailCall.rewriteFunction function
      (output.push rewritten, count + rewrittenCount)).1 =
    functions.map fun function =>
      (Fir.Wasm.Emit.TailCall.rewriteFunction function).1 := by
  apply Array.toList_inj.mp
  simpa only [← Array.foldl_toList, Array.toList_map, List.nil_append] using
    tailCallFoldToList functions.toList #[] 0
where
  tailCallFoldToList (functions : List Fir.Wasm.Function)
      (output : Array Fir.Wasm.Function) (count : Nat) :
      ((functions.foldl (fun (state : Array Fir.Wasm.Function × Nat) function =>
        let (rewritten, rewrittenCount) :=
          Fir.Wasm.Emit.TailCall.rewriteFunction function
        (state.1.push rewritten, state.2 + rewrittenCount)) (output, count)).1).toList =
      output.toList ++ functions.map fun function =>
        (Fir.Wasm.Emit.TailCall.rewriteFunction function).1 := by
    induction functions generalizing output count with
    | nil => simp
    | cons function rest ih =>
        simpa [Array.toList_push, List.append_assoc] using
          ih (output.push (Fir.Wasm.Emit.TailCall.rewriteFunction function).1)
            (count + (Fir.Wasm.Emit.TailCall.rewriteFunction function).2)

theorem tailCall_preserves_module_tables {source : Fir.Wasm.Module}
    {result : Fir.Wasm.Emit.TailCall.Result}
    (checked : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls source true = .ok result) :
    result.module.imports = source.imports ∧
      result.module.exports = source.exports ∧
      result.module.initializers = source.initializers ∧
      result.module.runtimeOperations = source.runtimeOperations ∧
      result.module.functions = source.functions.map fun function =>
        (Fir.Wasm.Emit.TailCall.rewriteFunction function).1 := by
  unfold Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls at checked
  simp only [ite_true, Bind.bind, Except.bind] at checked
  cases input : Fir.Wasm.validateModule source with
  | error error => simp [input] at checked
  | ok _ =>
      rw [input] at checked
      let folded := source.functions.foldl
        (init := (#[], 0)) fun (functions, count) function =>
          let (function, rewritten) := Fir.Wasm.Emit.TailCall.rewriteFunction function
          (functions.push function, count + rewritten)
      let outputModule := { source with functions := folded.1 }
      cases output : Fir.Wasm.validateModule outputModule with
      | error error => rw [output] at checked; cases checked
      | ok _ =>
          rw [output] at checked
          injection checked with resultEq
          cases resultEq
          simpa [outputModule, folded] using tailCall_fold_function_table source.functions

theorem tailCall_preserves_closure_tables {source : Fir.Wasm.Module}
    {result : Fir.Wasm.Emit.TailCall.Result}
    (checked : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls source true = .ok result) :
    result.module.closureDispatch = source.closureDispatch ∧
      result.module.closureDescriptors = source.closureDescriptors := by
  unfold Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls at checked
  simp only [ite_true, Bind.bind, Except.bind] at checked
  cases input : Fir.Wasm.validateModule source with
  | error error => simp [input] at checked
  | ok _ =>
      rw [input] at checked
      let folded := source.functions.foldl
        (init := (#[], 0)) fun (functions, count) function =>
          let (function, rewritten) := Fir.Wasm.Emit.TailCall.rewriteFunction function
          (functions.push function, count + rewritten)
      let outputModule := { source with functions := folded.1 }
      cases output : Fir.Wasm.validateModule outputModule with
      | error error => rw [output] at checked; cases checked
      | ok _ =>
          rw [output] at checked
          injection checked with resultEq
          cases resultEq
          simp [outputModule]

/-- A successful `lowerWithTailCalls` result is the real lowerer's module
with exactly the source tables left intact by the checked rewrite pass. -/
theorem lowerWithTailCalls_preserves_module_tables
    {program : ImpureProgram} {output : Fir.Wasm.Module}
    (success : Fir.Compiler.Contract.lowerWithTailCalls program = .ok output) :
    ∃ source, Fir.Wasm.lower program = .ok source ∧
      output.imports = source.imports ∧ output.exports = source.exports ∧
      output.initializers = source.initializers ∧
      output.runtimeOperations = source.runtimeOperations ∧
      output.functions = source.functions.map fun function =>
        (Fir.Wasm.Emit.TailCall.rewriteFunction function).1 := by
  unfold Fir.Compiler.Contract.lowerWithTailCalls at success
  simp only [Bind.bind, Except.bind] at success
  cases hLower : Fir.Wasm.lower program with
  | error error =>
      rw [hLower] at success
      simp only [Except.mapError] at success
      cases success
  | ok source =>
      rw [hLower] at success
      simp only [Except.mapError] at success
      cases hTail : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls source true with
      | error error =>
          rw [hTail] at success
          cases success
      | ok result =>
          rw [hTail] at success
          simp only [pure, Except.pure] at success
          have tables := tailCall_preserves_module_tables hTail
          cases success
          exact ⟨source, rfl, tables.1, tables.2.1, tables.2.2.1,
            tables.2.2.2.1, tables.2.2.2.2⟩

private theorem lowerWithTailCalls_preserves_closure_tables
    {program : ImpureProgram} {output : Fir.Wasm.Module}
    (success : Fir.Compiler.Contract.lowerWithTailCalls program = .ok output) :
    ∃ source, Fir.Wasm.lower program = .ok source ∧
      output.runtimeOperations = source.runtimeOperations ∧
      output.closureDispatch = source.closureDispatch ∧
      output.closureDescriptors = source.closureDescriptors := by
  unfold Fir.Compiler.Contract.lowerWithTailCalls at success
  simp only [Bind.bind, Except.bind] at success
  cases lowerResult : Fir.Wasm.lower program with
  | error error => rw [lowerResult] at success; cases success
  | ok source =>
      rw [lowerResult] at success
      simp only [Except.mapError] at success
      cases tailResult : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls source true with
      | error error => rw [tailResult] at success; cases success
      | ok result =>
          rw [tailResult] at success
          simp only [pure, Except.pure] at success
          have runtime := tailCall_preserves_module_tables tailResult
          have closure := tailCall_preserves_closure_tables tailResult
          cases success
          exact ⟨source, rfl, runtime.2.2.2.1, closure.1, closure.2⟩

/-- The checked tail-call consumer preserves both closure lookup tables from
the runtime operations that produced them during real module lowering. -/
theorem lowerWithTailCalls_closure_tables
    {program : ImpureProgram} {output : Fir.Wasm.Module}
    (success : Fir.Compiler.Contract.lowerWithTailCalls program = .ok output) :
    output.closureDispatch = collectClosureDispatch output.runtimeOperations ∧
      output.closureDescriptors = collectClosureDescriptors output.runtimeOperations := by
  obtain ⟨source, lowered, runtimeEq, dispatchEq, descriptorsEq⟩ :=
    lowerWithTailCalls_preserves_closure_tables success
  obtain ⟨_, _, _, sourceDispatch, sourceDescriptors⟩ := lower_success_field_equations lowered
  constructor
  · rw [dispatchEq, runtimeEq, sourceDispatch]
  · rw [descriptorsEq, runtimeEq, sourceDescriptors]

/-- Successful production compilation through the checked tail-call pass
returns a module accepted by the symbolic validator. -/
theorem validateModule_of_lowerWithTailCalls_success
    {program : ImpureProgram} {output : Fir.Wasm.Module}
    (success : Fir.Compiler.Contract.lowerWithTailCalls program = .ok output) :
    Fir.Wasm.validateModule output = .ok () := by
  unfold Fir.Compiler.Contract.lowerWithTailCalls at success
  simp only [Bind.bind, Except.bind] at success
  cases hLower : Fir.Wasm.lower program with
  | error error =>
      rw [hLower] at success
      simp only [Except.mapError] at success
      cases success
  | ok source =>
      rw [hLower] at success
      simp only [Except.mapError] at success
      cases hTail : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls source true with
      | error error =>
          rw [hTail] at success
          cases success
      | ok result =>
          rw [hTail] at success
          simp only [pure, Except.pure] at success
          have valid := Fir.Wasm.Emit.TailCall.validateOutput_of_eliminateDirectSelfCalls hTail
          cases success
          exact valid

/-- A source local returned from a function has a validator-compatible
singleton stack whenever its resolved kind is compatible with the declared
result kind. This is the stack condition used by the emitted `localGet; ret`
return case. -/
theorem stackMatches_singleton_of_leanCompatible
    (actual expected : AbiKind)
    (compatible : actual.leanCompatible expected = true) :
    stackMatches [actual] [expected] = true := by
  simp [stackMatches, compatible]

/-- Check the exact straight-line instruction sequence for a resolved source
return. The premise names the validator environment's successful lookup and
the function's (possibly coarser object-family) result ABI. -/
theorem checkInstructions_localGet_ret
    (context : CheckContext) (fvarId : FVarId)
    (actual result : AbiKind)
    (resolved : context.localKind? fvarId = some actual)
    (compatible : actual.leanCompatible result = true)
    (functionResult : context.function.results = #[result]) :
    checkInstructions context (some []) [.localGet fvarId, .ret] =
      .ok { fallthrough := none, branches := [] } := by
  have stackValid := stackMatches_singleton_of_leanCompatible actual result compatible
  simp [checkInstructions, checkInstruction, resolved, functionResult, stackValid]
  rfl

/-- Compose production return lowering with symbolic validation for arbitrary
compiler and checker environments. Successful `getLocal` supplies the exact
instruction; the checker premises discharge lookup and result-stack validity. -/
theorem compileCode_return_checkInstructions
    {compileContext : Fir.Wasm.Context} {checkContext : CheckContext}
    {fvarId : FVarId} {actual result : AbiKind}
    (localCompiled : getLocal compileContext fvarId =
      .ok (.localGet fvarId, actual))
    (resolved : checkContext.localKind? fvarId = some actual)
    (compatible : actual.leanCompatible result = true)
    (functionResult : checkContext.function.results = #[result]) :
    ∃ instructions,
      compileCode compileContext (.return fvarId) = .ok instructions ∧
      checkInstructions checkContext (some []) instructions =
        .ok { fallthrough := none, branches := [] } := by
  refine ⟨[.localGet fvarId, .ret], compileCode_return localCompiled, ?_⟩
  exact checkInstructions_localGet_ret checkContext fvarId actual result
    resolved compatible functionResult

set_option linter.unusedSimpArgs false in
/-- For an actual production declaration whose body is a return, successful
declaration lowering exposes the exact parameter rows, compiled body, name,
and result-free local table of the emitted function. The return's source local
environment is exactly the reversed checked parameter environment. -/
theorem lowerDecl_return_success_fields
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {fvarId : FVarId} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (isReturn : decl.value = .code (.return fvarId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ∃ params body,
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      Fir.Wasm.compileCode
        (Fir.Wasm.Context.mk program params.reverse [] cachedDeclarations closureCandidates?)
        (.return fvarId) = .ok body ∧
      function.name = decl.name ∧
      function.params = params.reverse.toArray ∧
      function.locals = #[] ∧
      function.body = body := by
  have collected : Fir.Wasm.collectLocals [] (.return fvarId) = .ok [] := by
    simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions,
      Fir.Wasm.applyLocalKindInsertions]
    rfl
  have refined : Fir.Wasm.refineNamedCallLocalKinds program []
      (.return fvarId) = .ok [] := by
    simp [Fir.Wasm.refineNamedCallLocalKinds,
      Fir.Wasm.collectEffectiveLocalKindUpdates,
      Fir.Wasm.applyEffectiveLocalKindUpdates]
    rfl
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at lowered
  rw [isReturn] at lowered
  simp only [Bind.bind, Except.bind, pure, Except.pure] at lowered
  rw [collected] at lowered
  simp only [Bind.bind, Except.bind, pure, Except.pure] at lowered
  rw [refined] at lowered
  simp only [Bind.bind, Except.bind, pure, Except.pure] at lowered
  cases paramsResult : Fir.Wasm.addDeclarationParams program decl with
  | error error => simp [paramsResult] at lowered
  | ok params =>
      rw [paramsResult] at lowered
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        List.reverse_nil, List.append_nil] at lowered
      cases bodyResult : Fir.Wasm.compileCode
          (Fir.Wasm.Context.mk program params.reverse [] cachedDeclarations
            closureCandidates?) (.return fvarId) with
      | error error => simp [bodyResult] at lowered
      | ok body =>
          rw [bodyResult] at lowered
          cases resultKind : Fir.Wasm.effectiveDeclarationResultKind? decl with
          | some kind =>
              simp only [resultKind, Bind.bind, Except.bind, pure, Except.pure] at lowered
              have fields : Fir.Wasm.Function.mk decl.name params.reverse.toArray
                  #[kind] #[] body = function := by
                injection lowered with someEq
                injection someEq
              refine ⟨params, body, rfl, bodyResult, ?_, ?_, ?_, ?_⟩
              · exact (congrArg Fir.Wasm.Function.name fields).symm
              · exact (congrArg Fir.Wasm.Function.params fields).symm
              · simpa using (congrArg Fir.Wasm.Function.locals fields).symm
              · exact (congrArg Fir.Wasm.Function.body fields).symm
          | none =>
              cases resultKinds : Fir.Wasm.resultKinds decl.type with
              | error error => simp [resultKind, resultKinds] at lowered
              | ok results =>
                  simp only [resultKind, resultKinds, Bind.bind, Except.bind,
                    pure, Except.pure] at lowered
                  have fields : Fir.Wasm.Function.mk decl.name params.reverse.toArray
                      results #[] body = function := by
                    injection lowered with someEq
                    injection someEq
                  refine ⟨params, body, rfl, bodyResult, ?_, ?_, ?_, ?_⟩
                  · exact (congrArg Fir.Wasm.Function.name fields).symm
                  · exact (congrArg Fir.Wasm.Function.params fields).symm
                  · simpa using (congrArg Fir.Wasm.Function.locals fields).symm
                  · exact (congrArg Fir.Wasm.Function.body fields).symm

set_option linter.unusedSimpArgs false in
/-- For any successful internal declaration lowering, the emitted signature is
the checked parameter list and the result ABI selected by production lowering.
This projection is independent of the shape of the source body. -/
theorem lowerDecl_code_success_signature
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (isCode : decl.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ∃ params results,
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      (match Fir.Wasm.effectiveDeclarationResultKind? decl with
        | some kind => results = #[kind]
        | none => Fir.Wasm.resultKinds decl.type = .ok results) ∧
      function.name = decl.name ∧
      function.params = params.reverse.toArray ∧
      function.results = results := by
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at lowered
  rw [isCode] at lowered
  simp only [Bind.bind, Except.bind, pure, Except.pure] at lowered
  cases paramsResult : Fir.Wasm.addDeclarationParams program decl with
  | error error => simp [paramsResult] at lowered
  | ok params =>
      rw [paramsResult] at lowered
      simp only [Bind.bind, Except.bind, pure, Except.pure] at lowered
      cases collectResult : Fir.Wasm.collectLocals [] code with
      | error error => simp [collectResult] at lowered
      | ok bodyLocals =>
          rw [collectResult] at lowered
          simp only [Bind.bind, Except.bind, pure, Except.pure] at lowered
          cases refineResult : Fir.Wasm.refineNamedCallLocalKinds program
              bodyLocals code with
          | error error => simp [refineResult] at lowered
          | ok refinedLocals =>
              rw [refineResult] at lowered
              simp only [Bind.bind, Except.bind, pure, Except.pure] at lowered
              cases bodyResult : Fir.Wasm.compileCode
                  (Fir.Wasm.Context.mk program
                    (params.reverse ++ refinedLocals.reverse) [] cachedDeclarations
                    closureCandidates?) code with
              | error error => simp [bodyResult] at lowered
              | ok body =>
                  rw [bodyResult] at lowered
                  cases resultKind : Fir.Wasm.effectiveDeclarationResultKind? decl with
                  | some kind =>
                      simp only [resultKind, Bind.bind, Except.bind,
                        pure, Except.pure] at lowered
                      have fields : Fir.Wasm.Function.mk decl.name
                          params.reverse.toArray #[kind] refinedLocals.reverse.toArray
                          body = function := by
                        injection lowered with someEq
                        injection someEq
                      refine ⟨params, #[kind], rfl, ?_, ?_, ?_, ?_⟩
                      · simp [resultKind]
                      · exact (congrArg Fir.Wasm.Function.name fields).symm
                      · exact (congrArg Fir.Wasm.Function.params fields).symm
                      · exact (congrArg Fir.Wasm.Function.results fields).symm
                  | none =>
                      cases resultsResult : Fir.Wasm.resultKinds decl.type with
                      | error error => simp [resultKind, resultsResult] at lowered
                      | ok results =>
                          simp only [resultKind, resultsResult, Bind.bind,
                            Except.bind, pure, Except.pure] at lowered
                          have fields : Fir.Wasm.Function.mk decl.name
                              params.reverse.toArray results refinedLocals.reverse.toArray
                              body = function := by
                            injection lowered with someEq
                            injection someEq
                          refine ⟨params, results, rfl, ?_, ?_, ?_, ?_⟩
                          · simp [resultKind, resultsResult]
                          · exact (congrArg Fir.Wasm.Function.name fields).symm
                          · exact (congrArg Fir.Wasm.Function.params fields).symm
                          · exact (congrArg Fir.Wasm.Function.results fields).symm

/-- Successful compilation of a source return can only come from a successful
local lookup, and its instruction is exactly the lookup's `localGet` followed
by `ret`. -/
theorem compileCode_return_success_fields
    {context : Fir.Wasm.Context} {fvarId : FVarId}
    {body : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileCode context (.return fvarId) = .ok body) :
    ∃ kind,
      Fir.Wasm.getLocal context fvarId = .ok (.localGet fvarId, kind) ∧
      body = [.localGet fvarId, .ret] := by
  have core := (Fir.Wasm.finishCompileResult_eq_ok_iff).mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  cases localResult : Fir.Wasm.getLocal context fvarId with
  | error error =>
      simp only [localResult, Fir.Wasm.liftCompileResult] at core
      injection core with errorEq
      cases errorEq
  | ok pair =>
      cases pair with
      | mk value kind =>
          simp only [localResult, Fir.Wasm.liftCompileResult] at core
          injection core with outputEq
          injection outputEq with bodyEq
          have localInstruction : value = .localGet fvarId := by
            unfold Fir.Wasm.getLocal at localResult
            cases found : Fir.Wasm.findLocalKind? context.localKinds fvarId with
            | none => simp [found] at localResult
            | some foundKind =>
                simp [found] at localResult
                rcases localResult with ⟨instructionEq, kindEq⟩
                exact instructionEq.symm
          subst value
          refine ⟨kind, ?_, ?_⟩
          · rfl
          · simpa using bodyEq.symm

/-- Successful production lowering of a return declaration exposes the
resolved parameter-local kind and the exact symbolic return body. This joins
the declaration traversal to the general validator-stack theorem above. -/
theorem lowerDecl_return_success_instructions
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {fvarId : FVarId} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (isReturn : decl.value = .code (.return fvarId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ∃ params actual,
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      Fir.Wasm.getLocal
        (Fir.Wasm.Context.mk program params.reverse [] cachedDeclarations
          closureCandidates?) fvarId = .ok (.localGet fvarId, actual) ∧
      function.name = decl.name ∧
      function.params = params.reverse.toArray ∧
      function.locals = #[] ∧
      function.body = [.localGet fvarId, .ret] := by
  obtain ⟨params, body, paramsResult, bodyResult, nameEq, paramsEq,
      localsEq, bodyEq⟩ := lowerDecl_return_success_fields isReturn lowered
  obtain ⟨actual, localResult, instructionEq⟩ :=
    compileCode_return_success_fields bodyResult
  refine ⟨params, actual, paramsResult, ?_, nameEq, paramsEq, localsEq, ?_⟩
  · exact localResult
  · rw [bodyEq, instructionEq]

/-- The actual declaration return branch passes symbolic validation when the
validator environment resolves its local and the emitted singleton result ABI
is Lean-compatible with that local. The premises are the remaining source to
validator context bridge for this branch. -/
theorem lowerDecl_return_checkInstructions
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {fvarId : FVarId} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    {checkContext : CheckContext} {result : AbiKind}
    (isReturn : decl.value = .code (.return fvarId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function))
    :
    ∃ params actual,
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      Fir.Wasm.getLocal
        (Fir.Wasm.Context.mk program params.reverse [] cachedDeclarations
          closureCandidates?) fvarId = .ok (.localGet fvarId, actual) ∧
      function.params = params.reverse.toArray ∧ function.locals = #[] ∧
      (checkContext.localKind? fvarId = some actual →
        actual.leanCompatible result = true →
        checkContext.function.results = #[result] →
        checkInstructions checkContext (some []) function.body =
          .ok { fallthrough := none, branches := [] }) := by
  obtain ⟨params, loweredKind, paramsResult, localResult,
      functionName, functionParams, functionLocals, functionBody⟩ :=
    lowerDecl_return_success_instructions isReturn lowered
  refine ⟨params, loweredKind, paramsResult, localResult, functionParams,
    functionLocals, ?_⟩
  intro resolved compatible functionResult
  have checked := checkInstructions_localGet_ret checkContext fvarId
    loweredKind result resolved compatible functionResult
  rw [functionBody]
  exact checked

end Fir.Compiler.Coverage
