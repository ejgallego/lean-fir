import Fir.Compiler.Contract
import Fir.Wasm.Validate
import Fir.Wasm.LowerInversion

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

/-- Production lowering exports the lowered declarations, and not the generated
apply functions, and carries its initializer and runtime metadata from the
generated functions. -/
theorem lower_success_field_equations {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module) :
    (∃ declared, module.functions =
        declared ++ applyFunctions program program.decls declared ∧
      module.exports = declared.map (·.name)) ∧
      module.initializers = cachedDeclarationNames program ∧
      module.runtimeOperations = collectRuntimeOps module.functions ∧
      module.closureDispatch = collectClosureDispatch module.runtimeOperations ∧
      module.closureDescriptors = collectClosureDescriptors module.runtimeOperations := by
  obtain ⟨declared, externals, _, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp success
  exact ⟨⟨declared, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem list_filterMapM_mem_of_mem
    {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (mapped : xs.filterMapM f = .ok ys)
    (sourceMember : x ∈ xs)
    (selected : f x = .ok (some y)) : y ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at sourceMember
  | cons head tail ih =>
      cases headResult : f head with
      | error error =>
          simp only [List.filterMapM_cons, headResult, Bind.bind,
            Except.bind] at mapped
          cases mapped
      | ok headOption =>
          cases tailResult : tail.filterMapM f with
          | error error =>
              cases headOption with
              | none =>
                  simp only [List.filterMapM_cons, headResult, tailResult,
                    Bind.bind, Except.bind] at mapped
                  cases mapped
              | some headValue =>
                  simp only [List.filterMapM_cons, headResult, tailResult,
                    Bind.bind, Except.bind] at mapped
                  cases mapped
          | ok tailValues =>
              cases headOption with
              | none =>
                  simp only [List.filterMapM_cons, headResult, tailResult,
                    Bind.bind, Except.bind,
                    Except.ok.injEq] at mapped
                  subst ys
                  rcases List.mem_cons.mp sourceMember with headEq | tailMember
                  · subst head
                    simp [headResult] at selected
                  · exact ih tailResult tailMember
              | some headValue =>
                  simp only [List.filterMapM_cons, headResult, tailResult,
                    Bind.bind, Except.bind, pure, Except.pure,
                    Except.ok.injEq] at mapped
                  subst ys
                  rcases List.mem_cons.mp sourceMember with headEq | tailMember
                  · subst head
                    have valueEq : y = headValue := by
                      apply Option.some.inj
                      exact Except.ok.inj (selected.symm.trans headResult)
                    subst y
                    simp
                  · exact List.mem_cons.mpr (Or.inr (ih tailResult tailMember))

/-- The functions of the module: the lowered declarations, then the apply functions. -/
theorem lower_success_function_rows
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module) :
    ∃ declared, program.decls.filterMapM
      (Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none) = .ok declared ∧
      module.functions = declared ++ applyFunctions program program.decls declared := by
  obtain ⟨declared, externals, rows, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp success
  exact ⟨declared, rows, rfl⟩

/-- A declaration row selected by production `Wasm.lower` is present in the
actual emitted function table. This is the forward membership direction for
the production `filterMapM`; consumers may recover source declarations from
an emitted row with their own inverse theorem. -/
theorem lower_success_emitted_function_member
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    {decl : LCNF.Decl .impure} {function : Fir.Wasm.Function}
    (success : Fir.Wasm.lower program = .ok module)
    (declMember : decl ∈ program.decls)
    (declLowered : Fir.Wasm.lowerDeclWithClosureCandidates program
      (Fir.Wasm.cachedDeclarationNames program) none decl = .ok (some function)) :
    function ∈ module.functions := by
  obtain ⟨declared, rows, functions⟩ := lower_success_function_rows success
  have rowsList : List.filterMapM
      (Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none)
      program.decls.toList = .ok declared.toList := by
    rw [← Array.toList_filterMapM]
    rw [rows]
    rfl
  have memberList : decl ∈ program.decls.toList :=
    Array.mem_toList_iff.mpr declMember
  have emittedList := list_filterMapM_mem_of_mem rowsList memberList declLowered
  rw [functions]
  exact Array.mem_append_left _ (Array.mem_toList_iff.mp emittedList)

/-- The name of a lowered declaration is exported. -/
theorem lower_success_exported_member
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    {decl : LCNF.Decl .impure} {function : Fir.Wasm.Function}
    (success : Fir.Wasm.lower program = .ok module)
    (declMember : decl ∈ program.decls)
    (declLowered : Fir.Wasm.lowerDeclWithClosureCandidates program
      (Fir.Wasm.cachedDeclarationNames program) none decl = .ok (some function)) :
    function.name ∈ module.exports := by
  obtain ⟨declared, externals, rows, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp success
  have rowsList := congrArg (Functor.map Array.toList) rows
  rw [Array.toList_filterMapM] at rowsList
  have emitted := list_filterMapM_mem_of_mem rowsList (Array.mem_toList_iff.mpr declMember) declLowered
  exact Array.mem_map.mpr ⟨function, Array.mem_toList_iff.mp emitted, rfl⟩

/-- Every export names a function of the module. -/
theorem lower_success_exports_defined
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module) {name : Name}
    (exported : name ∈ module.exports) : name ∈ module.functions.map (·.name) := by
  obtain ⟨declared, functions, exports⟩ := (lower_success_field_equations success).1
  rw [exports] at exported
  rw [functions, Array.map_append]
  exact Array.mem_append_left _ exported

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
      (Fir.Wasm.Emit.TailCall.rewriteFunction function).1 :=
  Fir.Wasm.Emit.TailCall.rewriteFold functions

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
          simp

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

/-- Once lowering produces a valid symbolic module, the production
optimizer succeeds. Its output is the same module with the mapped bodies.
There is no condition on the number or nesting of recursive calls. -/
theorem lowerWithTailCalls_eq_of_valid
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    (raw : Fir.Wasm.lower program = .ok m)
    (valid : Fir.Wasm.validateModule m = .ok ()) :
    lowerWithTailCalls program = .ok
      {m with functions := m.functions.map fun f => (Emit.TailCall.rewriteFunction f).1} := by
  obtain ⟨r, checked, unchecked, _⟩ := Emit.TailCall.eliminateDirectSelfCalls_total m valid
  have result : r.module =
      {m with functions := m.functions.map fun f => (Emit.TailCall.rewriteFunction f).1} := by
    unfold Emit.TailCall.eliminateDirectSelfCalls at unchecked
    simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure,
      Except.ok.injEq] at unchecked
    cases unchecked
    simp only [tailCall_fold_function_table]
  simp only [lowerWithTailCalls, raw, Except.mapError, Bind.bind, Except.bind, checked,
    Pure.pure, Except.pure, result]

/-- The validation premise for coverage is exactly validity of the raw
lowered module. The optimizer introduces no further failure mode. -/
theorem lowerWithTailCalls_success_iff (program : ImpureProgram) :
    (∃ output, lowerWithTailCalls program = .ok output) ↔
      ∃ m, Fir.Wasm.lower program = .ok m ∧ Fir.Wasm.validateModule m = .ok () := by
  constructor
  · rintro ⟨output, success⟩
    obtain ⟨m, raw, _⟩ := lowerWithTailCalls_preserves_module_tables success
    refine ⟨m, raw, ?_⟩
    simp only [lowerWithTailCalls, raw, Except.mapError, Bind.bind, Except.bind] at success
    cases pass : Emit.TailCall.eliminateDirectSelfCalls m true with
    | error error => rw [pass] at success; cases success
    | ok r => exact Emit.TailCall.validateInput_of_eliminateDirectSelfCalls pass
  · rintro ⟨m, raw, valid⟩
    exact ⟨_, lowerWithTailCalls_eq_of_valid raw valid⟩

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

private theorem checkInstructions_append
    (context : CheckContext) (stack? : Option OperandStack)
    (headInstructions suffix : List Instruction) :
    checkInstructions context stack? (headInstructions ++ suffix) = (do
      let first ← checkInstructions context stack? headInstructions
      let tail ← checkInstructions context first.fallthrough suffix
      pure ({ fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches } : Flow)) := by
  induction headInstructions generalizing stack? with
  | nil => simp [checkInstructions]
  | cons instruction rest ih =>
      rw [List.cons_append]
      rw [checkInstructions_cons]
      rw [checkInstructions_cons]
      cases checked : checkInstruction context stack? instruction with
      | error error => rfl
      | ok first =>
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          rw [ih first.fallthrough]
          cases restChecked : checkInstructions context first.fallthrough rest with
          | error error =>
              simp [Bind.bind, Except.bind]
          | ok restFlow =>
              cases suffixChecked : checkInstructions context restFlow.fallthrough suffix with
              | error error =>
                  simp [suffixChecked, Bind.bind, Except.bind]
              | ok suffixFlow =>
                  simp [suffixChecked, List.append_assoc, Bind.bind,
                    Except.bind, pure, Except.pure]

/-- One recursive checker step for an emitted scalar let. Any instruction
sequence that leaves exactly the stored scalar can be followed by the
compiler's localSet and an independently checked continuation. -/
theorem checkInstructions_scalarLet_continuation
    (context : CheckContext) (fvarId : FVarId) (kind : AbiKind)
    (valueInstructions continuationInstructions : List Instruction)
    (flow : Flow)
    (valueChecked : checkInstructions context (some []) valueInstructions =
      .ok { fallthrough := some [kind], branches := [] })
    (localResolved : context.localKind? fvarId = some kind)
    (continuationChecked : checkInstructions context (some [])
      continuationInstructions = .ok flow) :
    checkInstructions context (some [])
      (valueInstructions ++ ([.localSet fvarId] ++ continuationInstructions)) =
        .ok flow := by
  have selfRefines : kind.refines kind = true := by
    cases kind <;> rfl
  have appendValue := checkInstructions_append context (some [])
    valueInstructions ([.localSet fvarId] ++ continuationInstructions)
  rw [appendValue, valueChecked]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  have appendStore := checkInstructions_append context (some [kind])
    [.localSet fvarId] continuationInstructions
  rw [appendStore]
  simp [checkInstructions, checkInstruction, localResolved, popKinds,
    continuationChecked, stackMatches, AbiKind.leanCompatible, selfRefines]

/-- Consume the production `compileCode_let` equation at the symbolic checker
boundary. The value and arbitrary continuation are checked compositionally,
with `localSet` discharging the scalar left by the value. -/
theorem compileCode_let_checkInstructions
    {compileContext : Fir.Wasm.Context} {checkContext : CheckContext}
    {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
    {valueInstructions continuationInstructions : List Instruction}
    {kind : AbiKind} {flow : Flow}
    (valueCompiled : Fir.Wasm.compileLetValue compileContext decl = .ok valueInstructions)
    (continuationCompiled : Fir.Wasm.compileCode compileContext continuation =
      .ok continuationInstructions)
    (valueChecked : checkInstructions checkContext (some []) valueInstructions =
      .ok { fallthrough := some [kind], branches := [] })
    (localResolved : checkContext.localKind? decl.fvarId = some kind)
    (continuationChecked : checkInstructions checkContext (some [])
      continuationInstructions = .ok flow) :
    ∃ instructions,
      Fir.Wasm.compileCode compileContext (.let decl continuation) = .ok instructions ∧
      checkInstructions checkContext (some []) instructions = .ok flow := by
  refine ⟨valueInstructions ++ [.localSet decl.fvarId] ++ continuationInstructions,
    Fir.Wasm.compileCode_let valueCompiled continuationCompiled, ?_⟩
  simpa [List.append_assoc] using
    checkInstructions_scalarLet_continuation checkContext decl.fvarId kind
      valueInstructions continuationInstructions flow valueChecked localResolved
      continuationChecked

/-- The source body made of the given bindings followed by a named return. -/
def scalarLiteralLetChainCode : List (LCNF.LetDecl .impure) →
    FVarId → LCNF.Code .impure
  | [], returnId => .return returnId
  | decl :: rest, returnId => .let decl (scalarLiteralLetChainCode rest returnId)

private theorem collectLabels_append (left right : List Instruction) :
    Fir.Wasm.collectLabels (left ++ right) =
      Fir.Wasm.collectLabels left ++ Fir.Wasm.collectLabels right := by
  rw [Fir.Wasm.collectLabels_eq_flatMap, List.flatMap_append,
    ← Fir.Wasm.collectLabels_eq_flatMap, ← Fir.Wasm.collectLabels_eq_flatMap]

private instance abiKindDecidableEq : DecidableEq AbiKind := by
  intro left right
  cases left <;> cases right <;> first
    | exact isTrue rfl
    | exact isFalse (by intro h; cases h)

private theorem abiKind_beq_iff_eq (left right : AbiKind) :
    (left == right) = true ↔ left = right := by
  letI : DecidableEq AbiKind := abiKindDecidableEq
  cases left <;> cases right <;> decide

private theorem checkInstructions_compileLiteral_scalar
    {checkContext : CheckContext} {kind : AbiKind} {literal : LCNF.LitValue}
    (scalar : kind.isScalar = true)
    (accepted : AbiKind.acceptsLiteral kind literal = true) :
    checkInstructions checkContext (some []) (Fir.Wasm.compileLiteral kind literal) =
        .ok { fallthrough := some [kind], branches := [] } ∧
      Fir.Wasm.collectLabels (Fir.Wasm.compileLiteral kind literal) = [] := by
  cases literal with
  | nat value =>
      have accepted' : (kind = .object ∨ kind = .tagged) ∨ kind = .tobject := by
        change (kind == .object || kind == .tagged || kind == .tobject) = true at accepted
        simp only [Bool.or_eq_true, abiKind_beq_iff_eq] at accepted
        exact accepted
      rcases accepted' with (object | tagged) | tobject
      · subst kind
        simp [AbiKind.isScalar] at scalar
      · subst kind
        simp [AbiKind.isScalar] at scalar
      · subst kind
        simp [AbiKind.isScalar] at scalar
  | str value =>
      have accepted' : kind = .object ∨ kind = .tobject := by
        change (kind == .object || kind == .tobject) = true at accepted
        simp only [Bool.or_eq_true, abiKind_beq_iff_eq] at accepted
        exact accepted
      rcases accepted' with object | tobject
      · subst kind
        simp [AbiKind.isScalar] at scalar
      · subst kind
        simp [AbiKind.isScalar] at scalar
  | uint8 value =>
      have kindEq : kind = .uint8 := by
        apply (abiKind_beq_iff_eq kind .uint8).mp
        simpa [AbiKind.acceptsLiteral, Fir.Wasm.literalKind] using accepted
      subst kind
      constructor
      · simp [Fir.Wasm.compileLiteral, Fir.Wasm.AbiKind.valueType,
          checkInstructions, checkInstruction]
        rfl
      · simp [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabelsInstruction,
          Fir.Wasm.compileLiteral]
  | uint16 value =>
      have kindEq : kind = .uint16 := by
        apply (abiKind_beq_iff_eq kind .uint16).mp
        simpa [AbiKind.acceptsLiteral, Fir.Wasm.literalKind] using accepted
      subst kind
      constructor
      · simp [Fir.Wasm.compileLiteral, Fir.Wasm.AbiKind.valueType,
          checkInstructions, checkInstruction]
        rfl
      · simp [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabelsInstruction,
          Fir.Wasm.compileLiteral]
  | uint32 value =>
      have kindEq : kind = .uint32 := by
        apply (abiKind_beq_iff_eq kind .uint32).mp
        simpa [AbiKind.acceptsLiteral, Fir.Wasm.literalKind] using accepted
      subst kind
      constructor
      · simp [Fir.Wasm.compileLiteral, Fir.Wasm.AbiKind.valueType,
          checkInstructions, checkInstruction]
        rfl
      · simp [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabelsInstruction,
          Fir.Wasm.compileLiteral]
  | uint64 value =>
      have kindEq : kind = .uint64 := by
        apply (abiKind_beq_iff_eq kind .uint64).mp
        simpa [AbiKind.acceptsLiteral, Fir.Wasm.literalKind] using accepted
      subst kind
      constructor
      · simp [Fir.Wasm.compileLiteral, Fir.Wasm.AbiKind.valueType,
          checkInstructions, checkInstruction]
        rfl
      · simp [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabelsInstruction,
          Fir.Wasm.compileLiteral]
  | usize value =>
      have kindEq : kind = .usize := by
        apply (abiKind_beq_iff_eq kind .usize).mp
        simpa [AbiKind.acceptsLiteral, Fir.Wasm.literalKind] using accepted
      subst kind
      constructor
      · simp [Fir.Wasm.compileLiteral, Fir.Wasm.AbiKind.valueType,
          checkInstructions, checkInstruction]
        rfl
      · simp [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabelsInstruction,
          Fir.Wasm.compileLiteral]

private theorem checkInstructions_compiledScalarLiteral
    {compileContext : Fir.Wasm.Context} {checkContext : CheckContext}
    {decl : LCNF.LetDecl .impure} {literal : LCNF.LitValue}
    {kind : AbiKind} {instructions : List Instruction}
    (literalValue : decl.value = .lit literal)
    (sourceKind : Fir.Wasm.letValueKind decl = .ok kind)
    (scalar : kind.isScalar = true)
    (compiled : Fir.Wasm.compileLetValue compileContext decl = .ok instructions) :
    instructions = Fir.Wasm.compileLiteral kind literal ∧
      checkInstructions checkContext (some []) instructions =
        .ok { fallthrough := some [kind], branches := [] } ∧
      Fir.Wasm.collectLabels instructions = [] := by
  have accepted : AbiKind.acceptsLiteral kind literal = true := by
    have compiled' := compiled
    unfold Fir.Wasm.compileLetValue at compiled'
    rw [literalValue, sourceKind] at compiled'
    simp only [Bind.bind, Except.bind, pure, Except.pure] at compiled'
    by_cases h : AbiKind.acceptsLiteral kind literal = true
    · exact h
    · simp [h] at compiled'
  have compilerEquation : Fir.Wasm.compileLetValue compileContext decl =
      .ok (Fir.Wasm.compileLiteral kind literal) := by
    unfold Fir.Wasm.compileLetValue
    rw [literalValue]
    rw [sourceKind]
    simp [Bind.bind, Except.bind, pure, Except.pure, accepted]
  have instructionsEq : instructions = Fir.Wasm.compileLiteral kind literal := by
    have valuesEq := compiled.symm.trans compilerEquation
    exact Except.ok.inj valuesEq
  have shape := checkInstructions_compileLiteral_scalar
    (checkContext := checkContext) scalar accepted
  exact ⟨instructionsEq, by simpa [instructionsEq] using shape.1,
    by simpa [instructionsEq] using shape.2⟩

/-- The production return has a checked straight-line body with no labels. -/
theorem compileCode_return_checked_labels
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
        .ok { fallthrough := none, branches := [] } ∧
      Fir.Wasm.collectLabels instructions = [] := by
  refine ⟨[.localGet fvarId, .ret], compileCode_return localCompiled, ?_, ?_⟩
  · exact checkInstructions_localGet_ret checkContext fvarId actual result
      resolved compatible functionResult
  · simp [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabelsInstruction]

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
  obtain ⟨code,compiled,checked,_⟩ := compileCode_return_checked_labels
    localCompiled resolved compatible functionResult
  exact ⟨code,compiled,checked⟩

/-- Validate any finite scalar literal let chain ending in a represented
return. Each binder's emitted constant, local store and resolved kind are
checked compositionally. -/
theorem compileCode_scalarLiteralChain_checked
    {compileContext : Fir.Wasm.Context} {checkContext : CheckContext}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    {actual result : AbiKind}
    (returnLocalCompiled : Fir.Wasm.getLocal compileContext returnId =
      .ok (.localGet returnId, actual))
    (returnResolved : checkContext.localKind? returnId = some actual)
    (returnCompatible : actual.leanCompatible result = true)
    (functionResult : checkContext.function.results = #[result])
    (literalPremise : ∀ decl, decl ∈ lets →
      ∃ literal kind valueInstructions,
        decl.value = .lit literal ∧
        Fir.Wasm.letValueKind decl = .ok kind ∧
        kind.isScalar = true ∧
        Fir.Wasm.compileLetValue compileContext decl = .ok valueInstructions ∧
        checkContext.localKind? decl.fvarId = some kind) :
    ∃ instructions,
      Fir.Wasm.compileCode compileContext
        (scalarLiteralLetChainCode lets returnId) = .ok instructions ∧
      checkInstructions checkContext (some []) instructions =
        .ok { fallthrough := none, branches := [] } ∧
      Fir.Wasm.collectLabels instructions = [] := by
  obtain ⟨returnInstructions, returnCompiled, returnChecked⟩ :=
    compileCode_return_checked_labels returnLocalCompiled returnResolved
      returnCompatible functionResult
  induction lets with
  | nil =>
      exact ⟨returnInstructions, returnCompiled, returnChecked⟩
  | cons decl rest ih =>
      obtain ⟨literal, kind, valueInstructions, literalShape, sourceKind, scalar,
        valueCompiled, localResolved⟩ :=
        literalPremise decl (by simp)
      have valueShape := checkInstructions_compiledScalarLiteral
        (checkContext := checkContext) literalShape sourceKind scalar valueCompiled
      have restPremise : ∀ restDecl, restDecl ∈ rest →
          ∃ literal kind valueInstructions,
            restDecl.value = .lit literal ∧
            Fir.Wasm.letValueKind restDecl = .ok kind ∧
            kind.isScalar = true ∧
            Fir.Wasm.compileLetValue compileContext restDecl = .ok valueInstructions ∧
            checkContext.localKind? restDecl.fvarId = some kind := by
        intro restDecl restMember
        exact literalPremise restDecl (by simp [restMember])
      obtain ⟨restInstructions, restCompiled, restChecked, restLabels⟩ :=
        ih restPremise
      have valueChecked := valueShape.2.1
      obtain ⟨instructions, compiled, checked⟩ :=
        compileCode_let_checkInstructions valueCompiled restCompiled
          valueChecked localResolved restChecked
      have instructionsEq : instructions =
          valueInstructions ++ [.localSet decl.fvarId] ++ restInstructions := by
        exact Except.ok.inj (compiled.symm.trans
          (Fir.Wasm.compileCode_let valueCompiled restCompiled))
      refine ⟨instructions, ?_, checked, ?_⟩
      · simpa [scalarLiteralLetChainCode] using compiled
      · have labelsEq : Fir.Wasm.collectLabels
            (valueInstructions ++ [.localSet decl.fvarId] ++ restInstructions) =
            Fir.Wasm.collectLabels valueInstructions ++
              Fir.Wasm.collectLabels [.localSet decl.fvarId] ++
              Fir.Wasm.collectLabels restInstructions := by
          rw [collectLabels_append, collectLabels_append]
        rw [instructionsEq, labelsEq, valueShape.2.2, restLabels]
        simp [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabelsInstruction]

/-- Apply the whole-list scalar literal result to the production validator.
The local table's uniqueness and per-call lookups are explicit premises; the
chain proof supplies the exact checked body and proves its labels empty. -/
theorem validateFunction_scalarLiteralLetChain
    {compileContext : Fir.Wasm.Context} {module : Fir.Wasm.Module}
    {function : Fir.Wasm.Function}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    {actual result : AbiKind}
    (localsUnique : ((function.params ++ function.locals).map (·.fst)).toList.Nodup)
    (bodyCompiled : Fir.Wasm.compileCode compileContext
      (scalarLiteralLetChainCode lets returnId) = .ok function.body)
    (returnLocalCompiled : Fir.Wasm.getLocal compileContext returnId =
      .ok (.localGet returnId, actual))
    (returnResolved : (Fir.Wasm.validationContext module.checkIndex module function).localKind?
      returnId = some actual)
    (returnCompatible : actual.leanCompatible result = true)
    (functionResult : function.results = #[result])
    (literalPremise : ∀ decl, decl ∈ lets →
      ∃ literal kind valueInstructions,
        decl.value = .lit literal ∧
        Fir.Wasm.letValueKind decl = .ok kind ∧
        kind.isScalar = true ∧
        Fir.Wasm.compileLetValue compileContext decl = .ok valueInstructions ∧
        (Fir.Wasm.validationContext module.checkIndex module function).localKind?
          decl.fvarId = some kind) :
    Fir.Wasm.validateFunction module function = .ok () := by
  let checkContext := Fir.Wasm.validationContext module.checkIndex module function
  obtain ⟨instructions, compiled, checked, labels⟩ :=
    compileCode_scalarLiteralChain_checked (checkContext := checkContext)
      returnLocalCompiled returnResolved returnCompatible functionResult literalPremise
  have bodyEq : instructions = function.body := Except.ok.inj (compiled.symm.trans bodyCompiled)
  subst instructions
  have labelsUnique : (Fir.Wasm.collectLabels function.body).Nodup := by
    simp [labels]
  exact Fir.Wasm.validateFunction_ok_of_nodup module function localsUnique labelsUnique
    { fallthrough := none, branches := [] }
    (by simpa [checkContext] using checked)
    rfl
    (by intro actual empty; cases empty)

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

private def supportedDeclarationParamStep (program : ImpureProgram)
    (decl : LCNF.Decl .impure) (locals : Fir.Wasm.LocalKinds)
    (param : LCNF.Param .impure) : Option Fir.Wasm.LocalKinds := do
  if !abiTypeKnown param.type then none
  let kind ← declarationParamKind? program decl param
  some (insertLocal locals param.fvarId kind)

private def checkedDeclarationParamStep (program : ImpureProgram)
    (decl : LCNF.Decl .impure) (locals : Fir.Wasm.LocalKinds)
    (param : LCNF.Param .impure) : Except CompileError Fir.Wasm.LocalKinds := do
  let kind ← checkedDeclarationParamKind program decl param
  return insertLocal locals param.fvarId kind

private theorem checkedDeclarationParamStep_matches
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
              have erasedFalse : erasedOnlyParameter program decl param = false := by
                exact Bool.eq_false_iff.mpr erased
              simp [checkedDeclarationParamKind, checkedAbiKind?, abiResult,
                erasedFalse, pure, Except.pure, Bind.bind, Except.bind]
            exact ⟨kind, by simp [declarationParamKind?, abiResult, erased], checked⟩

private theorem supportedDeclarationParamStep_matches
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (locals : Fir.Wasm.LocalKinds) (param : LCNF.Param .impure)
    (known : abiTypeKnown param.type = true) {result : Fir.Wasm.LocalKinds}
    (supported : supportedDeclarationParamStep program decl locals param = some result) :
    checkedDeclarationParamStep program decl locals param = .ok result := by
  cases kindResult : declarationParamKind? program decl param with
  | none => simp [supportedDeclarationParamStep, known, kindResult] at supported
  | some kind =>
      obtain ⟨supportedKind, supportedKindResult, checkedKind⟩ :=
        checkedDeclarationParamStep_matches program decl param known
      have supportedKindEq : supportedKind = kind := by
        have same : some supportedKind = some kind := by
          rw [← supportedKindResult, kindResult]
        exact Option.some.inj same
      subst supportedKind
      have expected : supportedDeclarationParamStep program decl locals param =
          some (insertLocal locals param.fvarId kind) := by
        simp [supportedDeclarationParamStep, known, kindResult]
      rw [expected] at supported
      cases supported
      simp [checkedDeclarationParamStep, checkedKind, pure, Except.pure, Bind.bind, Except.bind]

private theorem listFoldM_option_to_except
    {α σ ε : Type} (optionStep : σ → α → Option σ)
    (exceptStep : σ → α → Except ε σ) (params : List α) (initial : σ)
    {result : σ} (known : ∀ param ∈ params, True)
    (stepMatches : ∀ param ∈ params, ∀ state next,
      optionStep state param = some next → exceptStep state param = .ok next)
    (supported : params.foldlM optionStep initial = some result) :
    params.foldlM exceptStep initial = .ok result := by
  induction params generalizing initial result with
  | nil =>
      change some initial = some result at supported
      cases supported
      rfl
  | cons param rest ih =>
      have headKnown := known param (by simp)
      have tailKnown : ∀ item ∈ rest, True := by
        intro item member
        exact known item (by simp [member])
      have headMatches := stepMatches param (by simp) initial
      simp only [List.foldlM_cons] at supported ⊢
      cases headResult : optionStep initial param with
      | none =>
          simp [headResult] at supported
      | some next =>
          have checkedHead := headMatches next headResult
          have tailSupported : rest.foldlM optionStep next = some result := by
            simpa [headResult] using supported
          cases tailResult : rest.foldlM optionStep next with
          | none =>
              rw [tailResult] at tailSupported
              cases tailSupported
          | some final =>
              rw [tailResult] at tailSupported
              cases tailSupported
              simp only [checkedHead]
              exact ih next tailKnown
                (fun item member state nextValue success =>
                  stepMatches item (by simp [member]) state nextValue success)
                tailResult

private theorem supportedDeclarationParamFold_to_checked
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (params : List (LCNF.Param .impure)) (initial : Fir.Wasm.LocalKinds)
    {result : Fir.Wasm.LocalKinds}
    (known : ∀ param ∈ params, abiTypeKnown param.type = true)
    (supported : params.foldlM (supportedDeclarationParamStep program decl)
      initial = some result) :
    params.foldlM (checkedDeclarationParamStep program decl) initial = .ok result := by
  exact listFoldM_option_to_except _ _ params initial
    (fun param member => True.intro)
    (fun param member state next step =>
      supportedDeclarationParamStep_matches program decl state param
        (known param member) step)
    supported

private theorem supportedDeclarationParamFold_known
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (params : List (LCNF.Param .impure)) (initial : Fir.Wasm.LocalKinds)
    {result : Fir.Wasm.LocalKinds}
    (supported : params.foldlM (supportedDeclarationParamStep program decl)
      initial = some result) :
    ∀ param ∈ params, abiTypeKnown param.type = true := by
  induction params generalizing initial result with
  | nil => intro param member; simp at member
  | cons param rest ih =>
      simp only [List.foldlM_cons] at supported
      cases headResult : supportedDeclarationParamStep program decl initial param with
      | none => simp [headResult] at supported
      | some next =>
          have headKnown : abiTypeKnown param.type = true := by
            by_cases known : abiTypeKnown param.type = true
            · exact known
            · have unknown : abiTypeKnown param.type = false := Bool.eq_false_iff.mpr known
              simp [supportedDeclarationParamStep, unknown] at headResult
          have tailSupported : rest.foldlM (supportedDeclarationParamStep program decl)
              next = some result := by
            simpa [headResult] using supported
          intro item member
          rcases List.mem_cons.mp member with same | tail
          · cases same
            exact headKnown
          · exact ih next tailSupported item tail

private theorem supportedDeclarationParamFold_names_nodup
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (params : List (LCNF.Param .impure)) (initial : Fir.Wasm.LocalKinds)
    (initialUnique : (initial.map fun entry => entry.fst.name).Nodup)
    {result : Fir.Wasm.LocalKinds}
    (supported : params.foldlM (supportedDeclarationParamStep program decl)
      initial = some result) :
    (result.map fun entry => entry.fst.name).Nodup := by
  induction params generalizing initial result with
  | nil =>
      change some initial = some result at supported
      cases supported
      exact initialUnique
  | cons param rest ih =>
      simp only [List.foldlM_cons] at supported
      cases headResult : supportedDeclarationParamStep program decl initial param with
      | none => simp [headResult] at supported
      | some next =>
          have stepShape : ∃ kind, next = insertLocal initial param.fvarId kind := by
            by_cases known : abiTypeKnown param.type = true
            · cases kindResult : declarationParamKind? program decl param with
              | none => simp [supportedDeclarationParamStep, known, kindResult] at headResult
              | some kind =>
                  have shape : some (insertLocal initial param.fvarId kind) = some next := by
                    simpa [supportedDeclarationParamStep, known, kindResult] using headResult
                  exact ⟨kind, (Option.some.inj shape).symm⟩
            · have unknown : abiTypeKnown param.type = false := Bool.eq_false_iff.mpr known
              simp [supportedDeclarationParamStep, unknown] at headResult
          obtain ⟨kind, nextEq⟩ := stepShape
          have nextUnique : (next.map fun entry => entry.fst.name).Nodup := by
            rw [nextEq]
            exact insertLocal_names_nodup initial param.fvarId kind initialUnique
          have tailSupported : rest.foldlM (supportedDeclarationParamStep program decl)
              next = some result := by
            simpa [headResult] using supported
          exact ih next nextUnique tailSupported

private theorem addSupportedDeclarationParams?_to_checked
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    {result : Fir.Wasm.LocalKinds}
    (known : ∀ param ∈ decl.params.toList, abiTypeKnown param.type = true)
    (supported : addSupportedDeclarationParams? program decl = some result) :
    addDeclarationParams program decl = .ok result := by
  unfold addSupportedDeclarationParams? at supported
  unfold addDeclarationParams
  rw [← Array.foldlM_toList] at supported ⊢
  exact supportedDeclarationParamFold_to_checked program decl decl.params.toList []
    known supported

private theorem findLocalKind?_append (left right : Fir.Wasm.LocalKinds)
    (query : FVarId) :
    Fir.Wasm.findLocalKind? (left ++ right) query =
      match Fir.Wasm.findLocalKind? left query with
      | some kind => some kind
      | none => Fir.Wasm.findLocalKind? right query := by
  induction left with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      by_cases same : candidate.name = query.name
      · simp [Fir.Wasm.findLocalKind?, same]
      · simp [Fir.Wasm.findLocalKind?, same, ih]

private theorem findLocalKind?_none_of_names_differ
    (locals : Fir.Wasm.LocalKinds) (query : FVarId)
    (different : ∀ entry ∈ locals, entry.fst.name ≠ query.name) :
    Fir.Wasm.findLocalKind? locals query = none := by
  induction locals with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      have headDifferent := different (candidate, kind) (by simp)
      have restDifferent : ∀ entry ∈ rest, entry.fst.name ≠ query.name := by
        intro entry member
        exact different entry (by simp [member])
      simp [Fir.Wasm.findLocalKind?, headDifferent, ih restDifferent]

private theorem findLocalKind?_reverse_of_names_nodup
    (locals : Fir.Wasm.LocalKinds) (query : FVarId)
    (unique : (locals.map fun entry => entry.fst.name).Nodup) :
    Fir.Wasm.findLocalKind? locals.reverse query =
      Fir.Wasm.findLocalKind? locals query := by
  induction locals with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      have uniqueCons := List.nodup_cons.mp unique
      have restUnique : (rest.map fun entry => entry.fst.name).Nodup := uniqueCons.2
      have restAvoidsCandidate : ∀ item ∈ rest, item.fst.name ≠ candidate.name := by
        intro item member
        intro same
        exact uniqueCons.1 (List.mem_map.mpr ⟨item, member, same⟩)
      by_cases headMatches : candidate.name = query.name
      · rw [List.reverse_cons, findLocalKind?_append]
        have restAvoidsQuery : ∀ item ∈ rest, item.fst.name ≠ query.name := by
          intro item member same
          apply restAvoidsCandidate item member
          exact same.trans headMatches.symm
        have restNone := findLocalKind?_none_of_names_differ rest.reverse query (by
          intro item member
          have original : item ∈ rest := by simpa using member
          exact restAvoidsQuery item original)
        simp [Fir.Wasm.findLocalKind?, headMatches, restNone]
      · rw [List.reverse_cons, findLocalKind?_append, ih restUnique]
        have testFalse : (candidate.name == query.name) = false :=
          beq_eq_false_iff_ne.mpr headMatches
        cases found : Fir.Wasm.findLocalKind? rest query <;>
          simp [Fir.Wasm.findLocalKind?, testFalse, found]

private theorem list_nodup_reverse {α : Type} {items : List α}
    (unique : items.Nodup) : items.reverse.Nodup := by
  induction items with
  | nil => simp
  | cons item rest ih =>
      have uniqueCons := List.nodup_cons.mp unique
      rw [List.reverse_cons, List.nodup_append]
      refine ⟨ih uniqueCons.2, by simp, ?_⟩
      intro left leftMem right rightMem
      simp only [List.mem_singleton] at rightMem
      subst right
      intro same
      subst left
      exact uniqueCons.1 (by simpa using leftMem)

private def indexLocalKinds (locals : Fir.Wasm.LocalKinds)
    (initial : Std.HashMap Name AbiKind) : Std.HashMap Name AbiKind :=
  locals.foldl (fun index row => index.insert row.fst.name row.snd) initial

private theorem indexLocalKinds_get?
    (locals : Fir.Wasm.LocalKinds) (initial : Std.HashMap Name AbiKind)
    (query : FVarId)
    (unique : (locals.map fun entry => entry.fst.name).Nodup) :
    (indexLocalKinds locals initial).get? query.name =
      match findLocalKind? locals query with
      | some kind => some kind
      | none => initial.get? query.name := by
  induction locals generalizing initial with
  | nil => simp [indexLocalKinds, findLocalKind?]
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      have uniqueCons := List.nodup_cons.mp unique
      have restUnique : (rest.map fun entry => entry.fst.name).Nodup := uniqueCons.2
      change (indexLocalKinds rest (initial.insert candidate.name kind)).get? query.name = _
      rw [ih (initial.insert candidate.name kind) restUnique]
      by_cases headMatches : candidate.name = query.name
      · have restAvoids : ∀ item ∈ rest, item.fst.name ≠ query.name := by
          intro item member same
          have itemCandidate : item.fst.name = candidate.name := same.trans headMatches.symm
          exact uniqueCons.1 (List.mem_map.mpr ⟨item, member, itemCandidate⟩)
        have restNone := findLocalKind?_none_of_names_differ rest query restAvoids
        simp [findLocalKind?, headMatches, restNone]
      · have headTest : (candidate.name == query.name) = false :=
          beq_eq_false_iff_ne.mpr headMatches
        cases found : findLocalKind? rest query with
        | some foundKind => simp [findLocalKind?, headTest, found]
        | none =>
            simp [findLocalKind?, headTest, found]
            change (initial.insert candidate.name kind).get? query.name = initial.get? query.name
            rw [Std.HashMap.get?_insert]
            simp [headTest]

private theorem supportedDecl_return_facts
    (program : ImpureProgram) (decl : LCNF.Decl .impure) (fvarId : FVarId)
    (accepted : supportedDecl program decl = true)
    (isReturn : decl.value = .code (.return fvarId)) :
    ∃ locals actual expected,
      addSupportedDeclarationParams? program decl = some locals ∧
      findLocalKind? locals fvarId = some actual ∧
      effectiveDeclarationResultKind? decl = some expected ∧
      actual.leanCompatible expected = true := by
  unfold supportedDecl at accepted
  simp only [Bool.and_eq_true] at accepted
  have supportedBody := accepted.2
  have supportedMatch := supportedBody.2
  rw [isReturn] at supportedMatch
  cases paramsResult : addSupportedDeclarationParams? program decl with
  | none => simp [paramsResult] at supportedMatch
  | some locals =>
      cases resultKind : effectiveDeclarationResultKind? decl with
      | none => simp [paramsResult, resultKind, supportedCode, supportedCodeWithJoins] at supportedMatch
      | some expected =>
          cases localKind : findLocalKind? locals fvarId with
          | none => simp [paramsResult, resultKind, localKind,
              supportedCode, supportedCodeWithJoins] at supportedMatch
          | some actual =>
              simp [paramsResult, resultKind, localKind,
                supportedCode, supportedCodeWithJoins] at supportedMatch
              exact ⟨locals, actual, expected, rfl, localKind, rfl,
                supportedMatch⟩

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

private theorem bind_success {α β ε : Type} {v : Except ε α}
    {k : α → Except ε β} {result : β}
    (success : (v >>= k) = .ok result) :
    ∃ value, v = .ok value ∧ k value = .ok result := by
  cases v with
  | error fault => simp [Bind.bind, Except.bind] at success
  | ok value => exact ⟨value, rfl, success⟩

/-- Invert successful production lowering of any code declaration. The exact
compiler body and local rows are carried out of the successful declaration
construction for downstream consumers. -/
theorem lowerDecl_code_success_fields
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (isCode : decl.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ∃ params collected refined body results,
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      Fir.Wasm.collectLocals [] code = .ok collected ∧
      Fir.Wasm.refineNamedCallLocalKinds program collected code = .ok refined ∧
      Fir.Wasm.compileCode
        (Fir.Wasm.Context.mk program (params.reverse ++ refined.reverse) []
          cachedDeclarations closureCandidates?) code = .ok body ∧
      (match Fir.Wasm.effectiveDeclarationResultKind? decl with
        | some kind => results = #[kind]
        | none => Fir.Wasm.resultKinds decl.type = .ok results) ∧
      function.name = decl.name ∧
      function.params = params.reverse.toArray ∧
      function.results = results ∧
      function.locals = refined.reverse.toArray ∧
      function.body = body := by
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at lowered
  rw [isCode] at lowered
  obtain ⟨params, paramsOk, lowered⟩ := bind_success lowered
  obtain ⟨collected, collectedOk, lowered⟩ := bind_success lowered
  obtain ⟨refined, refinedOk, lowered⟩ := bind_success lowered
  obtain ⟨body, bodyOk, lowered⟩ := bind_success lowered
  cases resultKind : Fir.Wasm.effectiveDeclarationResultKind? decl with
  | some kind =>
      simp only [resultKind, Bind.bind, Except.bind, pure, Except.pure] at lowered
      have fields : Fir.Wasm.Function.mk decl.name params.reverse.toArray
          #[kind] refined.reverse.toArray body = function := by
        injection lowered with someEq
        injection someEq
      refine ⟨params, collected, refined, body, #[kind], paramsOk, collectedOk,
        refinedOk, bodyOk, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · exact (congrArg Fir.Wasm.Function.name fields).symm
      · exact (congrArg Fir.Wasm.Function.params fields).symm
      · exact (congrArg Fir.Wasm.Function.results fields).symm
      · exact (congrArg Fir.Wasm.Function.locals fields).symm
      · exact (congrArg Fir.Wasm.Function.body fields).symm
  | none =>
      cases resultsResult : Fir.Wasm.resultKinds decl.type with
      | error error =>
          simp [resultKind, resultsResult, Bind.bind, Except.bind,
            pure, Except.pure] at lowered
      | ok results =>
          simp only [resultKind, resultsResult, Bind.bind, Except.bind,
            pure, Except.pure] at lowered
          have fields : Fir.Wasm.Function.mk decl.name params.reverse.toArray
              results refined.reverse.toArray body = function := by
            injection lowered with someEq
            injection someEq
          refine ⟨params, collected, refined, body, results, paramsOk, collectedOk,
            refinedOk, bodyOk, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp
          · exact (congrArg Fir.Wasm.Function.name fields).symm
          · exact (congrArg Fir.Wasm.Function.params fields).symm
          · exact (congrArg Fir.Wasm.Function.results fields).symm
          · exact (congrArg Fir.Wasm.Function.locals fields).symm
          · exact (congrArg Fir.Wasm.Function.body fields).symm

private theorem list_filterMapM_source_of_mem
    {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {y : β}
    (mapped : xs.filterMapM f = .ok ys)
    (member : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok (some y) := by
  induction xs generalizing ys y with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure,
        Except.ok.injEq] at mapped
      subst ys
      simp at member
  | cons head tail ih =>
      cases headResult : f head with
      | error error =>
          simp only [List.filterMapM_cons, headResult, Bind.bind,
            Except.bind] at mapped
          contradiction
      | ok headOption =>
          cases tailResult : tail.filterMapM f with
          | error error =>
              cases headOption <;>
                simp only [List.filterMapM_cons, headResult, Bind.bind,
                  Except.bind, tailResult] at mapped <;> contradiction
          | ok mappedTail =>
              cases headOption with
              | none =>
                  simp only [List.filterMapM_cons, headResult,
                    Bind.bind, Except.bind, tailResult, Except.ok.injEq] at mapped
                  subst ys
                  obtain ⟨input, inputMem, selected⟩ := ih tailResult member
                  exact ⟨input, by simp [inputMem], selected⟩
              | some headValue =>
                  simp only [List.filterMapM_cons, headResult,
                    Bind.bind, Except.bind, tailResult, pure, Except.pure,
                    Except.ok.injEq] at mapped
                  subst ys
                  rcases List.mem_cons.mp member with rfl | tailMember
                  · exact ⟨head, by simp, headResult⟩
                  · obtain ⟨input, inputMem, selected⟩ := ih tailResult tailMember
                    exact ⟨input, by simp [inputMem], selected⟩

/-- Every row of a successful `filterMapM` comes from a source element. -/
theorem filterMapM_source_of_mem
    {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : Array α} {ys : Array β} {y : β}
    (mapped : xs.filterMapM f = .ok ys) (member : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok (some y) := by
  have rows := congrArg (Functor.map Array.toList) mapped
  rw [Array.toList_filterMapM] at rows
  obtain ⟨x, mem, row⟩ := list_filterMapM_source_of_mem rows (Array.mem_toList_iff.mpr member)
  exact ⟨x, Array.mem_toList_iff.mp mem, row⟩

/-- A lowered function has the name of its declaration, which has code. -/
theorem lowerDecl_success_name
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    function.name = decl.name ∧ ∃ code, decl.value = .code code := by
  cases value : decl.value with
  | extern a =>
    simp [Fir.Wasm.lowerDeclWithClosureCandidates, value, pure, Except.pure] at lowered
  | code code =>
    obtain ⟨_, _, _, _, name, _⟩ := lowerDecl_code_success_signature value lowered
    exact ⟨name, code, rfl⟩

/-- A function of the module is a lowered declaration, or an apply function
whose name no declaration has. -/
theorem lower_success_function_source
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module)
    {function : Fir.Wasm.Function} (member : function ∈ module.functions) :
    (∃ decl ∈ program.decls, Fir.Wasm.lowerDeclWithClosureCandidates program
      (Fir.Wasm.cachedDeclarationNames program) none decl = .ok (some function)) ∨
    ∃ n, function = applyFunction program program.decls (n + 1) ∧
      ∀ decl ∈ program.decls, decl.name ≠ function.name := by
  obtain ⟨declared, externals, rows, _, fresh, _, rfl⟩ :=
    lowerWithClosureTargetFilter_ok_iff.mp success
  rcases Array.mem_append.mp member with member | member
  · exact .inl (filterMapM_source_of_mem rows member)
  · obtain ⟨n, same⟩ := mem_applyFunctions member
    refine .inr ⟨n, same, fun decl declMember eq => ?_⟩
    have none_ := Array.find?_eq_none.mp (applyFunctions_fresh fresh function member) decl declMember
    simp [eq] at none_

/-- The function of the module with the name of a declaration is its lowering. -/
theorem lower_success_function_of_name
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module)
    {function : Fir.Wasm.Function} (member : function ∈ module.functions)
    {decl : LCNF.Decl .impure} (declMember : decl ∈ program.decls)
    (name : function.name = decl.name) :
    ∃ decl' ∈ program.decls, decl'.name = decl.name ∧
      Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none decl' = .ok (some function) := by
  rcases lower_success_function_source success member with ⟨decl', member', lowered⟩ | ⟨n, _, fresh⟩
  · exact ⟨decl', member', (lowerDecl_success_name lowered).1.symm.trans name, lowered⟩
  · exact absurd name.symm (fresh decl declMember)

/-- Every export is the name of a declaration with code. -/
theorem lower_success_export_source
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module) {name : Name}
    (exported : name ∈ module.exports) :
    ∃ decl ∈ program.decls, decl.name = name ∧ ∃ function ∈ module.functions,
      Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none decl = .ok (some function) := by
  obtain ⟨declared, externals, rows, _, fresh, _, rfl⟩ :=
    lowerWithClosureTargetFilter_ok_iff.mp success
  obtain ⟨function, member, rfl⟩ := Array.mem_map.mp exported
  obtain ⟨decl, declMember, lowered⟩ := filterMapM_source_of_mem rows member
  exact ⟨decl, declMember, (lowerDecl_success_name lowered).1.symm,
    function, Array.mem_append_left _ member, lowered⟩

private theorem insertLocal_names_sublist
    (locals : Fir.Wasm.LocalKinds) (fvarId : FVarId) (kind : AbiKind) :
    ((Fir.Wasm.insertLocal locals fvarId kind).map fun entry => entry.fst.name).Sublist
      (fvarId.name :: (locals.map fun entry => entry.fst.name)) := by
  unfold Fir.Wasm.insertLocal
  simp only [List.map_cons]
  have filteredSublist :
      List.Sublist
        ((locals.filter fun entry => entry.fst.name != fvarId.name).map
          (fun entry => entry.fst.name))
        (locals.map (fun entry => entry.fst.name)) :=
    List.filter_sublist.map (fun entry : FVarId × AbiKind => entry.fst.name)
  exact List.Sublist.cons_cons _ filteredSublist

private theorem checkedDeclarationParamFold_names_mem
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (parameters : List (LCNF.Param .impure))
    (initial : Fir.Wasm.LocalKinds) {result : Fir.Wasm.LocalKinds}
    (success : parameters.foldlM (checkedDeclarationParamStep program decl)
      initial = .ok result) :
    ∀ entry ∈ result, entry.fst.name ∈
      (parameters.map fun param => param.fvarId.name) ++
        (initial.map fun entry => entry.fst.name) := by
  induction parameters generalizing initial result with
  | nil =>
      change Except.ok initial = .ok result at success
      cases success
      intro entry member
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨entry, member, rfl⟩)
  | cons param rest ih =>
      simp only [List.foldlM_cons] at success
      cases headResult : checkedDeclarationParamStep program decl initial param with
      | error error => simp [headResult, Bind.bind, Except.bind] at success
      | ok next =>
          have tailSuccess : rest.foldlM
              (checkedDeclarationParamStep program decl) next = .ok result := by
            simpa [headResult, Bind.bind, Except.bind] using success
          have nextShape : ∃ kind, next = Fir.Wasm.insertLocal initial
              param.fvarId kind := by
            cases kindResult : checkedDeclarationParamKind program decl param with
            | error error =>
                simp [checkedDeclarationParamStep, kindResult,
                  Bind.bind, Except.bind] at headResult
            | ok kind =>
                have equal : Except.ok
                    (Fir.Wasm.insertLocal initial param.fvarId kind) =
                    (Except.ok next : Except CompileError Fir.Wasm.LocalKinds) := by
                  simpa [checkedDeclarationParamStep, kindResult,
                    Bind.bind, Except.bind, pure, Except.pure] using headResult
                exact ⟨kind, (Except.ok.inj equal).symm⟩
          obtain ⟨kind, nextEq⟩ := nextShape
          intro entry member
          have tailMember := ih next tailSuccess entry member
          change entry.fst.name ∈
            (rest.map fun item => item.fvarId.name) ++
              (next.map fun item => item.fst.name) at tailMember
          change entry.fst.name ∈ param.fvarId.name ::
            ((rest.map fun item => item.fvarId.name) ++
              (initial.map fun item => item.fst.name))
          rcases List.mem_append.mp tailMember with inRest | inNext
          · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl inRest)))
          · have insertedMember : entry.fst.name ∈
                param.fvarId.name :: (initial.map fun row => row.fst.name) := by
              rw [nextEq] at inNext
              exact (insertLocal_names_sublist initial param.fvarId kind).mem inNext
            rcases List.mem_cons.mp insertedMember with isParam | inInitial
            · exact List.mem_cons.mpr (Or.inl isParam)
            · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr inInitial)))

private theorem addDeclarationParams_names_mem
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (params : Fir.Wasm.LocalKinds)
    (success : Fir.Wasm.addDeclarationParams program decl = .ok params) :
    ∀ entry ∈ params, entry.fst.name ∈
      (decl.params.toList.map fun param => param.fvarId.name) := by
  unfold Fir.Wasm.addDeclarationParams at success
  rw [← Array.foldlM_toList] at success
  have membership := checkedDeclarationParamFold_names_mem program decl
    decl.params.toList [] success
  intro entry member
  have sourceOrInitial := membership entry member
  simpa using sourceOrInitial

private theorem applyLocalKindInsertions_names_sublist
    (locals : Fir.Wasm.LocalKinds)
    (insertions : List (FVarId × AbiKind)) :
    ((Fir.Wasm.applyLocalKindInsertions locals insertions).map
        fun entry => entry.fst.name).Sublist
      ((insertions.reverse.map fun entry => entry.fst.name) ++
        (locals.map fun entry => entry.fst.name)) := by
  induction insertions generalizing locals with
  | nil => simp [Fir.Wasm.applyLocalKindInsertions]
  | cons insertion rest ih =>
      obtain ⟨fvarId, kind⟩ := insertion
      change ((Fir.Wasm.applyLocalKindInsertions
          (Fir.Wasm.insertLocal locals fvarId kind) rest).map
          fun entry => entry.fst.name).Sublist _
      have restRows := ih (Fir.Wasm.insertLocal locals fvarId kind)
      have insertedRows := insertLocal_names_sublist locals fvarId kind
      apply restRows.trans
      simpa [List.map_append, List.reverse_cons, List.append_assoc] using
        (List.Sublist.append (List.Sublist.refl
          (rest.reverse.map fun entry => entry.fst.name)) insertedRows)

private theorem refineNamedCallLocalKinds_names
    (program : ImpureProgram) (locals : Fir.Wasm.LocalKinds)
    (code : LCNF.Code .impure) (refined : Fir.Wasm.LocalKinds)
    (success : Fir.Wasm.refineNamedCallLocalKinds program locals code = .ok refined) :
    (refined.map fun entry => entry.fst.name) =
      (locals.map fun entry => entry.fst.name) := by
  unfold Fir.Wasm.refineNamedCallLocalKinds at success
  cases updatesResult : Fir.Wasm.collectEffectiveLocalKindUpdates program code with
  | error error => simp [updatesResult] at success; cases success
  | ok updates =>
      simp [updatesResult, Bind.bind, Except.bind, pure, Except.pure] at success
      subst refined
      exact Fir.Wasm.applyEffectiveLocalKindUpdates_names locals updates

/-- Successful local collection only emits names from the raw insertion list,
which the production collector relates to the source code's binder traversal. -/
private theorem collectLocals_names_mem_codeBinders
    (code : LCNF.Code .impure) (locals : Fir.Wasm.LocalKinds)
    (success : Fir.Wasm.collectLocals [] code = .ok locals) :
    ∀ entry ∈ locals, entry.fst.name ∈
      (Fir.LeanIR.ImpureHygiene.codeBinders code).map FVarId.name := by
  unfold Fir.Wasm.collectLocals at success
  cases insertionsResult : Fir.Wasm.collectLocalKindInsertions code with
  | error error => simp [insertionsResult, Bind.bind, Except.bind] at success
  | ok insertions =>
      simp [insertionsResult, Bind.bind, Except.bind, pure, Except.pure] at success
      subst locals
      have outputSublist := applyLocalKindInsertions_names_sublist [] insertions
      have rawSublist :=
        Fir.Wasm.collectLocalKindInsertions_names_sublist code insertions insertionsResult
      have rawNamesSublist :
          (insertions.map fun entry => entry.fst.name).Sublist
            ((Fir.LeanIR.ImpureHygiene.codeBinders code).map FVarId.name) := by
        simpa [List.map_map, Function.comp_def] using rawSublist.map FVarId.name
      intro entry member
      have entryNameMember : entry.fst.name ∈
          (Fir.Wasm.applyLocalKindInsertions [] insertions).map
            (fun row => row.fst.name) := List.mem_map.mpr ⟨entry, member, rfl⟩
      have rawNameMember : entry.fst.name ∈ insertions.reverse.map
          (fun row => row.fst.name) := by
        have mapped := outputSublist.mem entryNameMember
        simpa using mapped
      exact rawNamesSublist.mem (by simpa using rawNameMember)

/-- Every emitted local row of a successfully lowered code declaration comes
from a binder in that declaration's source body. -/
theorem lowerDecl_code_function_local_names_mem
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (isCode : decl.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ∀ entry ∈ function.locals, entry.fst.name ∈
      (Fir.LeanIR.ImpureHygiene.codeBinders code).map FVarId.name := by
  obtain ⟨params, collected, refined, body, results, paramsOk, collectedOk,
      refinedOk, bodyOk, resultShape, functionName, functionParams,
      functionResults, functionLocals, functionBody⟩ :=
    lowerDecl_code_success_fields isCode lowered
  have refinedNames := refineNamedCallLocalKinds_names program collected code
    refined refinedOk
  have collectedNames := collectLocals_names_mem_codeBinders code collected collectedOk
  intro entry member
  have reversedMember : entry ∈ refined.reverse := by
    simpa [functionLocals] using member
  have refinedMember : entry ∈ refined := by simpa using reversedMember
  have refinedNameMember : entry.fst.name ∈
      refined.map (fun row => row.fst.name) := List.mem_map.mpr ⟨entry, refinedMember, rfl⟩
  have collectedNameMember : entry.fst.name ∈
      collected.map (fun row => row.fst.name) := by
    rw [← refinedNames]
    exact refinedNameMember
  obtain ⟨row, rowMember, nameEq⟩ := List.mem_map.mp collectedNameMember
  rw [← nameEq]
  exact collectedNames row rowMember

private theorem collectLocals_names_nodup
    (code : LCNF.Code .impure) (locals : Fir.Wasm.LocalKinds)
    (success : Fir.Wasm.collectLocals [] code = .ok locals) :
    (locals.map fun entry => entry.fst.name).Nodup := by
  unfold Fir.Wasm.collectLocals at success
  cases insertionsResult : Fir.Wasm.collectLocalKindInsertions code with
  | error error => simp [insertionsResult, Bind.bind, Except.bind] at success
  | ok insertions =>
      simp [insertionsResult, Bind.bind, Except.bind, pure, Except.pure] at success
      subst locals
      exact Fir.Wasm.applyLocalKindInsertions_names_nodup [] insertions (by simp)

private theorem refinedLocal_names_mem_codeBinders
    (program : ImpureProgram) (code : LCNF.Code .impure)
    (collected refined : Fir.Wasm.LocalKinds)
    (collectedOk : Fir.Wasm.collectLocals [] code = .ok collected)
    (refinedOk : Fir.Wasm.refineNamedCallLocalKinds program collected code =
      .ok refined) :
    ∀ entry ∈ refined, entry.fst.name ∈
      (Fir.LeanIR.ImpureHygiene.codeBinders code).map FVarId.name := by
  have refinedNames := refineNamedCallLocalKinds_names program collected code refined refinedOk
  have collectedNames := collectLocals_names_mem_codeBinders code collected collectedOk
  intro entry member
  have refinedNameMember : entry.fst.name ∈
      refined.map (fun row => row.fst.name) := List.mem_map.mpr ⟨entry, member, rfl⟩
  have collectedNameMember : entry.fst.name ∈
      collected.map (fun row => row.fst.name) := by
    rw [← refinedNames]
    exact refinedNameMember
  obtain ⟨row, rowMember, nameEq⟩ := List.mem_map.mp collectedNameMember
  rw [← nameEq]
  exact collectedNames row rowMember

private theorem binderNames_nodup
    (binders : List FVarId)
    (unique : Fir.LeanIR.ImpureHygiene.BinderNamesUnique binders) :
    (binders.map FVarId.name).Nodup := by
  induction binders with
  | nil => simp
  | cons head tail ih =>
      have pairwise := List.pairwise_cons.mp unique
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro member
        obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
        exact pairwise.1 other otherMember same.symm
      · exact ih pairwise.2

private theorem fvarNames_nodup_of_nodup : ∀ values : List FVarId,
    values.Nodup → (values.map FVarId.name).Nodup
  | [], _ => by simp
  | head :: tail, unique => by
      have unique' : head ∉ tail ∧ tail.Nodup := by
        simpa only [List.nodup_cons] using unique
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro member
        obtain ⟨fvar, fvarMember, sameName⟩ := List.mem_map.mp member
        have sameFvar : fvar = head := by
          cases fvar with
          | mk fvarName =>
            cases head with
            | mk headName =>
                cases sameName
                rfl
        exact unique'.1 (sameFvar ▸ fvarMember)
      · exact fvarNames_nodup_of_nodup tail unique'.2

private theorem validationContext_localKind?_eq_findLocalKind?
    (module : Fir.Wasm.Module) (function : Fir.Wasm.Function) (query : FVarId)
    (unique : (((function.params ++ function.locals).toList).map
      fun entry => entry.fst.name).Nodup) :
    (Fir.Wasm.validationContext module.checkIndex module function).localKind? query =
      Fir.Wasm.findLocalKind? (function.params ++ function.locals).toList query := by
  change ((function.params ++ function.locals).foldl
      (fun index row => index.insert row.fst.name row.snd)
      (Std.HashMap.emptyWithCapacity (function.params ++ function.locals).size)).get?
      query.name = _
  rw [← Array.foldl_toList]
  change (indexLocalKinds (function.params ++ function.locals).toList
      (Std.HashMap.emptyWithCapacity (function.params ++ function.locals).size)).get?
      query.name = _
  rw [indexLocalKinds_get? (function.params ++ function.locals).toList
    (Std.HashMap.emptyWithCapacity (function.params ++ function.locals).size) query unique]
  cases Fir.Wasm.findLocalKind? (function.params ++ function.locals).toList query <;>
    simp

private theorem collectLocals_success_parts
    (code : LCNF.Code .impure) (locals : Fir.Wasm.LocalKinds)
    (success : Fir.Wasm.collectLocals [] code = .ok locals) :
    ∃ insertions,
      Fir.Wasm.collectLocalKindInsertions code = .ok insertions ∧
      Fir.Wasm.applyLocalKindInsertions [] insertions = locals := by
  unfold Fir.Wasm.collectLocals at success
  cases insertionsResult : Fir.Wasm.collectLocalKindInsertions code with
  | error error => simp [insertionsResult, Bind.bind, Except.bind] at success
  | ok insertions =>
      simp only [insertionsResult, Bind.bind, Except.bind, pure, Except.pure] at success
      exact ⟨insertions, rfl, Except.ok.inj success⟩

private theorem refineNamedCallLocalKinds_success_parts
    (program : ImpureProgram) (locals : Fir.Wasm.LocalKinds)
    (code : LCNF.Code .impure) (refined : Fir.Wasm.LocalKinds)
    (success : Fir.Wasm.refineNamedCallLocalKinds program locals code = .ok refined) :
    ∃ updates,
      Fir.Wasm.collectEffectiveLocalKindUpdates program code = .ok updates ∧
      Fir.Wasm.applyEffectiveLocalKindUpdates locals updates = refined := by
  unfold Fir.Wasm.refineNamedCallLocalKinds at success
  cases updatesResult : Fir.Wasm.collectEffectiveLocalKindUpdates program code with
  | error error => simp [updatesResult, Bind.bind, Except.bind] at success
  | ok updates =>
      simp only [updatesResult, Bind.bind, Except.bind, pure, Except.pure] at success
      exact ⟨updates, rfl, Except.ok.inj success⟩

private theorem effectiveLetValueKind_of_literal
    (program : ImpureProgram) (decl : LCNF.LetDecl .impure)
    (literal : LCNF.LitValue) (kind : AbiKind)
    (value : decl.value = .lit literal)
    (kindOk : Fir.Wasm.letValueKind decl = .ok kind) :
    Fir.Wasm.effectiveLetValueKind program decl = .ok kind := by
  simp [Fir.Wasm.effectiveLetValueKind, value, kindOk,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem collectEffectiveLocalKindUpdates_scalarLiteralLetChain
    (program : ImpureProgram) (lets : List (LCNF.LetDecl .impure))
    (returnId : FVarId)
    (literalFacts : ∀ decl, decl ∈ lets →
      ∃ literal kind,
        decl.value = .lit literal ∧ Fir.Wasm.letValueKind decl = .ok kind) :
    ∃ updates,
      Fir.Wasm.collectEffectiveLocalKindUpdates program
          (scalarLiteralLetChainCode lets returnId) = .ok updates ∧
      ∀ decl, decl ∈ lets →
        ∃ literal kind,
          decl.value = .lit literal ∧
          Fir.Wasm.letValueKind decl = .ok kind ∧
          (decl.fvarId, kind) ∈ updates := by
  induction lets with
  | nil =>
      refine ⟨[], ?_, ?_⟩
      · simp [scalarLiteralLetChainCode, Fir.Wasm.collectEffectiveLocalKindUpdates]
      · intro decl member
        simp at member
  | cons head rest ih =>
      obtain ⟨literal, kind, headValue, headKind⟩ := literalFacts head (by simp)
      have headEffective := effectiveLetValueKind_of_literal program head literal kind
        headValue headKind
      have restFacts : ∀ decl, decl ∈ rest →
          ∃ literal kind,
            decl.value = .lit literal ∧ Fir.Wasm.letValueKind decl = .ok kind := by
        intro decl member
        exact literalFacts decl (by simp [member])
      obtain ⟨restUpdates, restOk, restMembers⟩ := ih restFacts
      refine ⟨(head.fvarId, kind) :: restUpdates, ?_, ?_⟩
      · simp [scalarLiteralLetChainCode,
          Fir.Wasm.collectEffectiveLocalKindUpdates, headEffective, restOk,
          Bind.bind, Except.bind, pure, Except.pure]
      · intro decl member
        rcases List.mem_cons.mp member with headMember | restMember
        · cases headMember
          exact ⟨literal, kind, headValue, headKind, by simp⟩
        · obtain ⟨nextLiteral, nextKind, nextValue, nextKindOk, nextMember⟩ :=
            restMembers decl restMember
          exact ⟨nextLiteral, nextKind, nextValue, nextKindOk, by simp [nextMember]⟩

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

theorem WasmSupported.supportedDecl_of_mem
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    (supported : WasmSupported program) (member : decl ∈ program.decls) :
    supportedDecl program decl = true := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at supported
  exact (Array.all_eq_true'.mp supported.1.1) decl member

/-- Admission supplies the local and singleton result premises for the exact
return body produced by declaration lowering. -/
theorem lowerDecl_supported_return_facts
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {fvarId : FVarId} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isReturn : decl.value = .code (.return fvarId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ∃ params actual expected,
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      Fir.Wasm.getLocal
        (Fir.Wasm.Context.mk program params.reverse [] cachedDeclarations
          closureCandidates?) fvarId = .ok (.localGet fvarId, actual) ∧
      function.name = decl.name ∧
      function.params = params.reverse.toArray ∧
      function.locals = #[] ∧
      function.body = [.localGet fvarId, .ret] ∧
      function.results = #[expected] ∧
      AbiKind.leanCompatible actual expected = true ∧
      (params.map fun entry => entry.fst.name).Nodup := by
  have declSupported := WasmSupported.supportedDecl_of_mem supported member
  obtain ⟨locals, supportedActual, expected, paramsSupported, sourceLocal,
      sourceResult, compatible⟩ :=
    supportedDecl_return_facts program decl fvarId declSupported isReturn
  have foldSupported : decl.params.toList.foldlM
      (supportedDeclarationParamStep program decl) [] = some locals := by
    unfold addSupportedDeclarationParams? at paramsSupported
    rw [← Array.foldlM_toList] at paramsSupported
    exact paramsSupported
  have known := supportedDeclarationParamFold_known program decl decl.params.toList [] foldSupported
  have unique := supportedDeclarationParamFold_names_nodup program decl
    decl.params.toList [] (by simp) foldSupported
  obtain ⟨params, loweredActual, paramsResult, localResult,
      functionName, functionParams, functionLocals, functionBody⟩ :=
    lowerDecl_return_success_instructions isReturn lowered
  have paramsEq : params = locals := by
    exact Except.ok.inj (paramsResult.symm.trans
      (addSupportedDeclarationParams?_to_checked program decl known paramsSupported))
  subst params
  have supportedLookup : Fir.Wasm.getLocal
      (Fir.Wasm.Context.mk program locals.reverse [] cachedDeclarations
        closureCandidates?) fvarId = .ok (.localGet fvarId, supportedActual) := by
    unfold Fir.Wasm.getLocal
    rw [findLocalKind?_reverse_of_names_nodup locals fvarId unique, sourceLocal]
  have actualEq : loweredActual = supportedActual := by
    have rows := Except.ok.inj (localResult.symm.trans supportedLookup)
    exact congrArg Prod.snd rows
  have signature := lowerDecl_code_success_signature isReturn lowered
  obtain ⟨signatureParams, results, signatureParamsResult, resultShape,
      _, _, functionResults⟩ := signature
  have resultsEq : results = #[expected] := by
    rw [sourceResult] at resultShape
    exact resultShape
  refine ⟨locals, supportedActual, expected, ?_, supportedLookup, functionName,
    functionParams, functionLocals, functionBody, ?_, compatible, unique⟩
  · exact addSupportedDeclarationParams?_to_checked program decl known paramsSupported
  · exact functionResults.trans resultsEq

/-- A supported source return resolves in the exact indexed checker context
constructed for its emitted function, and its compiled body checks. -/
theorem lowerDecl_supported_return_checkInstructions
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {fvarId : FVarId} {function : Fir.Wasm.Function} {module : Fir.Wasm.Module}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isReturn : decl.value = .code (.return fvarId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ∃ params actual expected,
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      function.name = decl.name ∧
      function.params = params.reverse.toArray ∧
      function.locals = #[] ∧
      function.body = [.localGet fvarId, .ret] ∧
      function.results = #[expected] ∧
      AbiKind.leanCompatible actual expected = true ∧
      (let checkContext := Fir.Wasm.validationContext module.checkIndex module function
       Fir.Wasm.checkInstructions checkContext (some []) function.body =
         .ok { fallthrough := none, branches := [] }) := by
  obtain ⟨params, actual, expected, paramsResult, sourceLocalResult, functionName, functionParams,
      functionLocals, functionBody, functionResults, compatible, unique⟩ :=
    lowerDecl_supported_return_facts supported member isReturn lowered
  have localFind : Fir.Wasm.findLocalKind? params.reverse fvarId = some actual := by
    unfold Fir.Wasm.getLocal at sourceLocalResult
    cases found : Fir.Wasm.findLocalKind? params.reverse fvarId with
    | none => simp [found] at sourceLocalResult
    | some foundKind =>
        simp [found] at sourceLocalResult
        have kindEq : foundKind = actual := sourceLocalResult
        exact congrArg some kindEq
  have reverseUnique : (params.reverse.map fun entry => entry.fst.name).Nodup := by
    simpa [List.map_reverse] using list_nodup_reverse unique
  let checkContext := Fir.Wasm.validationContext module.checkIndex module function
  have resolved : checkContext.localKind? fvarId = some actual := by
    have rows : function.params ++ function.locals = params.reverse.toArray := by
      rw [functionParams, functionLocals]
      simp
    dsimp [checkContext, Fir.Wasm.validationContext, Fir.Wasm.CheckContext.localKind?]
    rw [rows]
    rw [← Array.foldl_toList]
    rw [List.toList_toArray]
    change (indexLocalKinds params.reverse
      (Std.HashMap.emptyWithCapacity (params.reverse.toArray).size)).get? fvarId.name =
        some actual
    rw [indexLocalKinds_get? params.reverse
      (Std.HashMap.emptyWithCapacity (params.reverse.toArray).size) fvarId reverseUnique]
    simp [localFind]
  have checked := checkInstructions_localGet_ret checkContext fvarId actual expected
    resolved compatible (by change function.results = #[expected]; exact functionResults)
  refine ⟨params, actual, expected, paramsResult, functionName, functionParams,
    functionLocals, functionBody, functionResults, compatible, ?_⟩
  rw [functionBody]
  exact checked

private theorem collectLocals_return_empty (fvarId : FVarId) :
    Fir.Wasm.collectLocals [] (.return fvarId) = .ok [] := by
  simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions,
    Fir.Wasm.applyLocalKindInsertions, Functor.map]
  rfl

private theorem refineNamedCallLocalKinds_return_empty
    (program : ImpureProgram) (fvarId : FVarId) :
    Fir.Wasm.refineNamedCallLocalKinds program [] (.return fvarId) = .ok [] := by
  simp [Fir.Wasm.refineNamedCallLocalKinds,
    Fir.Wasm.collectEffectiveLocalKindUpdates,
    Fir.Wasm.applyEffectiveLocalKindUpdates, Functor.map]
  rfl

/-- Every supported direct return declaration lowers successfully. This closes
the per-declaration success premise for this body form without requiring a
module traversal success theorem. -/
theorem lowerDecl_supported_return_success
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {fvarId : FVarId} {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isReturn : decl.value = .code (.return fvarId)) :
    ∃ function : Fir.Wasm.Function,
      Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
        closureCandidates? decl = .ok (some function) := by
  have declSupported := WasmSupported.supportedDecl_of_mem supported member
  obtain ⟨locals, actual, expected, paramsSupported, sourceLocal, sourceResult,
      compatible⟩ :=
    supportedDecl_return_facts program decl fvarId declSupported isReturn
  have foldSupported : decl.params.toList.foldlM
      (supportedDeclarationParamStep program decl) [] = some locals := by
    unfold addSupportedDeclarationParams? at paramsSupported
    rw [← Array.foldlM_toList] at paramsSupported
    exact paramsSupported
  have known := supportedDeclarationParamFold_known program decl decl.params.toList [] foldSupported
  have unique := supportedDeclarationParamFold_names_nodup program decl
    decl.params.toList [] (by simp) foldSupported
  have paramsChecked := addSupportedDeclarationParams?_to_checked program decl known paramsSupported
  have sourceLocalReverse : Fir.Wasm.findLocalKind? locals.reverse fvarId = some actual := by
    rw [findLocalKind?_reverse_of_names_nodup locals fvarId unique, sourceLocal]
  have sourceLocalGet : Fir.Wasm.getLocal
      (Fir.Wasm.Context.mk program locals.reverse [] cachedDeclarations closureCandidates?)
      fvarId = .ok (.localGet fvarId, actual) := by
    unfold Fir.Wasm.getLocal
    rw [sourceLocalReverse]
  let function : Fir.Wasm.Function := {
    name := decl.name
    params := locals.reverse.toArray
    results := #[expected]
    locals := #[]
    body := [.localGet fvarId, .ret] }
  have bodyCompiled : Fir.Wasm.compileCode
      (Fir.Wasm.Context.mk program locals.reverse [] cachedDeclarations closureCandidates?)
      (.return fvarId) = .ok [.localGet fvarId, .ret] :=
    Fir.Wasm.compileCode_return sourceLocalGet
  refine ⟨function, ?_⟩
  unfold Fir.Wasm.lowerDeclWithClosureCandidates
  rw [isReturn]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  simp only [paramsChecked, collectLocals_return_empty, refineNamedCallLocalKinds_return_empty,
    List.reverse_nil, List.append_nil]
  rw [bodyCompiled]
  simp only [sourceResult]
  rfl

/-- A supported direct-return declaration lowered inside a successful module is
present in the module's actual function table and passes the instruction
checker under that module's production validation context. -/
theorem lower_success_supported_return_checked
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    {decl : LCNF.Decl .impure} {fvarId : FVarId}
    (supported : WasmSupported program)
    (declMember : decl ∈ program.decls)
    (isReturn : decl.value = .code (.return fvarId))
    (success : Fir.Wasm.lower program = .ok module) :
    ∃ function params actual expected,
      Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none decl = .ok (some function) ∧
      function ∈ module.functions ∧
      Fir.Wasm.addDeclarationParams program decl = .ok params ∧
      function.name = decl.name ∧
      function.params = params.reverse.toArray ∧
      function.locals = #[] ∧
      function.body = [.localGet fvarId, .ret] ∧
      function.results = #[expected] ∧
      AbiKind.leanCompatible actual expected = true ∧
      (let checkContext := Fir.Wasm.validationContext module.checkIndex module function
       Fir.Wasm.checkInstructions checkContext (some []) function.body =
         .ok { fallthrough := none, branches := [] }) := by
  obtain ⟨function, declarationLowered⟩ :=
    lowerDecl_supported_return_success (cachedDeclarations :=
      Fir.Wasm.cachedDeclarationNames program) (closureCandidates? := none)
      supported declMember isReturn
  have functionMember := lower_success_emitted_function_member
    success declMember declarationLowered
  obtain ⟨params, actual, expected, paramsChecked, functionName,
      functionParams, functionLocals, functionBody, functionResults,
      compatible, checked⟩ :=
    lowerDecl_supported_return_checkInstructions supported declMember isReturn
      declarationLowered
  exact ⟨function, params, actual, expected, declarationLowered, functionMember,
    paramsChecked, functionName, functionParams, functionLocals, functionBody,
    functionResults, compatible, checked⟩

/-- Shape facts for the remaining front-end guards in `validateFunction`: the
emitted return function has unique physical local IDs and no labels in its
body. -/
private theorem localIds_nodup_of_names_nodup
    (locals : List (FVarId × AbiKind))
    (namesUnique : (locals.map fun entry => entry.fst.name).Nodup) :
    (locals.map fun entry => entry.fst).Nodup := by
  induction locals with
  | nil => simp
  | cons entry rest ih =>
      simp only [List.map_cons, List.nodup_cons] at namesUnique ⊢
      constructor
      · intro idMember
        obtain ⟨row, rowMember, idEq⟩ := List.mem_map.mp idMember
        apply namesUnique.1
        exact List.mem_map.mpr ⟨row, rowMember, congrArg (fun id => id.name) idEq⟩
      · exact ih namesUnique.2

/-- Admission hygiene and the actual local-row constructors establish
duplicate-free physical IDs for every supported code declaration. No emitted
table uniqueness premise is needed from the caller. -/
theorem lowerDecl_supported_code_localIds_nodup
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isCode : decl.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) :
    ((function.params ++ function.locals).map fun entry => entry.fst).toList.Nodup := by
  obtain ⟨params, collected, refined, body, results, paramsOk, collectedOk,
      refinedOk, bodyOk, resultShape, functionName, functionParams,
      functionResults, functionLocals, functionBody⟩ :=
    lowerDecl_code_success_fields isCode lowered
  have declarationSupported := WasmSupported.supportedDecl_of_mem supported member
  simp only [Fir.Wasm.supportedDecl, Bool.and_eq_true] at declarationSupported
  have declarationHygiene := declarationSupported.1
  cases supportedParams : addSupportedDeclarationParams? program decl with
  | none => simp [supportedParams] at declarationSupported
  | some sourceParams =>
      have foldSupported : decl.params.toList.foldlM
          (supportedDeclarationParamStep program decl) [] = some sourceParams := by
        unfold addSupportedDeclarationParams? at supportedParams
        rw [← Array.foldlM_toList] at supportedParams
        exact supportedParams
      have paramsKnown := supportedDeclarationParamFold_known program decl
        decl.params.toList [] foldSupported
      have checkedParams := addSupportedDeclarationParams?_to_checked program decl
        paramsKnown supportedParams
      have paramsEq : params = sourceParams :=
        Except.ok.inj (paramsOk.symm.trans checkedParams)
      have paramsNamesUnique :
          (params.map fun entry => entry.fst.name).Nodup := by
        rw [paramsEq]
        exact supportedDeclarationParamFold_names_nodup program decl
          decl.params.toList [] (by simp) foldSupported
      have refinedNamesUnique :
          (refined.map fun entry => entry.fst.name).Nodup := by
        rw [refineNamedCallLocalKinds_names program collected code refined refinedOk]
        exact collectLocals_names_nodup code collected collectedOk
      have paramsNamesUniqueRev :
          (params.reverse.map fun entry => entry.fst.name).Nodup := by
        simpa [List.map_reverse] using list_nodup_reverse paramsNamesUnique
      have refinedNamesUniqueRev :
          (refined.reverse.map fun entry => entry.fst.name).Nodup := by
        simpa [List.map_reverse] using list_nodup_reverse refinedNamesUnique
      have paramsNamesMem := addDeclarationParams_names_mem program decl params paramsOk
      have refinedNamesMem := refinedLocal_names_mem_codeBinders program code
        collected refined collectedOk refinedOk
      have hygieneNames := Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique
        declarationHygiene
      have sourceBinderNames : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
          (Fir.LeanIR.ImpureHygiene.paramIds decl.params ++
            Fir.LeanIR.ImpureHygiene.codeBinders code) := by
        simpa [Fir.LeanIR.ImpureHygiene.declBinders, isCode] using hygieneNames
      have sourceCross := (List.pairwise_append.mp sourceBinderNames).2.2
      have combinedNamesUnique :
          ((params.reverse.map fun entry => entry.fst.name) ++
            (refined.reverse.map fun entry => entry.fst.name)).Nodup := by
        rw [List.nodup_append]
        refine ⟨paramsNamesUniqueRev, refinedNamesUniqueRev, ?_⟩
        intro paramName paramMember localName localMember same
        have paramMember' : paramName ∈ params.map (fun row => row.fst.name) := by
          simpa using paramMember
        have localMember' : localName ∈ refined.map (fun row => row.fst.name) := by
          simpa using localMember
        obtain ⟨paramRow, paramRowMem, paramNameEq⟩ := List.mem_map.mp paramMember'
        obtain ⟨localRow, localRowMem, localNameEq⟩ := List.mem_map.mp localMember'
        have paramSourceMember := paramsNamesMem paramRow paramRowMem
        have localSourceMember := refinedNamesMem localRow localRowMem
        obtain ⟨paramId, paramIdMem, paramSourceEq⟩ :=
          List.mem_map.mp paramSourceMember
        obtain ⟨localId, localIdMem, localSourceEq⟩ :=
          List.mem_map.mp localSourceMember
        have paramFvarMem : paramId.fvarId ∈
            Fir.LeanIR.ImpureHygiene.paramIds decl.params := by
          change paramId.fvarId ∈ decl.params.toList.map (fun row => row.fvarId)
          exact List.mem_map.mpr ⟨paramId, paramIdMem, rfl⟩
        apply sourceCross paramId.fvarId paramFvarMem localId localIdMem
        calc
          paramId.fvarId.name = paramRow.fst.name := paramSourceEq
          _ = paramName := paramNameEq
          _ = localName := same
          _ = localRow.fst.name := localNameEq.symm
          _ = localId.name := localSourceEq.symm
      have rowsUnique := localIds_nodup_of_names_nodup
        (params.reverse ++ refined.reverse) (by
          simpa [List.map_append] using combinedNamesUnique)
      simpa [functionParams, functionLocals] using rowsUnique

/-- A successful lowering retains the exact effective ABI kind for every
code-body update in its emitted function table, including both compiler and
validator local lookup views. -/
theorem lowerDecl_supported_code_findLocalKind_of_update_mem
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {function : Fir.Wasm.Function}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isCode : decl.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function))
    {fvarId : FVarId} {kind : AbiKind} {updates : List (FVarId × AbiKind)}
    (effectiveOk : Fir.Wasm.collectEffectiveLocalKindUpdates program code = .ok updates)
    (updateMember : (fvarId, kind) ∈ updates) :
    Fir.Wasm.findLocalKind? (function.params.toList ++ function.locals.toList) fvarId =
      some kind := by
  obtain ⟨params, collected, refined, body, results, paramsOk, collectedOk,
      refinedOk, bodyOk, resultShape, functionName, functionParams,
      functionResults, functionLocals, functionBody⟩ :=
    lowerDecl_code_success_fields isCode lowered
  obtain ⟨insertions, rawOk, collectedEq⟩ :=
    collectLocals_success_parts code collected collectedOk
  obtain ⟨actualUpdates, actualEffectiveOk, refinedEq⟩ :=
    refineNamedCallLocalKinds_success_parts program collected code refined refinedOk
  have updatesEq : actualUpdates = updates :=
    Except.ok.inj (actualEffectiveOk.symm.trans effectiveOk)
  subst actualUpdates
  have declarationSupported := WasmSupported.supportedDecl_of_mem supported member
  have declarationHygiene : Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
    exact Fir.Wasm.supportedDecl_declHygienic declarationSupported
  have hygieneNames := Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique
    declarationHygiene
  have sourceBinderNames : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
      (Fir.LeanIR.ImpureHygiene.paramIds decl.params ++
        Fir.LeanIR.ImpureHygiene.codeBinders code) := by
    simpa [Fir.LeanIR.ImpureHygiene.declBinders, isCode] using hygieneNames
  have codeHygiene : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
      (Fir.LeanIR.ImpureHygiene.codeBinders code) :=
    Fir.LeanIR.ImpureHygiene.BinderNamesUnique.right_of_append sourceBinderNames
  have refinedNames := refineNamedCallLocalKinds_names program collected code refined refinedOk
  have refinedUnique : (refined.map fun row => row.fst.name).Nodup := by
    rw [refinedNames]
    exact collectLocals_names_nodup code collected collectedOk
  have lookupRefinedRows : Fir.Wasm.findLocalKind? refined fvarId = some kind := by
    rw [← refinedEq, ← collectedEq]
    exact Fir.Wasm.findLocalKind?_of_collected_effective_mem
      program code [] insertions updates rawOk effectiveOk codeHygiene fvarId kind
      updateMember
  have lookupRefinedReverse :=
    findLocalKind?_reverse_of_names_nodup refined fvarId refinedUnique
  have paramsNamesMem := addDeclarationParams_names_mem program decl params paramsOk
  have sourceCross := (List.pairwise_append.mp sourceBinderNames).2.2
  have paramsAvoidQuery : ∀ row ∈ params, row.fst.name ≠ fvarId.name := by
    intro row rowMember sameName
    have sourceParamName := paramsNamesMem row rowMember
    obtain ⟨param, paramMember, paramNameEq⟩ := List.mem_map.mp sourceParamName
    have paramFvarMember : param.fvarId ∈
        Fir.LeanIR.ImpureHygiene.paramIds decl.params := by
      change param.fvarId ∈ decl.params.toList.map (fun item => item.fvarId)
      exact List.mem_map.mpr ⟨param, paramMember, rfl⟩
    have codeMember : fvarId ∈ Fir.LeanIR.ImpureHygiene.codeBinders code := by
      have updateIdMember : fvarId ∈ updates.map Prod.fst :=
        List.mem_map.mpr ⟨(fvarId, kind), updateMember, rfl⟩
      have updateRawSublist := Fir.Wasm.collectEffectiveLocalKindUpdates_names_sublist
        program code insertions updates rawOk effectiveOk
      have rawCodeSublist :=
        Fir.Wasm.collectLocalKindInsertions_names_sublist code insertions rawOk
      exact (updateRawSublist.trans rawCodeSublist).mem updateIdMember
    exact sourceCross param.fvarId paramFvarMember fvarId codeMember
      (paramNameEq.trans sameName)
  have reverseParamsAvoidQuery : ∀ row ∈ params.reverse,
      row.fst.name ≠ fvarId.name := by
    intro row rowMember
    apply paramsAvoidQuery row
    simpa using rowMember
  have lookupParams : Fir.Wasm.findLocalKind? params.reverse fvarId = none :=
    findLocalKind?_none_of_names_differ params.reverse fvarId reverseParamsAvoidQuery
  have compilerLookup : Fir.Wasm.findLocalKind?
      (params.reverse ++ refined.reverse) fvarId = some kind := by
    rw [findLocalKind?_append, lookupParams]
    rw [lookupRefinedReverse]
    exact lookupRefinedRows
  have functionRows : function.params.toList ++ function.locals.toList =
      params.reverse ++ refined.reverse := by
    simp [functionParams, functionLocals]
  simpa [functionRows] using compilerLookup

/-- Validate a supported scalar-literal chain from the actual declaration
lowering result. The generated function body linkage and physical local-ID
uniqueness both come from the production compiler and source hygiene. -/
theorem validateFunction_loweredScalarLiteralLetChain
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {function : Fir.Wasm.Function} {module : Fir.Wasm.Module}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    {actual result : AbiKind}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function))
    (returnLocalCompiled : Fir.Wasm.getLocal
      (Fir.Wasm.Context.mk program
        (function.params.toList ++ function.locals.toList) []
        cachedDeclarations closureCandidates?) returnId =
          .ok (.localGet returnId, actual))
    (returnResolved :
      (Fir.Wasm.validationContext module.checkIndex module function).localKind?
        returnId = some actual)
    (returnCompatible : actual.leanCompatible result = true)
    (functionResult : function.results = #[result])
    (literalPremise : ∀ decl, decl ∈ lets →
      ∃ literal kind valueInstructions,
        decl.value = .lit literal ∧
        Fir.Wasm.letValueKind decl = .ok kind ∧
        kind.isScalar = true ∧
        Fir.Wasm.compileLetValue
          (Fir.Wasm.Context.mk program
            (function.params.toList ++ function.locals.toList) []
            cachedDeclarations closureCandidates?) decl = .ok valueInstructions ∧
        (Fir.Wasm.validationContext module.checkIndex module function).localKind?
          decl.fvarId = some kind) :
    Fir.Wasm.validateFunction module function = .ok () := by
  obtain ⟨params, collected, refined, body, results, paramsOk, collectedOk,
      refinedOk, bodyOk, resultShape, functionName, functionParams,
      functionResults, functionLocals, functionBody⟩ :=
    lowerDecl_code_success_fields (code := scalarLiteralLetChainCode lets returnId)
      isChain lowered
  have localsUnique := lowerDecl_supported_code_localIds_nodup
    supported member isChain lowered
  have functionRows : function.params.toList ++ function.locals.toList =
      params.reverse ++ refined.reverse := by
    simp [functionParams, functionLocals]
  let compileContext := Fir.Wasm.Context.mk program
    (function.params.toList ++ function.locals.toList) []
    cachedDeclarations closureCandidates?
  have bodyCompiled : Fir.Wasm.compileCode compileContext
      (scalarLiteralLetChainCode lets returnId) = .ok function.body := by
    simpa [compileContext, functionRows, functionBody] using bodyOk
  exact validateFunction_scalarLiteralLetChain localsUnique bodyCompiled
    returnLocalCompiled returnResolved returnCompatible functionResult literalPremise

/-- Derive checker-context local lookups for every scalar-chain binder from
the actual compiler local table and effective local-update traversal. The
return checker lookup is also identified with the successful compiler lookup
through the same emitted table. -/
theorem validateFunction_loweredScalarLiteralLetChain_fromTables
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {function : Fir.Wasm.Function} {module : Fir.Wasm.Module}
    {lets : List (LCNF.LetDecl .impure)} {returnId : FVarId}
    {actual result : AbiKind}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (member : decl ∈ program.decls)
    (isChain : decl.value = .code (scalarLiteralLetChainCode lets returnId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function))
    (returnLocalCompiled : Fir.Wasm.getLocal
      (Fir.Wasm.Context.mk program
        (function.params.toList ++ function.locals.toList) []
        cachedDeclarations closureCandidates?) returnId =
          .ok (.localGet returnId, actual))
    (returnCompatible : actual.leanCompatible result = true)
    (functionResult : function.results = #[result])
    (literalFacts : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind valueInstructions,
        sourceDecl.value = .lit literal ∧
        Fir.Wasm.letValueKind sourceDecl = .ok kind ∧
        kind.isScalar = true ∧
        Fir.Wasm.compileLetValue
          (Fir.Wasm.Context.mk program
            (function.params.toList ++ function.locals.toList) []
            cachedDeclarations closureCandidates?) sourceDecl = .ok valueInstructions) :
    Fir.Wasm.validateFunction module function = .ok () := by
  obtain ⟨params, collected, refined, body, results, paramsOk, collectedOk,
      refinedOk, bodyOk, resultShape, functionName, functionParams,
      functionResults, functionLocals, functionBody⟩ :=
    lowerDecl_code_success_fields (code := scalarLiteralLetChainCode lets returnId)
      isChain lowered
  have localsUnique := lowerDecl_supported_code_localIds_nodup
    supported member isChain lowered
  have idsUnique : (((function.params ++ function.locals).toList).map Prod.fst).Nodup := by
    simpa [Array.toList_map] using localsUnique
  have tableNamesUnique :
      (((function.params ++ function.locals).toList).map
        fun row => row.fst.name).Nodup := by
    simpa [List.map_map, Function.comp_def] using
      fvarNames_nodup_of_nodup ((function.params ++ function.locals).toList.map Prod.fst)
        idsUnique
  let compileContext := Fir.Wasm.Context.mk program
    (function.params.toList ++ function.locals.toList) []
    cachedDeclarations closureCandidates?
  let checkContext := Fir.Wasm.validationContext module.checkIndex module function
  have functionRows : function.params.toList ++ function.locals.toList =
      params.reverse ++ refined.reverse := by
    simp [functionParams, functionLocals]
  have returnFind : Fir.Wasm.findLocalKind?
      (function.params.toList ++ function.locals.toList) returnId = some actual := by
    cases found : Fir.Wasm.findLocalKind?
        (function.params.toList ++ function.locals.toList) returnId with
    | none => simp [Fir.Wasm.getLocal, found] at returnLocalCompiled
    | some foundKind =>
        have kindEq : foundKind = actual := by
          have compiledEq := returnLocalCompiled
          simp [Fir.Wasm.getLocal, found] at compiledEq
          exact compiledEq
        exact congrArg some kindEq
  have returnResolved : checkContext.localKind? returnId = some actual := by
    rw [validationContext_localKind?_eq_findLocalKind? module function returnId tableNamesUnique]
    simpa [Array.toList_append] using returnFind
  have literalKinds : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind,
        sourceDecl.value = .lit literal ∧
        Fir.Wasm.letValueKind sourceDecl = .ok kind := by
    intro sourceDecl sourceMember
    obtain ⟨literal, kind, _valueInstructions, value, kindOk, _scalar, _compiled⟩ :=
      literalFacts sourceDecl sourceMember
    exact ⟨literal, kind, value, kindOk⟩
  obtain ⟨updates, effectiveOk, updatesMember⟩ :=
    collectEffectiveLocalKindUpdates_scalarLiteralLetChain program lets returnId literalKinds
  have literalPremise : ∀ sourceDecl, sourceDecl ∈ lets →
      ∃ literal kind valueInstructions,
        sourceDecl.value = .lit literal ∧
        Fir.Wasm.letValueKind sourceDecl = .ok kind ∧
        kind.isScalar = true ∧
        Fir.Wasm.compileLetValue compileContext sourceDecl = .ok valueInstructions ∧
        checkContext.localKind? sourceDecl.fvarId = some kind := by
    intro sourceDecl sourceMember
    obtain ⟨literal, kind, valueInstructions, value, kindOk, scalar, valueCompiled⟩ :=
      literalFacts sourceDecl sourceMember
    obtain ⟨updateLiteral, updateKind, updateValue, updateKindOk, updateMember⟩ :=
      updatesMember sourceDecl sourceMember
    have kindEq : updateKind = kind := Except.ok.inj (updateKindOk.symm.trans kindOk)
    subst updateKind
    have compilerLookup := lowerDecl_supported_code_findLocalKind_of_update_mem
      supported member isChain lowered effectiveOk updateMember
    have checkerLookup : checkContext.localKind? sourceDecl.fvarId = some kind := by
      rw [validationContext_localKind?_eq_findLocalKind? module function
        sourceDecl.fvarId tableNamesUnique]
      simpa [Array.toList_append] using compilerLookup
    exact ⟨literal, kind, valueInstructions, value, kindOk, scalar,
      by simpa [compileContext] using valueCompiled, checkerLookup⟩
  have bodyCompiled : Fir.Wasm.compileCode compileContext
      (scalarLiteralLetChainCode lets returnId) = .ok function.body := by
    simpa [compileContext, functionRows, functionBody] using bodyOk
  have compileReturn : Fir.Wasm.getLocal compileContext returnId =
      .ok (.localGet returnId, actual) := by
    simpa [compileContext] using returnLocalCompiled
  exact validateFunction_scalarLiteralLetChain localsUnique bodyCompiled
    compileReturn returnResolved returnCompatible functionResult literalPremise

private theorem return_validation
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {fvarId : FVarId}
    {function : Fir.Wasm.Function} {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (declMember : decl ∈ program.decls)
    (isReturn : decl.value = .code (.return fvarId))
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function)) (module : Fir.Wasm.Module) :
    ((function.params ++ function.locals).map fun entry => entry.fst).toList.Nodup ∧
    Fir.Wasm.collectLabels function.body = [] ∧
    Fir.Wasm.validateFunction module function = .ok () := by
  obtain ⟨params, _, _, paramsChecked, _, functionParams, functionLocals, functionBody,
      _, _, checked⟩ :=
    lowerDecl_supported_return_checkInstructions (module := module) supported declMember
      isReturn lowered
  have declSupported := WasmSupported.supportedDecl_of_mem supported declMember
  obtain ⟨locals, _localKind, _resultKind, paramsSupported, _sourceLocal,
      _sourceResult, _compatible⟩ :=
    supportedDecl_return_facts program decl fvarId declSupported isReturn
  have foldSupported : decl.params.toList.foldlM
      (supportedDeclarationParamStep program decl) [] = some locals := by
    unfold addSupportedDeclarationParams? at paramsSupported
    rw [← Array.foldlM_toList] at paramsSupported
    exact paramsSupported
  have known := supportedDeclarationParamFold_known program decl decl.params.toList [] foldSupported
  have sourceParamsChecked := addSupportedDeclarationParams?_to_checked
    program decl known paramsSupported
  have paramsEq : params = locals :=
    Except.ok.inj (paramsChecked.symm.trans sourceParamsChecked)
  have unique := supportedDeclarationParamFold_names_nodup program decl
    decl.params.toList [] (by simp) foldSupported
  have reverseUnique : (params.reverse.map fun entry => entry.fst.name).Nodup := by
    rw [paramsEq]
    simpa [List.map_reverse] using list_nodup_reverse unique
  have functionIdsUnique := localIds_nodup_of_names_nodup params.reverse reverseUnique
  have functionLocalIdsUnique :
      ((function.params ++ function.locals).map fun entry => entry.fst).toList.Nodup := by
    simpa [functionParams, functionLocals, List.toList_toArray] using functionIdsUnique
  have noLabels : Fir.Wasm.collectLabels function.body = [] := by
    rw [functionBody]
    simp [Fir.Wasm.collectLabels, Fir.Wasm.collectLabelsInstruction]
  refine ⟨functionLocalIdsUnique, noLabels, ?_⟩
  exact validateFunction_ok_of_nodup module function functionLocalIdsUnique
    (by simp [noLabels]) _ checked rfl (by intro actual h; cases h)

/-- A supported direct return produces a function accepted by the production
validator in any surrounding module. No success of module lowering or
validation is required. -/
theorem lowerDecl_supported_return_validated
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {fvarId : FVarId}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    (supported : WasmSupported program) (declMember : decl ∈ program.decls)
    (isReturn : decl.value = .code (.return fvarId)) :
    ∃ function, Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some function) ∧
      ∀ module, Fir.Wasm.validateFunction module function = .ok () := by
  obtain ⟨function, lowered⟩ :=
    lowerDecl_supported_return_success (cachedDeclarations := cachedDeclarations)
      (closureCandidates? := closureCandidates?) supported declMember isReturn
  exact ⟨function, lowered, fun module =>
    (return_validation supported declMember isReturn lowered module).2.2⟩

theorem lower_success_supported_return_validator_shape
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    {decl : LCNF.Decl .impure} {fvarId : FVarId}
    (supported : WasmSupported program)
    (declMember : decl ∈ program.decls)
    (isReturn : decl.value = .code (.return fvarId))
    (success : Fir.Wasm.lower program = .ok module) :
    ∃ function,
      Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none decl = .ok (some function) ∧
      function ∈ module.functions ∧
      ((function.params ++ function.locals).map fun entry => entry.fst).toList.Nodup ∧
      (Fir.Wasm.collectLabels function.body).Nodup ∧
      Fir.Wasm.collectLabels function.body = [] := by
  obtain ⟨function, lowered, _⟩ :=
    lowerDecl_supported_return_validated (cachedDeclarations := cachedDeclarationNames program)
      (closureCandidates? := none) supported declMember isReturn
  obtain ⟨unique, labels, _⟩ := return_validation supported declMember isReturn lowered module
  exact ⟨function, lowered, lower_success_emitted_function_member success declMember lowered,
    unique, by simp [labels], labels⟩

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
