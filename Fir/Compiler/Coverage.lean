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

end Fir.Compiler.Coverage
