import FirBlueprint.Targets.CallArgumentGap
import FirBlueprint.Targets.PapVoidCompile
import FirBlueprint.Targets.InputStable
import FirBlueprint.Targets.EvaluatedArguments
import FirBlueprint.Targets.PipelineFresh
import FirBlueprint.Targets.PipelineOperands
import FirBlueprint.Targets.PipelineValues
import FirBlueprint.Targets.PipelineValidateArgs
import FirBlueprint.Targets.ReturnParameterKinds
import FirBlueprint.Targets.PipelineDirect
import FirBlueprint.Targets.PipelineActualKinds
import FirBlueprint.Targets.PipelineABI
import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.ApplyPrefixABI
import FirBlueprint.Targets.ApplyProjectionABI

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The entry locals agree with the compiler. Before the binding the
fixed arguments have a row of kinds. After the binding the supplied row
has exactly the kinds emitted by argument compilation. Intermediate
count edits introduce no variables. -/
theorem validated_call_arguments
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {inputKinds : Array AbiKind} {papKind : AbiKind}
    {pap decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {steps : List (Bool × Nat)} {name : Name}
    {fixed args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {kinds : Array AbiKind}
    (spec : ConcreteSupportedFunction program context
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) sm sf module hosts)
    (producer : pap.value = .pap name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds)
    (slot : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
    (compiled : compileArgs context args = .ok (code, kinds)) :
    let locals := semanticParameterLocalKinds spec.sourceDeclaration.params.toList inputKinds.toList
    ConcreteStructuredValidationLocalsAgree context locals ∧
    (∃ raw, fixed.mapM (supportedArgKind? locals) = some raw) ∧
    args.mapM (supportedArgKind? (insertLocal locals pap.fvarId papKind)) = some kinds := by
  obtain ⟨locals, kind, _, added, valid, fixedSupported, supported⟩ :=
    supported_pap_rcPrefix_closureCall spec.programSupported
      spec.sourceDeclarationFound spec.sourceDeclarationBody producer call
  obtain ⟨checked, found⟩ := supportedClosureCall_mapM_supportedArgKind? supported
  have entry : ConcreteStructuredValidationLocalsAgree context locals := validated_entry_locals spec added
  have binding := spec.residualLocalAlignment.letHead (supportedLetDeclKind?_effectiveLetValueKind valid)
  have aligned : ConcreteStructuredValidationLocalsAgree context (insertLocal locals pap.fvarId kind) :=
    ConcreteStructuredValidationLocalsAgree.insert entry binding
  obtain ⟨_, same⟩ := ConcreteStructuredValidationLocalsAgree.compileArgs_of_supported aligned found
  cases (Prod.mk.inj (Except.ok.inj (same.symm.trans compiled))).2
  rw [← validated_semantic_parameters added known,
      (Prod.mk.inj (Except.ok.inj (slot.symm.trans binding))).2]
  exact ⟨entry, supportedPartialApply_mapM_supportedArgKind? fixedSupported, found⟩

/-- The compiler records exactly the source operand kinds when a void
parameter receives an erased argument. Only the normalized row needs
to compile to the same instructions. -/
theorem validated_capture_kinds
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {fixed : Array (LCNF.Arg .impure)} {locals : LocalKinds}
    {argCode : List Fir.Wasm.Instruction} {fields : Array AbiKind}
    (aligned : ConcreteStructuredValidationLocalsAgree context locals)
    (found : ∃ raw, fixed.mapM (supportedArgKind? locals) = some raw)
    (erased : ∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → supportedArgKind? locals pair.2 = some .erased)
    (compiled : compilePartialArguments context target fixed = .ok (argCode, fields))
    (fits : fixed.size ≤ target.params.size) :
    fixed.mapM (supportedArgKind? locals) = some fields := by
  obtain ⟨raw, classified⟩ := found
  let ps := (target.params.extract 0 fixed.size).toList
  have len : ps.length = fixed.toList.length := by simp [ps, fits]
  have normalized :
      (normalizePapArgs ps fixed.toList).toArray.mapM (supportedArgKind? locals) =
        some raw := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray,
      mapM_normalizePapArgs (supportedArgKind? locals) len erased]
    rwa [Array.mapM_eq_mapM_toList] at classified
  obtain ⟨_, emitted⟩ := aligned.compileArgs_of_supported normalized
  have same := Except.ok.inj (emitted.symm.trans (normalized_compile_args compiled fits))
  rw [← (Prod.mk.inj same).2]
  exact classified

/-- A successful read has the kind selected by source validation.
The environment may omit unused variables. -/
theorem validated_argument_value
    {env : Env} {locals : LocalKinds} {arg : LCNF.Arg .impure}
    {kind : AbiKind} {value : Value}
    (typed : SemanticEnvAtLocalKinds locals env)
    (supported : supportedArgKind? locals arg = some kind)
    (read : evalArg env arg = .ok value) :
    SemanticValueAtAbi kind value := by
  cases arg with
  | erased =>
    cases supported
    cases read
    exact .erased
  | fvar id =>
    simp only [evalArg] at read
    split at read
    · rename_i found
      cases read
      exact typed.binding supported found
    · contradiction
  | type _ h => cases h

/-- A variable in a void position is allowed when its source binding
has erased kind. Merely compiling the operand to zero would not
suffice to identify the value stored by the source interpreter. -/
theorem validated_void_captures
    {env : Env} {locals : LocalKinds} {target : LCNF.Decl .impure}
    {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    (typed : SemanticEnvAtLocalKinds locals env)
    (evaluated : evalArgs env fixed = .ok captures)
    (erased : ∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → supportedArgKind? locals pair.2 = some .erased) :
    ∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased := by
  intro pair member void
  obtain ⟨value, read⟩ := evalArg_mem_of_evalArgs_ok evaluated (List.of_mem_zip member).2
  cases validated_argument_value typed (erased pair member void) read
  exact read

/-- Source conditions at the actual capture count. An operand in a void
slot must have erased kind before the closure is bound. A precise
object receiver must agree with the fixed operand's kind. The
supplied row refines the following interval after the binding.

The lookups are conditional here. Validation and lowering establish
their success in a supported caller. This condition alone does not
establish support. -/
def CallRowFits (program : Fir.LeanIR.ImpureProgram) (entry target : LCNF.Decl .impure)
    (binder : FVarId) (inputs : Array AbiKind) (fixed args : Array (LCNF.Arg .impure)) : Prop :=
  let locals := semanticParameterLocalKinds entry.params.toList inputs.toList
  (∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
    checkedAbiKind? pair.1.type = .ok none → supportedArgKind? locals pair.2 = some .erased) ∧
  ∀ params row,
    declarationParameterKinds? program target = some params →
    args.mapM (supportedArgKind? (insertLocal locals binder .tobject)) = some row →
    (∀ fields, fixed.mapM (supportedArgKind? locals) = some fields →
      ¬ ArgumentGap fields (params.extract 0 fixed.size)) ∧
    kindsRefine row (params.extract fixed.size (fixed.size + args.size)) = true

private theorem objectRow
    {ps : Array (LCNF.Param .impure)} {inputs kinds : Array AbiKind} {x : FVarId}
    {args : Array (LCNF.Arg .impure)}
    (allVars : ∀ a ∈ args, ∃ y, a = .fvar y)
    (objects : ∀ kind ∈ inputs.toList, kind = .tobject)
    (row : args.mapM (supportedArgKind?
      (insertLocal (semanticParameterLocalKinds ps.toList inputs.toList) x .tobject)) =
      some kinds) :
    kinds.size = args.size ∧ ∀ k ∈ kinds.toList, k.isObjectLike = true := by
  let f := supportedArgKind? (insertLocal
    (semanticParameterLocalKinds ps.toList inputs.toList) x .tobject)
  change args.mapM f = some kinds at row
  rw [Array.mapM_eq_mapM_toList] at row
  cases result : args.toList.mapM f with
  | none => simp [result] at row
  | some ks =>
    have eq : ks.toArray = kinds := by simpa [result] using row
    subst kinds
    obtain ⟨same, paired⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp result)
    refine ⟨by simpa using same.symm, ?_⟩
    rw [List.toList_toArray]
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    have lt : i < args.toList.length := by rwa [same]
    have atIndex := paired i lt hi
    simp only [List.get_eq_getElem] at atIndex
    obtain ⟨id, named⟩ := allVars _ (Array.mem_toList_iff.mp (List.getElem_mem lt))
    rw [named] at atIndex
    simp only [f, supportedArgKind?, Fir.Wasm.findLocalKind?_insertLocal] at atIndex
    split at atIndex
    · rw [← Option.some.inj atIndex]
      rfl
    · obtain ⟨j, _, _, _, selected⟩ := findLocalKind?_semanticParameterLocalKinds_inv atIndex
      rw [objects _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? selected))]
      rfl

/-- When inputs and reached parameters are general objects, supplying
variables suffices. No restriction is placed on the unused tail. -/
theorem object_call_row_fits
    {program : Fir.LeanIR.ImpureProgram} {entry target : LCNF.Decl .impure}
    {inputs : Array AbiKind} {binder : FVarId} {fixed args : Array (LCNF.Arg .impure)}
    (targetKinds : ∀ p ∈ target.params.extract 0 (fixed.size + args.size),
      declarationParamKind? program target p = some .tobject)
    (allVars : ∀ a ∈ args, ∃ y, a = .fvar y)
    (objects : ∀ kind ∈ inputs.toList, kind = .tobject)
    (fits : fixed.size + args.size ≤ target.params.size) :
    CallRowFits program entry target binder inputs fixed args := by
  unfold CallRowFits
  intro locals
  constructor
  · apply value_prefix_void_vacuous (fun a => supportedArgKind? locals a = some .erased) fixed
    intro p hp
    obtain ⟨i, h, rfl⟩ := Array.mem_extract_iff_getElem.mp hp
    have found := targetKinds _ (Array.mem_extract_iff_getElem.mpr ⟨i, by omega, rfl⟩)
    unfold declarationParamKind? at found
    split at found
    · cases found
    · exact ⟨_, by assumption⟩
    · cases found
  intro params row expected supplied
  obtain ⟨len, kinds⟩ := objectRow allVars objects supplied
  have arity := declarationParameterKinds?_size_of_some expected
  constructor
  · intro fields _
    apply no_argument_gap_of_tobject
    exact fun k hk _ => object_parameter_slice expected targetKinds (by omega) k hk
  rw [← len]
  exact homogeneous_slice_refines (object_parameter_slice expected targetKinds (by omega)) kinds
    (by omega)

private theorem related_inputs_bound
    {program : Fir.LeanIR.ImpureProgram} {entry : LCNF.Decl .impure}
    {inputKinds : Array AbiKind} {actuals : Array Value} {inputs : List Wasm.Value}
    {witness : RefinementWitness}
    (known : declarationParameterKinds? program entry = some inputKinds)
    (related : ConstructorArgumentsRelated witness inputKinds.toList inputs.reverse actuals.toList) :
    ∃ env, bindParams entry.params actuals = .ok env := by
  have count : actuals.size = inputKinds.size := by simpa using related.semanticLength
  simp [bindParams, count.trans (declarationParameterKinds?_size_of_some known)]

/-- For a generated PAP and one nonempty argument row, recover the
compiled instructions and operand evaluations from the supported caller.
The supplied arguments can be evaluated after binding any receiver. Only
the invocation using that receiver determines its actual location.
Both underapplication and saturation use the same parameter interval.
No result or body shape of the callback is needed. -/
theorem object_call_operands_at
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {k : LCNF.Code .impure}
    {steps : List (Bool × Nat)} {w : RefinementWitness} {callKind : AbiKind}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    (spec : ConcreteSupportedFunction program context
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) sm sf module hosts)
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok callKind)
    (targetFound : context.program.findDecl? target.name = some target)
    (nonempty : args.isEmpty = false)
    (typed : CallRowFits context.program spec.sourceDeclaration target pap.fvarId inputKinds fixed args)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds)
    (inputsRelated : ConstructorArgumentsRelated w
      inputKinds.toList inputs.reverse actuals.toList) :
    ∃ env captures fixedCode fields newCode newKinds params,
      bindParams spec.sourceDeclaration.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      (∀ v, ∃ values, evalArgs (bind env pap.fvarId v) args = .ok values) ∧
      compilePartialArguments context target fixed = .ok (fixedCode, fields) ∧
      compileArgs context args = .ok (newCode, newKinds) ∧
      declarationParameterKinds? context.program target = some params ∧
      (∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
        checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased) ∧
      kindsRefine fields (params.extract 0 fields.size) = true ∧
      kindsRefine newKinds (params.extract captures.size (captures.size + newKinds.size)) = true ∧
      fields.size = fixed.size := by
  obtain ⟨env, bound⟩ := related_inputs_bound known inputsRelated
  have fresh := pipeline_entry_pap_fresh spec bound
  obtain ⟨fixedCode, fields, newCode, newKinds, papSlot, fixedCompiled, _, newCompiled, fits⟩ :=
    projection_compiled_operands spec producer targetFound call nonempty papType callType
  obtain ⟨params, _, parameters, _⟩ := papParameters_of_partial fixedCompiled
  obtain ⟨width, compatible⟩ := partial_prefix_compatible fixedCompiled parameters
  have typedEnv := (semanticValuesAtAbi_of_constructorArgumentsRelated inputsRelated).semanticEnv_of_bindParams
    (by simpa using (declarationParameterKinds?_size_of_some known).symm) bound
  obtain ⟨entry, fixedFound, sourceRow⟩ :=
    validated_call_arguments spec producer call known papSlot newCompiled
  have boundLocals := LocalsBound.of_bindParams bound inputKinds
  obtain ⟨captures, evaluated⟩ := fixedFound.elim fun _ h => boundLocals.evalArgs h
  have supplied := fun v => (boundLocals.insert pap.fvarId .tobject v).evalArgs sourceRow
  have fixedRow := validated_capture_kinds entry fixedFound typed.1 fixedCompiled fits.le
  obtain ⟨noGap, refines⟩ := typed.2 params newKinds parameters sourceRow
  have precise := noGap fields fixedRow
  rw [← width] at precise
  rw [← evalArgs_size_of_ok evaluated, ← compileArgs_size_of_ok newCompiled] at refines
  exact ⟨env, captures, fixedCode, fields, newCode, newKinds, params, bound, fresh,
    evaluated, supplied, fixedCompiled, newCompiled, parameters,
    validated_void_captures typedEnv evaluated typed.1,
    (kindsRefine_iff_no_argument_gap compatible).mpr precise, refines, width⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
