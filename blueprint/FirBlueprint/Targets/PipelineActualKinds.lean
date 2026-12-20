import FirTalos.ConcreteFinalLcnfTyping
import FirTalos.ConcreteResidualLocalAlignment
import FirBlueprint.Targets.ReturnSupport
import FirBlueprint.Targets.ReturnKindAt
import FirBlueprint.Targets.ReturnParameterKinds

/-!
# Entry and operand kinds

Validation and lowering choose the same local for each source parameter.
The general argument lemma also covers arbitrary contexts where every
supplied variable resolves to an object-like local.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem constructorArgsCompiled_objectLike
    {context : Fir.Wasm.Context}
    {args : List (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    {kinds : List AbiKind}
    (compiled : ConstructorArgsCompiled context args code kinds)
    (allFVar : ∀ arg ∈ args, ∃ id, arg = .fvar id)
    (localObj : ∀ id k, .fvar id ∈ args →
      getLocal context id = .ok (.localGet id, k) → k.isObjectLike = true) :
    ∀ k ∈ kinds, k.isObjectLike = true := by
  induction compiled with
  | nil =>
      intro k hk
      cases hk
  | erased _ _ =>
      exfalso
      obtain ⟨id, hEq⟩ := allFVar .erased List.mem_cons_self
      cases hEq
  | fvar headLocal _ ih =>
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hTail
      · exact localObj _ _ List.mem_cons_self (by simp [getLocal, headLocal])
      · exact ih
          (fun arg hMem => allFVar arg (List.mem_cons_of_mem _ hMem))
          (fun id k' hMem hGet => localObj id k' (List.mem_cons_of_mem _ hMem) hGet)
          k hTail

/-- Every kind emitted by `compileArgs` is object-like when every actual
argument is an `.fvar` whose `getLocal` lookup in `context` yields an
object-like ABI kind. -/
theorem projection_argument_objects
    {context : Fir.Wasm.Context}
    {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    {kinds : Array AbiKind}
    (compiled : compileArgs context args = .ok (code, kinds))
    (allFVar : ∀ arg ∈ args.toList, ∃ id, arg = .fvar id)
    (localObj : ∀ id k, .fvar id ∈ args.toList →
      getLocal context id = .ok (.localGet id, k) → k.isObjectLike = true) :
    ∀ k ∈ kinds.toList, k.isObjectLike = true :=
  constructorArgsCompiled_objectLike
    (ConstructorArgsCompiled.ofCompileArgs compiled) allFVar localObj

variable {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
  {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
  {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- Each entry lookup validated against the source parameter list has
the same kind in the generated function, including mixed parameters. -/
theorem validated_entry_locals
    {body : LCNF.Code .impure} {locals : LocalKinds}
    (spec : ConcreteSupportedFunction program context body sm sf module hosts)
    (added : addSupportedDeclarationParams? program spec.sourceDeclaration = some locals) :
    ConcreteStructuredValidationLocalsAgree context locals := by
  obtain ⟨row⟩ := spec.loweredInternalDeclaration
  have params : row.paramLocals = locals :=
    Except.ok.inj (row.paramsAdded.symm.trans (addSupportedDeclarationParams?_lowered added))
  have bindings : sf.params.toList = locals.reverse := by
    simpa [params] using congrArg Array.toList (congrArg Fir.Wasm.Function.params row.sourceFunctionEq)
  intro id kind found
  have reversed := findLocalKind?_reverse_eq_some (addSupportedDeclarationParams?_namesNodup added) found
  rw [← bindings] at reversed
  unfold getLocal
  rw [spec.localKindsExact]
  unfold functionBindings
  rw [findLocalKind?_append_eq_some reversed]

/-- Every entry parameter of a `ConcreteSupportedFunction` resolves in the
function's exact compiler context to `.localGet param.fvarId` at the ABI kind
selected by `declarationParameterKinds?`. -/
theorem entry_parameter_getLocal
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {paramKinds : Array AbiKind}
    {i : Nat}
    {param : LCNF.Param .impure}
    {kind : AbiKind}
    (spec : ConcreteSupportedFunction program context body sm sf target hosts)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some paramKinds)
    (paramAt : spec.sourceDeclaration.params[i]? = some param)
    (kindAt : paramKinds[i]? = some kind) :
    getLocal context param.fvarId = .ok (.localGet param.fvarId, kind) := by
  have checked := supportedDecl_of_lowerSupported spec.lowered spec.sourceDeclarationFound
  obtain ⟨locals, added, _⟩ := supported_validation_focus checked spec.sourceDeclarationBody
  apply validated_entry_locals spec added
  rw [validated_semantic_parameters added known]
  apply parameter_kind_at_index _ paramAt kindAt
  have distinct := declarationParameterNamesNodup (supported_parameter_ids checked)
  rwa [List.Nodup, List.pairwise_map] at distinct

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
