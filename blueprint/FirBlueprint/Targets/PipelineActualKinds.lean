import FirTalos.ConcreteFinalLcnfTyping
import FirTalos.ConcreteResidualLocalAlignment

/-!
# Pipeline actual-argument ABI kinds

Derives object-like actual argument kinds from `compileArgs` when every actual
argument is an `.fvar` resolving to an object-like local in `context`, and
discharges that `getLocal` premise for real `ConcreteSupportedFunction` entry
parameters (with all-`.tobject` `declarationParameterKinds?`) and an optional
fresh `pap` closure binding.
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

private theorem findLocalKind?_eq_some_of_nodup_mem
    {locals : LocalKinds}
    {query bound : FVarId}
    {kind : AbiKind}
    (unique : (locals.map (·.fst.name)).Nodup)
    (member : (bound, kind) ∈ locals)
    (names : bound.name = query.name) :
    findLocalKind? locals query = some kind := by
  induction locals with
  | nil => cases member
  | cons entry rest ih =>
      obtain ⟨candidate, candidateKind⟩ := entry
      simp only [List.map_cons, List.nodup_cons] at unique
      rcases unique with ⟨candidateFresh, restUnique⟩
      rcases List.mem_cons.mp member with selected | member
      · cases selected
        simp [findLocalKind?, names]
      · have different : candidate.name ≠ query.name := by
          intro same
          apply candidateFresh
          exact List.mem_map.mpr ⟨(bound, kind), member, by simp [names, same]⟩
        simp [findLocalKind?, different, ih restUnique member]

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
  obtain ⟨lower⟩ := spec.loweredInternalDeclaration
  have hDeclUnique :=
    Fir.LeanIR.ImpureHygiene.bindersUnique_sound
      (spec.sourceBodyBindersUnique_of_hygienic spec.programSupported.impureHygienic)
  have hParamUnique :
      (spec.sourceDeclaration.params.toList.map (·.fvarId.name)).Nodup := by
    have hPairwise := (List.pairwise_append.mp hDeclUnique).1
    unfold Fir.LeanIR.ImpureHygiene.paramIds at hPairwise
    rw [List.pairwise_map] at hPairwise
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hPairwise
  have hBindings :
      sf.params.toList =
        (spec.sourceDeclaration.params.toList.zip paramKinds.toList).map
          (fun pair => (pair.fst.fvarId, pair.snd)) :=
    lower.sourceParameterBindings hParamUnique known
  have hSize : paramKinds.size = spec.sourceDeclaration.params.size :=
    declarationParameterKinds?_size_of_some known
  have hLenEq :
      spec.sourceDeclaration.params.toList.length = paramKinds.toList.length := by
    simpa using hSize.symm
  have hNamesEq :
      sf.params.toList.map (·.fst.name) =
        spec.sourceDeclaration.params.toList.map (·.fvarId.name) := by
    rw [hBindings, List.map_map]
    have hFst :=
      List.map_fst_zip (l₁ := spec.sourceDeclaration.params.toList)
        (l₂ := paramKinds.toList) (Nat.le_of_eq hLenEq)
    calc
      (spec.sourceDeclaration.params.toList.zip paramKinds.toList).map
          (fun pair => pair.fst.fvarId.name)
        = ((spec.sourceDeclaration.params.toList.zip paramKinds.toList).map Prod.fst).map
            (·.fvarId.name) := by
            rw [List.map_map]
            rfl
      _ = spec.sourceDeclaration.params.toList.map (·.fvarId.name) := by
            rw [hFst]
  have hNodup : (sf.params.toList.map (·.fst.name)).Nodup := by
    rw [hNamesEq]
    exact hParamUnique
  have hParamLt : i < spec.sourceDeclaration.params.size :=
    (getElem?_eq_some_iff.mp paramAt).choose
  have hParamEq : spec.sourceDeclaration.params[i] = param :=
    (getElem?_eq_some_iff.mp paramAt).choose_spec
  have hKindLt : i < paramKinds.size :=
    (getElem?_eq_some_iff.mp kindAt).choose
  have hKindEq : paramKinds[i] = kind :=
    (getElem?_eq_some_iff.mp kindAt).choose_spec
  have hZipLt :
      i < (spec.sourceDeclaration.params.toList.zip paramKinds.toList).length := by
    simp [hParamLt, hKindLt]
  have hZipMem :
      (param, kind) ∈ spec.sourceDeclaration.params.toList.zip paramKinds.toList := by
    have hAt :
        (spec.sourceDeclaration.params.toList.zip paramKinds.toList)[i]'hZipLt =
          (param, kind) := by
      rw [List.getElem_zip]
      exact Prod.ext hParamEq hKindEq
    rw [← hAt]
    exact List.getElem_mem hZipLt
  have hMem : (param.fvarId, kind) ∈ sf.params.toList := by
    rw [hBindings]
    exact List.mem_map.mpr ⟨(param, kind), hZipMem, rfl⟩
  have hFoundParams : findLocalKind? sf.params.toList param.fvarId = some kind :=
    findLocalKind?_eq_some_of_nodup_mem hNodup hMem rfl
  have hFoundAll : findLocalKind? (functionBindings sf) param.fvarId = some kind := by
    unfold functionBindings
    exact findLocalKind?_append_eq_some hFoundParams
  unfold getLocal
  rw [spec.localKindsExact, hFoundAll]

/-- Under an all-`.tobject` `declarationParameterKinds?` row, every entry
parameter of a `ConcreteSupportedFunction` resolves in the function's compiler
context at `.tobject`. -/
theorem entry_parameter_getLocal_tobject
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {paramKinds : Array AbiKind}
    {param : LCNF.Param .impure}
    (spec : ConcreteSupportedFunction program context body sm sf target hosts)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some paramKinds)
    (paramsTobject : ∀ k ∈ paramKinds.toList, k = .tobject)
    (paramMem : param ∈ spec.sourceDeclaration.params.toList) :
    getLocal context param.fvarId = .ok (.localGet param.fvarId, .tobject) := by
  obtain ⟨i, hi, hpEq⟩ := List.mem_iff_getElem.mp paramMem
  have hSize : paramKinds.size = spec.sourceDeclaration.params.size :=
    declarationParameterKinds?_size_of_some known
  have hiParam : i < spec.sourceDeclaration.params.size := by simpa using hi
  have hiKind : i < paramKinds.size := by omega
  have hParamAt : spec.sourceDeclaration.params[i]? = some param := by
    rw [getElem?_pos spec.sourceDeclaration.params i hiParam]
    exact congrArg some hpEq
  have hKindAt : paramKinds[i]? = some paramKinds[i] :=
    getElem?_pos paramKinds i hiKind
  have hEntry := entry_parameter_getLocal spec known hParamAt hKindAt
  have hTobj : paramKinds[i] = .tobject :=
    paramsTobject _ (Array.mem_toList_iff.mpr (Array.getElem_mem hiKind))
  rwa [hTobj] at hEntry

/-- Derive the `getLocal` object-like premise for arguments whose `.fvar`s are
either entry parameters (under an all-`.tobject` `declarationParameterKinds?`
row) or a specific fresh `pap` closure with a known object-like `getLocal`. -/
theorem entry_or_pap_argument_locals
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {paramKinds : Array AbiKind}
    {args : Array (LCNF.Arg .impure)}
    {papId : FVarId}
    {papKind : AbiKind}
    (spec : ConcreteSupportedFunction program context body sm sf target hosts)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some paramKinds)
    (paramsTobject : ∀ k ∈ paramKinds.toList, k = .tobject)
    (papLocal : getLocal context papId = .ok (.localGet papId, papKind))
    (papObj : papKind.isObjectLike = true)
    (sources : ∀ id, .fvar id ∈ args.toList →
      (∃ p ∈ spec.sourceDeclaration.params.toList, p.fvarId = id) ∨ id = papId) :
    ∀ id k, .fvar id ∈ args.toList →
      getLocal context id = .ok (.localGet id, k) → k.isObjectLike = true := by
  intro id k hMem hGet
  rcases sources id hMem with ⟨p, hpMem, hpId⟩ | rfl
  · have hEntry := entry_parameter_getLocal_tobject spec known paramsTobject hpMem
    rw [hpId] at hEntry
    have hKEq : k = .tobject := (Prod.mk.inj (Except.ok.inj (hGet.symm.trans hEntry))).2
    rw [hKEq]
    rfl
  · have hKEq : k = papKind := (Prod.mk.inj (Except.ok.inj (hGet.symm.trans papLocal))).2
    rw [hKEq]
    exact papObj

/-- End-to-end actual-argument object-likeness when every actual argument is
an `.fvar` referring either to an entry parameter (under an all-`.tobject`
`declarationParameterKinds?` row) or to a specific fresh `pap` closure with a
known object-like `getLocal`. -/
theorem projection_argument_objects_of_entry_or_pap
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {paramKinds : Array AbiKind}
    {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    {kinds : Array AbiKind}
    {papId : FVarId}
    {papKind : AbiKind}
    (spec : ConcreteSupportedFunction program context body sm sf target hosts)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some paramKinds)
    (paramsTobject : ∀ k ∈ paramKinds.toList, k = .tobject)
    (papLocal : getLocal context papId = .ok (.localGet papId, papKind))
    (papObj : papKind.isObjectLike = true)
    (compiled : compileArgs context args = .ok (code, kinds))
    (allFVar : ∀ arg ∈ args.toList, ∃ id, arg = .fvar id)
    (sources : ∀ id, .fvar id ∈ args.toList →
      (∃ p ∈ spec.sourceDeclaration.params.toList, p.fvarId = id) ∨ id = papId) :
    ∀ k ∈ kinds.toList, k.isObjectLike = true :=
  projection_argument_objects compiled allFVar
    (entry_or_pap_argument_locals spec known paramsTobject papLocal papObj sources)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
