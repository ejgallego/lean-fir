module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedEntry
import all FirTalos.HostedBackend

/-!
# Source and compiler evidence for a UInt8 case parameter

The compiler selects scalar case dispatch from the physical local kind of the
discriminator.  This file connects that selected mode to the declaration's
first source parameter and, when inputs are supplied, connects the same
parameter to its source value.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm

open private checkedParamRows addDeclarationParams_checkedRows from FirTalos.HostedBackend

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {decl : Spec.Decl} {fn : Fir.Wasm.Function}
  {p : LCNF.Param .impure} {ps : List (LCNF.Param .impure)}
  {cs : LCNF.Cases .impure} {t : ScalarType}

private theorem sourceUInt8Expr_eq (expr : Lean.Expr)
    (type : ImpureType.ofExpr? expr = some (.scalar .uint8)) :
    expr = LCNF.ImpureType.uint8 := by
  cases expr with
  | const name levels =>
      simp only [ImpureType.ofExpr?] at type
      split at type <;> simp_all
      rfl
  | _ => simp [ImpureType.ofExpr?] at type

private theorem checkedUInt8Parameter (program : ImpureProgram)
    (decl : Spec.Decl) (param : LCNF.Param .impure)
    (type : ImpureType.ofExpr? param.type = some (.scalar .uint8)) :
    checkedDeclarationParamKind program decl param = .ok .uint8 := by
  have expr := sourceUInt8Expr_eq param.type type
  have notCarrier : erasedParameterCarrierType param.type = false := by
    rw [expr]
    exact Fir.Wasm.erasedParameterCarrierType_uint8
  unfold checkedDeclarationParamKind checkedAbiKind?
  rw [expr, Fir.Wasm.abiKind?_uint8]
  simp [erasedOnlyParameter, notCarrier, Bind.bind, Except.bind,
    pure, Except.pure]

private theorem exceptBind_success {α β ε : Type} {action : Except ε α}
    {continuation : α → Except ε β} {result : β}
    (success : action >>= continuation = .ok result) :
    ∃ value, action = .ok value ∧ continuation value = .ok result := by
  cases action with
  | error error => simp [Bind.bind, Except.bind] at success
  | ok value => exact ⟨value, rfl, success⟩

private theorem checkedRows_head_kind
    (program : ImpureProgram) (decl : Spec.Decl)
    (params : List (LCNF.Param .impure)) (param : LCNF.Param .impure)
    (rest : List (LCNF.Param .impure))
    (paramEq : params = param :: rest)
    (rows : List (FVarId × AbiKind))
    (rowsOk : checkedParamRows program decl params = .ok rows)
    (type : ImpureType.ofExpr? param.type = some (.scalar .uint8)) :
    ∃ tail, rows = (param.fvarId, .uint8) :: tail := by
  subst params
  have head := checkedUInt8Parameter program decl param type
  unfold checkedParamRows at rowsOk
  rw [List.mapM_cons] at rowsOk
  obtain ⟨headRow, headResult, restResult⟩ := exceptBind_success rowsOk
  have headEq : headRow = (param.fvarId, AbiKind.uint8) := by
    simpa [head, Bind.bind, Except.bind, pure, Except.pure] using headResult.symm
  subst headRow
  obtain ⟨tail, tailOk, resultEq⟩ := exceptBind_success restResult
  exact ⟨tail, (Except.ok.inj resultEq).symm⟩

/-- The actual compiled local table selects the UInt8 discriminator mode.
No source branch or runtime input is required to determine this mode. -/
theorem caseDefault_mode
    (params : decl.params.toList = p :: ps)
    (which : cs.discr = p.fvarId)
    (type : ImpureType.ofExpr? p.type = some (.scalar .uint8))
    (unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (lowered : lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some fn)) :
    caseDiscriminatorMode
      (entryContext mod fn (cachedDeclarationNames mod.program) none)
      cs.discr = .scalarUInt8 := by
  cases isCode : decl.value with
  | extern external =>
      exfalso
      have impossible := lowered
      simp [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates,
        isCode, pure, Except.pure] at impossible
  | code body =>
      have fields := Coverage.lowerDecl_code_success_fields
        (program := mod.program) (decl := decl) (code := body)
        (function := fn) (cachedDeclarations := cachedDeclarationNames mod.program)
        (closureCandidates? := none) isCode (by
          simpa [Fir.Wasm.lowerDecl] using lowered)
      obtain ⟨parameterLocals, collected, refined, compiledBody, results,
        paramsAdded, _, _, _, _, nameEq, functionParams, _, _, _⟩ := fields
      have rowsEquation := addDeclarationParams_checkedRows
        (program := mod.program) (declaration := decl) unique
      rw [paramsAdded] at rowsEquation
      cases rowsResult : checkedParamRows mod.program decl decl.params.toList with
      | error error => simp [rowsResult, Except.map] at rowsEquation
      | ok rows =>
        have rowsOk : checkedParamRows mod.program decl decl.params.toList = .ok rows :=
          rowsResult
        obtain ⟨tail, rowsHead⟩ := checkedRows_head_kind
          mod.program decl decl.params.toList p ps params rows rowsOk type
        have localsEq : parameterLocals = rows.reverse := by
          have equation := rowsEquation
          simp only [rowsResult, Except.map] at equation
          injection equation with localEq
        have fnParamsEq : fn.params.toList = rows := by
          rw [functionParams, localsEq]
          simp
        have discriminatorKind :
            findLocalKind? (fn.params.toList ++ fn.locals.toList) cs.discr = some .uint8 := by
          rw [which, fnParamsEq, rowsHead]
          simp [findLocalKind?]
        simp [caseDiscriminatorMode, entryContext, discriminatorKind]

private theorem lookup_unique_names {env : Spec.Env .bits32}
    {x : FVarId} {v : Spec.Value .bits32}
    (unique : (env.map fun row => row.fst.name).Nodup)
    (member : (x, v) ∈ env) : env.lookup x = some v := by
  induction env with
  | nil => cases member
  | cons head rest ih =>
      obtain ⟨y, value⟩ := head
      have unique' := List.nodup_cons.mp unique
      rcases List.mem_cons.mp member with equal | later
      · cases equal
        simp [List.lookup]
      · have namesDiffer : x.name ≠ y.name := by
          intro same
          apply unique'.1
          exact List.mem_map.mpr ⟨(x, v), later, same⟩
        have different : x ≠ y := by
          intro same
          subst y
          exact namesDiffer rfl
        simp [List.lookup, beq_eq_false_iff_ne.mpr different, ih unique'.2 later]

private theorem inputs_head {param : Spec.Param} {value : Spec.Value .bits32}
    {restParams : List Spec.Param} {restValues : List (Spec.Value .bits32)}
    (inputs : Spec.RC.Inputs (param :: restParams) (value :: restValues)) :
    ∃ actual, ImpureType.ofExpr? param.type = some actual ∧
      Spec.RC.HasType value actual ∧ Spec.RC.Inputs restParams restValues := by
  cases inputs with
  | cons type typed rest => exact ⟨_, type, typed, rest⟩

private theorem inputs_pairs_keys {params : List Spec.Param}
    {values : List (Spec.Value .bits32)}
    (inputs : Spec.RC.Inputs params values) :
    (Spec.RC.pairs params values).map Prod.fst = params.map (·.fvarId) := by
  induction params generalizing values with
  | nil =>
      cases values with
      | nil => rfl
      | cons value rest => cases inputs
  | cons param params ih =>
      cases values with
      | nil => cases inputs
      | cons value values =>
          cases inputs with
          | cons type typed rest =>
              simpa [Spec.RC.pairs] using ih rest

/-- A well-related entry supplies a concrete UInt8 for the source-side case
discriminator lookup, paired with the compiler-selected mode. -/
theorem caseDefault_discriminator
    (params : decl.params.toList = p :: ps)
    (which : cs.discr = p.fvarId)
    (type : ImpureType.ofExpr? p.type = some (.scalar .uint8))
    (unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList)
    (lowered : lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some fn)) :
    (∃ u, (entryScope decl input (.scalar t)).get cs.discr =
      .ok (.scalar (.uint8 u))) ∧
      caseDiscriminatorMode
        (entryContext mod fn (cachedDeclarationNames mod.program) none)
        cs.discr = .scalarUInt8 := by
  have mode := caseDefault_mode params which type unique lowered
  cases args : input.args.toList with
  | nil =>
      have impossible : Spec.RC.Inputs (p :: ps) ([] : List (Spec.Value .bits32)) := by
        simpa [params, args] using inputs
      cases impossible
  | cons value rest =>
      have inputs' : Spec.RC.Inputs (p :: ps) (value :: rest) := by
        simpa [params, args] using inputs
      obtain ⟨inputTy, inputType, typed, tail⟩ := inputs_head inputs'
      have inputTypeEq : inputTy = .scalar .uint8 :=
        Option.some.inj (inputType.symm.trans type)
      subst inputTy
      cases value with
      | scalar scalar =>
          cases scalar with
          | uint8 u =>
              constructor
              · refine ⟨u, ?_⟩
                have envMember : (p.fvarId, Spec.Value.scalar (.uint8 u)) ∈
                    Spec.RC.pairs (p :: ps) (Spec.Value.scalar (.uint8 u) :: rest) := by
                  simp [Spec.RC.pairs]
                have envUnique :
                    (((Spec.RC.pairs (p :: ps) (Spec.Value.scalar (.uint8 u) :: rest)).reverse).map
                      fun row => row.fst.name).Nodup := by
                  have keyNames :
                      (Spec.RC.pairs (p :: ps)
                        (Spec.Value.scalar (.uint8 u) :: rest)).map
                        (fun row => row.fst.name) =
                      (p :: ps).map (fun parameter => parameter.fvarId.name) := by
                    calc
                      _ = ((Spec.RC.pairs (p :: ps)
                          (Spec.Value.scalar (.uint8 u) :: rest)).map Prod.fst).map
                            FVarId.name := by simp [Function.comp_def]
                      _ = ((p :: ps).map (·.fvarId)).map FVarId.name := by
                            rw [inputs_pairs_keys inputs']
                      _ = _ := by simp [Function.comp_def]
                  rw [List.map_reverse, keyNames]
                  have sourceUnique :
                      ((p :: ps).map (fun parameter => parameter.fvarId.name)).Nodup := by
                    simpa [params] using unique
                  exact List.nodup_reverse.mpr sourceUnique
                have looked := lookup_unique_names envUnique
                  (List.mem_reverse.mpr envMember)
                simp [entryScope, Spec.Scope.get, Spec.need, which, params, args, looked]
              · exact mode
          | _ => have good := typed.matches; contradiction
      | object o => cases o <;> have good := typed.matches <;> contradiction
      | erased => have good := typed.matches; contradiction

end FirTalos.HostedSteps
