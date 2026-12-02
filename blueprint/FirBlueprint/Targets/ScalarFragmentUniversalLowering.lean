import FirBlueprint.Contracts.ScalarFragmentUniversal
import FirBlueprint.Targets.CoreFragmentLowering
import FirBlueprint.Targets.ScalarFragmentLowering

/-! Source-side admission facts for the mixed scalar ABI. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds declBinders)
open FirBlueprint.Contracts.ScalarFragment
open private Fir.LeanIR.ImpureHygiene.exprFVarIds from Fir.LeanIR.Hygiene
open private bindersUniqueOfNames from FirBlueprint.Targets.NatFragmentLowering
open private FirBlueprint.Targets.CoreFragment.foldPreserves
  from FirBlueprint.Targets.CoreFragmentLowering

namespace FirBlueprint.Targets.ScalarFragment

variable {program : ImpureProgram} {entryName : Name}
variable {decl : LCNF.Decl .impure} {result : ScalarAbi}
variable {code : LCNF.Code .impure} {scope extended : Scope} {binder : LCNF.LetDecl .impure}

private theorem letScopeParts (bound : letScope? program scope binder = some extended) :
    ∃ abi, scalarAbi? binder.type = some abi ∧ letAbi? program scope abi binder.value = some abi ∧
      extended = (binder.fvarId.name, abi) :: scope := by
  cases type : scalarAbi? binder.type with
  | none => simp [letScope?, type, Bind.bind, Option.bind] at bound
  | some abi =>
    by_cases value : letAbi? program scope abi binder.value = some abi
    · exact ⟨abi, rfl, value, by simpa [letScope?, type, value, Bind.bind, Option.bind] using bound.symm⟩
    · simp [letScope?, type, value, Bind.bind, Option.bind] at bound

private theorem paramScopeList {params : List (LCNF.Param .impure)}
    (found : params.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) = some scope) :
    scope.map Prod.fst = params.map (·.fvarId.name) ∧
      ∀ p ∈ params, ∃ abi, scalarAbi? p.type = some abi := by
  induction params generalizing scope with
  | nil =>
    simp at found
    simp [← found]
  | cons p rest ih =>
    cases type : scalarAbi? p.type with
    | none => simp [List.mapM_cons, type] at found
    | some abi =>
      cases tail : rest.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) with
      | none => simp [List.mapM_cons, type, tail] at found
      | some rows =>
        have eq : (p.fvarId.name, abi) :: rows = scope := by
          simpa [List.mapM_cons, type, tail] using found
        subst scope
        obtain ⟨names, typed⟩ := ih tail
        refine ⟨by simp [names], ?_⟩
        intro q member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact ⟨abi, type⟩
        · exact typed q inTail

private theorem declParts (valid : ScalarDecl program decl) :
    ∃ body scope result,
      decl.value = .code body ∧ paramScope? decl = some scope ∧
      scalarAbi? decl.type = some result ∧ ScalarCode program result scope body := by
  cases typ : scalarAbi? decl.type <;> cases params : paramScope? decl <;>
      cases value : decl.value <;> simp_all [ScalarDecl]

private theorem mapM_some {α β : Type} {f : α → Option β} {elems : List α}
    {values : List β} (mapped : elems.mapM f = some values) :
    elems.length = values.length ∧ ∀ x ∈ elems, (f x).isSome = true := by
  induction elems generalizing values with
  | nil => simp_all
  | cons hd tl ih =>
    cases head : f hd with
    | none => simp [List.mapM_cons, head] at mapped
    | some a =>
      cases tail : tl.mapM f with
      | none => simp [List.mapM_cons, head, tail] at mapped
      | some rest =>
        have eq : a :: rest = values := by simpa [List.mapM_cons, head, tail] using mapped
        subst values
        obtain ⟨size, present⟩ := ih tail
        simp_all

private theorem callParts {name : Name} {args : Array (LCNF.Arg .impure)}
    (found : callAbi? program scope name args = some result) :
    ∃ target params, program.findDecl? name = some target ∧
      paramScope? target = some params ∧ scalarAbi? target.type = some result ∧
      args.toList.mapM (argAbi? scope) = some (params.map Prod.snd) ∧ args.isEmpty = false := by
  cases lookup : program.findDecl? name with
  | none => simp [callAbi?, lookup] at found
  | some target =>
    cases value : target.value with
    | extern => simp [callAbi?, lookup, value] at found
    | code body =>
      cases paramTypes : paramScope? target with
      | none => simp [callAbi?, lookup, value, paramTypes] at found
      | some params =>
        cases actualTypes : args.toList.mapM (argAbi? scope) with
        | none => simp [callAbi?, lookup, value, paramTypes, actualTypes] at found
        | some operands =>
          simp [callAbi?, lookup, value, paramTypes, actualTypes] at found
          obtain ⟨⟨positive, kinds⟩, res⟩ := found
          have size := (mapM_some actualTypes).1
          have nonempty : args.isEmpty = false := by
            rw [Array.isEmpty_eq_false_iff]
            intro empty
            simp [empty, kinds] at size
            exact positive (List.length_eq_zero_iff.mp size.symm)
          exact ⟨target, params, rfl, paramTypes, res, congrArg some kinds, nonempty⟩

private theorem codeCache (valid : ScalarCode program result scope code) (acc : Array Name) :
    collectCachedCallsCode acc code = acc := by
  induction valid with
  | ret => apply collectCachedCallsCode_return
  | @letBind scope extended binder tail bound _ ih =>
    cases value : binder.value with
    | fap name args =>
      obtain ⟨_, _, typed, _⟩ := letScopeParts bound
      rw [value] at typed
      obtain ⟨_, _, _, _, _, _, nonempty⟩ := callParts typed
      rw [collectCachedCallsCode_nonemptyFap _ _ _ _ _ value nonempty, ih]
    | _ => simpa [collectCachedCallsCode, value] using ih
  | @cases scope cases _ _ ih =>
    rw [collectCachedCallsCode, ← Array.foldl_toList]
    apply FirBlueprint.Targets.CoreFragment.foldPreserves
    intro alt _
    have body := ih alt.val (Array.mem_toList_iff.mpr alt.property)
    obtain ⟨alt, member⟩ := alt
    cases alt with
    | ctorAlt info code => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using body
    | default code => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using body
    | alt _ _ _ impossible => nomatch impossible

theorem scalarCacheEmpty (source : ScalarProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply FirBlueprint.Targets.CoreFragment.foldPreserves
  intro decl member
  obtain ⟨body, _, _, code, _, _, typed⟩ := declParts (source.declarations decl member)
  rw [code]
  exact codeCache typed _

private theorem scopeMem {vars : List FVarId} {id : FVarId}
    (names : vars.map (·.name) = scope.map Prod.fst)
    (found : (scopeAbi? scope id).isSome = true) : vars.contains id = true := by
  have member : id.name ∈ scope.map Prod.fst := by
    cases eq : scopeAbi? scope id with
    | none => simp [eq] at found
    | some lane =>
      obtain ⟨pre, post, split, _⟩ := List.lookup_eq_some_iff.mp eq
      rw [split]
      simp
  rw [← names] at member
  obtain ⟨old, present, same⟩ := List.mem_map.mp member
  have eq : old = id := by cases old; cases id; cases same; rfl
  simpa [eq] using present

open Fir.LeanIR.ImpureHygiene (exprScoped letValueScoped argsScoped argScoped codeScoped altsScoped)

private theorem canonicalExprScoped {type : Expr} {abi : ScalarAbi}
    (canonical : scalarAbi? type = some abi) (vars : List FVarId) :
    exprScoped vars type = true := by
  rw [type_of_scalarAbi? canonical]
  cases abi <;> simp [exprScoped, Fir.LeanIR.ImpureHygiene.exprFVarIds, ScalarAbi.type, LCNF.ImpureType.tobject,
    LCNF.ImpureType.uint64, LCNF.ImpureType.uint32, LCNF.ImpureType.uint8]

private theorem typedArgsScoped {args : Array (LCNF.Arg .impure)} {vars : List FVarId}
    (names : vars.map (·.name) = scope.map Prod.fst)
    (typed : ∀ arg ∈ args, (argAbi? scope arg).isSome = true) :
    argsScoped vars args = true := by
  apply Array.all_eq_true'.mpr
  intro arg member
  have found := typed arg member
  cases arg with
  | fvar id => exact scopeMem names found
  | erased => cases found
  | type _ impossible => nomatch impossible

private theorem typedLetScoped {vars : List FVarId} {value : LCNF.LetValue .impure}
    (names : vars.map (·.name) = scope.map Prod.fst)
    (typed : letAbi? program scope result value = some result) :
    letValueScoped vars value = true := by
  cases value with
  | lit => rfl
  | fap name args =>
    obtain ⟨_, _, _, _, _, mapped, _⟩ := callParts typed
    exact typedArgsScoped names fun arg member => (mapM_some mapped).2 arg (by simpa using member)
  | ctor info args =>
    have fields : args.all (fun arg => argAbi? scope arg == some .tobject) = true := by
      by_contra absent
      simp [letAbi?, absent] at typed
    exact typedArgsScoped names fun arg member => by
      have typedArg := (Array.all_eq_true'.mp fields) arg member
      simp only [beq_iff_eq] at typedArg
      simp [typedArg]
  | oproj index id =>
    have found : scopeAbi? scope id = some .tobject := by
      by_contra absent
      simp [letAbi?, absent] at typed
    exact scopeMem names (by simp [found])
  | unbox id =>
    have found : scopeAbi? scope id = some .tobject := by
      by_contra absent
      simp [letAbi?, absent] at typed
    exact scopeMem names (by simp [found])
  | box type id =>
    cases abi : scalarAbi? type with
    | none => simp [letAbi?, abi] at typed
    | some lane =>
      have found : scopeAbi? scope id = some lane := by
        by_contra absent
        simp [letAbi?, abi, absent] at typed
      rw [letValueScoped, Bool.and_eq_true]
      exact ⟨canonicalExprScoped abi vars, scopeMem names (by simp [found])⟩
  | _ => cases typed

private theorem caseParts {cases : LCNF.Cases .impure}
    (accepted : checkCases scope result cases = true) :
    scalarAbi? cases.resultType = some result ∧
      ∃ discr bound, scopeAbi? scope cases.discr = some discr ∧
        caseTagBound? discr = some bound ∧ checkCaseTable bound cases.alts.toList = true := by
  simp only [checkCases, Bool.and_eq_true, beq_iff_eq] at accepted
  refine ⟨accepted.1, ?_⟩
  cases found : scopeAbi? scope cases.discr with
  | none => simp [found] at accepted
  | some lane =>
    cases limit : caseTagBound? lane with
    | none => simp [found, limit] at accepted
    | some bound => exact ⟨lane, bound, rfl, limit, by simpa [found, limit] using accepted.2⟩

private theorem codeScopedOfScalar (valid : ScalarCode program result scope code)
    (vars : List FVarId) (names : vars.map (·.name) = scope.map Prod.fst) :
    codeScoped { vars } code = true := by
  induction valid generalizing vars with
  | ret localType =>
    simpa [codeScoped] using scopeMem names (by simp [localType])
  | @letBind scope extended binder tail bound _ ih =>
    obtain ⟨abi, type, value, rfl⟩ := letScopeParts bound
    rw [codeScoped, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨canonicalExprScoped type vars, typedLetScoped names value⟩,
      ih (binder.fvarId :: vars) (by simp [names])⟩
  | @cases scope cases table _ ih =>
    obtain ⟨typ, lane, bound, found, _, _⟩ := caseParts table
    have branches (alts : List (LCNF.Alt .impure))
        (verified : ∀ alt ∈ alts, codeScoped { vars } alt.getCode = true) :
        altsScoped { vars } alts = true := by
      induction alts with
      | nil => simp [altsScoped]
      | cons alt rest ih =>
        have head := verified alt (by simp)
        have tail := ih fun other member => verified other (List.mem_cons_of_mem _ member)
        cases alt with
        | ctorAlt info body => simpa [altsScoped, LCNF.Alt.getCode, tail] using head
        | default body => simpa [altsScoped, LCNF.Alt.getCode, tail] using head
        | alt _ _ _ impossible => nomatch impossible
    rw [codeScoped, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨canonicalExprScoped typ vars, scopeMem names (by simp [found])⟩,
      branches _ fun alt member => ih alt member vars names⟩

private theorem declarationHygiene (valid : ScalarDecl program decl) :
    Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
  obtain ⟨body, rows, abi, code, params, type, typed⟩ := declParts valid
  obtain ⟨names, parameterTypes⟩ := paramScopeList params
  have signature : decl.params.all (fun param => exprScoped (paramIds decl.params) param.type) = true := by
    apply Array.all_eq_true'.mpr
    intro param member
    obtain ⟨lane, kind⟩ := parameterTypes param (by simpa using member)
    exact canonicalExprScoped kind _
  have distinct := bindersUniqueOfNames valid.2.1
  have bodyScoped := codeScopedOfScalar typed (paramIds decl.params) (by simpa [paramIds, Function.comp_def] using names.symm)
  simp [Fir.LeanIR.ImpureHygiene.declHygienic, code, signature, canonicalExprScoped type _, bodyScoped]
  simpa [declBinders, code] using distinct

theorem scalarImpureHygienic (source : ScalarProgram program entryName) :
    program.ImpureHygienic := by
  unfold Fir.LeanIR.Program.ImpureHygienic
  exact Array.all_eq_true'.mpr fun decl member => declarationHygiene
    (source.declarations decl (by simpa using member))

end FirBlueprint.Targets.ScalarFragment
