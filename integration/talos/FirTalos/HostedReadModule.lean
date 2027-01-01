module

public import FirTalos.HostedReadContract
public import FirTalos.HostedReadResolver
import all FirTalos.HostedBackend
import all FirTalos.HostedReturn
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedReads
import all FirTalos.HostedContinuation
import all FirTalos.HostedReadResolver

/-!
# Module-wide premises for read-only entries

Read-only bodies use only concrete projection, constructor-allocation, and
scalar-unboxing runtime helpers. Every external row has a value result, so
the concrete resolver can instantiate every import in a compiled module.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Emit.CachedExport (routeOne)
open private hostedCompile_lower_and_route from FirTalos.HostedBackend
open private lower_functions_of_success filterMapM_source_of_mem findDecl_of_nameUnique_mem
  from FirTalos.HostedBackend
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private Elided.lower from FirTalos.HostedContinuation
open private validateOperations_ok_of_validateModule validateOperations_abiWellFormed
  from FirTalos.HostedReadResolver
open private validator_bind_ok from FirTalos.HostedReadResolver

/-- A module whose code declarations are read-only bodies and whose external
declarations have a concrete single-result ABI. -/
def ReadProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls,
    (d.params.isEmpty = false ∧ ∃ body count cost, d.value = .code body ∧ ReadBody body count cost) ∨
    (∃ attr kind, d.value = .extern attr ∧ abiKind? d.type = .ok (some kind))

theorem ReadProgram.applicationFree {program : ImpureProgram} (fragment : ReadProgram program) :
    ApplicationFree program := by
  intro d member code value
  rcases fragment d member with ⟨_, _, _, _, isCode, chain⟩ | ⟨_, _, isExtern, _⟩
  · rw [isCode] at value; cases value; exact chain.applies_nothing
  · rw [isExtern] at value; cases value

private theorem stable_fold {α β : Type} {xs : Array α} {step : β → α → β} (s : β)
    (stable : ∀ x ∈ xs, step s x = s) : xs.foldl step s = s := by
  rw [← Array.foldl_toList]
  have keep : ∀ x ∈ xs.toList, step s x = s := by simpa using stable
  generalize xs.toList = items at keep ⊢
  induction items with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, keep x (by simp)]
      exact ih fun y h => keep y (List.mem_cons_of_mem _ h)

private theorem readBody_no_cache (chain : ReadBody body count cost)
    (names : Array Name) : collectCachedCallsCode names body = names := by
  induction chain generalizing names with
  | done x => simp [collectCachedCallsCode]
  | literal value _ _ ih =>
      simpa [collectCachedCallsCode, value] using ih names
  | ctor value _ _ _ _ ih =>
      simpa [collectCachedCallsCode, value] using ih names
  | read kind _ ih =>
      cases kind <;> simp [collectCachedCallsCode, *]
  | join params _ _ ih =>
      simp [collectCachedCallsCode, FirTalos.HostedSteps.forward, ih]
  | persistent skip _ ih =>
      cases skip <;> simpa [collectCachedCallsCode] using ih names

private theorem check_let_tail {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    (checked : Spec.Check.code g (.let d tail) = .ok ()) :
    ∃ t g', ImpureType.ofExpr? d.type = some t ∧
      Spec.Check.letDecl g t d.value = .ok () ∧ Spec.Check.code g' tail = .ok () := by
  unfold Spec.Check.code at checked
  cases type : ImpureType.ofExpr? d.type with
  | none => simp [Spec.Check.classify, type, bind, Except.bind] at checked
  | some t =>
      have classified : Spec.Check.classify d.type = .ok t := by
        simp [Spec.Check.classify, type]
      rw [classified] at checked
      cases head : Spec.Check.letDecl g t d.value with
      | error err => simp [head, bind, Except.bind] at checked
      | ok _ =>
          let tested := match d.value with
            | .isShared x => (d.fvarId, x) :: g.tested
            | _ => g.tested
          let vars := match d.value with
            | .oproj _ x | .uproj _ x | .sproj _ _ x => (x, ImpureType.object) :: g.vars
            | _ => g.vars
          let persistent := if d.value.isPersistent then d.fvarId :: g.persistent else g.persistent
          let next : Spec.Check.Context := { g with
            vars := (d.fvarId, Spec.Check.produced g.arch d.value t) :: vars,
            tested, persistent }
          simp only [head, bind, Except.bind] at checked
          change Spec.Check.code next tail = .ok () at checked
          exact ⟨t, next, rfl, head, checked⟩

private theorem check_join_value {g : Spec.Check.Context}
    {j : LCNF.FunDecl .impure} {tail : Spec.Code} {p : LCNF.Param .impure}
    (params : j.params = #[p])
    (checked : Spec.Check.code g (.jp j tail) = .ok ()) :
    ∃ body, g.addParams j.params = .ok body ∧ Spec.Check.code body j.value = .ok () := by
  unfold Spec.Check.code at checked
  cases result : ImpureType.ofExpr? j.type with
  | none => simp [Spec.Check.classify, result, bind, Except.bind] at checked
  | some resultTy =>
      have classified : Spec.Check.classify j.type = .ok resultTy := by
        simp [Spec.Check.classify, result]
      rw [classified] at checked
      cases resultMatch : (resultTy == g.result) with
      | false => simp [Spec.Check.requireThat, resultMatch, bind, Except.bind] at checked
      | true =>
          have resultOk : Spec.Check.requireThat (resultTy == g.result) "join result" = .ok () := by
            simp [Spec.Check.requireThat, resultMatch]
          cases added : g.addParams j.params with
          | error err => simp [resultOk, added, bind, Except.bind] at checked
          | ok body =>
              cases value : Spec.Check.code body j.value with
              | ok done =>
                  cases done
                  exact ⟨body, rfl, value⟩
              | error err =>
                  have resetFalse : Spec.Check.resetParams j.params = false := by
                    simp [params, Spec.Check.resetParams]
                  simp [resultOk, added, value, resetFalse, bind, Except.bind] at checked

private theorem check_sproj_not_usize {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {i off : Nat} {x : FVarId} {ty : ScalarType}
    (rhs : d.value = .sproj i off x)
    (shape : ImpureType.ofExpr? d.type = some (.scalar ty))
    (head : Spec.Check.letDecl g (.scalar ty) d.value = .ok ()) : ty ≠ .usize := by
  intro equal
  subst ty
  unfold Spec.Check.letDecl at head
  replace head := Spec.Check.after_require head
  rw [rhs] at head
  have different : (ImpureType.scalar ScalarType.usize !=
      ImpureType.scalar ScalarType.usize) = false := by decide
  cases heap : g.heap x <;>
    simp [heap, different, Spec.Check.requireThat, bind, Except.bind] at head

private theorem check_elided_tail {g : Spec.Check.Context} {body tail : Spec.Code}
    (skip : Elided body tail) (checked : Spec.Check.code g body = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  cases skip with
  | inc x amount check =>
      unfold Spec.Check.code at checked
      simp only [bind, Except.bind] at checked
      cases first : Spec.Check.requireThat (g.persistent.contains x) "unjustified persistent inc" with
      | error err => simp [first] at checked
      | ok _ =>
          cases value : g.get x with
          | error err => simp [first, value] at checked
          | ok ty =>
              cases second : Spec.Check.requireThat
                  (amount > 0 && ty.isObjectField && (check || Spec.Check.mayHeap ty)) "inc" with
              | error err => simp [first, value, second] at checked
              | ok _ => simpa [first, value, second] using checked
  | dec x amount check fields =>
      unfold Spec.Check.code at checked
      simp only [bind, Except.bind] at checked
      cases first : Spec.Check.requireThat (g.persistent.contains x) "unjustified persistent dec" with
      | error err => simp [first] at checked
      | ok _ =>
          cases value : g.get x with
          | error err => simp [first, value] at checked
          | ok ty =>
              cases second : Spec.Check.requireThat
                  (amount == 1 && ty.isObjectField && (check || Spec.Check.mayHeap ty)) "dec" with
              | error err => simp [first, value, second] at checked
              | ok _ =>
                  cases fields with
                  | none => simpa [first, value, second] using checked
                  | some count =>
                      cases third : Spec.Check.requireThat
                          (ty == .object && count ≤ g.limits.maxObjectFields)
                          "known dec needs definite heap" with
                      | error err => simp [first, value, second, third] at checked
                      | ok _ => simpa [first, value, second, third] using checked

inductive ReadRuntimeOp : RuntimeOp → Prop where
  | allocCtor (info result) : ReadRuntimeOp (.allocCtor info #[] result)
  | objectProj (i result) : ReadRuntimeOp (.objectProj i result)
  | usizeProj (i) : ReadRuntimeOp (.usizeProj i)
  | scalarProj (i off result) (notUSize : result ≠ .usize) :
      ReadRuntimeOp (.scalarProj i off result)
  | unbox (kind) : ReadRuntimeOp (.unbox kind)
  | shared : ReadRuntimeOp .isShared

def onlyReadRuntime : List Instruction → Prop
  | [] => True
  | .call (.runtime op) :: rest => ReadRuntimeOp op ∧ onlyReadRuntime rest
  | .block _ body :: rest => onlyReadRuntime body ∧ onlyReadRuntime rest
  | .loop _ body :: rest => onlyReadRuntime body ∧ onlyReadRuntime rest
  | .ifElse yes no :: rest => onlyReadRuntime yes ∧ onlyReadRuntime no ∧ onlyReadRuntime rest
  | _ :: rest => onlyReadRuntime rest
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals omega

private def ReadRuntimeState (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  ∀ op ∈ state.1, ReadRuntimeOp op

private theorem onlyReadRuntime_fold_good (code : List Instruction)
    (allowed : onlyReadRuntime code) (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (good : ReadRuntimeState state) :
    ReadRuntimeState (code.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) := by
  cases code with
  | nil => simpa using good
  | cons instruction rest =>
      have restAllowed : onlyReadRuntime rest := by
        cases instruction with
        | call target =>
            cases target with
            | declaration name => simp_all [onlyReadRuntime]
            | runtime op => simp_all [onlyReadRuntime]
        | _ => simp_all [onlyReadRuntime]
      have afterHead : ReadRuntimeState
          (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state instruction) := by
        cases instruction with
        | call target =>
            cases target with
            | runtime op =>
                simp [onlyReadRuntime] at allowed
                have opAllowed : ReadRuntimeOp op := allowed.1
                simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
                by_cases seen : state.2.contains op
                · simp only [seen]
                  exact good
                · simp only [seen]
                  intro other member
                  rcases Array.mem_push.mp member with old | equal
                  · exact good other old
                  · cases equal
                    exact opAllowed
            | declaration name =>
                simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
        | block label body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyReadRuntime] at allowed
            exact onlyReadRuntime_fold_good body allowed.1 state good
        | loop label body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyReadRuntime] at allowed
            exact onlyReadRuntime_fold_good body allowed.1 state good
        | ifElse yes no =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyReadRuntime] at allowed
            have first := onlyReadRuntime_fold_good yes allowed.1 state good
            exact onlyReadRuntime_fold_good no allowed.2.1 _ first
        | _ => simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
      exact onlyReadRuntime_fold_good rest restAllowed _ afterHead
termination_by sizeOf code
decreasing_by
  all_goals
    subst code
    try subst instruction
    simp_wf
    all_goals omega

private theorem collectRuntimeOps_good {functions : Array Fir.Wasm.Function}
    (goodFunctions : ∀ fn ∈ functions, onlyReadRuntime fn.body) :
    ∀ op ∈ Fir.Wasm.collectRuntimeOps functions, ReadRuntimeOp op := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  rw [← Array.foldl_toList]
  let state0 : Array RuntimeOp × Std.HashSet RuntimeOp :=
    (#[], Std.HashSet.emptyWithCapacity functions.size)
  have stateGood : ReadRuntimeState state0 := by
    intro op member
    simp [state0] at member
  have go : ∀ rows : List Fir.Wasm.Function,
      (∀ fn ∈ rows, onlyReadRuntime fn.body) →
      ∀ state, ReadRuntimeState state →
        ReadRuntimeState (rows.foldl (fun state fn =>
          fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) state) := by
    intro rows
    induction rows with
    | nil => intro permitted state good; simpa using good
    | cons fn rest ih =>
        intro permitted state good
        have bodyGood := onlyReadRuntime_fold_good fn.body
          (permitted fn (by simp)) state good
        have tailGood := ih
          (fun other member => permitted other (List.mem_cons_of_mem _ member))
          (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) bodyGood
        simpa only [List.foldl_cons] using tailGood
  have finalGood := go functions.toList (fun fn member => goodFunctions fn
    (Array.mem_toList_iff.mp member)) state0 stateGood
  simpa [state0, ReadRuntimeState, Array.foldl_toList] using finalGood

theorem ReadBody.only_read_runtime (chain : ReadBody body count cost)
    {g : Spec.Check.Context} {ctx : Fir.Wasm.Context} {code : List Instruction}
    (checked : Spec.Check.code g body = .ok ())
    (compiled : compileCode ctx body = .ok code) : onlyReadRuntime code := by
  induction chain generalizing g ctx code with
  | done x =>
      rw [return_compiled compiled]
      simp [onlyReadRuntime]
  | @literal d lit tail n k rhs scalar rest ih =>
      obtain ⟨_, next, _, _, tailChecked⟩ := check_let_tail checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨kind, _, _, valueEq⟩ := literal_compiled rhs valueCompiled
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          rw [bodyEq, valueEq]
          simpa [onlyReadRuntime, compileLiteral] using ih tailChecked restCompiled
  | @ctor d info tail n k rhs tag bound kept rest ih =>
      obtain ⟨_, next, _, _, tailChecked⟩ := check_let_tail checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨kind, constructorCode⟩ := enum_compiled rhs valueCompiled
      rw [bodyEq, constructorCode]
      simp [onlyReadRuntime, ReadRuntimeOp.allocCtor, ih tailChecked restCompiled]
  | @read d tail n k kind rest ih =>
      obtain ⟨_, _, _, headChecked, tailChecked⟩ := check_let_tail checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      have restAllowed := ih tailChecked restCompiled
      cases kind with
      | object i x rhs kept =>
          obtain ⟨kResult, valueEq⟩ := projection_compiled rhs valueCompiled
          rw [bodyEq, valueEq]
          simp [onlyReadRuntime, restAllowed, ReadRuntimeOp.objectProj]
      | usize i x rhs =>
          rw [bodyEq, usize_compiled rhs valueCompiled]
          simp [onlyReadRuntime, restAllowed, ReadRuntimeOp.usizeProj]
      | scalar i off x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          have checkedType : ImpureType.ofExpr? d.type = some (.scalar scalarTy) := scalarType
          have typeEq : (ImpureType.ofExpr? d.type) = some (.scalar scalarTy) := scalarType
          obtain ⟨checkedTy, _, typeFromCheck, head, _⟩ := check_let_tail checked
          have sameTy : checkedTy = .scalar scalarTy := by
            rw [typeFromCheck] at typeEq
            exact Option.some.inj typeEq
          subst checkedTy
          have notUSize : scalarTy ≠ .usize :=
            check_sproj_not_usize rhs scalarType head
          rw [bodyEq, scalar_compiled rhs scalarType valueCompiled]
          have laneNotUSize : (Fir.Wasm.Concrete.SpecHeap.scalarKind scalarTy).abiKind ≠ .usize := by
            cases scalarTy <;> first
              | exact False.elim (notUSize rfl)
              | simp [Fir.Wasm.Concrete.SpecHeap.scalarKind,
                  Fir.Wasm.Concrete.BoxedScalarKind.abiKind]
          simp [onlyReadRuntime, restAllowed, ReadRuntimeOp.scalarProj, laneNotUSize]
      | unbox x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          rw [bodyEq, unbox_compiled rhs scalarType valueCompiled]
          simp [onlyReadRuntime, restAllowed, ReadRuntimeOp.unbox]
      | shared x rhs =>
          rw [bodyEq, shared_compiled rhs valueCompiled]
          simp [onlyReadRuntime, restAllowed, ReadRuntimeOp.shared]
  | @join j p x n k params kept rest ih =>
      obtain ⟨joined, joinedParams, bodyChecked⟩ := check_join_value params checked
      obtain ⟨load, restCode, loadShape, joinCompiled, bodyEq⟩ := forward_lower params compiled
      rw [bodyEq]
      have inner := ih bodyChecked joinCompiled
      rcases loadShape with rfl | rfl <;>
        simp [onlyReadRuntime, inner]
  | @persistent code' tail n k skip rest ih =>
      have tailChecked := check_elided_tail skip checked
      rw [Elided.lower skip] at compiled
      exact ih tailChecked compiled

theorem ReadProgram.runtime_ops {mod : Spec.Module} (fragment : ReadProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true)
    {source : Fir.Wasm.Module} (lowered : lower mod.program = .ok source) :
    ∀ op ∈ collectRuntimeOps source.functions, ReadRuntimeOp op := by
  have rows := lower_functions_of_success fragment.applicationFree lowered
  have rowsList : List.filterMapM
      (lowerDecl mod.program (cachedDeclarationNames mod.program)) mod.program.decls.toList =
      .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]
    rfl
  have goodFunctions : ∀ fn ∈ source.functions, onlyReadRuntime fn.body := by
    intro fn fnMember
    have fnListMember : fn ∈ source.functions.toList := by simpa using fnMember
    obtain ⟨d, declMember, result⟩ := filterMapM_source_of_mem rowsList
      fnListMember
    have declarationMember : d ∈ mod.program.decls := Array.mem_toList_iff.mp declMember
    rcases fragment d declarationMember with
      ⟨_, code, n, k, isCode, chain⟩ | ⟨attr, kind, isExtern, _abi⟩
    · have typed := (Spec.checkModule_sound checked).typed.declarations d declarationMember
      obtain ⟨ty, g, _typeEq, _params, typedCode⟩ := typed
      rw [isCode] at typedCode
      have names := (Spec.checkModule_sound checked).typed.names
      have found := findDecl_of_nameUnique_mem names declarationMember rfl
      have unique := checkedModule_declarationParams_nodup checked found
      obtain ⟨_order, compiled⟩ := regular_lower unique isCode result
      exact chain.only_read_runtime typedCode compiled
    · simp [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates,
        isExtern, pure, Except.pure] at result
  exact collectRuntimeOps_good goodFunctions

private theorem lower_success_imports {program : ImpureProgram} {source : Fir.Wasm.Module}
    (lowered : lower program = .ok source) :
    ∃ externals, program.decls.filterMapM externalDeclarationRow = .ok externals ∧
      source.imports = source.runtimeOperations.mapIdx runtimeImport ++ externals := by
  obtain ⟨_, externals, _, rows, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp lowered
  exact ⟨externals, rows, rfl⟩

theorem ReadProgram.no_cache (fragment : ReadProgram program) :
    cachedDeclarationNames program = #[] := by
  have hFirst : program.decls.foldl (fun names decl =>
      match decl.value with
      | .code code => collectCachedCallsCode names code
      | .extern _ => names) #[] = #[] := by
    apply stable_fold
    intro d member
    rcases fragment d member with
      ⟨_, body, count, cost, value, chain⟩ | ⟨attr, kind, value, abi⟩
    · simp only [value]
      exact readBody_no_cache chain #[]
    · simp [value]
  have hEq : cachedDeclarationNames program =
      program.decls.foldl (fun names decl =>
        if isCachedConstantDecl decl then addUniqueName names decl.name else names)
      (program.decls.foldl (fun names decl =>
        match decl.value with
        | .code code => collectCachedCallsCode names code
        | .extern _ => names) #[]) := rfl
  rw [hEq, hFirst]
  apply stable_fold
  intro d member
  rcases fragment d member with
    ⟨hNonempty, _, _, _, value, _⟩ | ⟨_, _, value, _⟩
  · simp [isCachedConstantDecl, value, hNonempty]
  · simp [isCachedConstantDecl, value]

private theorem route_empty {source : Fir.Wasm.Module} (none : source.initializers = #[])
    (entries : Array Name) : route source entries = .ok source := by
  unfold route
  rw [← Array.foldlM_toList]
  generalize entries.toList = names
  induction names with
  | nil => rfl
  | cons name rest ih =>
      have skip : routeOne source name = .ok source := by
        simp [routeOne, none, pure, Except.pure]
      rw [List.foldlM_cons, skip]
      exact ih

theorem ReadProgram.empty_initializers (fragment : ReadProgram program)
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry) :
    art.artifact.symbolic.initializers = #[] := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, _runtimeOps,
      _functions⟩ := Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables
    lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have same : route lowered entries = .ok art.artifact.symbolic := routeSuccess
  have noOp : route lowered entries = .ok lowered :=
    route_empty loweredEmpty entries
  have equal : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans same)
  rw [← equal]
  exact loweredEmpty

theorem ReadProgram.artifact_runtime_ops {mod : Spec.Module} (fragment : ReadProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    ∀ op ∈ art.artifact.symbolic.runtimeOperations, ReadRuntimeOp op := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  intro op member
  rw [← same, runtimeOps] at member
  obtain ⟨_, _, hOpsEq⟩ := (Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.2.1
  rw [hOpsEq, fragment.no_cache, addDeclaredCacheOps_empty] at member
  exact fragment.runtime_ops accepted.start.1 sourceLowered op member

private theorem ReadRuntimeOp.concrete_resolves {operation : RuntimeOp}
    (readable : ReadRuntimeOp operation) (wellFormed : operation.abiWellFormed = true) :
    ConcreteRuntimeImportResolves operation := by
  cases readable with
  | allocCtor info result =>
      refine ⟨FirTalos.Concrete.allocCtorFn info #[] result, rfl, ?_, ?_⟩ <;> rfl
  | objectProj index result =>
      change result.isObjectField = true at wellFormed
      cases result <;>
        simp_all [ConcreteRuntimeImportResolves, FirTalos.Concrete.hostFn?,
          Fir.Wasm.RuntimeOp.signature, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType,
          AbiKind.isObjectField, FirTalos.Concrete.objectProjFn]
  | usizeProj index =>
      refine ⟨FirTalos.Concrete.usizeProjFn index, rfl, ?_, ?_⟩ <;> rfl
  | scalarProj index offset result notUSize =>
      change result.isScalar = true at wellFormed
      cases result with
      | uint8 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint8,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | uint16 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint16,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | uint32 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint32,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | uint64 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint64,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | float32 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .float32,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | float => exact ⟨FirTalos.Concrete.scalarProjFn index offset .float,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | usize => exact False.elim (notUSize rfl)
      | object => simp [AbiKind.isScalar] at wellFormed
      | tagged => simp [AbiKind.isScalar] at wellFormed
      | tobject => simp [AbiKind.isScalar] at wellFormed
      | erased => simp [AbiKind.isScalar] at wellFormed
      | reuseToken => simp [AbiKind.isScalar] at wellFormed
  | unbox kind =>
      change kind.isScalar = true at wellFormed
      cases kind with
      | uint8 => exact ⟨FirTalos.Concrete.unboxFn .uint8, rfl, rfl, rfl⟩
      | uint16 => exact ⟨FirTalos.Concrete.unboxFn .uint16, rfl, rfl, rfl⟩
      | uint32 => exact ⟨FirTalos.Concrete.unboxFn .uint32, rfl, rfl, rfl⟩
      | uint64 => exact ⟨FirTalos.Concrete.unboxFn .uint64, rfl, rfl, rfl⟩
      | usize => exact ⟨FirTalos.Concrete.unboxFn .usize, rfl, rfl, rfl⟩
      | float32 => exact ⟨FirTalos.Concrete.unboxFn .float32, rfl, rfl, rfl⟩
      | float => exact ⟨FirTalos.Concrete.unboxFn .float, rfl, rfl, rfl⟩
      | object => simp [AbiKind.isScalar] at wellFormed
      | tagged => simp [AbiKind.isScalar] at wellFormed
      | tobject => simp [AbiKind.isScalar] at wellFormed
      | erased => simp [AbiKind.isScalar] at wellFormed
      | reuseToken => simp [AbiKind.isScalar] at wellFormed
  | shared =>
      refine ⟨FirTalos.Concrete.isSharedFn, rfl, ?_, ?_⟩ <;> rfl

private theorem externalTypes_result_singleton
    {types : Fir.Wasm.ExternalTypes} {signature : Fir.Wasm.Signature} {kind : AbiKind}
    (valid : types.signature = .ok signature)
    (kindOk : abiKind? types.result = .ok (some kind)) : signature.results.size = 1 := by
  unfold Fir.Wasm.ExternalTypes.signature at valid
  obtain ⟨params, paramsValid, afterParams⟩ := validator_bind_ok valid
  obtain ⟨results, resultsValid, finished⟩ := validator_bind_ok afterParams
  have expectedResults : Fir.Wasm.resultKinds types.result = .ok #[kind] := by
    simp [Fir.Wasm.resultKinds, kindOk, Bind.bind, Except.bind, pure, Except.pure]
  rw [expectedResults] at resultsValid
  have resultsEq : results = #[kind] := by
    injection resultsValid with equal
    exact equal.symm
  subst results
  have signatureEq : signature = { params, results := #[kind] } := by
    injection finished with equal
    exact equal.symm
  rw [signatureEq]
  rfl

private theorem externalImport_result_singleton
    {declaration : LCNF.Decl .impure} {sourceImport : Fir.Wasm.Import} {kind : AbiKind}
    (kindOk : abiKind? declaration.type = .ok (some kind))
    (imported : Fir.Wasm.externalImport declaration = .ok sourceImport) :
    sourceImport.signature.results.size = 1 := by
  let externalTypes : Fir.Wasm.ExternalTypes := {
    params := declaration.params.map (·.type)
    result := declaration.type }
  unfold Fir.Wasm.externalImport at imported
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at imported
  split at imported
  · cases imported
  · cases imported
    exact externalTypes_result_singleton (by assumption) kindOk

theorem ReadProgram.resolved_hosts {mod : Spec.Module} (fragment : ReadProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, imports, _exports, initializers, runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  obtain ⟨externalImports, externalRows, importsAppend⟩ := lower_success_imports sourceLowered
  have externalRowsList : mod.program.decls.toList.filterMapM externalDeclarationRow =
      .ok externalImports.toList := by
    rw [← Array.toList_filterMapM, externalRows]
    rfl
  have validated := adapt_source_valid art.artifact.adaptedFromSource
  have runtimeHosts : ∀ operation ∈ art.artifact.symbolic.runtimeOperations.toList,
      ConcreteRuntimeImportResolves operation := by
    intro operation member
    have artifactMember := member
    have operationsValid := validateOperations_ok_of_validateModule validated
    have wellFormed := validateOperations_abiWellFormed
      art.artifact.symbolic.runtimeOperations.toList 0 operationsValid operation
      artifactMember
    have readable := fragment.artifact_runtime_ops art accepted operation
      (Array.mem_toList_iff.mp artifactMember)
    exact ReadRuntimeOp.concrete_resolves readable wellFormed
  have externalOneResult : ∀ sourceImport ∈ art.artifact.symbolic.imports.toList,
      ExternalImportResolverShape sourceImport := by
    intro sourceImport member
    have sourceMember : sourceImport ∈ source.imports.toList := by
      rw [← same, imports] at member
      exact member
    rw [importsAppend] at sourceMember
    rcases Array.mem_append.mp (Array.mem_toList_iff.mp sourceMember) with
      runtimeMember | externalMember
    · have mappedMember : sourceImport ∈ source.runtimeOperations.toList.mapIdx
            (fun index operation => Fir.Wasm.runtimeImport index operation) := by
          simpa [Array.toList_mapIdx] using Array.mem_toList_iff.mpr runtimeMember
      obtain ⟨index, bound, eq⟩ := List.mem_mapIdx.mp mappedMember
      subst sourceImport
      simp [ExternalImportResolverShape, Fir.Wasm.runtimeImport]
    · obtain ⟨declaration, declarationMember, rowResult⟩ :=
        filterMapM_source_of_mem externalRowsList (Array.mem_toList_iff.mpr externalMember)
      have declarationMember' : declaration ∈ mod.program.decls :=
        Array.mem_toList_iff.mp declarationMember
      rcases fragment declaration declarationMember' with
        ⟨_, body, count, cost, isCode, chain⟩ | ⟨attr, kind, isExtern, kindOk⟩
      · simp [externalDeclarationRow, isCode, pure, Except.pure] at rowResult
      · have imported : Fir.Wasm.externalImport declaration = .ok sourceImport := by
          unfold externalDeclarationRow at rowResult
          rw [isExtern] at rowResult
          cases result : Fir.Wasm.externalImport declaration with
          | error error => simp [result] at rowResult
          | ok import_ =>
              simp only [result, Bind.bind, Except.bind, pure, Except.pure,
                Except.ok.injEq] at rowResult
              injection rowResult with equal
              simpa [equal] using result
        have keyEq := (Fir.Wasm.externalImport_names imported).1
        have resultSize := externalImport_result_singleton kindOk imported
        simp [ExternalImportResolverShape, keyEq, resultSize]
  exact FirTalos.Concrete.resolveHosts_ok_of_validated_readShapes
    art.artifact.symbolic validated runtimeHosts externalOneResult

/-- A checked module containing only read-only code entries and concrete
single-result externals supplies the import and initializer premises for each
accepted read-only entry contract. -/
theorem ReadProgram.meetsContract
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType} {count cost : Nat}
    (fragment : ReadProgram mod.program)
    (chain : ReadBody body count cost)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty) (lane : ImmediateReturn ty)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    MeetsContract (hostedModel services) art oracle tgt := by
  obtain ⟨hosts, resolved⟩ := fragment.resolved_hosts art accepted
  exact chain.meetsContract art accepted admissible found regular isCode repr lane
    resolved (fragment.empty_initializers art) services tgt ordinary

end FirTalos.HostedSteps
