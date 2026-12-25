import Batteries.Tactic.OpenPrivate
import FirTalos.HostedDecrement
import FirTalos.HostedReadModule
import FirTalos.HostedAllocateStep

/-!
# Balanced RC, allocation, and projection programs on the hosted model

Composes `HostedIncrement`, `HostedDecrement`, `HostedReadModule`, and
`HostedAllocateStep` into a universally quantified `MeetsContract` theorem
for compiled modules whose bodies contain arbitrary finite sequences of:
- checked and unchecked nonpersistent `inc` and `dec`
- persistent `inc` and `dec`
- heap-allocating reference constructors and immediate empty constructors
- scalar literals
- constructor/scalar/unbox/isShared projections
- direct scalar, tagged, or object returns.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program Elided.lower from FirTalos.HostedContinuation
open private return_compiled return_source return_adapted execute_return from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private load_constructor from FirTalos.HostedConstructors
open private alloc_return from FirTalos.HostedAllocation
open private routeOne from Fir.Wasm.Emit.CachedExport
open private hostedCompile_lower_and_route lower_functions_of_success filterMapM_source_of_mem
  findDecl_of_nameUnique_mem from FirTalos.HostedBackend
open private validateOperations_ok_of_validateModule validateOperations_abiWellFormed
  validator_bind_ok from FirTalos.HostedReadResolver
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
open private hostedAtomic_emitted from FirTalos.HostedTrace
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private no_fields from FirTalos.HostedInline

/-! ## Fragment syntax -/

/-- Straight-line code combining scalar literals, immediate and heap-allocating
constructors, read-only projections/unbox/sharing queries, checked/unchecked
nonpersistent `inc`/`dec`, persistent `inc`/`dec`, and direct scalar/tagged/object
returns. -/
inductive BalancedRCBody : Spec.Code → Nat → Prop where
  | done (x : FVarId) : BalancedRCBody (.return x) 0
  | literal {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code} {n : Nat}
      (value : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
      (rest : BalancedRCBody tail n) : BalancedRCBody (.let d tail) (n + 1)
  | enumCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code} {n : Nat}
      (value : d.value = .ctor info #[]) (tag : info.isRef = false)
      (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (rest : BalancedRCBody tail n) : BalancedRCBody (.let d tail) (n + 1)
  | refCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
      {tail : Spec.Code} {n : Nat}
      (value : d.value = .ctor info raw) (ref : info.isRef = true)
      (rest : BalancedRCBody tail n) : BalancedRCBody (.let d tail) (n + 1)
  | read {d : LCNF.LetDecl .impure} {tail : Spec.Code} {n : Nat}
      (kind : ReadBinding d) (rest : BalancedRCBody tail n) :
      BalancedRCBody (.let d tail) (n + 1)
  | inc {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code} {n : Nat}
      (rest : BalancedRCBody tail n) :
      BalancedRCBody (.inc x amount check false tail) (n + 1)
  | dec {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat}
      {tail : Spec.Code} {n : Nat}
      (rest : BalancedRCBody tail n) :
      BalancedRCBody (.dec x amount check false known tail) (n + 1)
  | persistent {code tail : Spec.Code} {n : Nat}
      (skip : Elided code tail) (rest : BalancedRCBody tail n) :
      BalancedRCBody code (n + 1)

/-- A module whose code declarations are `BalancedRCBody` bodies. External
declarations are unrestricted because `resolveHosts_ok_of_validated` handles
both value-returning and `void` externals unconditionally. -/
def BalancedRCProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls,
    (∃ body count, d.value = .code body ∧ BalancedRCBody body count) ∨
    (∃ attr, d.value = .extern attr)

/-! ## Module lowering, cache-freedom, tail-call invariance, and host resolution -/

private theorem stable_fold_rc {α β : Type} {xs : Array α} {step : β → α → β} (s : β)
    (stable : ∀ x ∈ xs, step s x = s) : xs.foldl step s = s := by
  rw [← Array.foldl_toList]
  have keep : ∀ x ∈ xs.toList, step s x = s := by simpa using stable
  generalize xs.toList = items at keep ⊢
  induction items with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, keep x (by simp)]
      exact ih fun y h => keep y (List.mem_cons_of_mem _ h)

private theorem balancedRCBody_no_cache {body : Spec.Code} {count : Nat}
    (chain : BalancedRCBody body count) (names : Array Name) :
    collectCachedCallsCode names body = names := by
  induction chain generalizing names with
  | done x => simp [collectCachedCallsCode]
  | literal value _ _ ih => simpa [collectCachedCallsCode, value] using ih names
  | enumCtor value _ _ _ _ ih => simpa [collectCachedCallsCode, value] using ih names
  | refCtor value _ _ ih => simpa [collectCachedCallsCode, value] using ih names
  | read kind _ ih => cases kind <;> simp [collectCachedCallsCode, *]
  | inc _ ih => simpa [collectCachedCallsCode] using ih names
  | dec _ ih => simpa [collectCachedCallsCode] using ih names
  | persistent skip _ ih => cases skip <;> simpa [collectCachedCallsCode] using ih names

theorem BalancedRCProgram.no_cache {program : ImpureProgram}
    (fragment : BalancedRCProgram program) :
    cachedDeclarationNames program = #[] := by
  unfold cachedDeclarationNames
  apply stable_fold_rc
  intro d member
  rcases fragment d member with ⟨body, count, value, chain⟩ | ⟨attr, value⟩
  · simp only [value]
    exact balancedRCBody_no_cache chain #[]
  · simp [value]

private theorem route_empty_rc {source : Fir.Wasm.Module} (none : source.initializers = #[])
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

theorem BalancedRCProgram.empty_initializers {program : ImpureProgram}
    {entries : Array Name} {entry : Name}
    (fragment : BalancedRCProgram program)
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry) :
    art.artifact.symbolic.initializers = #[] := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, _runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_rc loweredEmpty entries
  have equal : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  rw [← equal]
  exact loweredEmpty

private theorem containsDirectSelfTailCall_operands (fn : Fir.Wasm.Function)
    (raw : List Spec.Arg) {rest : List Fir.Wasm.Instruction}
    (hRest : containsDirectSelfTailCall fn rest = false) :
    containsDirectSelfTailCall fn (raw.map operand ++ rest) = false := by
  induction raw with
  | nil => exact hRest
  | cons arg args ih =>
      cases arg with
      | erased =>
          simp only [List.map_cons, operand, List.cons_append]
          exact ih
      | fvar y =>
          simp only [List.map_cons, operand, List.cons_append]
          exact ih
      | type _ hTy => nomatch hTy

theorem BalancedRCBody.unchanged {body : Spec.Code} {count : Nat}
    {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
    (chain : BalancedRCBody body count)
    (compiled : compileCode ctx body = .ok fn.body) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
  have absent {code : List Fir.Wasm.Instruction}
      (ok : compileCode ctx body = .ok code) :
      containsDirectSelfTailCall fn code = false := by
    clear compiled
    induction chain generalizing ctx code with
    | done x => rw [return_compiled ok]; rfl
    | @literal d lit _ _ rhs scalar _ ih =>
        obtain ⟨value, rest, head, last, rfl⟩ := compileCode_let_inv ok
        obtain ⟨k, _, _, rfl⟩ := literal_compiled rhs head
        cases lit with
        | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
        | str s => exact False.elim (scalar ⟨_, .str s⟩)
        | _ => exact ih (code := rest) last
    | enumCtor rhs _ _ _ _ ih =>
        obtain ⟨value, rest, head, last, rfl⟩ := compileCode_let_inv ok
        obtain ⟨_, rfl⟩ := enum_compiled rhs head
        exact ih (code := rest) last
    | refCtor rhs _ _ ih =>
        obtain ⟨value, rest, head, last, rfl⟩ := compileCode_let_inv ok
        obtain ⟨kinds, result, rfl, _⟩ := compiled_constructor rhs head
        rw [List.append_assoc, List.append_assoc, Array.toList_map]
        exact containsDirectSelfTailCall_operands fn _ (ih (code := rest) last)
    | read kind _ ih =>
        obtain ⟨value, rest, head, last, rfl⟩ := compileCode_let_inv ok
        obtain ⟨_, _, _, rfl⟩ := kind.lower head
        exact ih (code := rest) last
    | inc _ ih =>
        obtain ⟨rest, last, rfl⟩ := compileCode_inc_nonPersistent_inv ok
        exact ih (code := rest) last
    | dec _ ih =>
        obtain ⟨rest, last, rfl⟩ := compileCode_dec_nonPersistent_inv ok
        exact ih (code := rest) last
    | persistent skip _ ih =>
        rw [Elided.lower skip] at ok
        exact ih ok
  simp only [Fir.Wasm.Emit.TailCall.rewriteFunction, absent compiled, Bool.not_false, ↓reduceIte]

theorem BalancedRCBody.lowered {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {decl : Spec.Decl} {body : Spec.Code} {count : Nat}
    (chain : BalancedRCBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body) :
    lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
  obtain ⟨_, d, raw, lookup, lowered, row⟩ :=
    hostedCompiled_origin art (accepted_start accepted).1
  rw [found] at lookup
  cases lookup
  have checked := (accepted_start accepted).1
  have unique := checkedModule_declarationParams_nodup checked found
  obtain ⟨_, compiled⟩ := regular_lower unique isCode lowered
  have free := CacheArity.regular_not_cached mod entry checked found regular
  rw [row free, chain.unchanged compiled]
  exact lowered

/-- Runtime operations that can be emitted by a `BalancedRCBody`. -/
inductive BalancedRCRuntimeOp : RuntimeOp → Prop where
  | allocCtor (info fields result) : BalancedRCRuntimeOp (.allocCtor info fields result)
  | objectProj (i result) : BalancedRCRuntimeOp (.objectProj i result)
  | usizeProj (i) : BalancedRCRuntimeOp (.usizeProj i)
  | scalarProj (i off result) (notUSize : result ≠ .usize) :
      BalancedRCRuntimeOp (.scalarProj i off result)
  | unbox (kind) : BalancedRCRuntimeOp (.unbox kind)
  | shared : BalancedRCRuntimeOp .isShared
  | inc (amount check) : BalancedRCRuntimeOp (.inc amount check)
  | dec (amount check known) : BalancedRCRuntimeOp (.dec amount check known)

def onlyBalancedRCRuntime : List Instruction → Prop
  | [] => True
  | .call (.runtime op) :: rest => BalancedRCRuntimeOp op ∧ onlyBalancedRCRuntime rest
  | .block _ body :: rest => onlyBalancedRCRuntime body ∧ onlyBalancedRCRuntime rest
  | .loop _ body :: rest => onlyBalancedRCRuntime body ∧ onlyBalancedRCRuntime rest
  | .ifElse yes no :: rest =>
      onlyBalancedRCRuntime yes ∧ onlyBalancedRCRuntime no ∧ onlyBalancedRCRuntime rest
  | _ :: rest => onlyBalancedRCRuntime rest
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals omega

private theorem onlyBalancedRCRuntime_operands (raw : List Spec.Arg)
    {rest : List Instruction} (hb : onlyBalancedRCRuntime rest) :
    onlyBalancedRCRuntime (raw.map operand ++ rest) := by
  induction raw with
  | nil => exact hb
  | cons arg args ih =>
      cases arg with
      | erased =>
          simp only [List.map_cons, operand, List.cons_append, onlyBalancedRCRuntime]
          exact ih
      | fvar y =>
          simp only [List.map_cons, operand, List.cons_append, onlyBalancedRCRuntime]
          exact ih
      | type _ hTy => nomatch hTy

private def BalancedRCRuntimeState (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  ∀ op ∈ state.1, BalancedRCRuntimeOp op

private theorem onlyBalancedRCRuntime_fold_good (code : List Instruction)
    (allowed : onlyBalancedRCRuntime code)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (good : BalancedRCRuntimeState state) :
    BalancedRCRuntimeState (code.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) := by
  cases code with
  | nil => simpa using good
  | cons instruction rest =>
      have restAllowed : onlyBalancedRCRuntime rest := by
        cases instruction with
        | call target =>
            cases target with
            | declaration _ => simp_all [onlyBalancedRCRuntime]
            | runtime _ => simp_all [onlyBalancedRCRuntime]
        | _ => simp_all [onlyBalancedRCRuntime]
      have afterHead : BalancedRCRuntimeState
          (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state instruction) := by
        cases instruction with
        | call target =>
            cases target with
            | runtime op =>
                simp [onlyBalancedRCRuntime] at allowed
                have opAllowed : BalancedRCRuntimeOp op := allowed.1
                simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
                by_cases seen : state.2.contains op
                · simp only [seen]; exact good
                · simp only [seen]
                  intro other member
                  rcases Array.mem_push.mp member with old | equal
                  · exact good other old
                  · cases equal; exact opAllowed
            | declaration _ =>
                simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
        | block _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyBalancedRCRuntime] at allowed
            exact onlyBalancedRCRuntime_fold_good body allowed.1 state good
        | loop _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyBalancedRCRuntime] at allowed
            exact onlyBalancedRCRuntime_fold_good body allowed.1 state good
        | ifElse yes no =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyBalancedRCRuntime] at allowed
            have first := onlyBalancedRCRuntime_fold_good yes allowed.1 state good
            exact onlyBalancedRCRuntime_fold_good no allowed.2.1 _ first
        | _ => simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
      exact onlyBalancedRCRuntime_fold_good rest restAllowed _ afterHead
termination_by sizeOf code
decreasing_by
  all_goals (subst_vars; simp_wf)
  all_goals omega

private theorem collectRuntimeOps_balancedRC_good {functions : Array Fir.Wasm.Function}
    (goodFunctions : ∀ fn ∈ functions, onlyBalancedRCRuntime fn.body) :
    ∀ op ∈ Fir.Wasm.collectRuntimeOps functions, BalancedRCRuntimeOp op := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  rw [← Array.foldl_toList]
  let state0 : Array RuntimeOp × Std.HashSet RuntimeOp :=
    (#[], Std.HashSet.emptyWithCapacity functions.size)
  have stateGood : BalancedRCRuntimeState state0 := by
    intro op member; simp [state0] at member
  have go : ∀ rows : List Fir.Wasm.Function,
      (∀ fn ∈ rows, onlyBalancedRCRuntime fn.body) →
      ∀ state, BalancedRCRuntimeState state →
        BalancedRCRuntimeState (rows.foldl (fun state fn =>
          fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) state) := by
    intro rows
    induction rows with
    | nil => intro _ state good; simpa using good
    | cons fn rest ih =>
        intro permitted state good
        have bodyGood := onlyBalancedRCRuntime_fold_good fn.body
          (permitted fn (by simp)) state good
        have tailGood := ih
          (fun other member => permitted other (List.mem_cons_of_mem _ member))
          (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) bodyGood
        simpa only [List.foldl_cons] using tailGood
  have finalGood := go functions.toList (fun fn member => goodFunctions fn
    (Array.mem_toList_iff.mp member)) state0 stateGood
  simpa [state0, BalancedRCRuntimeState, Array.foldl_toList] using finalGood

private theorem check_let_tail_rc {g : Spec.Check.Context}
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
      | error _ => simp [head, bind, Except.bind] at checked
      | ok _ =>
          simp only [head, bind, Except.bind] at checked
          exact ⟨t, _, rfl, head, checked⟩

private theorem check_sproj_not_usize_rc {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {i off : Nat} {x : FVarId} {ty : ScalarType}
    (rhs : d.value = .sproj i off x)
    (head : Spec.Check.letDecl g (.scalar ty) d.value = .ok ()) : ty ≠ .usize := by
  intro equal
  subst ty
  unfold Spec.Check.letDecl at head
  rw [rhs] at head
  have different : (ImpureType.scalar ScalarType.usize !=
      ImpureType.scalar ScalarType.usize) = false := by decide
  cases heap : g.heap x <;>
    simp [heap, different, Spec.Check.requireThat, bind, Except.bind] at head

private theorem check_inc_tail_rc {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {tail : Spec.Code}
    (checked : Spec.Check.code g (.inc x amount check persistent tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_dec_tail_rc {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {known : Option Nat} {tail : Spec.Code}
    (checked : Spec.Check.code g (.dec x amount check persistent known tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  cases known with
  | none => exact checked
  | some _ =>
      obtain ⟨_, _, checked⟩ := validator_bind_ok checked
      exact checked

theorem BalancedRCBody.only_runtime_ops {body : Spec.Code} {count : Nat}
    (chain : BalancedRCBody body count)
    {g : Spec.Check.Context} {ctx : Fir.Wasm.Context} {code : List Instruction}
    (checked : Spec.Check.code g body = .ok ())
    (compiled : compileCode ctx body = .ok code) :
    onlyBalancedRCRuntime code := by
  induction chain generalizing g ctx code with
  | done x =>
      rw [return_compiled compiled]
      simp [onlyBalancedRCRuntime]
  | @literal d lit tail n rhs scalar _ ih =>
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_rc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨kind, _, _, valueEq⟩ := literal_compiled rhs valueCompiled
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          rw [bodyEq, valueEq]
          simpa [onlyBalancedRCRuntime, compileLiteral] using ih tailChecked restCompiled
  | @enumCtor d info tail n rhs tag bound kept _ ih =>
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_rc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨kind, constructorCode⟩ := enum_compiled rhs valueCompiled
      rw [bodyEq, constructorCode]
      simp [onlyBalancedRCRuntime, BalancedRCRuntimeOp.allocCtor, ih tailChecked restCompiled]
  | @refCtor d info raw tail n rhs ref _ ih =>
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_rc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨kinds, result, valueEq, _⟩ := compiled_constructor rhs valueCompiled
      rw [bodyEq, valueEq, List.append_assoc, List.append_assoc, Array.toList_map]
      apply onlyBalancedRCRuntime_operands raw.toList
      simp only [List.cons_append, List.nil_append, onlyBalancedRCRuntime]
      exact ⟨.allocCtor info kinds result, ih tailChecked restCompiled⟩
  | @read d tail n kind _ ih =>
      obtain ⟨checkedTy, _, typeFromCheck, headChecked, tailChecked⟩ := check_let_tail_rc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      have restAllowed := ih tailChecked restCompiled
      cases kind with
      | object i x rhs kept =>
          obtain ⟨kResult, valueEq⟩ := projection_compiled rhs valueCompiled
          rw [bodyEq, valueEq]
          simp [onlyBalancedRCRuntime, restAllowed, BalancedRCRuntimeOp.objectProj]
      | usize i x rhs =>
          rw [bodyEq, usize_compiled rhs valueCompiled]
          simp [onlyBalancedRCRuntime, restAllowed, BalancedRCRuntimeOp.usizeProj]
      | scalar i off x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          have sameTy : checkedTy = .scalar scalarTy :=
            Option.some.inj (typeFromCheck.symm.trans scalarType)
          subst checkedTy
          have notUSize : scalarTy ≠ .usize := check_sproj_not_usize_rc rhs headChecked
          rw [bodyEq, scalar_compiled rhs scalarType valueCompiled]
          have laneNotUSize : (scalarKind scalarTy).abiKind ≠ .usize := by
            cases scalarTy <;> first
              | exact False.elim (notUSize rfl)
              | simp [scalarKind, BoxedScalarKind.abiKind]
          simp [onlyBalancedRCRuntime, restAllowed, BalancedRCRuntimeOp.scalarProj, laneNotUSize]
      | unbox x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          rw [bodyEq, unbox_compiled rhs scalarType valueCompiled]
          simp [onlyBalancedRCRuntime, restAllowed, BalancedRCRuntimeOp.unbox]
      | shared x rhs =>
          rw [bodyEq, shared_compiled rhs valueCompiled]
          simp [onlyBalancedRCRuntime, restAllowed, BalancedRCRuntimeOp.shared]
  | inc _ ih =>
      have tailChecked := check_inc_tail_rc checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_inc_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyBalancedRCRuntime, BalancedRCRuntimeOp.inc, ih tailChecked restCompiled]
  | dec _ ih =>
      have tailChecked := check_dec_tail_rc checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_dec_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyBalancedRCRuntime, BalancedRCRuntimeOp.dec, ih tailChecked restCompiled]
  | @persistent code' tail' _ skip _ ih =>
      have tailChecked : Spec.Check.code g tail' = .ok () := by
        cases skip with
        | inc => exact check_inc_tail_rc checked
        | dec => exact check_dec_tail_rc checked
      rw [Elided.lower skip] at compiled
      exact ih tailChecked compiled

private theorem BalancedRCRuntimeOp.concrete_resolves {operation : RuntimeOp}
    (allowed : BalancedRCRuntimeOp operation) (wellFormed : operation.abiWellFormed = true) :
    ConcreteRuntimeImportResolves operation := by
  cases allowed with
  | allocCtor info fields result =>
      exact ⟨FirTalos.Concrete.allocCtorFn info fields result, rfl, rfl, rfl⟩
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
  | inc amount check =>
      refine ⟨FirTalos.Concrete.incrementFn amount check, rfl, ?_, ?_⟩ <;> rfl
  | dec amount check known =>
      refine ⟨FirTalos.Concrete.decrementFn amount check known, rfl, ?_, ?_⟩ <;> rfl

theorem BalancedRCProgram.resolved_hosts {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : BalancedRCProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_rc loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  have checked := (accepted_start accepted).1
  have rows := lower_functions_of_success sourceLowered
  have rowsList : List.filterMapM
      (lowerDecl mod.program (cachedDeclarationNames mod.program)) mod.program.decls.toList =
      .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  have goodFunctions : ∀ fn ∈ source.functions, onlyBalancedRCRuntime fn.body := by
    intro fn fnMember
    obtain ⟨d, declMember, result⟩ := filterMapM_source_of_mem rowsList
      (by simpa using fnMember)
    have declarationMember : d ∈ mod.program.decls := Array.mem_toList_iff.mp declMember
    rcases fragment d declarationMember with ⟨code, n, isCode, chain⟩ | ⟨attr, isExtern⟩
    · have typed := (Spec.checkModule_sound checked).typed.declarations d declarationMember
      obtain ⟨ty, g, _typeEq, _params, typedCode⟩ := typed
      rw [isCode] at typedCode
      have names := (Spec.checkModule_sound checked).typed.names
      have found := findDecl_of_nameUnique_mem names declarationMember rfl
      have unique := checkedModule_declarationParams_nodup checked found
      obtain ⟨_order, compiled⟩ := regular_lower unique isCode result
      exact chain.only_runtime_ops typedCode compiled
    · simp [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates,
        isExtern, pure, Except.pure] at result
  have validated := adapt_source_valid art.artifact.adaptedFromSource
  have runtimeHosts : ∀ operation ∈ art.artifact.symbolic.runtimeOperations.toList,
      ConcreteRuntimeImportResolves operation := by
    intro operation member
    have operationsValid := validateOperations_ok_of_validateModule validated
    have wellFormed := validateOperations_abiWellFormed
      art.artifact.symbolic.runtimeOperations.toList 0 operationsValid operation member
    have inSource : operation ∈ collectRuntimeOps source.functions := by
      have m' : operation ∈ art.artifact.symbolic.runtimeOperations :=
        Array.mem_toList_iff.mp member
      rw [← same, runtimeOps,
        (Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.2.1] at m'
      exact m'
    exact (collectRuntimeOps_balancedRC_good goodFunctions operation inSource).concrete_resolves
      wellFormed
  exact FirTalos.Concrete.resolveHosts_ok_of_validated art.artifact.symbolic validated runtimeHosts

/-! ## Structured path extraction from `atTime` -/

private theorem targetStep_to_structuredStep
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {n : Nat} {before after : StructuredWasmState Host}
    (step : returnMachine cache trap wm env n before = .inr after) :
    StructuredWasmStep wm env before after := by
  obtain ⟨store, ctrl, frames⟩ := before
  unfold returnMachine targetStepWithTerminal at step
  dsimp only at step
  split at step
  · cases step
  · cases step
  · cases step; exact .haltFallthrough
  · cases step; exact .leaveLabel
  · cases step; exact .leaveLoop
  · cases step; exact .leaveCall
  · cases step; exact .haltReturn
  · cases step; exact .returnLabel
  · cases step; exact .returnLoop
  · cases step; exact .returnCall
  · cases step; exact .breakLabelZero
  · cases step; exact .breakLabelSucc
  · cases step; exact .breakLoopZero
  · cases step; exact .breakLoopSucc
  · cases step
  · cases step; exact .enterBlock
  · cases step
  · cases step; exact .enterLoop
  · cases step
  · rename_i _ locals p r thenBody elseBody rest
    cases hVals : locals.values with
    | nil => simp [hVals] at step
    | cons head vs =>
        cases head with
        | i32 c =>
            simp only [hVals] at step
            by_cases hZero : c = 0
            · subst hZero
              simp only [↓reduceIte, Sum.inr.injEq] at step
              subst after
              have hEq : locals = { locals with values := .i32 0 :: vs } := by
                cases locals; simp_all
              rw [hEq]
              exact .enterIffElse
            · simp only [hZero, ↓reduceIte, Sum.inr.injEq] at step
              subst after
              have hEq : locals = { locals with values := .i32 c :: vs } := by
                cases locals; simp_all
              rw [hEq]
              exact .enterIffThen hZero
        | _ => simp [hVals] at step
  · cases step
  · cases step; exact .beginBreak
  · cases step; exact .beginReturn
  · rename_i _ locals id rest
    cases hImp : wm.imports[id]? with
    | some imp =>
        simp only [hImp] at step
        cases hExec : Wasm.execOne 1 wm store locals (.call id) env with
        | Fallthrough nextStore nextLocals =>
            simp only [hExec, Sum.inr.injEq] at step
            subst after
            exact .importedCall hImp hExec
        | _ => simp [hExec] at step
    | none =>
        simp only [hImp] at step
        cases hFn : wm.funcs[id - wm.imports.length]? with
        | none => simp [hFn] at step
        | some f =>
            simp only [hFn, Sum.inr.injEq] at step
            subst after
            exact .enterCall hImp hFn
  · split at step
    · rename_i hAt
      split at step
      · rename_i nextStore nextLocals hExec
        cases step
        exact .atomic (hostedAtomic_emitted hAt) hExec
      · cases step
      · cases step
    · cases step

theorem finitePath_of_atTime_returnMachine
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {start state : StructuredWasmState Host} {k : Nat}
    (reached : atTime (returnMachine cache trap wm env) start k = .inr state) :
    FinitePath (StructuredWasmStep wm env) k start state := by
  induction k generalizing state with
  | zero =>
      cases reached
      exact .refl _
  | succ k ih =>
      rw [atTime_succ] at reached
      cases prev : atTime (returnMachine cache trap wm env) start k with
      | inl _ => rw [prev] at reached; cases reached
      | inr mid =>
          rw [prev] at reached
          exact (ih prev).trans (.single (targetStep_to_structuredStep reached))

/-! ## Oracle independence and strict-ownership return closure -/

private theorem step_oracle_indep_code
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {o₁ o₂ : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {body : Spec.Code} {fr : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} :
    Spec.step mod policy o₁ ⟨.code sc body, fr, rt⟩ =
      Spec.step mod policy o₂ ⟨.code sc body, fr, rt⟩ := by
  simp [Spec.step, Spec.advance]

private theorem spec_stopped {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {n k : Nat} {b : Spec.Outcome .bits32}
    (e : Spec.atTime mod policy oracle st n = .inl b) (le : n ≤ k) :
    Spec.atTime mod policy oracle st k = .inl b := by
  induction le with
  | refl => exact e
  | step _ ih => rw [Spec.atTime, ih]

/-- A strictly checked (`checkOwnership`) program never faults and every
reached top-level return has closed `Spec.noSlots` ownership, for both
scalar/tagged and heap-object returns and arbitrary caller `base`. -/
theorem owned_return_of_checkOwnership
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32}
    {mode : Spec.ResultMode} {rt : Spec.Runtime .bits32}
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩) :
    Spec.Owned mod ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base := by
  obtain ⟨wf, _, rules, here⟩ := Spec.checkOwnership_sound strict entryArgs input.rt
  obtain ⟨g, _, guide⟩ := rules.guided wf admissible here initial (Spec.stickyRcPolicy .bits32)
  have ownAt := guide.owned wf admissible reached
  have inst := guide.check n _ reached
  cases hG : g n with
  | mk vars slots =>
      cases hG1 : g (n + 1) with
      | mk vars1 slots1 =>
          rw [hG] at ownAt inst
          rw [hG1] at inst
          have noVars : vars = [] := by
            simpa [Spec.Aligned, Spec.bindings] using ownAt.aligned
          have closed : slots = Spec.noSlots := by
            cases inst with
            | finish => rfl
            | ground _ => rfl
            | control cr => cases cr
          rw [noVars, closed] at ownAt
          exact ownAt

/-- A strictly checked (`checkOwnership`) program never reaches `.goesWrong`. -/
theorem noLocalFault_of_checkOwnership
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput}
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (fresh : input.rt.trace = #[])
    (admissible : Spec.ExternalOracle.Admissible mod oracle) :
    NoLocalFault mod entry oracle input := by
  obtain ⟨b, exec, safe, _⟩ :=
    Spec.checked_executes strict entryArgs initial fresh admissible (Spec.stickyRcPolicy .bits32)
  intro n bad
  obtain ⟨_, raw, runs, eq⟩ := exec
  have rawEq : raw = .goesWrong input.rt.trace := by
    cases runs with
    | @finite k _ stop =>
        exact Sum.inl.inj ((spec_stopped stop (Nat.le_max_left k n)).symm.trans
          (spec_stopped bad (Nat.le_max_right k n)))
    | silent path _ | reactive path _ =>
        have h := path.atTime_eq n
        rw [bad] at h
        cases h
  subst raw
  rw [← eq] at safe
  simp [Spec.publicBehavior, Fir.Compiler.Behavior.isSafe] at safe

/-! ## Local source-progress lemmas for non-failing `BalancedRCBody` steps -/

private def NoFail {α : Type} (x : Spec.Exec α) : Prop :=
  ∀ why, x ≠ .error (.failure why)

private theorem noFail_pure {α : Type} (v : α) : NoFail (pure v) := by
  intro _ h; cases h

private theorem noFail_bind {α β : Type} {x : Spec.Exec α} {f : α → Spec.Exec β}
    (hx : NoFail x) (hf : ∀ y, NoFail (f y)) : NoFail (x >>= f) := by
  cases x with
  | ok y => exact hf y
  | error e => intro why h; cases h; exact hx why rfl

private theorem noFail_need {α : Type} (o : Option α) : NoFail (Spec.need o) := by
  cases o <;> intro _ h <;> cases h

private theorem noFail_ensure (g : Spec.Guard) (b : Bool) : NoFail (Spec.ensure g b) := by
  cases b <;> intro _ h <;> cases h

private theorem noFail_live (h : Spec.Heap .bits32) (l : Spec.Location) :
    NoFail (Spec.live h l) := by
  unfold Spec.live
  exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _

private theorem noFail_ctorAt (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.ctorAt h v) := by
  unfold Spec.ctorAt
  refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c => ?_
  cases c.object <;> first | exact noFail_pure _ | (intro _ h; cases h)

private theorem noFail_checkedValue (v : Spec.Value .bits32) (t : ImpureType) :
    NoFail (Spec.checkedValue v t) := by
  unfold Spec.checkedValue
  split <;> exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _

private theorem noFail_continueLet (st : Spec.State .bits32) (sc : Spec.Scope .bits32)
    (x : FVarId) (t : ImpureType) (k : Spec.Code) (v : Spec.Value .bits32) :
    NoFail (Spec.continueLet st sc x t k v) := by
  unfold Spec.continueLet
  exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _

private theorem noFail_scopeArg (sc : Spec.Scope .bits32) (a : Spec.Arg) :
    NoFail (sc.arg a) := by
  cases a with
  | erased => exact noFail_pure _
  | fvar x => exact noFail_need _
  | type _ h => nomatch h

private theorem noFail_arrayMapM {α β : Type} {f : α → Spec.Exec β}
    (hf : ∀ x, NoFail (f x)) (xs : Array α) : NoFail (xs.mapM f) := by
  have hList : ∀ (l : List α), NoFail (l.mapM f) := by
    intro l
    induction l with
    | nil => exact noFail_pure _
    | cons a as ih =>
        rw [List.mapM_cons]
        exact noFail_bind (hf a) fun _ => noFail_bind ih fun _ => noFail_pure _
  intro why eq
  have hEq : xs.mapM f = List.toArray <$> xs.toList.mapM f := by
    rw [Array.mapM_eq_mapM_toList]
  rw [hEq] at eq
  cases hM : xs.toList.mapM f with
  | ok _ => simp [hM, Functor.map, Except.map] at eq
  | error e =>
      simp [hM, Functor.map, Except.map] at eq
      cases eq
      exact hList xs.toList why hM

private theorem noFail_tag (n : Nat) : NoFail (Spec.tag (a := .bits32) n) := by
  unfold Spec.tag
  split
  · exact noFail_pure _
  · intro _ h; cases h

private theorem noFail_scalarRead (c : Spec.Constructor .bits32) (slot off : Nat) (ty : ScalarType) :
    NoFail (c.read slot off ty) := by
  unfold Spec.Constructor.read Spec.Constructor.width
  refine noFail_bind (noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _) fun m => ?_
  dsimp only
  refine noFail_bind ?_ fun _ => noFail_pure _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = is
  generalize (0 : Nat) = bits
  induction is generalizing bits with
  | nil => exact noFail_pure _
  | cons j js ih =>
      rw [List.forIn_cons]
      cases c.scalarBytes[off + j]? with
      | none => intro _ h; simp [Spec.need, bind, Except.bind] at h
      | some b =>
          cases b with
          | none => intro _ h; simp [Spec.need, bind, Except.bind] at h
          | some b =>
              simp only [Spec.need, bind, Except.bind, pure, Except.pure]
              exact ih _

private theorem noFail_unbox (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (ty : ScalarType) :
    NoFail (Spec.unbox h v ty) := by
  unfold Spec.unbox
  cases v with
  | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
      | heap l =>
          refine noFail_bind (noFail_live _ _) fun c => ?_
          cases c.object with
          | boxed _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
          | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem progress_of_runCode_noFail
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {body : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩)
    (nf : NoFail (Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, [], rt⟩ sc body)) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc body, [], rt⟩ = .inr next := by
  cases hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, [], rt⟩ sc body with
  | ok next =>
      exact ⟨next, by simp [Spec.step, Spec.advance, hRun, bind, Except.bind, pure, Except.pure]⟩
  | error err =>
      cases err with
      | failure why => exact False.elim (nf why hRun)
      | invalid =>
          have wrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong input.rt.trace) := by
            rw [Spec.atTime, atCode]
            simp [Spec.step, Spec.advance, hRun, traceEq, bind, Except.bind]
          exact False.elim (safe (n + 1) wrong)

private theorem refCtor_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
    {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atCtor : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (rhs : d.value = .ctor info raw) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCtor
  dsimp only [Spec.runCode]
  unfold Spec.evalLet
  rw [rhs]
  refine noFail_bind (noFail_need _) fun t =>
    noFail_bind (noFail_ensure _ _) fun _ => ?_
  split
  · exact noFail_bind (noFail_arrayMapM (noFail_scopeArg sc) raw) fun _ =>
      noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
  · exact noFail_bind (noFail_tag _) fun _ =>
      noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _

private theorem inc_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atInc : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.code sc (.inc x amount check false tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.inc x amount check false tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atInc
  simp only [Spec.runCode, Bool.false_eq_true, ↓reduceIte]
  refine noFail_bind (noFail_need _) fun v => noFail_bind ?_ (fun _ => noFail_pure _)
  unfold Spec.retains
  refine noFail_bind (noFail_ensure _ _) fun _ => ?_
  cases v with
  | scalar _ => intro _ h; cases h
  | erased => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
  | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
      | heap l => exact noFail_bind (noFail_live _ _) fun _ => noFail_pure _

private theorem noFail_releaseAt (depth : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.releaseAt depth h v) := by
  induction depth generalizing h v with
  | zero =>
      cases v with
      | scalar _ => simp [Spec.releaseAt, NoFail]
      | erased => exact noFail_pure _
      | object ref => cases ref <;> first | exact noFail_pure _ | (intro _ eq; cases eq)
  | succ depth ih =>
      cases v with
      | scalar _ => simp [Spec.releaseAt, NoFail]
      | erased => exact noFail_pure _
      | object ref =>
          cases ref with
          | tagged _ _ => exact noFail_pure _
          | heap l =>
              unfold Spec.releaseAt
              refine noFail_bind (noFail_live _ _) fun c => ?_
              split
              · exact noFail_pure _
              · refine noFail_bind (noFail_ensure _ _) fun _ => ?_
                split
                · exact noFail_pure _
                · intro why eq
                  rw [← Array.foldlM_toList] at eq
                  have go : ∀ (xs : List (Spec.Value .bits32)) (h₀ : Spec.Heap .bits32),
                      NoFail (xs.foldlM (Spec.releaseAt depth) h₀) := by
                    intro xs
                    induction xs with
                    | nil => intro _; exact noFail_pure _
                    | cons w ws ihL =>
                        intro h₀
                        rw [List.foldlM_cons]
                        exact noFail_bind (ih h₀ w) fun mid => ihL mid
                  exact go _ _ why eq

private theorem dec_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat}
    {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atDec : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.code sc (.dec x amount check false known tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.dec x amount check false known tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atDec
  simp only [Spec.runCode, Bool.false_eq_true, ↓reduceIte]
  refine noFail_bind (noFail_ensure _ _) fun _ =>
    noFail_bind (noFail_need _) fun v => noFail_bind ?_ (fun _ => noFail_pure _)
  unfold Spec.release
  cases known with
  | none =>
      dsimp only
      split
      · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
      · exact noFail_releaseAt _ _ _
  | some k =>
      dsimp only
      refine noFail_bind (noFail_need _) fun l => noFail_bind (noFail_live _ _) fun c => ?_
      cases c.object with
      | ctor _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
      | _ => intro _ h; cases h

private theorem return_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atRet : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.return x), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.return x), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atRet
  dsimp only [Spec.runCode]
  refine noFail_bind (noFail_need _) fun v => ?_
  cases sc.result with
  | none => exact noFail_pure _
  | some t => exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _

private theorem literal_progress_rt
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atLit : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (rhs : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atLit
  dsimp only [Spec.runCode]
  unfold Spec.evalLet
  rw [rhs]
  refine noFail_bind (noFail_need _) fun t => noFail_bind ?_ (fun _ => noFail_continueLet _ _ _ _ _ _)
  cases lit with
  | nat k => exact False.elim (scalar ⟨_, .nat k⟩)
  | str s => exact False.elim (scalar ⟨_, .str s⟩)
  | _ => exact noFail_pure _

private theorem enum_source_rt
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (ctor : d.value = .ctor info #[]) (tag : info.isRef = false)
    (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
    (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) =
      .inr ⟨.code (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))) tail, [], rt⟩ := by
  specialize safe (n + 1)
  rw [Spec.atTime, sourceAt] at safe ⊢
  have fits : Spec.layoutFits .bits32 .leanC info := by
    simp only [Spec.layoutFits, tag, Bool.false_eq_true, ↓reduceIte, decide_eq_true bound]
  have size := (no_fields tag).1
  simp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, ctor, tag, fits, size,
    Spec.ensure, Spec.tag, bound, Array.size_empty, beq_self_eq_true, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
    traceEq] at safe ⊢
  cases type : ImpureType.ofExpr? d.type with
  | none => simp [type, Spec.need] at safe
  | some t =>
      obtain ⟨e, z⟩ := kept t type
      have rep : (t == .erased || t == .void) = false := by
        cases t <;> first | rfl | contradiction
      simp only [type, Spec.need, Spec.continueLet, Spec.checkedValue, rep, Bool.false_eq_true,
        ↓reduceIte, Spec.ensure, bind, Except.bind, pure, Except.pure] at safe ⊢
      split_ifs at safe ⊢
      · cases rt; simp_all [Spec.boundScope]
      · exact False.elim (safe rfl)

private theorem read_progress_rt
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atRead : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (kind : ReadBinding d) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atRead
  unfold Spec.runCode Spec.evalLet
  cases kind with
  | object i x rhs _ | usize i x rhs | scalar i off x rhs _ | unbox x rhs _ | shared x rhs =>
      simp only [rhs, Spec.Scope.get, Spec.Constructor.usizeIndex]
      repeat' first
        | exact noFail_pure _
        | exact noFail_need _
        | exact noFail_ensure _ _
        | exact noFail_live _ _
        | exact noFail_ctorAt _ _
        | exact noFail_scalarRead _ _ _ _
        | exact noFail_unbox _ _ _
        | exact noFail_continueLet _ _ _ _ _ _
        | refine noFail_bind ?_ (fun _ => ?_)
        | split
        | (intro _ h; cases h)

private theorem skip_progress_rt {body tail : Spec.Code}
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
    (skip : Elided body tail)
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inr ⟨.code sc tail, [], rt⟩ := by
  rw [Spec.atTime, sourceAt]
  cases skip with
  | inc => rfl
  | dec x k check fields =>
      by_cases one : k = 1
      · subst k; rfl
      · have wrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong input.rt.trace) := by
          rw [Spec.atTime, sourceAt]
          simp [Spec.step, Spec.advance, Spec.runCode, Spec.ensure, one, traceEq, bind, Except.bind]
        exact False.elim (safe (n + 1) wrong)

/-! ## Exact hosted execution of any `BalancedRCBody` (termination or genuine cut) -/

private def PersistentPreserved (h h' : Spec.Heap .bits32) : Prop :=
  ∀ (l : Spec.Location) (c : Spec.HeapCell .bits32),
    h[l]? = some c → c.live = true → c.persistent = true → h'[l]? = some c

private theorem persistentPreserved_refl (h : Spec.Heap .bits32) : PersistentPreserved h h :=
  fun _ _ hl _ _ => hl

private theorem persistentPreserved_trans {h₁ h₂ h₃ : Spec.Heap .bits32}
    (h12 : PersistentPreserved h₁ h₂) (h23 : PersistentPreserved h₂ h₃) :
    PersistentPreserved h₁ h₃ :=
  fun l c hl live pers => h23 l c (h12 l c hl live pers) live pers

private theorem persistentPreserved_alloc {h : Spec.Heap .bits32} {obj : Spec.HeapObject .bits32} :
    PersistentPreserved h (Spec.alloc h obj).1 := by
  intro l c hl _ _
  have hLt : l < h.size := by
    by_contra hGe
    have := Array.getElem?_eq_none (Nat.le_of_not_lt hGe)
    rw [this] at hl; cases hl
  simpa [Spec.alloc, Array.getElem?_push, hLt, Nat.ne_of_lt hLt] using hl

private theorem persistentPreserved_setIfInBounds_of_nonPersistent
    {h : Spec.Heap .bits32} {l₀ : Spec.Location} {c₀ c₁ : Spec.HeapCell .bits32}
    (at0 : h[l₀]? = some c₀) (nonPers : c₀.persistent = false) :
    PersistentPreserved h (h.setIfInBounds l₀ c₁) := by
  intro l c hl _ pers
  have hNe : l₀ ≠ l := by
    intro eq; subst eq
    rw [at0] at hl; cases hl
    rw [nonPers] at pers; cases pers
  rw [Array.getElem?_setIfInBounds]
  split
  · exfalso; exact hNe (by omega)
  · exact hl

private theorem persistentPreserved_retains {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {n : Nat} {check : Bool}
    (ok : Spec.retains h v n check = .ok h') :
    PersistentPreserved h h' := by
  unfold Spec.retains at ok
  obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
  cases v with
  | scalar _ => simp [throw, throwThe, MonadExceptOf.throw] at ok
  | erased =>
      obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
      cases ok; exact persistentPreserved_refl h
  | object ref =>
      cases ref with
      | tagged _ _ =>
          obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
          cases ok; exact persistentPreserved_refl h
      | heap l₀ =>
          obtain ⟨c₀, hLive, ok⟩ := Spec.bind_ok ok
          unfold Spec.live at hLive
          obtain ⟨c', hAt, hLive⟩ := Spec.bind_ok hLive
          obtain ⟨_, _, hLive⟩ := Spec.bind_ok hLive
          cases hLive
          have hAt0 : h[l₀]? = some c₀ := by
            unfold Spec.need at hAt; split at hAt <;> cases hAt; assumption
          cases ok
          intro l c hl _ pers
          by_cases hEq : l = l₀
          · subst hEq
            rw [hAt0] at hl; cases hl
            have hLt : l < h.size := by
              by_contra hGe
              have := Array.getElem?_eq_none (Nat.le_of_not_lt hGe)
              rw [this] at hAt0; cases hAt0
            simp [hLt, Spec.HeapCell.retain, pers]
          · simp [Ne.symm hEq, hl]

private theorem persistentPreserved_releaseAt {depth : Nat} {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32}
    (ok : Spec.releaseAt depth h v = .ok h') :
    PersistentPreserved h h' := by
  induction depth generalizing h h' v with
  | zero =>
      cases v with
      | scalar _ => simp [Spec.releaseAt] at ok
      | erased => cases ok; exact persistentPreserved_refl h
      | object ref =>
          cases ref with
          | tagged _ _ => cases ok; exact persistentPreserved_refl h
          | heap _ => simp [Spec.releaseAt] at ok
  | succ depth ih =>
      cases v with
      | scalar _ => simp [Spec.releaseAt] at ok
      | erased => cases ok; exact persistentPreserved_refl h
      | object ref =>
          cases ref with
          | tagged _ _ => cases ok; exact persistentPreserved_refl h
          | heap l₀ =>
              unfold Spec.releaseAt at ok
              obtain ⟨c₀, hLive, ok⟩ := Spec.bind_ok ok
              unfold Spec.live at hLive
              obtain ⟨c', hAt, hLive⟩ := Spec.bind_ok hLive
              obtain ⟨_, _, hLive⟩ := Spec.bind_ok hLive
              cases hLive
              have hAt0 : h[l₀]? = some c₀ := by
                unfold Spec.need at hAt; split at hAt <;> cases hAt; assumption
              by_cases keep : c₀.persistent || c₀.frozen
              · simp only [keep, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
                cases ok; exact persistentPreserved_refl h
              · have nonPers : c₀.persistent = false := by
                  cases hP : c₀.persistent <;> simp_all
                simp only [keep, Bool.false_eq_true, ↓reduceIte] at ok
                obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
                by_cases many : 1 < c₀.rc
                · simp only [many, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
                  cases ok
                  exact persistentPreserved_setIfInBounds_of_nonPersistent hAt0 nonPers
                · simp only [many, ↓reduceIte] at ok
                  have hStep0 := persistentPreserved_setIfInBounds_of_nonPersistent
                    (c₁ := { c₀ with rc := 0, live := false }) hAt0 nonPers
                  rw [← Array.foldlM_toList] at ok
                  have hFold : ∀ (xs : List (Spec.Value .bits32)) (h₁ h₂ : Spec.Heap .bits32),
                      xs.foldlM (Spec.releaseAt depth) h₁ = .ok h₂ → PersistentPreserved h₁ h₂ := by
                    intro xs
                    induction xs with
                    | nil => intro h₁ h₂ hEq; cases hEq; exact persistentPreserved_refl h₁
                    | cons w ws ihL =>
                        intro h₁ h₂ hEq
                        rw [List.foldlM_cons] at hEq
                        obtain ⟨mid, hW, hRest⟩ := Spec.bind_ok hEq
                        exact persistentPreserved_trans (ih hW) (ihL mid h₂ hRest)
                  exact persistentPreserved_trans hStep0 (hFold _ _ _ ok)

private theorem persistentPreserved_release {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {check : Bool} {known : Option Nat}
    (ok : Spec.release h v check known = .ok h') :
    PersistentPreserved h h' := by
  unfold Spec.release at ok
  cases known with
  | none =>
      dsimp only at ok
      split at ok
      · obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
        exact persistentPreserved_releaseAt ok
      · exact persistentPreserved_releaseAt ok
  | some k =>
      dsimp only at ok
      obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
      obtain ⟨c, _, ok⟩ := Spec.bind_ok ok
      cases hObj : c.object with
      | ctor _ =>
          rw [hObj] at ok
          obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
          exact persistentPreserved_releaseAt ok
      | _ => rw [hObj] at ok; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok

private theorem same_of_persistentPreserved {mod : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} {h₀ h₂ : Spec.Heap .bits32} {v₁ v₂ : Spec.Value .bits32}
    (own : Spec.Ownership mod rt roots Spec.noSlots)
    (same : Same h₀ rt.heap v₁ v₂)
    (rootPers : ∀ l, Spec.pointsTo v₂ l → ∃ c, rt.heap[l]? = some c ∧ c.live = true ∧ c.persistent = true)
    (pres : PersistentPreserved rt.heap h₂) :
    Same h₀ h₂ v₁ v₂ := by
  induction same with
  | erased => exact .erased
  | scalar s => exact .scalar s
  | tagged n p q => exact .tagged n p q
  | @heap i j c d hi hj livei livej shp children ih =>
      obtain ⟨c', hc', _, pers'⟩ := rootPers j rfl
      rw [hj] at hc'; cases hc'
      refine .heap hi (pres j d hj livej pers') livei livej shp ?_
      intro idx u w hu hw
      refine ih idx u w hu hw ?_
      intro child pt
      obtain ⟨rank, hGraph⟩ := own.graph
      obtain ⟨d', hd', liveD', _, persImp⟩ := hGraph j d idx w child hj livej hw rfl pt
      exact ⟨d', hd', liveD', persImp pers'⟩

private theorem genuineCaches_of_persistentPreserved
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {rt finalRt : Spec.Runtime .bits32} {roots : Spec.Roots}
    (own : Spec.Ownership mod rt roots Spec.noSlots)
    (caches : GenuineCaches mod oracle rt)
    (globalsEq : finalRt.globals = rt.globals)
    (pres : PersistentPreserved rt.heap finalRt.heap) :
    GenuineCaches mod oracle finalRt := by
  intro g mem
  rw [globalsEq] at mem
  cases caches g mem with
  | run hNone hWF hSub hBeh hSame =>
      exact .run hNone hWF hSub hBeh
        (same_of_persistentPreserved own hSame (own.global g mem) pres)

private theorem refCtor_step_exec
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {n time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {tail : Spec.Code}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (ctor : d.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn [] (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), []⟩) :
    (∃ v out mem am',
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := [] } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧
      HeapRel tables next.rt.heap mem am' ∧
      (WithinCharge store.host.runtime.heap rt.heap → WithinCharge mem next.rt.heap) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + (raw.size + 2)) = .inr ⟨replaceHeap store mem, .running out outer, []⟩) ∨
    (∃ (failAt : Nat) (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
          initial failAt),
      (WithinCharge store.host.runtime.heap rt.heap →
        ¬ (heapBase + heapBytes next.rt.heap ≤ wordModulus)) ∧
      witness.stepIndex = failAt ∧
      classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness)) := by
  by_cases room :
      store.host.runtime.heap.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤
        wordModulus
  · left
    obtain ⟨xs, fields, kinds, result, callId, index, fits, size, arity, count, words,
      called, post, state, _, load⟩ :=
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target hosts store outer []
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
    let alloc := Spec.alloc rt.heap (.ctor (newCtor info xs))
    have heapEq : next.rt.heap = alloc.1 := by rw [state]
    obtain ⟨mem, a, ok⟩ := spec_allocCtor_eq_ok_of_capacity heap.constructors info fields.toArray
      fits ref (by simpa using arity) room
    obtain ⟨h', v, am', eval, ext, heap', val⟩ :=
      heap.alloc_ctor fits (by simpa using arity) size words ok
    rw [ite_eq_left ref] at eval
    cases eval
    have spent := heap.ctor_spent fits ref (by simpa using arity) ok
    have invoke := alloc_return count ok result
    obtain ⟨idx, out, found, update, pars, locals, values, _, times⟩ :=
      call_set (args := fieldValues fields) hostedAtomic (fun s => s.host.runtime.trace)
        (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
        adapted resolved post (hf := allocCtorFn info kinds result) rfl
        (by simp [RuntimeOp.signature, fieldValues, count]) rfl invoke ls image.shape
        (fun _ => rfl) outer []
    have atCall := load initial time targetAt
    have done := times initial (time + raw.size) atCall
    rw [show time + raw.size + 2 = time + (raw.size + 2) by omega] at done
    let img' := image.assign found ext val update pars locals
    refine ⟨alloc.2, out, mem, am', ?_, ?_, ext, ?_, ?_, ⟨{ img' with
      reads := fun _ get => img'.reads (.inr trivial) get }⟩, values, done⟩
    · rw [state]
    · rw [heapEq]; exact persistentPreserved_alloc
    · rw [heapEq]; exact heap'
    · intro budget
      unfold WithinCharge at budget ⊢
      have cost : (ConstructorLayout.ofInfo info).allocationBytes ≤
          objectBytes (.ctor (newCtor info xs)) := by
        have same : (ConstructorLayout.ofInfo info).allocationBytes =
            cellBytes (.ctor (newCtor info xs)) := by
          simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, size, Concrete.target,
            Nat.add_assoc]
        rw [same]
        exact cellBytes_le _
      rw [spent, heapEq, heapBytes_alloc]
      omega
  · right
    have posAlloc : 0 < (ConstructorLayout.ofInfo info).allocationBytes := by
      simp [ConstructorLayout.ofInfo, align8, headerBytes]; omega
    have lack : wordModulus - store.host.runtime.heap.heapCursor <
        (ConstructorLayout.ofInfo info).allocationBytes := by omega
    have prior := finitePath_of_atTime_returnMachine targetAt
    obtain ⟨xs, fields, kinds, result, callId, index, fits, size, arity, count, words,
      called, post, state, _, load⟩ :=
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target hosts store outer []
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨cut, classified, stopped, _⟩ :=
      constructor_exhaustion (observe := viewEvents id) (isAtomic := hostedAtomic)
        (terminal := readReturn cache) (fallback := trap)
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl) adapted resolved heap lack
        prior targetAt
    refine ⟨time + raw.size, allocWitness store (time + raw.size) info lack, cut, ?_, rfl,
      classified, ⟨_, load initial time targetAt⟩, stopped⟩
    intro budget fitsRoom
    unfold WithinCharge at budget
    have heapEq : next.rt.heap = (Spec.alloc rt.heap (.ctor (newCtor info xs))).1 := by rw [state]
    have cost : (ConstructorLayout.ofInfo info).allocationBytes ≤
        objectBytes (.ctor (newCtor info xs)) := by
      have same : (ConstructorLayout.ofInfo info).allocationBytes =
          cellBytes (.ctor (newCtor info xs)) := by
        simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, size, Concrete.target,
          Nat.add_assoc]
      rw [same]
      exact cellBytes_le _
    rw [heapEq, heapBytes_alloc] at fitsRoom
    omega

/-- Execute any `BalancedRCBody` on the concrete hosted machine from an
arbitrary matched state (no `SmallRun` or `WithinCharge` assumed!).
Either execution terminates at the exact return with extended `AddrMap`,
preserved `HeapRel`, and matching return value, OR it encounters a genuine
heap-exhaustion `ValidCut` at a reference constructor — and exhaustion is
ruled out whenever `WithinCharge` and `SmallRun` hold. -/
theorem BalancedRCBody.run_or_exhaust
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {body : Spec.Code} {count n time : Nat}
    {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {src : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (chain : BalancedRCBody body count)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (safe : NoLocalFault mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩)
    (traceEq : rt.trace = input.rt.trace) (worldEq : rt.world = input.rt.world)
    (globalsEq : rt.globals = input.rt.globals)
    (kept : KeepsResult sc)
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = [])
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (descriptors : store.host.closureDescriptors = tables.descriptors)
    (ready : clearFailure store = store)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), []⟩) :
    (∃ finalTime finalRt v c am' finalStore,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + count + 1) = .inr ⟨.ret v, [], finalRt⟩ ∧
      finalRt.trace = input.rt.trace ∧ finalRt.world = input.rt.world ∧
      finalRt.globals = input.rt.globals ∧
      PersistentPreserved rt.heap finalRt.heap ∧
      am.Extends am' ∧
      HeapRel tables finalRt.heap finalStore.host.runtime.heap am' ∧
      SpecValueRel am' c v ∧
      finalStore.host.runtime.trace = store.host.runtime.trace ∧
      finalStore.host.runtime.world = store.host.runtime.world ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial finalTime =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨finalStore.host.runtime.heap, cache finalStore⟩, c⟩)) ∨
    (∃ (failAt : Nat) (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
          initial failAt),
      (WithinCharge store.host.runtime.heap rt.heap →
        ¬ (∀ k s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) k = .inr s →
          heapBytes s.rt.heap ≤ floorBytes)) ∧
      witness.stepIndex = failAt ∧
      classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness)) := by
  induction chain generalizing n time sc rt ls ctx code program store am with
  | done x =>
      left
      obtain ⟨next, step⟩ := return_progress safe traceEq sourceAt
      obtain ⟨v, get, stateEq⟩ := return_source rfl kept step
      obtain ⟨c, localVal, valRel⟩ := image.reads trivial get
      obtain ⟨i, slot, read⟩ := image.physical localVal
      rw [return_compiled compiled] at emitted
      rw [return_adapted emitted slot] at targetAt
      have terminal := execute_return (c := c) targetAt read empty
      have finalSource : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 0 + 1) = .inr ⟨.ret v, [], rt⟩ := by
        simp only [Spec.atTime, sourceAt, step, stateEq]
      exact ⟨time + 4, rt, v, c, am, store, finalSource, traceEq, worldEq, globalsEq,
        persistentPreserved_refl _, .refl _, heap, valRel, rfl, rfl, terminal⟩
  | @literal d lit tail count rhs scalar _ ih =>
      obtain ⟨next, step⟩ := literal_progress_rt safe traceEq sourceAt rhs scalar
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨kind, v, rfl, _, valueEq, stepEq⟩ := step_literal rhs rfl step head
      obtain ⟨idx, inst, c, heapEq, val, found, rfl, push⟩ := scalar_shape am scalar valueEq part
      rw [heapEq] at stepEq
      have valid := findFVar?_lt_length found
      rw [show (fn.params.toList ++ fn.locals.toList).length = ls.params.length + ls.locals.length
        by simpa using image.shape] at valid
      let pushed := { ls with values := physicalOfLane c.toLaneValue :: ls.values }
      obtain ⟨out, setOk⟩ := locals_set?_exists (locals := pushed)
        (value := physicalOfLane c.toLaneValue) valid
      have pushStep : ∀ k, returnMachine cache trap target.wasmModule hosts.env k
          ⟨store, .running ls (inst :: .localSet idx :: (last ++ outer)), []⟩ =
          .inr ⟨store, .running pushed (.localSet idx :: (last ++ outer)), []⟩ := by
        have hP := Push.step hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
          (classifyHeapTrap (viewEvents id) trap) (initial := store) push
          (fun _ => rfl) (fun _ => rfl) target.wasmModule hosts.env ls
          (.localSet idx :: (last ++ outer)) []
        exact hP.2
      have setExec : Wasm.execOne 1 target.wasmModule store pushed (.localSet idx) hosts.env =
          .Fallthrough store { out with values := ls.values } := by
        simp only [Wasm.execOne.eq_def, pushed, setOk]
      have later : atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 2) =
          .inr ⟨store, .running { out with values := ls.values } (last ++ outer), []⟩ := by
        rw [List.append_assoc] at targetAt
        rw [atTime_succ, atTime_succ, targetAt]
        dsimp only
        simp only [List.cons_append, List.nil_append]
        rw [pushStep time]
        dsimp only
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, setExec]
      have lengths := locals_lengths_of_set? setOk
      have changed := localUpdate_of_set? setOk
      let out' : Wasm.Locals := { out with values := ls.values }
      have imgOut : LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out' := by
        let img' := image.assign found (.refl _) val changed lengths.1 lengths.2
        exact {
          locals := img'.locals
          shape := img'.shape
          reads := fun _ get => img'.reads (.inr trivial) get
          physical := fun h => img'.physical h
        }
      have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, [], rt⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr stepEq
      rw [show n + (count + 1) + 1 = (n + 1) + count + 1 by omega]
      exact ih reachedNext traceEq worldEq globalsEq kept compiledRest emittedRest
        imgOut empty heap descriptors ready later
  | @enumCtor d info tail count rhs tag bound keptDecl _ ih =>
      have reachedNext := enum_source_rt rhs tag bound keptDecl safe traceEq sourceAt
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨k, rfl⟩ := enum_compiled rhs head
      have invoke := enum_call tag bound store k
      rw [ready] at invoke
      obtain ⟨idx, out, found, write, pars, locals, stack, _, run⟩ := call_set (args := [])
        hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
        (classifyHeapTrap (viewEvents id) trap) adapted resolved part
        (hf := allocCtorFn info #[] k) rfl rfl rfl invoke ls image.shape (fun _ => rfl)
        (last ++ outer) []
      rw [List.append_assoc] at targetAt
      have later := run initial time targetAt
      let img' := image.assign found (.refl _) (.tagged info.cidx bound) write pars locals
      rw [show n + (count + 1) + 1 = (n + 1) + count + 1 by omega]
      exact ih reachedNext traceEq worldEq globalsEq kept compiledRest emittedRest
        { img' with reads := fun _ get => img'.reads (.inr trivial) get } (stack.trans empty)
        heap descriptors ready later
  | @refCtor d info raw tail count rhs ref _ ih =>
      obtain ⟨next, step⟩ := refCtor_progress safe traceEq sourceAt rhs
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      rw [List.append_assoc] at targetAt
      rcases refCtor_step_exec accepted admissible entryArgs owned sourceAt rhs ref step
        head part image adapted resolved heap targetAt with
        ⟨v, out, mem, am', nextEq, persStep, ext, postHeap, keepCharge, ⟨img'⟩, stack, later⟩ |
        ⟨failAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
      · have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) =
            .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, [], { rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
        rw [show n + (count + 1) + 1 = (n + 1) + count + 1 by omega]
        rcases ih (store := replaceHeap store mem) reachedNext traceEq worldEq globalsEq kept
          compiledRest emittedRest img' (stack.trans empty) postHeap descriptors rfl later with
          ⟨fTime, fRt, rv, rc, am'', fStore, fSrc, fTr, fW, fGl, persTail, ext', fHeap, fVal,
            fSTr, fSW, fTerm⟩ |
          ⟨fAt, wit, cut', noRoom', idxEq', class', live', stop'⟩
        · exact .inl ⟨fTime, fRt, rv, rc, am'', fStore, fSrc, fTr, fW, fGl,
            persistentPreserved_trans persStep persTail, ext.trans ext', fHeap, fVal,
            fSTr, fSW, fTerm⟩
        · exact .inr ⟨fAt, wit, cut', fun budget => noRoom' (keepCharge budget),
            idxEq', class', live', stop'⟩
      · refine .inr ⟨failAt, witness, cut, ?_, idxEq, classified, live, stopped⟩
        intro budget smallBound
        have nextReached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) = .inr next := by
          rw [Spec.atTime, sourceAt]; exact step
        have hSmall := smallBound (n + 1) next nextReached
        exact noRoom budget (Nat.le_trans (Nat.add_le_add_left hSmall heapBase)
          (by decide : heapBase + floorBytes ≤ wordModulus))
  | @read d tail count kind _ ih =>
      obtain ⟨next, step⟩ := read_progress_rt safe traceEq sourceAt kind
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      rw [List.append_assoc] at targetAt
      have imported : ImportedCallObservationLaw target.wasmModule hosts.env :=
        resolvedImportedCallObservationLaw adapted resolved
          (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
      have law := targetTraceStepLaw (terminal := readReturn cache)
        (classifyTrap := classifyHeapTrap (viewEvents id) trap) imported
      have seg : ∃ advance : SegmentAdvance
          (target := localMachine (readReturn cache) trap imported)
          (ReadAfter ⟨.code sc (.let d tail), [], rt⟩ sc d.fvarId tail am (fun _ => True) fn
            store ls (last ++ outer) [])
          next time ⟨store, .running ls (first ++ (last ++ outer)), []⟩,
          advance.segment.last = time + 3 := by
        cases kind with
        | object i x rhs keptD =>
            exact object_projection_segment (reuse := .frontier) rhs keptD rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) [] time
        | usize i x rhs =>
            exact usize_projection_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) [] time
        | scalar i off x rhs _ =>
            exact scalar_projection_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) [] time
        | unbox x rhs _ =>
            exact unbox_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) [] time
        | shared x rhs =>
            exact isShared_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) [] time
      obtain ⟨adv, len⟩ := seg
      have atEnd : atTime (returnMachine cache trap target.wasmModule hosts.env) initial
          adv.segment.last = .inr (adv.segment.states adv.segment.last) := by
        let interval := RankedAdvance.ofSegment (target := localMachine (readReturn cache) trap imported)
          (st := ⟨.code sc (.let d tail), [], rt⟩) (rank := codeRank) adv
        have go : ∀ k, time ≤ k → k ≤ interval.last →
            atTime (returnMachine cache trap target.wasmModule hosts.env) initial k =
              .inr (interval.states k) := by
          intro k le
          induction le with
          | refl => intro _; rw [interval.starts, targetAt]
          | @step j le ihK =>
              intro endIdx
              rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
              exact interval.follows j le endIdx
        exact go interval.last interval.mono (Nat.le_refl _)
      obtain ⟨v, out, nextEq, pcEq, framesEq, stack, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
      have rebuild : adv.segment.states adv.segment.last =
          ⟨store, .running out (last ++ outer), []⟩ := by
        cases hS : adv.segment.states adv.segment.last with
        | mk s c f =>
            rw [hS] at pcEq framesEq storeEq
            dsimp only at pcEq framesEq storeEq
            subst c f
            rw [storeEq.trans ready]
      rw [rebuild, len] at atEnd
      have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, [], rt⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
      rw [show n + (count + 1) + 1 = (n + 1) + count + 1 by omega]
      exact ih reachedNext traceEq worldEq globalsEq kept compiledRest emittedRest
        { updated with reads := fun _ get => updated.reads (.inr trivial) get }
        (stack.trans empty) heap descriptors ready atEnd
  | @inc x amount check tail count _ ih =>
      obtain ⟨next, step⟩ := inc_progress safe traceEq sourceAt
      obtain ⟨value, get, retained, nextEq⟩ := source_inc_step' rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap :=
        persistentPreserved_retains retained
      have nonScalar := nonScalar_of_retains retained
      obtain ⟨restCode, compiledRest, rfl⟩ := compileCode_inc_nonPersistent_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cv, localVal, relVal⟩ := image.reads trivial get
      cases cv with
      | word32 a =>
          have objRel := relVal.toObjectRel nonScalar
          obtain ⟨idx, found, phys⟩ := image.physical localVal
          have loadX : ∀ i, findFVar? (fn.params.toList ++ fn.locals.toList) x = some i →
              ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
            intro i found'
            cases Option.some.inj (found'.symm.trans found)
            simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
          obtain ⟨mem, invoke, cursor, postHeap⟩ := incrementStep_of_objectRel heap objRel retained
          have done := exec_unary_void_call (op := .inc amount check) (hf := incrementFn amount check)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ outer) (frames := [])
            adapted resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
          rw [List.append_assoc] at targetAt
          have later : atTime (returnMachine cache trap target.wasmModule hosts.env) initial
              (time + 2) = .inr ⟨replaceHeap store mem, .running ls (last ++ outer), []⟩ := by
            have s0 : atTime (returnMachine cache trap target.wasmModule hosts.env)
                ⟨store, .running ls (first ++ (last ++ outer)), []⟩ 2 =
                .inr ⟨replaceHeap store mem, .running ls (last ++ outer), []⟩ := done
            rw [atTime_succ, atTime_succ] at s0
            cases h1 : returnMachine cache trap target.wasmModule hosts.env 0
                ⟨store, .running ls (first ++ (last ++ outer)), []⟩ with
            | inl _ => simp [atTime, h1] at s0
            | inr mid =>
                simp only [atTime, h1] at s0
                unfold returnMachine at h1 s0
                rw [atTime_succ, atTime_succ, targetAt]
                dsimp only
                unfold returnMachine
                rw [success_at_time h1 time]
                dsimp only
                exact success_at_time s0 (time + 1)
          have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
          rw [show n + (count + 1) + 1 = (n + 1) + count + 1 by omega]
          have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
              WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
            intro b; unfold WithinCharge at b ⊢
            change mem.heapCursor ≤ _
            rw [cursor, heapBytes_retains retained]; exact b
          rcases ih (store := replaceHeap store mem) reachedNext traceEq worldEq globalsEq kept
            compiledRest emittedRest image empty postHeap descriptors rfl later with
            ⟨fTime, fRt, rv, rc, am', fStore, fSrc, fTr, fW, fGl, persTail, ext, fHeap, fVal,
              fSTr, fSW, fTerm⟩ |
            ⟨fAt, wit, cut', noRoom', idxEq', class', live', stop'⟩
          · exact .inl ⟨fTime, fRt, rv, rc, am', fStore, fSrc, fTr, fW, fGl,
              persistentPreserved_trans persStep persTail, ext, fHeap, fVal, fSTr, fSW, fTerm⟩
          · exact .inr ⟨fAt, wit, cut', fun b => noRoom' (chargeKeep b), idxEq', class', live', stop'⟩
      | word64 _ => cases relVal with | uint64 => exact False.elim (nonScalar _ rfl)
      | float32 _ => cases relVal with | float32 => exact False.elim (nonScalar _ rfl)
      | float64 _ => cases relVal with | float => exact False.elim (nonScalar _ rfl)
  | @dec x amount check known tail count _ ih =>
      obtain ⟨next, step⟩ := dec_progress safe traceEq sourceAt
      obtain ⟨rfl, value, get, released, nextEq⟩ := source_dec_step rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap :=
        persistentPreserved_release released
      have nonScalar := nonScalar_of_release released
      obtain ⟨restCode, compiledRest, rfl⟩ := compileCode_dec_nonPersistent_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cv, localVal, relVal⟩ := image.reads trivial get
      cases cv with
      | word32 a =>
          have objRel := relVal.toObjectRel nonScalar
          obtain ⟨idx, found, phys⟩ := image.physical localVal
          have loadX : ∀ i, findFVar? (fn.params.toList ++ fn.locals.toList) x = some i →
              ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
            intro i found'
            cases Option.some.inj (found'.symm.trans found)
            simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
          obtain ⟨mem, invoke, cursor, postHeap⟩ :=
            decrementStep_of_objectRel heap descriptors objRel released
          have done := exec_unary_void_call (op := .dec 1 check known)
            (hf := decrementFn 1 check known)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ outer) (frames := [])
            adapted resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
          rw [List.append_assoc] at targetAt
          have later : atTime (returnMachine cache trap target.wasmModule hosts.env) initial
              (time + 2) = .inr ⟨replaceHeap store mem, .running ls (last ++ outer), []⟩ := by
            have s0 : atTime (returnMachine cache trap target.wasmModule hosts.env)
                ⟨store, .running ls (first ++ (last ++ outer)), []⟩ 2 =
                .inr ⟨replaceHeap store mem, .running ls (last ++ outer), []⟩ := done
            rw [atTime_succ, atTime_succ] at s0
            cases h1 : returnMachine cache trap target.wasmModule hosts.env 0
                ⟨store, .running ls (first ++ (last ++ outer)), []⟩ with
            | inl _ => simp [atTime, h1] at s0
            | inr mid =>
                simp only [atTime, h1] at s0
                unfold returnMachine at h1 s0
                rw [atTime_succ, atTime_succ, targetAt]
                dsimp only
                unfold returnMachine
                rw [success_at_time h1 time]
                dsimp only
                exact success_at_time s0 (time + 1)
          have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
          rw [show n + (count + 1) + 1 = (n + 1) + count + 1 by omega]
          have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
              WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
            intro b; unfold WithinCharge at b ⊢
            change mem.heapCursor ≤ _
            rw [cursor, heapBytes_release released]; exact b
          rcases ih (store := replaceHeap store mem) reachedNext traceEq worldEq globalsEq kept
            compiledRest emittedRest image empty postHeap descriptors rfl later with
            ⟨fTime, fRt, rv, rc, am', fStore, fSrc, fTr, fW, fGl, persTail, ext, fHeap, fVal,
              fSTr, fSW, fTerm⟩ |
            ⟨fAt, wit, cut', noRoom', idxEq', class', live', stop'⟩
          · exact .inl ⟨fTime, fRt, rv, rc, am', fStore, fSrc, fTr, fW, fGl,
              persistentPreserved_trans persStep persTail, ext, fHeap, fVal, fSTr, fSW, fTerm⟩
          · exact .inr ⟨fAt, wit, cut', fun b => noRoom' (chargeKeep b), idxEq', class', live', stop'⟩
      | word64 _ => cases relVal with | uint64 => exact False.elim (nonScalar _ rfl)
      | float32 _ => cases relVal with | float32 => exact False.elim (nonScalar _ rfl)
      | float64 _ => cases relVal with | float => exact False.elim (nonScalar _ rfl)
  | @persistent body' tail count skip _ ih =>
      rw [Elided.lower skip] at compiled
      rw [show n + (count + 1) + 1 = (n + 1) + count + 1 by omega]
      exact ih (skip_progress_rt skip safe traceEq sourceAt) traceEq worldEq globalsEq
        kept compiled emitted image empty heap descriptors ready targetAt

/-! ## Oracle independence, source termination, and `SmallRun` transport -/

private theorem step_ret_nil_stops {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {v : Spec.Value .bits32} {rt : Spec.Runtime .bits32} :
    ∃ b, Spec.step mod policy oracle ⟨.ret v, [], rt⟩ = .inl b := by
  unfold Spec.step Spec.advance
  cases hObs : Spec.observe rt.heap v with
  | ok w => exact ⟨.terminates rt.trace rt.world w, by simp [hObs, bind, Except.bind, pure, Except.pure]⟩
  | error e =>
      cases e with
      | invalid => exact ⟨.goesWrong rt.trace, by simp [hObs, bind, Except.bind]⟩
      | failure why => exact ⟨.definedFail rt.trace rt.world why, by simp [hObs, bind, Except.bind]⟩

private theorem step_return_next {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32} {x : FVarId}
    {rt : Spec.Runtime .bits32} {mid : Spec.State .bits32}
    (hS : Spec.step mod policy oracle ⟨.code sc (.return x), [], rt⟩ = .inr mid) :
    ∃ v, mid = ⟨.ret v, [], rt⟩ := by
  have run : Spec.advance mod policy oracle ⟨.code sc (.return x), [], rt⟩ = .ok (.inr mid) := by
    unfold Spec.step at hS; split at hS <;> cases hS; assumption
  simp only [Spec.advance, Spec.runCode] at run
  obtain ⟨_, run, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨v, _, run⟩ := Spec.bind_ok run
  cases hRes : sc.result with
  | none =>
      simp only [hRes, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at run
      exact ⟨v, run.symm⟩
  | some t =>
      simp only [hRes] at run
      obtain ⟨w, _, run⟩ := Spec.bind_ok run
      cases run
      exact ⟨w, rfl⟩

private theorem evalLet_step_of_rhs
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    {rt : Spec.Runtime .bits32} {mid : Spec.State .bits32}
    (hS : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), [], rt⟩ = .inr mid)
    (hKind : (∃ l, d.value = .lit l) ∨ (∃ info raw, d.value = .ctor info raw) ∨ ReadBinding d) :
    ∃ sc' h', mid = ⟨.code sc' tail, [], { rt with heap := h' }⟩ := by
  have eval := evalLet_of_step (st := ⟨.code sc (.let d tail), [], rt⟩) rfl hS
  unfold Spec.evalLet at eval
  obtain ⟨t, _, eval⟩ := Spec.bind_ok eval
  have finish : ∀ {h' : Spec.Heap .bits32} {v : Spec.Value .bits32},
      Spec.continueLet { control := .code sc (.let d tail), rt := { rt with heap := h' } }
        sc d.fvarId t tail v = .ok mid →
      ∃ sc' h'', mid = ⟨.code sc' tail, [], { rt with heap := h'' }⟩ := by
    intro h' v hc
    unfold Spec.continueLet at hc
    obtain ⟨v', _, hc⟩ := Spec.bind_ok hc
    cases hc
    exact ⟨_, h', rfl⟩
  rcases hKind with ⟨l, rhs⟩ | ⟨info, raw, rhs⟩ | kind
  · rw [rhs] at eval
    obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
    exact finish eval
  · rw [rhs] at eval
    obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
    split at eval
    · obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
      obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
      exact finish eval
    · obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
      obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
      exact finish eval
  · cases kind with
    | object _ _ rhs _ =>
        rw [rhs] at eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
        exact finish eval
    | usize _ _ rhs =>
        rw [rhs] at eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
        exact finish eval
    | scalar _ _ _ rhs _ =>
        rw [rhs] at eval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
            exact finish eval
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at eval
    | unbox _ rhs _ =>
        rw [rhs] at eval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
            exact finish eval
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at eval
    | shared _ rhs =>
        rw [rhs] at eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
        exact finish eval

private theorem balancedRC_step_next
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {body : Spec.Code} {count : Nat}
    {rt : Spec.Runtime .bits32} {mid : Spec.State .bits32}
    (hc : BalancedRCBody body (count + 1))
    (hS : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc body, [], rt⟩ = .inr mid) :
    ∃ sc' tail' rt', BalancedRCBody tail' count ∧
      mid = ⟨.code sc' tail', [], rt'⟩ ∧ rt'.trace = rt.trace ∧ rt'.world = rt.world := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc body, [], rt⟩ = .ok (.inr mid) := by
    unfold Spec.step at hS; split at hS <;> cases hS; assumption
  cases hc with
  | @literal d lit tail _ rhs _ rest =>
      obtain ⟨sc', h', eq⟩ := evalLet_step_of_rhs hS (.inl ⟨lit, rhs⟩)
      exact ⟨sc', tail, { rt with heap := h' }, rest, eq, rfl, rfl⟩
  | @enumCtor d info tail _ rhs _ _ _ rest =>
      obtain ⟨sc', h', eq⟩ := evalLet_step_of_rhs hS (.inr (.inl ⟨info, #[], rhs⟩))
      exact ⟨sc', tail, { rt with heap := h' }, rest, eq, rfl, rfl⟩
  | @refCtor d info raw tail _ rhs _ rest =>
      obtain ⟨sc', h', eq⟩ := evalLet_step_of_rhs hS (.inr (.inl ⟨info, raw, rhs⟩))
      exact ⟨sc', tail, { rt with heap := h' }, rest, eq, rfl, rfl⟩
  | @read d tail _ kind rest =>
      obtain ⟨sc', h', eq⟩ := evalLet_step_of_rhs hS (.inr (.inr kind))
      exact ⟨sc', tail, { rt with heap := h' }, rest, eq, rfl, rfl⟩
  | @inc x amount check tail _ rest =>
      obtain ⟨_, _, _, nextEq⟩ := source_inc_step' rfl hS
      exact ⟨sc, tail, { rt with heap := mid.rt.heap }, rest, nextEq, rfl, rfl⟩
  | @dec x amount check known tail _ rest =>
      obtain ⟨_, _, _, _, nextEq⟩ := source_dec_step rfl hS
      exact ⟨sc, tail, { rt with heap := mid.rt.heap }, rest, nextEq, rfl, rfl⟩
  | @persistent code' tail _ skip rest =>
      cases skip with
      | inc =>
          simp only [Spec.advance, Spec.runCode, ↓reduceIte,
            bind, Except.bind, pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at run
          exact ⟨sc, tail, rt, rest, run.symm, rfl, rfl⟩
      | dec =>
          simp only [Spec.advance, Spec.runCode, ↓reduceIte] at run
          obtain ⟨_, run, done⟩ := Spec.bind_ok run
          cases done
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          cases run
          exact ⟨sc, tail, rt, rest, rfl, rfl, rfl⟩

private theorem balancedRC_source_terminates
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {body : Spec.Code} {count n : Nat}
    {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
    (chain : BalancedRCBody body count)
    (safe : NoLocalFault mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩)
    (traceEq : rt.trace = input.rt.trace) (worldEq : rt.world = input.rt.world) :
    ∃ v finalRt,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + count + 1) = .inr ⟨.ret v, [], finalRt⟩ ∧
      finalRt.trace = input.rt.trace ∧ finalRt.world = input.rt.world := by
  induction chain generalizing n sc rt with
  | done x =>
      obtain ⟨next, hS⟩ := return_progress safe traceEq sourceAt
      obtain ⟨w, rfl⟩ := step_return_next hS
      exact ⟨w, rt, by simp only [Spec.atTime, sourceAt, hS], traceEq, worldEq⟩
  | @literal d lit tail cnt rhs scalar rest ih =>
      obtain ⟨next, hS⟩ := literal_progress_rt safe traceEq sourceAt rhs scalar
      obtain ⟨sc', h', rfl⟩ := evalLet_step_of_rhs hS (.inl ⟨lit, rhs⟩)
      have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc' tail, [], { rt with heap := h' }⟩ := by
        simp only [Spec.atTime, sourceAt, hS]
      rw [show n + (cnt + 1) + 1 = (n + 1) + cnt + 1 by omega]
      exact ih hAt1 traceEq worldEq
  | @enumCtor d info tail cnt rhs tag bound kept rest ih =>
      have hAt1 := enum_source_rt rhs tag bound kept safe traceEq sourceAt
      rw [show n + (cnt + 1) + 1 = (n + 1) + cnt + 1 by omega]
      exact ih hAt1 traceEq worldEq
  | @refCtor d info raw tail cnt rhs ref rest ih =>
      obtain ⟨next, hS⟩ := refCtor_progress safe traceEq sourceAt rhs
      obtain ⟨sc', h', rfl⟩ := evalLet_step_of_rhs hS (.inr (.inl ⟨info, raw, rhs⟩))
      have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc' tail, [], { rt with heap := h' }⟩ := by
        simp only [Spec.atTime, sourceAt, hS]
      rw [show n + (cnt + 1) + 1 = (n + 1) + cnt + 1 by omega]
      exact ih hAt1 traceEq worldEq
  | @read d tail cnt kind rest ih =>
      obtain ⟨next, hS⟩ := read_progress_rt safe traceEq sourceAt kind
      obtain ⟨sc', h', rfl⟩ := evalLet_step_of_rhs hS (.inr (.inr kind))
      have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc' tail, [], { rt with heap := h' }⟩ := by
        simp only [Spec.atTime, sourceAt, hS]
      rw [show n + (cnt + 1) + 1 = (n + 1) + cnt + 1 by omega]
      exact ih hAt1 traceEq worldEq
  | @inc x amount check tail cnt rest ih =>
      obtain ⟨next, hS⟩ := inc_progress safe traceEq sourceAt
      obtain ⟨_, _, _, nextEq⟩ := source_inc_step' rfl hS
      have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [hS]; exact congrArg Sum.inr nextEq
      rw [show n + (cnt + 1) + 1 = (n + 1) + cnt + 1 by omega]
      exact ih hAt1 traceEq worldEq
  | @dec x amount check known tail cnt rest ih =>
      obtain ⟨next, hS⟩ := dec_progress safe traceEq sourceAt
      obtain ⟨_, _, _, _, nextEq⟩ := source_dec_step rfl hS
      have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [hS]; exact congrArg Sum.inr nextEq
      rw [show n + (cnt + 1) + 1 = (n + 1) + cnt + 1 by omega]
      exact ih hAt1 traceEq worldEq
  | @persistent code' tail cnt skip rest ih =>
      have hAt1 := skip_progress_rt skip safe traceEq sourceAt
      rw [show n + (cnt + 1) + 1 = (n + 1) + cnt + 1 by omega]
      exact ih hAt1 traceEq worldEq

private theorem atTime_oracle_indep_of_balancedRC
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
    {o₁ o₂ : Spec.ExternalOracle .bits32} {input : SourceInput}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (k : Nat) (st : Spec.State .bits32)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
      (Spec.start mod entry input.args input.rt) k = .inr st)
    (noCalls : ∀ j, j < k → ∀ s,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
        (Spec.start mod entry input.args input.rt) j = .inr s →
      (j = 0 ∨ j = 1 ∨ ∃ sc c, s.control = .code sc c)) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂
      (Spec.start mod entry input.args input.rt) k = .inr st := by
  induction k generalizing st with
  | zero => exact reached
  | succ k ih =>
      rw [Spec.atTime] at reached ⊢
      cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
          (Spec.start mod entry input.args input.rt) k with
      | inl _ => rw [hPrev] at reached; cases reached
      | inr prev =>
          rw [hPrev] at reached
          dsimp only at reached
          have hPrev2 := ih prev hPrev (fun j hj => noCalls j (Nat.lt_succ_of_lt hj))
          rw [hPrev2]
          dsimp only
          rcases noCalls k (Nat.lt_succ_self k) prev hPrev with rfl | rfl | ⟨sc, c, hCtrl⟩
          · have hInit := (accepted_start accepted).2
            cases hPrev
            simpa [Spec.start, hInit, Spec.step, Spec.advance] using reached
          · have hInit := (accepted_start accepted).2
            have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
                (Spec.start mod entry input.args input.rt) 1 =
                .inr ⟨.call entry input.args, [], input.rt⟩ := by
              simp [Spec.atTime, Spec.start, hInit, Spec.step, Spec.advance, Spec.initNext,
                bind, Except.bind, pure, Except.pure]
            rw [hAt1] at hPrev
            cases hPrev
            have sameInvoke :
                Spec.invoke mod o₁ ⟨.call entry input.args, [], input.rt⟩ entry input.args =
                Spec.invoke mod o₂ ⟨.call entry input.args, [], input.rt⟩ entry input.args := by
              simp [Spec.invoke, found, regular, isCode, Spec.need, bind, Except.bind]
            unfold Spec.step Spec.advance at reached ⊢
            dsimp only at reached ⊢
            rw [sameInvoke] at reached
            exact reached
          · cases prev with
            | mk ctrl fr rt =>
                dsimp only at hCtrl
                subst ctrl
                rw [← step_oracle_indep_code (o₁ := o₁) (o₂ := o₂)]
                exact reached

private theorem balancedRC_noCalls
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code} {count : Nat}
    {oracle : Spec.ExternalOracle .bits32} {input : SourceInput}
    (chain : BalancedRCBody body count)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList) :
    ∀ k st, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) k = .inr st →
    (k = 0 ∨ k = 1 ∨ (∃ sc c, st.control = .code sc c) ∨ (∃ v rt', st = ⟨.ret v, [], rt'⟩)) := by
  have hAt : ∀ (c : Spec.Code) (cnt n : Nat) (sc : Spec.Scope .bits32) (rt : Spec.Runtime .bits32),
      BalancedRCBody c cnt →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc c, [], rt⟩ →
      ∀ j st, n ≤ j →
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) j = .inr st →
        (∃ sc' c', st.control = .code sc' c') ∨ (∃ v rt', st = ⟨.ret v, [], rt'⟩) := by
    intro c cnt
    induction cnt generalizing c with
    | zero =>
        intro n sc rt hc hAtN j st hLe hAtJ
        cases hc with
        | done x =>
            rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
            · rw [hAtN] at hAtJ; cases hAtJ; exact .inl ⟨sc, .return x, rfl⟩
            · have hGe : n + 1 ≤ j := hLt
              have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod entry input.args input.rt) (n + 1) =
                  Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.return x), [], rt⟩ := by
                rw [Spec.atTime, hAtN]
              cases hS : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.return x), [], rt⟩ with
              | inl b =>
                  rw [hS] at hAt1
                  have hStop := spec_stopped hAt1 hGe
                  rw [hAtJ] at hStop; cases hStop
              | inr mid =>
                  obtain ⟨v, rfl⟩ := step_return_next hS
                  rw [hS] at hAt1
                  rcases Nat.eq_or_lt_of_le hGe with rfl | hLt2
                  · rw [hAt1] at hAtJ; cases hAtJ; exact .inr ⟨v, rt, rfl⟩
                  · obtain ⟨b, hStopStep⟩ := step_ret_nil_stops (mod := mod)
                      (policy := Spec.stickyRcPolicy .bits32) (oracle := oracle) (v := v) (rt := rt)
                    have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod entry input.args input.rt) (n + 2) = .inl b := by
                      rw [Spec.atTime, hAt1]; exact hStopStep
                    have hStop := spec_stopped hAt2 hLt2
                    rw [hAtJ] at hStop; cases hStop
    | succ cnt ih =>
        intro n sc rt hc hAtN j st hLe hAtJ
        rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
        · rw [hAtN] at hAtJ; cases hAtJ; exact .inl ⟨sc, c, rfl⟩
        · have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc c, [], rt⟩ := by
            rw [Spec.atTime, hAtN]
          cases hS : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc c, [], rt⟩ with
          | inl b =>
              rw [hS] at hAt1
              have hStop := spec_stopped hAt1 hLt
              rw [hAtJ] at hStop; cases hStop
          | inr mid =>
              rw [hS] at hAt1
              obtain ⟨sc', tail', rt', hRest, rfl, _, _⟩ := balancedRC_step_next hc hS
              exact ih tail' (n + 1) sc' rt' hRest hAt1 j st hLt hAtJ
  intro k st hAtK
  match k with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | j + 2 =>
      obtain ⟨_, _, hAt2⟩ := regular_start (oracle := oracle) accepted found regular isCode inputs
      exact .inr (.inr (hAt body count 2 _ input.rt chain hAt2 (j + 2) st (by omega) hAtK))

private theorem smallRun_transport_balancedRC
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code} {count : Nat}
    {o₁ o₂ : Spec.ExternalOracle .bits32} {input : SourceInput}
    (chain : BalancedRCBody body count)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList)
    (small : SmallRun mod o₂ entry input) :
    ∀ k s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
      (Spec.start mod entry input.args input.rt) k = .inr s →
      heapBytes s.rt.heap ≤ floorBytes := by
  intro k s hAtK
  have hAtK2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂
      (Spec.start mod entry input.args input.rt) k = .inr s := by
    apply atTime_oracle_indep_of_balancedRC (body := body) accepted found regular isCode k s hAtK
    intro j hj s' hAtJ
    rcases balancedRC_noCalls chain accepted found regular isCode inputs j s' hAtJ with
      rfl | rfl | ⟨sc, c, hC⟩ | ⟨v, rt', rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨sc, c, hC⟩)
    · obtain ⟨b, hStopStep⟩ := step_ret_nil_stops (mod := mod)
        (policy := Spec.stickyRcPolicy .bits32) (oracle := o₁) (v := v) (rt := rt')
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
          (Spec.start mod entry input.args input.rt) (j + 1) = .inl b := by
        rw [Spec.atTime, hAtJ]; exact hStopStep
      have hStop := spec_stopped hAtNext hj
      rw [hAtK] at hStop; cases hStop
  exact small.heap hAtK2

/-! ## Universally quantified `MeetsContract` theorem -/

private theorem balancedRC_behavior_or_exhaust
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType} {count : Nat} {tables : ClosureTables}
    {hosts : FirTalos.Concrete.ResolvedHosts} {input : SourceInput} {init : TargetInit}
    (chain : BalancedRCBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (tablesEq : tables = ClosureTables.ofModule art.artifact.symbolic)
    (services : HostServices) (tgt : TargetOracle)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle (HeapRel tables)
      HostedAbiMatches art.abi input)
    (safe : NoLocalFault mod entry oracle input)
    (start : RelatedStart (HeapRel tables) art input init) :
    (∃ (finalRt : Spec.Runtime .bits32) (v : Spec.Value .bits32) (c : ConcreteValue)
        (am : AddrMap) (finalStore : Wasm.Store Host),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (2 + count + 1) = .inr ⟨.ret v, [], finalRt⟩ ∧
      finalRt.trace = #[] ∧ finalRt.world = input.rt.world ∧ finalRt.globals = input.rt.globals ∧
      PersistentPreserved input.rt.heap finalRt.heap ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ∃ am', am.Extends am' ∧
        HeapRel tables finalRt.heap finalStore.host.runtime.heap am' ∧
        SpecValueRel am' c v ∧
        ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
          out = .terminates #[] input.rt.world
            ⟨⟨⟨finalStore.host.runtime.heap, init.state.caches⟩, c⟩, init.hostAddrs⟩) ∨
    (∃ witness,
      (WithinCharge init.state.mem input.rt.heap →
        ¬ (∀ k s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) k = .inr s →
          heapBytes s.rt.heap ≤ floorBytes)) ∧
      (hostedModel services).ValidCut tgt art.artifact art.exportSymbol init
        #[] input.rt.world witness ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .exhausted #[] input.rt.world witness) := by
  obtain ⟨_, _, f, selected, translated⟩ := compiled_function art
  obtain ⟨world, am, related, args⟩ := start
  obtain ⟨d, lookup, inputs⟩ := legal.args.params
  rw [found] at lookup
  cases lookup
  obtain ⟨t, result, entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [repr] at result
  cases result
  have lower := chain.lowered art accepted found regular isCode
  have unique := checkedModule_declarationParams_nodup (accepted_start accepted).1 found
  obtain ⟨order, compiled⟩ := regular_lower unique isCode lower
  obtain ⟨image⟩ := entry_locals (ty := ty) order unique inputs args translated
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
      simp [prog, bind, Except.bind, pure, Except.pure] at translated
      subst f
      let store0 := entryStore art.artifact init (services.externals tgt)
      have desc0 : store0.host.closureDescriptors = tables.descriptors := by
        rw [tablesEq]; rfl
      have keptSc : KeepsResult (entryScope decl input ty) := by
        intro t' h; cases h; exact kept
      rcases chain.run_or_exhaust (time := 0)
        (initial := entryFrame store0 _ init)
        (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
        (store := store0) (cache := fun _ => init.state.caches) (trap := services.trap tgt)
        accepted admissible legal.args legal.owned safe entered rfl rfl rfl keptSc
        compiled prog image rfl related.heap desc0 rfl
        art.artifact.adaptedFromSource resolved rfl with
        ⟨fTime, fRt, v, c, am', fStore, fSrc, fTr, fW, fGl, fPers, ext, fHeap, fVal, _, _, fTerm⟩ |
        ⟨fAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
      · left
        refine ⟨fRt, v, c, am, fStore, fSrc, fTr.trans legal.trace, fW, fGl, fPers, related,
          am', ext, fHeap, fVal, ?_⟩
        intro out
        rw [hostedModel.behaves_empty services tgt art resolved empty,
          localBehaves_iff_terminal resolved selected fTerm]
        simp [filterMapEvents, keepHost, store0, entryStore, initialStore, initialHost, world]
      · right
        have fresh : store0.host.runtime.trace = #[] := rfl
        have worldStore0 : store0.host.runtime.world = input.rt.world := by
          simp [store0, entryStore, world]
        rw [fresh, worldStore0] at classified stopped
        cases idxEq
        refine ⟨witness, noRoom, ?_, ?_⟩
        · -- Discharge `(hostedModel services).ValidCut ...` (`instanceCut`)
          refine ⟨by simp [initializeInstance_empty empty, entryStore, initialStore, initialHost], ?_, ?_⟩
          · intro hosts' f' hRes hSel
            cases resolved.symm.trans hRes
            rw [selected] at hSel; cases hSel
            rw [initializeInstance_empty empty, readInstance_empty empty]
            exact live
          · have hCutEq : initializeInstance art.artifact init (services.externals tgt) = store0 :=
              initializeInstance_empty empty
            refine ⟨hosts, _, #[], resolved, selected, ?_, ?_, by simp⟩
            · exact hCutEq ▸ cut
            · generalize hInitStore : initializeInstance art.artifact init (services.externals tgt) =
                stInit at hCutEq ⊢
              cases hCutEq
              exact classified
        · intro out
          rw [hostedModel.behaves_empty services tgt art resolved empty,
            localBehaves_iff_terminal resolved selected stopped]
          simp [filterMapEvents, keepHost]

/-- **Universally quantified `MeetsContract` theorem for `BalancedRCProgram`.**

Every strictly ownership-checked regular entry in any `BalancedRCProgram`
meets the full Tier 1 `hostedModel` contract (`ArtifactRefines`,
`NoExhaustionWithinHeadroom`, and `ValidCutIsReal`) for arbitrary finite
sequences of checked/unchecked nonpersistent `inc`/`dec`, heap-allocating
reference constructors, immediate empty constructors, scalar literals,
and **both scalar/tagged and object returns** (`ty ≠ .erased ∧ ty ≠ .void`). -/
theorem BalancedRCProgram.meetsContract
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType} {count : Nat}
    (fragment : BalancedRCProgram mod.program)
    (chain : BalancedRCBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (live_meets_contract_iff (tables := tables) (hostedModel services) art rfl oracle tgt).mpr
  obtain ⟨hosts, resolved⟩ := fragment.resolved_hosts art accepted
  have empty := fragment.empty_initializers art
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b, runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_, b, runs, rfl⟩
  · intro src dst legal start out run
    have safe := noLocalFault_of_checkOwnership strict legal.args legal.owned legal.trace admissible
    rcases balancedRC_behavior_or_exhaust chain art accepted admissible found regular isCode repr
      kept resolved empty rfl services tgt legal safe start with
      ⟨finalRt, v, c, am, finalStore, final, fTr, fW, fGl, fPers, related, am', ext, fHeap, fVal, runs⟩ |
      ⟨witness, _, validCut, runs⟩
    · rw [(runs out).mp run]
      have ownedFinal := owned_return_of_checkOwnership strict legal.args legal.owned admissible final
      refine ⟨_, source_of_owned_return legal.trace final ownedFinal, ?_, fW.symm, ?_⟩
      · simp [publicObservedTrace, fTr, Spec.publicTrace, TraceRel]
      · have cachesRel' : CachesRel am' finalRt.globals dst.state.caches := by
          rw [fGl]
          refine ⟨related.caches.1, ?_⟩
          intro i h1 h2
          obtain ⟨hName, hVal⟩ := related.caches.2 i h1 h2
          exact ⟨hName, hVal.mono ext⟩
        have genuine' : GenuineCaches mod oracle finalRt :=
          genuineCaches_of_persistentPreserved legal.owned.heap legal.caches fGl fPers
        exact ResultRel.of_owned_return (init := dst)
          (out := ⟨finalStore.host.runtime.heap, dst.state.caches⟩)
          related.host (fun _ _ _ h => ext _ _ h) fHeap cachesRel' genuine' ownedFinal fVal
    · rw [(runs out).mp run]
      obtain ⟨d, hLook, hIns⟩ := legal.args.params
      rw [found] at hLook; cases hLook
      obtain ⟨_, _, hAt2⟩ :=
        regular_start (oracle := oracle) accepted found regular isCode hIns
      obtain ⟨v, finalRt, final, fTr, fW⟩ :=
        balancedRC_source_terminates chain safe hAt2 rfl rfl
      have ownedFinal := owned_return_of_checkOwnership strict legal.args legal.owned admissible final
      have hSrc := source_of_owned_return legal.trace final ownedFinal
      rw [fTr, legal.trace, fW] at hSrc
      refine ⟨_, hSrc, validCut, ⟨by simp [publicObservedTrace, Spec.publicTrace],
        fun i hi => by simp at hi⟩, fun _ => rfl⟩
  · intro src dst legal start headroom tr w ev exhausted
    obtain ⟨withinCharge, _, _, srcOracle, _, _, small⟩ := headroom
    have safe := noLocalFault_of_checkOwnership strict legal.args legal.owned legal.trace admissible
    obtain ⟨d, hLook, hIns⟩ := legal.args.params
    rw [found] at hLook; cases hLook
    have smallBound := smallRun_transport_balancedRC (o₁ := oracle) chain accepted found regular isCode hIns small
    rcases balancedRC_behavior_or_exhaust chain art accepted admissible found regular isCode repr
      kept resolved empty rfl services tgt legal safe start with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, runs⟩ |
      ⟨_, noRoom, _, _⟩
    · cases (runs _).mp exhausted
    · exact noRoom withinCharge smallBound
  · intro src dst legal start tr w ev cut
    exact hostedModel.cut_real cut

end FirTalos.HostedSteps

/-! ## Executable end-to-end `MeetsContract` witnesses & axiom verification -/

namespace FirTalos.BalancedRCWitness

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.InterpreterExamples
open Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.HostedSteps
open private Fir.LeanIR.Spec.RC.checkLet from Fir.LeanIR.Spec.OwnershipCheck

private def pairInfo : LCNF.CtorInfo := {
  name := `BalancedPair.mk
  cidx := 0
  size := 1
  usize := 0
  ssize := 0
}

private def p0 : FVarId := { name := `p0 }
private def obj1 : FVarId := { name := `obj1 }
private def lit1 : FVarId := { name := `lit1 }

/-- Object-returning entry: allocates a heap constructor wrapping `p0`,
performs checked and unchecked nonpersistent `inc`/`dec`, and returns the
newly allocated heap object. -/
private def allocRcReturnObjDecl : Spec.Decl :=
  decl `allocRcReturnObj #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.object
    (.code
      (.let (letDecl obj1 LCNF.ImpureType.object (.ctor pairInfo #[.fvar p0]))
        (.inc obj1 1 true false
          (.inc obj1 1 false false
            (.dec obj1 1 true false none
              (.dec obj1 1 false false none
                (.return obj1)))))))

/-- Scalar-returning entry: allocates a heap constructor wrapping `p0`,
retains and releases it (including unchecked `inc` and checked/unchecked `dec`
down to zero), and returns a `UInt32` scalar. -/
private def allocRcReturnScalarDecl : Spec.Decl :=
  decl `allocRcReturnScalar #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.uint32
    (.code
      (.let (letDecl obj1 LCNF.ImpureType.object (.ctor pairInfo #[.fvar p0]))
        (.inc obj1 1 false false
          (.dec obj1 1 true false none
            (.dec obj1 1 false false none
              (.let (letDecl lit1 LCNF.ImpureType.uint32 (.lit (.uint32 7)))
                (.return lit1)))))))

private def balancedRCProgram : ImpureProgram :=
  { decls := #[allocRcReturnObjDecl, allocRcReturnScalarDecl] }

private def balancedRCModule : Spec.Module :=
  Spec.Module.ofProgram balancedRCProgram

private theorem allocRcReturnObj_body :
    BalancedRCBody
      (.let (letDecl obj1 LCNF.ImpureType.object (.ctor pairInfo #[.fvar p0]))
        (.inc obj1 1 true false
          (.inc obj1 1 false false
            (.dec obj1 1 true false none
              (.dec obj1 1 false false none
                (.return obj1)))))) 5 :=
  .refCtor rfl rfl (.inc (.inc (.dec (.dec (.done obj1)))))

private theorem allocRcReturnScalar_body :
    BalancedRCBody
      (.let (letDecl obj1 LCNF.ImpureType.object (.ctor pairInfo #[.fvar p0]))
        (.inc obj1 1 false false
          (.dec obj1 1 true false none
            (.dec obj1 1 false false none
              (.let (letDecl lit1 LCNF.ImpureType.uint32 (.lit (.uint32 7)))
                (.return lit1)))))) 5 :=
  .refCtor rfl rfl (.inc (.dec (.dec (.literal rfl (by rintro ⟨_, h⟩; cases h) (.done lit1)))))

private theorem balancedRCProgram_in_fragment : BalancedRCProgram balancedRCProgram := by
  intro d mem
  simp only [balancedRCProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨_, 5, rfl, allocRcReturnObj_body⟩
  · exact .inl ⟨_, 5, rfl, allocRcReturnScalar_body⟩

#guard (Spec.checkOwnership .bits32 balancedRCModule `allocRcReturnObj).isOk
#guard (Spec.checkTier1Ownership .bits32 balancedRCModule `allocRcReturnObj).isOk
#guard (Spec.checkOwnership .bits32 balancedRCModule `allocRcReturnScalar).isOk
#guard (Spec.checkTier1Ownership .bits32 balancedRCModule `allocRcReturnScalar).isOk
#guard Fir.Wasm.supportedProgram balancedRCProgram

private theorem balancedRCModule_wf : Spec.checkModule .bits32 balancedRCModule = true := by
  have hyg1 : ImpureHygiene.declHygienic allocRcReturnObjDecl = true := by
    simp [ImpureHygiene.declHygienic, allocRcReturnObjDecl, decl, param, letDecl, pairInfo,
      p0, obj1, LCNF.ImpureType.tobject, LCNF.ImpureType.object, ImpureHygiene.codeScoped,
      ImpureHygiene.codeBinders, ImpureHygiene.paramIds, ImpureHygiene.bindersUnique,
      ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped, ImpureHygiene.argsScoped,
      ImpureHygiene.argScoped]
    decide
  have hyg2 : ImpureHygiene.declHygienic allocRcReturnScalarDecl = true := by
    simp [ImpureHygiene.declHygienic, allocRcReturnScalarDecl, decl, param, letDecl, pairInfo,
      p0, obj1, lit1, LCNF.ImpureType.tobject, LCNF.ImpureType.object, LCNF.ImpureType.uint32,
      ImpureHygiene.codeScoped, ImpureHygiene.codeBinders, ImpureHygiene.paramIds,
      ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, ImpureHygiene.argScoped]
    decide
  have dec1 : (Spec.Check.declaration .bits32 .leanC balancedRCModule.program allocRcReturnObjDecl).isOk := by
    simp [Spec.Check.declaration, allocRcReturnObjDecl, decl, param, letDecl, pairInfo,
      p0, obj1, Spec.Check.code]
    rfl
  have dec2 : (Spec.Check.declaration .bits32 .leanC balancedRCModule.program allocRcReturnScalarDecl).isOk := by
    simp [Spec.Check.declaration, allocRcReturnScalarDecl, decl, param, letDecl, pairInfo,
      p0, obj1, lit1, Spec.Check.code]
    rfl
  have md1 : balancedRCModule.validDecl allocRcReturnObjDecl = true := by
    simp [Spec.Module.validDecl, balancedRCModule, Spec.Module.ofProgram, balancedRCProgram,
      Program.findDecl?, Spec.boxedABI, allocRcReturnObjDecl, decl, param, letDecl, pairInfo, p0, obj1]
    rfl
  have md2 : balancedRCModule.validDecl allocRcReturnScalarDecl = true := by
    simp [Spec.Module.validDecl, balancedRCModule, Spec.Module.ofProgram, balancedRCProgram,
      Program.findDecl?, Spec.boxedABI, allocRcReturnObjDecl, allocRcReturnScalarDecl, decl,
      param, letDecl, pairInfo, p0, obj1, lit1]
    rfl
  simp [Spec.checkModule, Spec.checkTypedImpureProgram,
    show balancedRCModule.program.decls = #[allocRcReturnObjDecl, allocRcReturnScalarDecl] from rfl,
    hyg1, hyg2, dec1, dec2, md1, md2, show balancedRCModule.initOrder = [] from rfl]
  decide

private theorem allocRcReturnObj_checkWith (tier1 : Bool) :
    Spec.checkWith tier1 .bits32 balancedRCModule `allocRcReturnObj = .ok () := by
  rw [Spec.checkWith, balancedRCModule_wf]
  have lookup : balancedRCModule.program.findDecl? `allocRcReturnObj = some allocRcReturnObjDecl := rfl
  have declTy : ImpureType.ofExpr? allocRcReturnObjDecl.type = some .object := rfl
  have find : Spec.RC.bodyCallees balancedRCModule `allocRcReturnObj = [] := by
    simp [Spec.RC.bodyCallees, lookup, allocRcReturnObjDecl, decl, param, letDecl, Spec.RC.callees]
  have names : Spec.RC.reach balancedRCModule (balancedRCModule.program.decls.size + 1)
      [`allocRcReturnObj] [`allocRcReturnObj] = [`allocRcReturnObj] := by
    rw [Spec.RC.reach]; simp [find]
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl
  have all : ∃ q, Spec.RC.checkAll tier1 .bits32 balancedRCModule
      (Spec.RC.reach balancedRCModule (balancedRCModule.program.decls.size + 1)
        [`allocRcReturnObj] [`allocRcReturnObj])
      (Spec.RC.reach balancedRCModule (balancedRCModule.program.decls.size + 1)
        [`allocRcReturnObj] [`allocRcReturnObj]) = .ok q := by
    rw [names]
    cases tier1
    all_goals
      simp only [Spec.RC.checkAll, Spec.RC.checkDecl, got lookup, got declTy, Spec.RC.require,
        Bind.bind, Except.bind, pure, Except.pure,
        show (balancedRCModule.metaOf `allocRcReturnObj).initClass = .regular from rfl,
        show allocRcReturnObjDecl.params.isEmpty = false from rfl,
        Bool.false_eq_true, ↓reduceDIte]
      simp only [allocRcReturnObjDecl, decl, param, letDecl, pairInfo, p0, obj1,
        List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceDIte,
        Spec.RC.runCodeCheck, Spec.RC.checkCode, Fir.LeanIR.Spec.RC.checkLet, Spec.RC.checkPrefix,
        StateT.run', StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      exact ⟨_, rfl⟩
  have mem : `allocRcReturnObj ∈ Spec.RC.reach balancedRCModule
      (balancedRCModule.program.decls.size + 1) [`allocRcReturnObj] [`allocRcReturnObj] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, got lookup, got declTy, Spec.RC.require,
    show balancedRCModule.initOrder = [] from rfl,
    show allocRcReturnObjDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

private theorem allocRcReturnScalar_checkWith (tier1 : Bool) :
    Spec.checkWith tier1 .bits32 balancedRCModule `allocRcReturnScalar = .ok () := by
  rw [Spec.checkWith, balancedRCModule_wf]
  have lookup : balancedRCModule.program.findDecl? `allocRcReturnScalar = some allocRcReturnScalarDecl := rfl
  have declTy : ImpureType.ofExpr? allocRcReturnScalarDecl.type = some (.scalar .uint32) := rfl
  have find : Spec.RC.bodyCallees balancedRCModule `allocRcReturnScalar = [] := by
    simp [Spec.RC.bodyCallees, lookup, allocRcReturnScalarDecl, decl, param, letDecl, Spec.RC.callees]
  have names : Spec.RC.reach balancedRCModule (balancedRCModule.program.decls.size + 1)
      [`allocRcReturnScalar] [`allocRcReturnScalar] = [`allocRcReturnScalar] := by
    rw [Spec.RC.reach]; simp [find]
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl
  have all : ∃ q, Spec.RC.checkAll tier1 .bits32 balancedRCModule
      (Spec.RC.reach balancedRCModule (balancedRCModule.program.decls.size + 1)
        [`allocRcReturnScalar] [`allocRcReturnScalar])
      (Spec.RC.reach balancedRCModule (balancedRCModule.program.decls.size + 1)
        [`allocRcReturnScalar] [`allocRcReturnScalar]) = .ok q := by
    rw [names]
    cases tier1
    all_goals
      simp only [Spec.RC.checkAll, Spec.RC.checkDecl, got lookup, got declTy, Spec.RC.require,
        Bind.bind, Except.bind, pure, Except.pure,
        show (balancedRCModule.metaOf `allocRcReturnScalar).initClass = .regular from rfl,
        show allocRcReturnScalarDecl.params.isEmpty = false from rfl,
        Bool.false_eq_true, ↓reduceDIte]
      simp only [allocRcReturnScalarDecl, decl, param, letDecl, pairInfo, p0, obj1, lit1,
        List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceDIte,
        Spec.RC.runCodeCheck, Spec.RC.checkCode, Fir.LeanIR.Spec.RC.checkLet, Spec.RC.checkPrefix,
        StateT.run', StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      exact ⟨_, rfl⟩
  have mem : `allocRcReturnScalar ∈ Spec.RC.reach balancedRCModule
      (balancedRCModule.program.decls.size + 1) [`allocRcReturnScalar] [`allocRcReturnScalar] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, got lookup, got declTy, Spec.RC.require,
    show balancedRCModule.initOrder = [] from rfl,
    show allocRcReturnScalarDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-- Compiled object-returning balanced-RC + heap-allocating entry meets the
full hosted contract for every admissible oracle and host service. -/
theorem allocRcReturnObj_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend balancedRCModule.program
      #[`allocRcReturnObj, `allocRcReturnScalar] `allocRcReturnObj)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible balancedRCModule oracle)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt :=
  BalancedRCProgram.meetsContract balancedRCProgram_in_fragment allocRcReturnObj_body art
    (allocRcReturnObj_checkWith true) (allocRcReturnObj_checkWith false)
    admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ services tgt

/-- Compiled scalar-returning balanced-RC + heap-allocating entry meets the
full hosted contract for every admissible oracle and host service. -/
theorem allocRcReturnScalar_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend balancedRCModule.program
      #[`allocRcReturnObj, `allocRcReturnScalar] `allocRcReturnScalar)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible balancedRCModule oracle)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt :=
  BalancedRCProgram.meetsContract balancedRCProgram_in_fragment allocRcReturnScalar_body art
    (allocRcReturnScalar_checkWith true) (allocRcReturnScalar_checkWith false)
    admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ services tgt

end FirTalos.BalancedRCWitness
