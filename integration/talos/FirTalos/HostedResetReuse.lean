module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedBalancedRC
public import FirTalos.HostedUpdateSteps
public import FirTalos.HostedCases
public import FirTalos.HostedReadControl
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedReads
import all FirTalos.HostedConstants
import all FirTalos.HostedConstructors
import all FirTalos.HostedAllocation
import all FirTalos.HostedBackend
import all FirTalos.HostedReadResolver
import all FirTalos.HostedTrace
import all FirTalos.HostedDecrement
import all FirTalos.HostedUpdateSteps
import all FirTalos.HostedInline
import all FirTalos.HostedBalancedRC
import all Fir.Wasm.Emit.TailCall
import Fir.LeanIR.CoreBodies
import all Fir.Wasm.ABI

/-!
# Hosted Reset/Reuse, Constructor Updates, `UInt8` Cases, and Local Joins

Composes `HostedIncrement`, `HostedDecrement`, `HostedUpdateSteps`,
`HostedReadModule`, `HostedAllocateStep`, and `HostedCases` into a universally
quantified `MeetsContract` theorem for compiled modules whose bodies combine:
- checked and unchecked nonpersistent `inc` and `dec`, plus persistent `inc`/`dec`
- heap-allocating reference constructors and immediate empty constructors
- scalar literals and read-only projections (`oproj`/`uproj`/`sproj`/`unbox`/`isShared`)
- destructive constructor updates (`oset`/`uset`/`sset` for all 6 packed scalar types,
  `setTag`, and shallow `del`) on mixed heaps
- arbitrary finite `UInt8` `cases` branching (including `ExpandResetReuse`'s fast/slow
  `isShared` dispatch)
- arbitrary-arity local joins (`jp`/`jmp`, including guarded `.erased` sentinels and
  `.localGetObject` narrowing)
- direct scalar, tagged, or heap-object returns.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation
open private Elided.lower from FirTalos.HostedContinuation
open private return_source return_adapted execute_return from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private load_constructor from FirTalos.HostedConstructors
open private alloc_return from FirTalos.HostedAllocation
open Fir.Wasm.Emit.CachedExport (routeOne)
open private hostedCompile_lower_and_route lower_functions_of_success filterMapM_source_of_mem
  findDecl_of_nameUnique_mem checkedParamRows addDeclarationParams_checkedRows
  from FirTalos.HostedBackend
open private validateOperations_ok_of_validateModule validateOperations_abiWellFormed
  validator_bind_ok from FirTalos.HostedReadResolver
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)
open private hostedAtomic_emitted from FirTalos.HostedTrace
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private source_oset_step source_uset_step source_sset_step source_setTag_step
  source_del_step exec_binary_void_call heapObj_word32_of_modifyCtor ctor_write_sizes
  from FirTalos.HostedUpdateSteps
open private no_fields from FirTalos.HostedInline
open private refCtor_step_exec persistentPreserved_refl persistentPreserved_trans
  persistentPreserved_alloc persistentPreserved_retains persistentPreserved_release
  persistentPreserved_setIfInBounds_of_nonPersistent genuineCaches_of_persistentPreserved NoFail
  noFail_pure noFail_bind noFail_need noFail_ensure noFail_live noFail_ctorAt noFail_checkedValue
  noFail_continueLet noFail_scopeArg noFail_arrayMapM noFail_tag noFail_scalarRead noFail_unbox
  noFail_releaseAt progress_of_runCode_noFail refCtor_progress inc_progress dec_progress
  return_progress literal_progress_rt enum_source_rt read_progress_rt skip_progress_rt
  step_oracle_indep_code spec_stopped step_ret_nil_stops step_return_next evalLet_step_of_rhs
  targetStep_to_structuredStep
  from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)

/-! ## Section 1: Fragment syntax, static allocation budget, lowering, and host resolution -/

mutual

/-- Branching, mutating, RC-managed, local-join code fragment covering
`ExpandResetReuse` output (constructor updates, `isShared` branching, fast
in-place update vs slow allocation + `dec`, and local joins). The `Nat` index
is a static upper bound on concrete Wasm32 heap allocation bytes (including
8-byte alignment slack per reference constructor). -/
inductive ResetReuseBody : Spec.Code → Nat → Prop where
  | done (x : FVarId) : ResetReuseBody (.return x) 0
  | literal {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code} {b : Nat}
      (value : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
      (rest : ResetReuseBody tail b) : ResetReuseBody (.let d tail) b
  | enumCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code} {b : Nat}
      (value : d.value = .ctor info #[]) (tag : info.isRef = false)
      (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (rest : ResetReuseBody tail b) : ResetReuseBody (.let d tail) b
  | refCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
      {tail : Spec.Code} {b : Nat}
      (value : d.value = .ctor info raw) (ref : info.isRef = true)
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.let d tail) ((ConstructorLayout.ofInfo info).allocationBytes + 8 + b)
  | read {d : LCNF.LetDecl .impure} {tail : Spec.Code} {b : Nat}
      (kind : ReadBinding d) (rest : ResetReuseBody tail b) :
      ResetReuseBody (.let d tail) b
  | inc {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code} {b : Nat}
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.inc x amount check false tail) b
  | dec {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat}
      {tail : Spec.Code} {b : Nat}
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.dec x amount check false known tail) b
  | persistent {code tail : Spec.Code} {b : Nat}
      (skip : Elided code tail) (rest : ResetReuseBody tail b) :
      ResetReuseBody code b
  | oset {x : FVarId} {i : Nat} {arg : Spec.Arg} {tail : Spec.Code} {b : Nat}
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.oset x i arg tail) b
  | uset {x : FVarId} {i : Nat} {y : FVarId} {tail : Spec.Code} {b : Nat}
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.uset x i y tail) b
  | sset {x : FVarId} {width offset : Nat} {y : FVarId} {ty : Expr}
      {tail : Spec.Code} {b : Nat}
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.sset x width offset y ty tail) b
  | setTag {x : FVarId} {tag : Nat} {tail : Spec.Code} {b : Nat}
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.setTag x tag tail) b
  | del {x : FVarId} {tail : Spec.Code} {b : Nat}
      (rest : ResetReuseBody tail b) :
      ResetReuseBody (.del x tail) b
  | casesUInt8 {cs : LCNF.Cases .impure} {b : Nat}
      (altsOk : ResetReuseAlts cs.alts.toList b) :
      ResetReuseBody (.cases cs) b
  | jp {d : LCNF.FunDecl .impure} {k : Spec.Code} {bBody bCont : Nat}
      (keptParams : ∀ p ∈ d.params.toList, ∀ t,
        ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void)
      (body : ResetReuseBody d.value bBody)
      (cont : ResetReuseBody k bCont) :
      ResetReuseBody (.jp d k) (bCont + bBody)
  | jmp (j : FVarId) (args : Array Spec.Arg) : ResetReuseBody (.jmp j args) 0

/-- Alternatives of a `UInt8`-discriminated `cases` within `ResetReuseBody`. -/
inductive ResetReuseAlts : List (LCNF.Alt .impure) → Nat → Prop where
  | nil : ResetReuseAlts [] 0
  | ctor {info : LCNF.CtorInfo} {code : Spec.Code} {rest : List (LCNF.Alt .impure)}
      {bArm bRest : Nat}
      (fit : constructorTagFitsUInt8 info = true)
      (tag : info.isRef = false)
      (arm : ResetReuseBody code bArm)
      (more : ResetReuseAlts rest bRest) :
      ResetReuseAlts (.ctorAlt info code :: rest) (max bArm bRest)
  | default {code : Spec.Code} {rest : List (LCNF.Alt .impure)} {bArm bRest : Nat}
      (arm : ResetReuseBody code bArm)
      (more : ResetReuseAlts rest bRest) :
      ResetReuseAlts (.default code :: rest) (max bArm bRest)

end

/-- A module whose code declarations are `ResetReuseBody` bodies. External
declarations are unrestricted because `resolveHosts_ok_of_validated` handles
both value-returning and `void` externals unconditionally. -/
def ResetReuseProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls,
    (d.params.isEmpty = false ∧ ∃ body budget, d.value = .code body ∧ ResetReuseBody body budget) ∨
    (∃ attr, d.value = .extern attr)

mutual
theorem ResetReuseBody.applies_nothing {body : Spec.Code} {budget : Nat}
    (chain : ResetReuseBody body budget) : ¬ Applies body := by
  match chain with
  | .done _ | .jmp _ _ => intro h; cases h
  | .literal value _ rest | .enumCtor value _ _ _ rest | .refCtor value _ rest =>
    intro h
    cases h with
    | site rhs _ => rw [value] at rhs; cases rhs
    | «let» h => exact rest.applies_nothing h
  | .read kind rest =>
    intro h
    cases h with
    | site rhs _ => exact kind.no_site rhs
    | «let» h => exact rest.applies_nothing h
  | .inc rest | .dec rest | .oset rest | .uset rest | .sset rest | .setTag rest | .del rest =>
    intro h; cases h; exact rest.applies_nothing (by assumption)
  | .persistent skip rest => exact fun h => rest.applies_nothing (skip.applies h)
  | .casesUInt8 altsOk =>
    intro h
    cases h with
    | arm mem h => exact altsOk.applies_nothing _ mem h
  | .jp _ body cont =>
    intro h
    cases h with
    | body h => exact body.applies_nothing h
    | jp h => exact cont.applies_nothing h

theorem ResetReuseAlts.applies_nothing {alts : List (LCNF.Alt .impure)} {budget : Nat}
    (chain : ResetReuseAlts alts budget) : ∀ alt ∈ alts, ¬ Applies alt.getCode := by
  match chain with
  | .nil => simp
  | .ctor _ _ arm more | .default arm more =>
    intro alt mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simpa only [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] using arm.applies_nothing
    · exact more.applies_nothing alt mem
end

theorem ResetReuseProgram.applicationFree {program : ImpureProgram}
    (fragment : ResetReuseProgram program) : ApplicationFree program := by
  intro d member code value
  rcases fragment d member with ⟨_, _, _, isCode, chain⟩ | ⟨_, isExtern⟩
  · rw [isCode] at value; cases value; exact chain.applies_nothing
  · rw [isExtern] at value; cases value

private theorem stable_fold_rr {α β : Type} {xs : Array α} {step : β → α → β} (s : β)
    (stable : ∀ x ∈ xs, step s x = s) : xs.foldl step s = s := by
  rw [← Array.foldl_toList]
  have keep : ∀ x ∈ xs.toList, step s x = s := by simpa using stable
  generalize xs.toList = items at keep ⊢
  induction items with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, keep x (by simp)]
      exact ih fun y h => keep y (List.mem_cons_of_mem _ h)

mutual

private theorem resetReuseBody_no_cache :
    ∀ {body b}, ResetReuseBody body b →
      ∀ names : Array Name, collectCachedCallsCode names body = names
  | _, _, .done _, _ => by simp [collectCachedCallsCode]
  | _, _, .literal v _ rest, names => by
      simpa [collectCachedCallsCode, v] using resetReuseBody_no_cache rest names
  | _, _, .enumCtor v _ _ _ rest, names => by
      simpa [collectCachedCallsCode, v] using resetReuseBody_no_cache rest names
  | _, _, .refCtor v _ rest, names => by
      simpa [collectCachedCallsCode, v] using resetReuseBody_no_cache rest names
  | _, _, .read kind rest, names => by
      cases kind <;> simp [collectCachedCallsCode, resetReuseBody_no_cache rest names, *]
  | _, _, .inc rest, names => by
      simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .dec rest, names => by
      simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .persistent skip rest, names => by
      cases skip <;> simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .oset rest, names => by
      simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .uset rest, names => by
      simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .sset rest, names => by
      simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .setTag rest, names => by
      simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .del rest, names => by
      simpa [collectCachedCallsCode] using resetReuseBody_no_cache rest names
  | _, _, .casesUInt8 altsOk, names => by
      simp only [collectCachedCallsCode]
      rw [← Array.foldl_toList]
      have hAttach : ∀ (P : LCNF.Alt .impure → Prop) (xs : List (LCNF.Alt .impure))
          (hP : ∀ x ∈ xs, P x) (acc : Array Name),
          (xs.attachWith P hP).foldl (fun a alt => collectCachedCallsAlt a alt.val) acc =
          xs.foldl collectCachedCallsAlt acc := by
        intro P xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
            intro hP acc
            simp only [List.attachWith_cons, List.foldl_cons]
            exact ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) _
      rw [Array.toList_attach, hAttach]
      exact resetReuseAlts_no_cache altsOk names
  | _, _, .jp _ body cont, names => by
      simp only [collectCachedCallsCode]
      rw [resetReuseBody_no_cache body names]
      exact resetReuseBody_no_cache cont names
  | _, _, .jmp _ _, _ => by simp [collectCachedCallsCode]

private theorem resetReuseAlts_no_cache :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ names : Array Name, alts.foldl collectCachedCallsAlt names = names
  | _, _, .nil, _ => rfl
  | _, _, .ctor _ _ arm more, names => by
      simp only [List.foldl_cons, collectCachedCallsAlt]
      rw [resetReuseBody_no_cache arm names]
      exact resetReuseAlts_no_cache more names
  | _, _, .default arm more, names => by
      simp only [List.foldl_cons, collectCachedCallsAlt]
      rw [resetReuseBody_no_cache arm names]
      exact resetReuseAlts_no_cache more names

end

theorem ResetReuseProgram.no_cache {program : ImpureProgram}
    (fragment : ResetReuseProgram program) :
    cachedDeclarationNames program = #[] := by
  have hFirst : program.decls.foldl (fun names decl =>
      match decl.value with
      | .code code => collectCachedCallsCode names code
      | .extern _ => names) #[] = #[] := by
    apply stable_fold_rr
    intro d member
    rcases fragment d member with ⟨_, body, b, value, chain⟩ | ⟨attr, value⟩
    · simp only [value]
      exact resetReuseBody_no_cache chain #[]
    · simp [value]
  have hEq : cachedDeclarationNames program =
      program.decls.foldl (fun names decl =>
        if isCachedConstantDecl decl then addUniqueName names decl.name else names)
      (program.decls.foldl (fun names decl =>
        match decl.value with
        | .code code => collectCachedCallsCode names code
        | .extern _ => names) #[]) := rfl
  rw [hEq, hFirst]
  apply stable_fold_rr
  intro d member
  rcases fragment d member with ⟨hNonempty, _, _, value, _⟩ | ⟨_, value⟩
  · simp [isCachedConstantDecl, value, hNonempty]
  · simp [isCachedConstantDecl, value]

private theorem route_empty_rr {source : Fir.Wasm.Module} (none : source.initializers = #[])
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

theorem ResetReuseProgram.empty_initializers {program : ImpureProgram}
    {entries : Array Name} {entry : Name}
    (fragment : ResetReuseProgram program)
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry) :
    art.artifact.symbolic.initializers = #[] := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, _runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_rr loweredEmpty entries
  have equal : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  rw [← equal]
  exact loweredEmpty

/-! ### Compiler inversions for `jp`, `jmp`, and `cases` -/

theorem compileCode_jp_inv
    {ctx : Fir.Wasm.Context} {d : LCNF.FunDecl .impure} {k : LCNF.Code .impure}
    {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.jp d k) = .ok code) :
    let joinCtx := { ctx with joins := (d.fvarId, d) :: ctx.joins }
    ∃ entryCode bodyCode,
      compileCode joinCtx k = .ok entryCode ∧
      compileCode joinCtx d.value = .ok bodyCode ∧
      code = .block d.fvarId entryCode :: bodyCode := by
  dsimp only
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  let joinCtx := { ctx with joins := (d.fvarId, d) :: ctx.joins }
  cases hE : compileCodeCore joinCtx k with
  | none => rw [hE] at core; cases core
  | some rE =>
      cases rE with
      | error e => rw [hE] at core; cases core
      | ok entryCode =>
          rw [hE] at core
          cases hB : compileCodeCore joinCtx d.value with
          | none => rw [hB] at core; cases core
          | some rB =>
              cases rB with
              | error e => rw [hB] at core; cases core
              | ok bodyCode =>
                  rw [hB] at core
                  injection core with hEq
                  injection hEq with hEq
                  exact ⟨entryCode, bodyCode,
                    finishCompileResult_eq_ok_iff.mpr hE,
                    finishCompileResult_eq_ok_iff.mpr hB, hEq.symm⟩

theorem compileCode_jmp_inv
    {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.jmp j args) = .ok code) :
    compileJump ctx j args = .ok code := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only [liftCompileResult] at core
  exact Option.some.inj core

theorem compileCode_cases_inv
    {ctx : Fir.Wasm.Context} {cs : LCNF.Cases .impure}
    {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.cases cs) = .ok code) :
    ∃ fallback,
      compileCaseFallback ctx cs.alts.toList = .ok fallback ∧
      compileCaseChain ctx cs.discr cs.alts.toList fallback = .ok code := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases hF : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
  | none => rw [hF] at core; cases core
  | some rF =>
      cases rF with
      | error e => rw [hF] at core; cases core
      | ok fallback =>
          rw [hF] at core
          exact ⟨fallback,
            compileCaseFallback_eq_ok_of_core hF,
            compileCaseChain_eq_ok_of_core core⟩

/-! ### Tail-call invariance (`ResetReuseBody.unchanged` and `.lowered`) -/

private theorem no_selfTailCall_append_of_flat (fn : Fir.Wasm.Function)
    {xs rest : List Fir.Wasm.Instruction}
    (flat : ∀ i ∈ xs, ∀ callee, i ≠ .call (.declaration callee) ∧
      instructionContainsDirectSelfTailCall fn i = false)
    (hRest : containsDirectSelfTailCall fn rest = false) :
    containsDirectSelfTailCall fn (xs ++ rest) = false := by
  induction xs with
  | nil => exact hRest
  | cons x xs ih =>
      have hx := flat x (List.mem_cons_self ..)
      have hxs : ∀ i ∈ xs, ∀ callee, i ≠ .call (.declaration callee) ∧
          instructionContainsDirectSelfTailCall fn i = false :=
        fun i hi => flat i (List.mem_cons_of_mem _ hi)
      have hTail := ih hxs
      rw [List.cons_append]
      cases x with
      | call target =>
          cases target with
          | declaration callee => exact False.elim ((hx callee).1 rfl)
          | runtime _ =>
              simp only [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
                Bool.false_or]
              exact hTail
      | block _ _ =>
          have h := (hx `dummy).2
          simp only [containsDirectSelfTailCall, h, Bool.false_or]
          exact hTail
      | loop _ _ =>
          have h := (hx `dummy).2
          simp only [containsDirectSelfTailCall, h, Bool.false_or]
          exact hTail
      | ifElse _ _ =>
          have h := (hx `dummy).2
          simp only [containsDirectSelfTailCall, h, Bool.false_or]
          exact hTail
      | _ =>
          simp only [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
            Bool.false_or]
          exact hTail

private theorem compileArg_flat (fn : Fir.Wasm.Function)
    {ctx : Fir.Wasm.Context} {arg : Spec.Arg}
    {argCode : List Fir.Wasm.Instruction} {kind : AbiKind}
    (ok : compileArg ctx arg = .ok (argCode, kind)) :
    ∀ i ∈ argCode, ∀ callee, i ≠ .call (.declaration callee) ∧
      instructionContainsDirectSelfTailCall fn i = false := by
  cases arg with
  | type _ h => nomatch h
  | erased =>
      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      intro i hi _; simp at hi; subst i; exact ⟨(by intro h; cases h), rfl⟩
  | fvar y =>
      simp only [compileArg] at ok
      cases hF : findLocalKind? ctx.localKinds y with
      | none => simp [hF] at ok
      | some fk =>
          simp only [hF, Except.ok.injEq, Prod.mk.injEq] at ok
          obtain ⟨rfl, rfl⟩ := ok
          intro i hi _; simp at hi; subst i; exact ⟨(by intro h; cases h), rfl⟩

/-- Every single instruction emitted by `compileJump` is one of
`i32Const`, `localGet`, `localGetObject`, `localSet`, or `br`. -/
private def IsJumpInstr : Fir.Wasm.Instruction → Prop
  | .i32Const _ _ | .localGet _ | .localGetObject _ | .localSet _ | .br _ => True
  | _ => False

private theorem compileJump_all_isJumpInstr
    {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array Spec.Arg}
    {code : List Fir.Wasm.Instruction}
    (ok : compileJump ctx j args = .ok code) :
    ∀ i ∈ code, IsJumpInstr i := by
  unfold compileJump at ok
  cases hJ : findJoinPoint? ctx.joins j with
  | none => simp [hJ, throw, throwThe, MonadExceptOf.throw] at ok
  | some jd =>
      simp only [hJ] at ok
      by_cases hArity : (args.size != jd.params.size) = true
      · simp [hArity, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
      · simp only [hArity, Bool.false_eq_true, ↓reduceIte] at ok
        rw [← Array.foldlM_toList] at ok
        have hFold : ∀ (pairs : List (LCNF.Param .impure × Spec.Arg)) acc res,
            (∀ i ∈ acc, IsJumpInstr i) →
            pairs.foldlM (fun instructions pair => do
              let expected ← checkedJoinParamKind jd pair.fst
              let (argument, actual) ←
                match pair.snd, expected with
                | .erased, .object => pure ([Instruction.i32Const .object 0], AbiKind.object)
                | arg@(.fvar fvarId), .object =>
                    let compiled@(_, actual) ← compileArg ctx arg
                    if actual == AbiKind.tobject && guardedObjectJoinParam jd pair.fst then
                      pure ([Instruction.localGetObject fvarId], AbiKind.object)
                    else
                      pure compiled
                | arg, _ => compileArg ctx arg
              unless actual.leanCompatible expected do
                throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
              return instructions ++ argument) acc = .ok res →
            ∀ i ∈ res, IsJumpInstr i := by
          intro pairs
          induction pairs with
          | nil => intro acc res hA hO; cases hO; exact hA
          | cons pair ps ih =>
              intro acc res hA hO
              rw [List.foldlM_cons] at hO
              obtain ⟨mid, hMid, hRest⟩ := validator_bind_ok hO
              apply ih mid res _ hRest
              rcases pair with ⟨p, a⟩
              obtain ⟨expected, _, hMid⟩ := validator_bind_ok hMid
              have hFinish : ∀ (argCode : List Instruction) (actual : AbiKind),
                  (∀ i ∈ argCode, IsJumpInstr i) →
                  (if actual.leanCompatible expected = true then
                      (pure (acc ++ argCode) : Except CompileError (List Instruction))
                    else do
                      let _ ← (throw (CompileError.malformed
                        "jump argument is not Lean-compatible with its join parameter ABI") :
                        Except CompileError PUnit)
                      pure (acc ++ argCode)) = .ok mid →
                  ∀ i ∈ mid, IsJumpInstr i := by
                intro argCode actual hAC hIf
                split at hIf
                · simp only [pure, Except.pure, Except.ok.injEq] at hIf
                  subst mid
                  intro i hi
                  rcases List.mem_append.mp hi with h1 | h2
                  · exact hA i h1
                  · exact hAC i h2
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hIf
              have hCA : ∀ (arg : Spec.Arg) (argCode : List Instruction) (actual : AbiKind),
                  compileArg ctx arg = .ok (argCode, actual) → ∀ i ∈ argCode, IsJumpInstr i := by
                intro arg argCode actual hOk
                cases arg with
                | type _ h => nomatch h
                | erased =>
                    simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hOk
                    rw [← hOk.1]; intro i hi; simp at hi; subst i; trivial
                | fvar y =>
                    simp only [compileArg] at hOk
                    cases hF : findLocalKind? ctx.localKinds y with
                    | none => simp [hF] at hOk
                    | some fk =>
                        simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hOk
                        rw [← hOk.1]; intro i hi; simp at hi; subst i; trivial
              dsimp only at hMid
              cases a with
              | type _ h => nomatch h
              | erased =>
                  cases expected with
                  | object =>
                      exact hFinish [.i32Const .object 0] .object
                        (fun i hi => by simp at hi; subst i; trivial) hMid
                  | _ =>
                      obtain ⟨⟨argCode, actual⟩, hArg, hDone⟩ := validator_bind_ok hMid
                      exact hFinish argCode actual (hCA .erased argCode actual hArg) hDone
              | fvar y =>
                  cases expected with
                  | object =>
                      obtain ⟨⟨c0, act0⟩, hArg, hBr⟩ := validator_bind_ok hMid
                      split at hBr
                      · exact hFinish [.localGetObject y] .object
                          (fun i hi => by simp at hi; subst i; trivial) hBr
                      · exact hFinish c0 act0 (hCA (.fvar y) c0 act0 hArg) hBr
                  | _ =>
                      obtain ⟨⟨argCode, actual⟩, hArg, hDone⟩ := validator_bind_ok hMid
                      exact hFinish argCode actual (hCA (.fvar y) argCode actual hArg) hDone
        obtain ⟨argCode, hArgs, hRest⟩ := validator_bind_ok ok
        simp only [pure, Except.pure, Except.ok.injEq] at hRest
        subst hRest
        have hA := hFold _ [] argCode (by simp) hArgs
        intro i hi
        rcases List.mem_append.mp hi with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · exact hA i h1a
          · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h1b; trivial
        · simp at h2; subst i; trivial

private theorem compileJump_flat (fn : Fir.Wasm.Function)
    {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array Spec.Arg}
    {code : List Fir.Wasm.Instruction}
    (ok : compileJump ctx j args = .ok code) :
    ∀ i ∈ code, ∀ callee, i ≠ .call (.declaration callee) ∧
      instructionContainsDirectSelfTailCall fn i = false := by
  intro i hi callee
  have hJ := compileJump_all_isJumpInstr ok i hi
  cases i <;> first | exact False.elim hJ | exact ⟨(by intro h; cases h), rfl⟩

private theorem compileCaseFallback_nil {ctx : Fir.Wasm.Context} {fb : List Instruction}
    (ok : compileCaseFallback ctx [] = .ok fb) : fb = [.unreachable] := by
  simp [compileCaseFallback, compileCaseFallbackWithM, pure, Except.pure] at ok
  exact ok.symm

private theorem compileCaseFallback_ctor {ctx : Fir.Wasm.Context} {info : LCNF.CtorInfo}
    {code : Spec.Code} {rest : List (LCNF.Alt .impure)} {fb : List Instruction}
    (ok : compileCaseFallback ctx (.ctorAlt info code :: rest) = .ok fb) :
    compileCaseFallback ctx rest = .ok fb := by
  simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using ok

private theorem compileCaseFallback_default {ctx : Fir.Wasm.Context}
    {code : Spec.Code} {rest : List (LCNF.Alt .impure)} {fb : List Instruction}
    (ok : compileCaseFallback ctx (.default code :: rest) = .ok fb) :
    compileCode ctx code = .ok fb := by
  simpa [compileCaseFallback, compileCaseFallbackWithM, List.find?, isDefaultAlt] using ok

mutual

private theorem resetReuseBody_no_selfTailCall (fn : Fir.Wasm.Function) :
    ∀ {body b}, ResetReuseBody body b →
      ∀ {ctx code}, compileCode ctx body = .ok code →
        containsDirectSelfTailCall fn code = false
  | _, _, .done _, _, _, ok => by rw [return_compiled ok]; rfl
  | _, _, @ResetReuseBody.literal _ lit _ _ rhs scalar rest, _, _, ok => by
      obtain ⟨_, restCode, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨_, _, _, rfl⟩ := literal_compiled rhs head
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          simpa [compileLiteral, containsDirectSelfTailCall,
            instructionContainsDirectSelfTailCall] using
            resetReuseBody_no_selfTailCall fn rest last
  | _, _, .enumCtor rhs _ _ _ rest, _, _, ok => by
      obtain ⟨_, restCode, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨_, rfl⟩ := enum_compiled rhs head
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .refCtor rhs _ rest, _, _, ok => by
      obtain ⟨_, restCode, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨kinds, result, rfl, _⟩ := compiled_constructor rhs head
      rw [List.append_assoc, List.append_assoc, Array.toList_map]
      apply no_selfTailCall_append_of_flat fn
      · intro i hi _
        obtain ⟨arg, _, rfl⟩ := List.mem_map.mp hi
        cases arg with
        | erased => exact ⟨(by intro h; cases h), rfl⟩
        | fvar _ => exact ⟨(by intro h; cases h), rfl⟩
        | type _ h => nomatch h
      · simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
          resetReuseBody_no_selfTailCall fn rest last
  | _, _, .read kind rest, _, _, ok => by
      obtain ⟨_, restCode, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨_, _, _, rfl⟩ := kind.lower head
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .inc rest, _, _, ok => by
      obtain ⟨_, last, rfl⟩ := compileCode_inc_nonPersistent_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .dec rest, _, _, ok => by
      obtain ⟨_, last, rfl⟩ := compileCode_dec_nonPersistent_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .persistent skip rest, ctx, _, ok => by
      rw [Elided.lower skip (ctx := ctx)] at ok
      exact resetReuseBody_no_selfTailCall fn rest ok
  | _, _, .oset rest, _, _, ok => by
      obtain ⟨fieldCode, fieldKind, restCode, hArg, last, rfl⟩ := compileCode_oset_inv ok
      simp only [List.cons_append, List.append_assoc, containsDirectSelfTailCall,
        instructionContainsDirectSelfTailCall, Bool.false_or]
      apply no_selfTailCall_append_of_flat fn (compileArg_flat fn hArg)
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .uset rest, _, _, ok => by
      obtain ⟨_, last, rfl⟩ := compileCode_uset_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .sset rest, _, _, ok => by
      obtain ⟨_, _, _, last, rfl⟩ := compileCode_sset_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .setTag rest, _, _, ok => by
      obtain ⟨_, last, rfl⟩ := compileCode_setTag_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .del rest, _, _, ok => by
      obtain ⟨_, last, rfl⟩ := compileCode_del_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        resetReuseBody_no_selfTailCall fn rest last
  | _, _, .casesUInt8 altsOk, _, _, ok => by
      obtain ⟨fallback, hFb, hChain⟩ := compileCode_cases_inv ok
      have hFbNo := resetReuseAlts_fallback_no_selfTailCall fn altsOk hFb
      exact resetReuseAlts_chain_no_selfTailCall fn altsOk hFbNo hChain
  | _, _, .jp _ body cont, _, _, ok => by
      obtain ⟨entryCode, bodyCode, hE, hB, rfl⟩ := compileCode_jp_inv ok
      simp only [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
        resetReuseBody_no_selfTailCall fn cont hE,
        resetReuseBody_no_selfTailCall fn body hB, Bool.or_self]
  | _, _, .jmp _ _, _, _, ok => by
      have hJ := compileCode_jmp_inv ok
      simpa using no_selfTailCall_append_of_flat fn (rest := []) (compileJump_flat fn hJ) rfl

private theorem resetReuseAlts_fallback_no_selfTailCall (fn : Fir.Wasm.Function) :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ {ctx fallback}, compileCaseFallback ctx alts = .ok fallback →
        containsDirectSelfTailCall fn fallback = false
  | _, _, .nil, _, fallback, ok => by
      rw [compileCaseFallback_nil ok]; rfl
  | _, _, .ctor _ _ _ more, ctx, fallback, ok =>
      resetReuseAlts_fallback_no_selfTailCall fn more (compileCaseFallback_ctor ok)
  | _, _, .default arm _, ctx, fallback, ok =>
      resetReuseBody_no_selfTailCall fn arm (compileCaseFallback_default ok)

private theorem resetReuseAlts_chain_no_selfTailCall (fn : Fir.Wasm.Function) :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ {ctx discr fallback code},
        containsDirectSelfTailCall fn fallback = false →
        compileCaseChain ctx discr alts fallback = .ok code →
        containsDirectSelfTailCall fn code = false
  | _, _, .nil, _, _, _, _, hFb, ok => by
      unfold compileCaseChain compileCaseChainWith at ok
      rw [compileCaseChainWithM.eq_def] at ok
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok; exact hFb
  | _, _, .default _ more, _, _, _, _, hFb, ok => by
      unfold compileCaseChain compileCaseChainWith at ok
      rw [compileCaseChainWithM.eq_def] at ok
      exact resetReuseAlts_chain_no_selfTailCall fn more hFb ok
  | _, _, @ResetReuseAlts.ctor info armCode rest _ _ _ _ arm more, ctx, discr, fallback, code, hFb, ok => by
      unfold compileCaseChain compileCaseChainWith at ok
      rw [compileCaseChainWithM.eq_def] at ok
      by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx discr) info = true
      · simp only [hFit, ↓reduceIte] at ok
        cases hThen : compileCode ctx armCode with
        | error e => simp [hThen, bind, Except.bind] at ok
        | ok thenBody =>
            simp only [hThen, bind, Except.bind] at ok
            cases hElse : compileCaseChainWithM (compileCode ctx)
                (caseDiscriminatorMode ctx discr) discr rest fallback with
            | error e => simp [hElse] at ok
            | ok elseBody =>
                simp only [hElse, pure, Except.pure, Except.ok.injEq] at ok
                subst code
                have hT := resetReuseBody_no_selfTailCall fn arm hThen
                have hE := resetReuseAlts_chain_no_selfTailCall fn more hFb hElse
                cases caseDiscriminatorMode ctx discr <;>
                  simp [caseTagTest, caseTagEq, containsDirectSelfTailCall,
                    instructionContainsDirectSelfTailCall, hT, hE]
      · simp only [hFit, Bool.not_false, throw, throwThe, MonadExceptOf.throw] at ok
        cases ok

end

theorem ResetReuseBody.unchanged {body : Spec.Code} {b : Nat}
    {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
    (chain : ResetReuseBody body b)
    (compiled : compileCode ctx body = .ok fn.body) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
  simp only [Fir.Wasm.Emit.TailCall.rewriteFunction,
    resetReuseBody_no_selfTailCall fn chain compiled, Bool.not_false, ↓reduceIte]

theorem ResetReuseBody.lowered {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {decl : Spec.Decl} {body : Spec.Code} {b : Nat}
    (chain : ResetReuseBody body b)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body) :
    lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
  obtain ⟨_, d, raw, lookup, lowered, row⟩ :=
    hostedCompiled_origin art accepted.start.1
  rw [found] at lookup
  cases lookup
  have checked := accepted.start.1
  have unique := checkedModule_declarationParams_nodup checked found
  obtain ⟨_, compiled⟩ := regular_lower unique isCode lowered
  have free := CacheArity.regular_not_cached mod entry checked found regular
  rw [row free, chain.unchanged compiled]
  exact lowered

/-! ## Section 2: Hygiene and `ScalarKindAligned` for `lowerDecl` -/

private theorem sourceScalarExpr_eq (e : Expr) (s : ScalarType)
    (h : ImpureType.ofExpr? e = some (.scalar s)) :
    e = match s with
      | .uint8 => LCNF.ImpureType.uint8
      | .uint16 => LCNF.ImpureType.uint16
      | .uint32 => LCNF.ImpureType.uint32
      | .uint64 => LCNF.ImpureType.uint64
      | .usize => LCNF.ImpureType.usize
      | .float32 => LCNF.ImpureType.float32
      | .float => LCNF.ImpureType.float := by
  unfold ImpureType.ofExpr? at h
  split at h <;> cases h <;> rfl

private theorem abiKind?_of_scalar (e : Expr) (s : ScalarType)
    (h : ImpureType.ofExpr? e = some (.scalar s)) :
    abiKind? e = .ok (some (scalarKind s).abiKind) := by
  rw [sourceScalarExpr_eq e s h]
  cases s with
  | uint8 => exact Fir.Wasm.abiKind?_uint8
  | uint16 => exact Fir.Wasm.abiKind?_uint16
  | uint32 => exact Fir.Wasm.abiKind?_uint32
  | uint64 => exact Fir.Wasm.abiKind?_uint64
  | usize => exact Fir.Wasm.abiKind?_usize
  | float32 => exact Fir.Wasm.abiKind?_float32
  | float => exact Fir.Wasm.abiKind?_float

private theorem checkedAbiKind_of_scalar (e : Expr) (s : ScalarType)
    (h : ImpureType.ofExpr? e = some (.scalar s)) :
    checkedAbiKind e = .ok (scalarKind s).abiKind := by
  unfold checkedAbiKind Fir.Wasm.abiKind
  rw [abiKind?_of_scalar e s h]
  rfl

private theorem checkedDeclarationParamKind_of_scalar (program : ImpureProgram)
    (decl : Spec.Decl) (param : LCNF.Param .impure) (s : ScalarType)
    (h : ImpureType.ofExpr? param.type = some (.scalar s)) :
    checkedDeclarationParamKind program decl param = .ok (scalarKind s).abiKind := by
  have hE := sourceScalarExpr_eq param.type s h
  have hNotCarrier : erasedParameterCarrierType param.type = false := by
    rw [hE]
    cases s with
    | uint8 => exact Fir.Wasm.erasedParameterCarrierType_uint8
    | uint16 => rfl
    | uint32 => rfl
    | uint64 => rfl
    | usize => rfl
    | float32 => rfl
    | float => rfl
  unfold checkedDeclarationParamKind checkedAbiKind?
  rw [abiKind?_of_scalar param.type s h]
  simp [erasedOnlyParameter, hNotCarrier, bind, Except.bind, pure, Except.pure]

private theorem checkedJoinParamKind_of_scalar (jd : LCNF.FunDecl .impure)
    (param : LCNF.Param .impure) (s : ScalarType)
    (h : ImpureType.ofExpr? param.type = some (.scalar s)) :
    checkedJoinParamKind jd param = .ok (scalarKind s).abiKind := by
  unfold checkedJoinParamKind
  rw [checkedAbiKind_of_scalar param.type s h]
  cases s <;> rfl

private theorem findLocalKind?_append_left {xs ys : LocalKinds} {x : FVarId} {k : AbiKind}
    (h : findLocalKind? xs x = some k) :
    findLocalKind? (xs ++ ys) x = some k := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
      simp only [List.cons_append, findLocalKind?] at h ⊢
      by_cases hName : (p.fst.name == x.name) = true
      · simp only [hName, ↓reduceIte] at h ⊢; exact h
      · simp only [hName, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih h

private theorem findLocalKind?_append_right {xs ys : LocalKinds} {x : FVarId}
    (hAvoid : ∀ p ∈ xs, p.fst.name ≠ x.name) :
    findLocalKind? (xs ++ ys) x = findLocalKind? ys x := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
      have hNe : p.fst.name ≠ x.name := hAvoid p (List.mem_cons_self ..)
      simp only [List.cons_append, findLocalKind?, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true,
        ↓reduceIte]
      exact ih (fun q hq => hAvoid q (List.mem_cons_of_mem _ hq))

private theorem findLocalKind?_reverse {xs : LocalKinds} {x : FVarId}
    (unique : (xs.map (·.fst.name)).Nodup) :
    findLocalKind? xs.reverse x = findLocalKind? xs x := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
      simp only [List.map_cons, List.nodup_cons] at unique
      rw [List.reverse_cons]
      by_cases hEq : p.fst.name = x.name
      · have hAvoid : ∀ q ∈ xs.reverse, q.fst.name ≠ x.name := by
          intro q hq hName
          apply unique.1
          rw [hEq, ← hName]
          exact List.mem_map.mpr ⟨q, List.mem_reverse.mp hq, rfl⟩
        rw [findLocalKind?_append_right hAvoid]
        simp [findLocalKind?, hEq]
      · have hLeft := ih unique.2
        cases hIn : findLocalKind? xs x with
        | some k =>
            rw [hIn] at hLeft
            rw [findLocalKind?_append_left hLeft]
            simp [findLocalKind?, beq_eq_false_iff_ne.mpr hEq, hIn]
        | none =>
            have hAvoid : ∀ q ∈ xs.reverse, q.fst.name ≠ x.name := by
              intro q hq hName
              have hMem := List.mem_reverse.mp hq
              clear hLeft ih unique hq
              induction xs with
              | nil => cases hMem
              | cons r rs ih2 =>
                  simp only [findLocalKind?] at hIn
                  by_cases hR : (r.fst.name == x.name) = true
                  · simp [hR] at hIn
                  · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hIn
                    rcases List.mem_cons.mp hMem with rfl | hMem'
                    · exact hR (beq_iff_eq.mpr hName)
                    · exact ih2 hIn hMem'
            rw [findLocalKind?_append_right hAvoid]
            simp [findLocalKind?, beq_eq_false_iff_ne.mpr hEq, hIn]

private theorem findLocalKind?_of_mem_nodup {xs : LocalKinds} {x : FVarId} {k : AbiKind}
    (unique : (xs.map (·.fst.name)).Nodup) (mem : (x, k) ∈ xs) :
    findLocalKind? xs x = some k := by
  induction xs with
  | nil => cases mem
  | cons p xs ih =>
      simp only [List.map_cons, List.nodup_cons] at unique
      rcases List.mem_cons.mp mem with rfl | mem'
      · simp [findLocalKind?]
      · have hNe : p.fst.name ≠ x.name := by
          intro hEq; apply unique.1
          rw [hEq]; exact List.mem_map.mpr ⟨(x, k), mem', rfl⟩
        simp only [findLocalKind?, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte]
        exact ih unique.2 mem'

private theorem checkedParamRows_mem_of_mem {program : ImpureProgram} {decl : Spec.Decl}
    {params : List (LCNF.Param .impure)} {rows : LocalKinds}
    (ok : checkedParamRows program decl params = .ok rows)
    {p : LCNF.Param .impure} (mem : p ∈ params) :
    ∃ k, checkedDeclarationParamKind program decl p = .ok k ∧ (p.fvarId, k) ∈ rows := by
  induction params generalizing rows with
  | nil => cases mem
  | cons q qs ih =>
      unfold checkedParamRows at ok
      rw [List.mapM_cons] at ok
      cases hQ : checkedDeclarationParamKind program decl q with
      | error e => simp [hQ, bind, Except.bind] at ok
      | ok kQ =>
          simp only [hQ, bind, Except.bind] at ok
          cases hRest : checkedParamRows program decl qs with
          | error e =>
              change (do let tail ← checkedParamRows program decl qs; pure ((q.fvarId, kQ) :: tail)) = .ok rows at ok
              rw [hRest] at ok; cases ok
          | ok tailRows =>
              change (do let tail ← checkedParamRows program decl qs; pure ((q.fvarId, kQ) :: tail)) = .ok rows at ok
              rw [hRest] at ok
              simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
              subst rows
              rcases List.mem_cons.mp mem with rfl | mem'
              · exact ⟨kQ, hQ, List.mem_cons_self ..⟩
              · obtain ⟨k, hK, hM⟩ := ih hRest mem'
                exact ⟨k, hK, List.mem_cons_of_mem _ hM⟩

private theorem checkedParamRows_names {program : ImpureProgram} {decl : Spec.Decl}
    {params : List (LCNF.Param .impure)} {rows : LocalKinds}
    (ok : checkedParamRows program decl params = .ok rows) :
    rows.map (·.fst.name) = params.map (·.fvarId.name) := by
  induction params generalizing rows with
  | nil =>
      unfold checkedParamRows at ok
      cases ok; rfl
  | cons q qs ih =>
      unfold checkedParamRows at ok
      rw [List.mapM_cons] at ok
      cases hQ : checkedDeclarationParamKind program decl q with
      | error e => simp [hQ, bind, Except.bind] at ok
      | ok kQ =>
          simp only [hQ, bind, Except.bind] at ok
          cases hRest : checkedParamRows program decl qs with
          | error e =>
              change (do let tail ← checkedParamRows program decl qs; pure ((q.fvarId, kQ) :: tail)) = .ok rows at ok
              rw [hRest] at ok; cases ok
          | ok tailRows =>
              change (do let tail ← checkedParamRows program decl qs; pure ((q.fvarId, kQ) :: tail)) = .ok rows at ok
              rw [hRest] at ok
              simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
              subst rows
              simp [ih hRest]

private theorem collectJoinParamKindInsertions_mem {jd : LCNF.FunDecl .impure}
    {params : List (LCNF.Param .impure)} {rows : LocalKinds}
    (ok : collectJoinParamKindInsertions jd params = .ok rows)
    {p : LCNF.Param .impure} (mem : p ∈ params) :
    ∃ k, checkedJoinParamKind jd p = .ok k ∧ (p.fvarId, k) ∈ rows := by
  induction params generalizing rows with
  | nil => cases mem
  | cons q qs ih =>
      simp only [collectJoinParamKindInsertions] at ok
      cases hQ : checkedJoinParamKind jd q with
      | error e => simp [hQ, bind, Except.bind] at ok
      | ok kQ =>
          simp only [hQ, bind, Except.bind] at ok
          cases hRest : collectJoinParamKindInsertions jd qs with
          | error e => simp [hRest] at ok
          | ok tailRows =>
              simp only [hRest, pure, Except.pure, Except.ok.injEq] at ok
              subst rows
              rcases List.mem_cons.mp mem with rfl | mem'
              · exact ⟨kQ, hQ, List.mem_cons_self ..⟩
              · obtain ⟨k, hK, hM⟩ := ih hRest mem'
                exact ⟨k, hK, List.mem_cons_of_mem _ hM⟩

private theorem effectiveLetValueKind_of_not_fap (program : ImpureProgram)
    (d : LCNF.LetDecl .impure) (notFap : ∀ f args, d.value ≠ .fap f args) :
    effectiveLetValueKind program d = letValueKind d := by
  unfold effectiveLetValueKind
  cases hV : d.value with
  | fap f args => exact False.elim (notFap f args hV)
  | _ =>
      cases letValueKind d <;> simp [bind, Except.bind, pure, Except.pure]

private theorem abiKind?_ne_uint8 {e : Expr} {t : ImpureType} (notU8 : t ≠ .scalar .uint8)
    (hT : ImpureType.ofExpr? e = some t) (hQ : abiKind? e = .ok (some .uint8)) : False := by
  cases t with
  | scalar s =>
      cases s with
      | uint8 => exact notU8 rfl
      | uint16 | uint32 | uint64 | usize | float32 | float =>
          have hS := abiKind?_of_scalar e _ hT
          rw [hQ] at hS
          simp [scalarKind, BoxedScalarKind.abiKind] at hS
  | object | tagged | tobject | erased | void =>
      unfold ImpureType.ofExpr? at hT
      split at hT <;> cases hT
      all_goals
        (try rw [Fir.Wasm.abiKind?_object] at hQ)
        (try rw [Fir.Wasm.abiKind?_tagged] at hQ)
        (try rw [Fir.Wasm.abiKind?_tobject] at hQ)
        (try rw [Fir.Wasm.abiKind?_erased] at hQ)
        (try rw [Fir.Wasm.abiKind?_void] at hQ)
        cases hQ

private theorem checkedAbiKind_ne_uint8 {e : Expr} {t : ImpureType} (notU8 : t ≠ .scalar .uint8)
    (hT : ImpureType.ofExpr? e = some t) (hK : checkedAbiKind e = .ok .uint8) : False := by
  unfold checkedAbiKind at hK
  cases hA : Fir.Wasm.abiKind e with
  | error _ => simp [hA, throw, throwThe, MonadExceptOf.throw] at hK
  | ok a =>
      simp only [hA, pure, Except.pure, Except.ok.injEq] at hK
      subst a
      unfold Fir.Wasm.abiKind at hA
      cases hQ : abiKind? e with
      | error _ => simp [hQ, bind, Except.bind] at hA
      | ok opt =>
          cases opt with
          | none => simp [hQ, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hA
          | some a' =>
              simp only [hQ, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hA
              subst a'
              exact abiKind?_ne_uint8 notU8 hT hQ

private theorem checkedDeclarationParamKind_ne_uint8 (program : ImpureProgram) (decl : Spec.Decl)
    (p : LCNF.Param .impure) (t : ImpureType) (hT : ImpureType.ofExpr? p.type = some t)
    (notU8 : t ≠ .scalar .uint8) {k : AbiKind}
    (hK : checkedDeclarationParamKind program decl p = .ok k) : k ≠ .uint8 := by
  intro hEq; subst hEq
  unfold checkedDeclarationParamKind checkedAbiKind? at hK
  cases hQ : abiKind? p.type with
  | error _ => simp [hQ, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hK
  | ok opt =>
      cases opt with
      | none => simp [hQ, bind, Except.bind, pure, Except.pure] at hK
      | some a =>
          simp only [hQ, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hK
          have hA8 : a = .uint8 := by
            split at hK
            · cases hK
            · exact hK
          subst hA8
          exact abiKind?_ne_uint8 notU8 hT hQ

private theorem checkedJoinParamKind_ne_uint8 (jd : LCNF.FunDecl .impure)
    (p : LCNF.Param .impure) (t : ImpureType) (hT : ImpureType.ofExpr? p.type = some t)
    (notU8 : t ≠ .scalar .uint8) {k : AbiKind}
    (hK : checkedJoinParamKind jd p = .ok k) : k ≠ .uint8 := by
  intro hEq; subst hEq
  unfold checkedJoinParamKind at hK
  cases hC : checkedAbiKind p.type with
  | error _ => simp [hC, bind, Except.bind] at hK
  | ok a =>
      simp only [hC, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hK
      have hA8 : a = .uint8 := by
        split at hK
        · cases hK
        · exact hK
      subst hA8
      exact checkedAbiKind_ne_uint8 notU8 hT hC

private theorem letValueKind_ne_uint8 (d : LCNF.LetDecl .impure)
    (t : ImpureType) (hT : ImpureType.ofExpr? d.type = some t)
    (notU8 : t ≠ .scalar .uint8) {k : AbiKind}
    (hK : letValueKind d = .ok k) : k ≠ .uint8 := by
  intro hEq; subst hEq
  unfold letValueKind at hK
  cases hV : d.value with
  | erased => rw [hV] at hK; cases hK
  | reset _ _ => rw [hV] at hK; cases hK
  | box ty _ =>
      rw [hV] at hK
      cases hC : checkedAbiKind d.type with
      | error _ => simp [hC, bind, Except.bind] at hK
      | ok a =>
          simp only [hC, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hK
          have hA8 : a = .uint8 := by
            unfold boxResultKind at hK
            split at hK
            all_goals first
              | exact hK
              | cases hK
              | (split at hK <;> first | exact hK | cases hK | (split at hK <;> first | exact hK | cases hK))
          subst hA8
          exact checkedAbiKind_ne_uint8 notU8 hT hC
  | proj _ _ _ h | const _ _ h => nomatch h
  | _ =>
      rw [hV] at hK
      exact checkedAbiKind_ne_uint8 notU8 hT hK

private theorem letValueKind_of_scalar_plain (d : LCNF.LetDecl .impure) (s : ScalarType)
    (hTy : ImpureType.ofExpr? d.type = some (.scalar s))
    (notSpecial : d.value ≠ .erased ∧ (∀ n x, d.value ≠ .reset n x) ∧ (∀ t x, d.value ≠ .box t x)) :
    letValueKind d = .ok (scalarKind s).abiKind := by
  unfold letValueKind
  cases hV : d.value with
  | erased => exact False.elim (notSpecial.1 hV)
  | reset n x => exact False.elim (notSpecial.2.1 n x hV)
  | box t x => exact False.elim (notSpecial.2.2 t x hV)
  | _ => exact checkedAbiKind_of_scalar d.type s hTy

/-- Local-kind agreement with source `Spec.Check.Context` typing: every
scalar-typed variable in `g` maps to its exact `(scalarKind s).abiKind` in
`localKinds`. -/
def CheckScalarKindsAligned (localKinds : LocalKinds) (g : Spec.Check.Context) : Prop :=
  ∀ x s, g.get x = .ok (.scalar s) → findLocalKind? localKinds x = some (scalarKind s).abiKind

/-- Local-kind agreement with a dynamic `Spec.Scope`: every variable holding a
`Spec.ScalarValue` in `sc` maps to its exact `(scalarKind sv.type).abiKind` in
`localKinds`. This discharges BOTH `CodeImage.advance_sset` (`kindAligned`) and
`caseDiscriminatorMode ctx cs.discr = .scalarUInt8` for ANY `UInt8` local. -/
def ScalarKindAligned (localKinds : LocalKinds) (sc : Spec.Scope .bits32) : Prop :=
  ∀ x (sv : Spec.ScalarValue .bits32),
    sc.get x = .ok (.scalar sv) → findLocalKind? localKinds x = some (scalarKind sv.type).abiKind

/- Every `let`-binder and `jp`-parameter inside a `ResetReuseBody` with a
scalar source type has its exact `(scalarKind s).abiKind` recorded in `localKinds`. -/
mutual

def BodyScalarKindsAligned (localKinds : LocalKinds) : Spec.Code → Prop
  | .return _ | .jmp _ _ | .unreach _ => True
  | .let d tail =>
      (∀ s, ImpureType.ofExpr? d.type = some (.scalar s) →
        findLocalKind? localKinds d.fvarId = some (scalarKind s).abiKind) ∧
      BodyScalarKindsAligned localKinds tail
  | .jp jd k =>
      (∀ p ∈ jd.params.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
        findLocalKind? localKinds p.fvarId = some (scalarKind s).abiKind) ∧
      BodyScalarKindsAligned localKinds jd.value ∧
      BodyScalarKindsAligned localKinds k
  | .cases cs => AltsScalarKindsAligned localKinds cs.alts.toList
  | .oset _ _ _ tail | .uset _ _ _ tail | .sset _ _ _ _ _ tail
  | .setTag _ _ tail | .inc _ _ _ _ tail | .dec _ _ _ _ _ tail
  | .del _ tail => BodyScalarKindsAligned localKinds tail
  | .fun _ _ h => nomatch h
termination_by c => sizeOf c
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases jd; simp_wf; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega
    | rcases cs with ⟨_, _, _, ⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega

def AltsScalarKindsAligned (localKinds : LocalKinds) : List (LCNF.Alt .impure) → Prop
  | [] => True
  | alt :: rest =>
      BodyScalarKindsAligned localKinds alt.getCode ∧ AltsScalarKindsAligned localKinds rest
termination_by xs => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; omega)

end

private theorem findLocalKind?_applyEffective_eq_of_mem_same
    {locals upd : LocalKinds}
    (same : ∀ u ∈ upd, findLocalKind? locals u.fst = some u.snd) :
    ∀ x, findLocalKind? (applyEffectiveLocalKindUpdates locals upd) x = findLocalKind? locals x := by
  induction upd generalizing locals with
  | nil => intro _; rfl
  | cons u rest ih =>
      intro x
      have hHead : findLocalKind? locals u.fst = some u.snd := same u (List.mem_cons_self ..)
      have hStep : ∀ y, findLocalKind? (replaceLocalKind locals u.fst u.snd) y = findLocalKind? locals y := by
        intro y
        rw [findLocalKind?_replaceLocalKind]
        split
        · rename_i hName
          have hEq : findLocalKind? locals y = findLocalKind? locals u.fst := by
            clear hHead same ih rest
            induction locals with
            | nil => rfl
            | cons p ls ihL =>
                simp only [findLocalKind?, hName]
                split <;> [rfl; exact ihL]
          rw [hEq, hHead]; rfl
        · rfl
      simp only [applyEffectiveLocalKindUpdates, List.foldl_cons]
      have hRest : ∀ v ∈ rest, findLocalKind? (replaceLocalKind locals u.fst u.snd) v.fst = some v.snd :=
        fun v hv => (hStep v.fst).trans (same v (List.mem_cons_of_mem _ hv))
      exact (ih hRest x).trans (hStep x)

mutual

private theorem resetReuse_effective_sub_insertions (program : ImpureProgram) :
    ∀ {body b}, ResetReuseBody body b →
      ∀ ins upd,
        collectLocalKindInsertions body = .ok ins →
        collectEffectiveLocalKindUpdates program body = .ok upd →
        ∀ p ∈ upd, p ∈ ins
  | _, _, .done _, _, _, _, hU, _, hp => by
      simp [collectEffectiveLocalKindUpdates] at hU; subst hU; cases hp
  | _, _, .jmp _ _, _, _, _, hU, _, hp => by
      simp [collectEffectiveLocalKindUpdates] at hU; subst hU; cases hp
  | _, _, @ResetReuseBody.literal d _ tail _ rhs _ rest, ins, upd, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      have hNotFap : ∀ f args, d.value ≠ LCNF.LetValue.fap f args := fun _ _ h => by rw [rhs] at h; cases h
      rw [effectiveLetValueKind_of_not_fap program d hNotFap] at hU
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hIR : collectLocalKindInsertions tail with
          | error e => simp [hK, hIR, bind, Except.bind] at hI
          | ok insR =>
              cases hUR : collectEffectiveLocalKindUpdates program tail with
              | error e => simp [hK, hUR, bind, Except.bind] at hU
              | ok updR =>
                  simp only [hK, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                  simp only [hK, hUR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hU
                  subst ins upd
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (resetReuse_effective_sub_insertions program rest insR updR hIR hUR p hp')
  | _, _, @ResetReuseBody.enumCtor d _ tail _ rhs _ _ _ rest, ins, upd, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      have hNotFap : ∀ f args, d.value ≠ LCNF.LetValue.fap f args := fun _ _ h => by rw [rhs] at h; cases h
      rw [effectiveLetValueKind_of_not_fap program d hNotFap] at hU
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hIR : collectLocalKindInsertions tail with
          | error e => simp [hK, hIR, bind, Except.bind] at hI
          | ok insR =>
              cases hUR : collectEffectiveLocalKindUpdates program tail with
              | error e => simp [hK, hUR, bind, Except.bind] at hU
              | ok updR =>
                  simp only [hK, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                  simp only [hK, hUR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hU
                  subst ins upd
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (resetReuse_effective_sub_insertions program rest insR updR hIR hUR p hp')
  | _, _, @ResetReuseBody.refCtor d _ _ tail _ rhs _ rest, ins, upd, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      have hNotFap : ∀ f args, d.value ≠ LCNF.LetValue.fap f args := fun _ _ h => by rw [rhs] at h; cases h
      rw [effectiveLetValueKind_of_not_fap program d hNotFap] at hU
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hIR : collectLocalKindInsertions tail with
          | error e => simp [hK, hIR, bind, Except.bind] at hI
          | ok insR =>
              cases hUR : collectEffectiveLocalKindUpdates program tail with
              | error e => simp [hK, hUR, bind, Except.bind] at hU
              | ok updR =>
                  simp only [hK, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                  simp only [hK, hUR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hU
                  subst ins upd
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (resetReuse_effective_sub_insertions program rest insR updR hIR hUR p hp')
  | _, _, @ResetReuseBody.read d tail _ kind rest, ins, upd, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      have hNotFap : ∀ f args, d.value ≠ LCNF.LetValue.fap f args := fun _ _ h => by
        cases kind with
        | object _ _ rhs _ | usize _ _ rhs | scalar _ _ _ rhs _ | unbox _ rhs _ | shared _ rhs =>
            rw [rhs] at h; cases h
      rw [effectiveLetValueKind_of_not_fap program d hNotFap] at hU
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hIR : collectLocalKindInsertions tail with
          | error e => simp [hK, hIR, bind, Except.bind] at hI
          | ok insR =>
              cases hUR : collectEffectiveLocalKindUpdates program tail with
              | error e => simp [hK, hUR, bind, Except.bind] at hU
              | ok updR =>
                  simp only [hK, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                  simp only [hK, hUR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hU
                  subst ins upd
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (resetReuse_effective_sub_insertions program rest insR updR hIR hUR p hp')
  | _, _, .inc rest, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .dec rest, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .persistent skip rest, _, _, hI, hU, p, hp => by
      cases skip with
      | inc | dec =>
          simp only [collectLocalKindInsertions] at hI
          simp only [collectEffectiveLocalKindUpdates] at hU
          exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .oset rest, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .uset rest, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .sset rest, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .setTag rest, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .del rest, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuse_effective_sub_insertions program rest _ _ hI hU p hp
  | _, _, .casesUInt8 altsOk, _, _, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      exact resetReuseAlts_effective_sub_insertions program altsOk _ _ hI hU p hp
  | _, _, @ResetReuseBody.jp jd k _ _ _ body cont, ins, upd, hI, hU, p, hp => by
      simp only [collectLocalKindInsertions] at hI
      simp only [collectEffectiveLocalKindUpdates] at hU
      cases hP : collectJoinParamKindInsertions jd jd.params.toList with
      | error e => simp [hP, bind, Except.bind] at hI
      | ok pRows =>
          cases hIB : collectLocalKindInsertions jd.value with
          | error e => simp [hP, hIB, bind, Except.bind] at hI
          | ok insB =>
              cases hIK : collectLocalKindInsertions k with
              | error e => simp [hP, hIB, hIK, bind, Except.bind] at hI
              | ok insK =>
                  cases hUB : collectEffectiveLocalKindUpdates program jd.value with
                  | error e => simp [hUB, bind, Except.bind] at hU
                  | ok updB =>
                      cases hUK : collectEffectiveLocalKindUpdates program k with
                      | error e => simp [hUB, hUK, bind, Except.bind] at hU
                      | ok updK =>
                          simp only [hP, hIB, hIK, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                          simp only [hUB, hUK, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hU
                          subst ins upd
                          simp only [List.mem_append]
                          rcases List.mem_append.mp hp with h1 | h2
                          · exact .inl (.inr (resetReuse_effective_sub_insertions program body insB updB hIB hUB p h1))
                          · exact .inr (resetReuse_effective_sub_insertions program cont insK updK hIK hUK p h2)

private theorem resetReuseAlts_effective_sub_insertions (program : ImpureProgram) :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ ins upd,
        collectLocalKindInsertionsAlts alts = .ok ins →
        collectEffectiveLocalKindUpdatesAlts program alts = .ok upd →
        ∀ p ∈ upd, p ∈ ins
  | _, _, .nil, _, _, _, hU, _, hp => by
      simp [collectEffectiveLocalKindUpdatesAlts] at hU; subst hU; cases hp
  | _, _, @ResetReuseAlts.ctor _ code rest _ _ _ _ arm more, ins, upd, hI, hU, p, hp => by
      simp only [collectLocalKindInsertionsAlts,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hI
      simp only [collectEffectiveLocalKindUpdatesAlts,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hU
      cases hIA : collectLocalKindInsertions code with
      | error e => simp [hIA, bind, Except.bind] at hI
      | ok insA =>
          cases hIR : collectLocalKindInsertionsAlts rest with
          | error e => simp [hIA, hIR, bind, Except.bind] at hI
          | ok insR =>
              cases hUA : collectEffectiveLocalKindUpdates program code with
              | error e => simp [hUA, bind, Except.bind] at hU
              | ok updA =>
                  cases hUR : collectEffectiveLocalKindUpdatesAlts program rest with
                  | error e => simp [hUA, hUR, bind, Except.bind] at hU
                  | ok updR =>
                      simp only [hIA, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                      simp only [hUA, hUR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hU
                      subst ins upd
                      simp only [List.mem_append]
                      rcases List.mem_append.mp hp with h1 | h2
                      · exact .inl (resetReuse_effective_sub_insertions program arm insA updA hIA hUA p h1)
                      · exact .inr (resetReuseAlts_effective_sub_insertions program more insR updR hIR hUR p h2)
  | _, _, @ResetReuseAlts.default code rest _ _ arm more, ins, upd, hI, hU, p, hp => by
      simp only [collectLocalKindInsertionsAlts,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hI
      simp only [collectEffectiveLocalKindUpdatesAlts,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hU
      cases hIA : collectLocalKindInsertions code with
      | error e => simp [hIA, bind, Except.bind] at hI
      | ok insA =>
          cases hIR : collectLocalKindInsertionsAlts rest with
          | error e => simp [hIA, hIR, bind, Except.bind] at hI
          | ok insR =>
              cases hUA : collectEffectiveLocalKindUpdates program code with
              | error e => simp [hUA, bind, Except.bind] at hU
              | ok updA =>
                  cases hUR : collectEffectiveLocalKindUpdatesAlts program rest with
                  | error e => simp [hUA, hUR, bind, Except.bind] at hU
                  | ok updR =>
                      simp only [hIA, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                      simp only [hUA, hUR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hU
                      subst ins upd
                      simp only [List.mem_append]
                      rcases List.mem_append.mp hp with h1 | h2
                      · exact .inl (resetReuse_effective_sub_insertions program arm insA updA hIA hUA p h1)
                      · exact .inr (resetReuseAlts_effective_sub_insertions program more insR updR hIR hUR p h2)

end

mutual

private theorem bodyScalarKindsAligned_of_ins (localKinds : LocalKinds) :
    ∀ {body b}, ResetReuseBody body b →
      ∀ ins, collectLocalKindInsertions body = .ok ins →
        (∀ p ∈ ins, findLocalKind? localKinds p.fst = some p.snd) →
        BodyScalarKindsAligned localKinds body
  | _, _, .done _, _, _, _ => by simp [BodyScalarKindsAligned]
  | _, _, .jmp _ _, _, _, _ => by simp [BodyScalarKindsAligned]
  | _, _, @ResetReuseBody.literal d _ tail _ rhs _ rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hR : collectLocalKindInsertions tail with
          | error e => simp [hK, hR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hK, hR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [BodyScalarKindsAligned]
              refine ⟨fun s hS => ?_,
                bodyScalarKindsAligned_of_ins localKinds rest insR hR
                  (fun p hp => hHit p (List.mem_cons_of_mem _ hp))⟩
              have hEq := letValueKind_of_scalar_plain d s hS
                ⟨(by rw [rhs]; intro h; cases h),
                 (fun _ _ h => by rw [rhs] at h; cases h),
                 (fun _ _ h => by rw [rhs] at h; cases h)⟩
              rw [hK] at hEq; cases hEq
              exact hHit (d.fvarId, (scalarKind s).abiKind) (List.mem_cons_self ..)
  | _, _, @ResetReuseBody.enumCtor d _ tail _ rhs _ _ _ rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hR : collectLocalKindInsertions tail with
          | error e => simp [hK, hR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hK, hR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [BodyScalarKindsAligned]
              refine ⟨fun s hS => ?_,
                bodyScalarKindsAligned_of_ins localKinds rest insR hR
                  (fun p hp => hHit p (List.mem_cons_of_mem _ hp))⟩
              have hEq := letValueKind_of_scalar_plain d s hS
                ⟨(by rw [rhs]; intro h; cases h),
                 (fun _ _ h => by rw [rhs] at h; cases h),
                 (fun _ _ h => by rw [rhs] at h; cases h)⟩
              rw [hK] at hEq; cases hEq
              exact hHit (d.fvarId, (scalarKind s).abiKind) (List.mem_cons_self ..)
  | _, _, @ResetReuseBody.refCtor d _ _ tail _ rhs _ rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hR : collectLocalKindInsertions tail with
          | error e => simp [hK, hR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hK, hR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [BodyScalarKindsAligned]
              refine ⟨fun s hS => ?_,
                bodyScalarKindsAligned_of_ins localKinds rest insR hR
                  (fun p hp => hHit p (List.mem_cons_of_mem _ hp))⟩
              have hEq := letValueKind_of_scalar_plain d s hS
                ⟨(by rw [rhs]; intro h; cases h),
                 (fun _ _ h => by rw [rhs] at h; cases h),
                 (fun _ _ h => by rw [rhs] at h; cases h)⟩
              rw [hK] at hEq; cases hEq
              exact hHit (d.fvarId, (scalarKind s).abiKind) (List.mem_cons_self ..)
  | _, _, @ResetReuseBody.read d tail _ kind rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hR : collectLocalKindInsertions tail with
          | error e => simp [hK, hR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hK, hR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [BodyScalarKindsAligned]
              refine ⟨fun s hS => ?_,
                bodyScalarKindsAligned_of_ins localKinds rest insR hR
                  (fun p hp => hHit p (List.mem_cons_of_mem _ hp))⟩
              have hNotSp : d.value ≠ LCNF.LetValue.erased ∧ (∀ n x, d.value ≠ LCNF.LetValue.reset n x) ∧
                  (∀ t x, d.value ≠ LCNF.LetValue.box t x) := by
                cases kind with
                | object _ _ rhs _ | usize _ _ rhs | scalar _ _ _ rhs _ | unbox _ rhs _ | shared _ rhs =>
                    exact ⟨(by rw [rhs]; intro h; cases h),
                      (fun _ _ h => by rw [rhs] at h; cases h),
                      (fun _ _ h => by rw [rhs] at h; cases h)⟩
              have hEq := letValueKind_of_scalar_plain d s hS hNotSp
              rw [hK] at hEq; cases hEq
              exact hHit (d.fvarId, (scalarKind s).abiKind) (List.mem_cons_self ..)
  | _, _, .inc rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .dec rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .persistent skip rest, ins, hI, hHit => by
      cases skip with
      | inc | dec =>
          simp only [collectLocalKindInsertions] at hI
          simp only [BodyScalarKindsAligned]
          exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .oset rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .uset rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .sset rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .setTag rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .del rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact bodyScalarKindsAligned_of_ins localKinds rest ins hI hHit
  | _, _, .casesUInt8 altsOk, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyScalarKindsAligned]
      exact altsScalarKindsAligned_of_ins localKinds altsOk ins hI hHit
  | _, _, @ResetReuseBody.jp jd k _ _ _ body cont, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      cases hP : collectJoinParamKindInsertions jd jd.params.toList with
      | error e => simp [hP, bind, Except.bind] at hI
      | ok pRows =>
          cases hIB : collectLocalKindInsertions jd.value with
          | error e => simp [hP, hIB, bind, Except.bind] at hI
          | ok insB =>
              cases hIK : collectLocalKindInsertions k with
              | error e => simp [hP, hIB, hIK, bind, Except.bind] at hI
              | ok insK =>
                  simp only [hP, hIB, hIK, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                  subst ins
                  simp only [BodyScalarKindsAligned]
                  refine ⟨?_,
                    bodyScalarKindsAligned_of_ins localKinds body insB hIB
                      (fun p hp => hHit p (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hp))))),
                    bodyScalarKindsAligned_of_ins localKinds cont insK hIK
                      (fun p hp => hHit p (List.mem_append.mpr (.inr hp)))⟩
                  intro p hp s hS
                  obtain ⟨pk, hK, hMem⟩ := collectJoinParamKindInsertions_mem hP hp
                  have hEq := checkedJoinParamKind_of_scalar jd p s hS
                  rw [hK] at hEq; cases hEq
                  exact hHit (p.fvarId, (scalarKind s).abiKind)
                    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hMem))))

private theorem altsScalarKindsAligned_of_ins (localKinds : LocalKinds) :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ ins, collectLocalKindInsertionsAlts alts = .ok ins →
        (∀ p ∈ ins, findLocalKind? localKinds p.fst = some p.snd) →
        AltsScalarKindsAligned localKinds alts
  | _, _, .nil, _, _, _ => by simp [AltsScalarKindsAligned]
  | _, _, @ResetReuseAlts.ctor _ code rest _ _ _ _ arm more, ins, hI, hHit => by
      simp only [collectLocalKindInsertionsAlts,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hI
      cases hIA : collectLocalKindInsertions code with
      | error e => simp [hIA, bind, Except.bind] at hI
      | ok insA =>
          cases hIR : collectLocalKindInsertionsAlts rest with
          | error e => simp [hIA, hIR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hIA, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [AltsScalarKindsAligned,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
              exact ⟨bodyScalarKindsAligned_of_ins localKinds arm insA hIA
                  (fun p hp => hHit p (List.mem_append.mpr (.inl hp))),
                altsScalarKindsAligned_of_ins localKinds more insR hIR
                  (fun p hp => hHit p (List.mem_append.mpr (.inr hp)))⟩
  | _, _, @ResetReuseAlts.default code rest _ _ arm more, ins, hI, hHit => by
      simp only [collectLocalKindInsertionsAlts,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hI
      cases hIA : collectLocalKindInsertions code with
      | error e => simp [hIA, bind, Except.bind] at hI
      | ok insA =>
          cases hIR : collectLocalKindInsertionsAlts rest with
          | error e => simp [hIA, hIR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hIA, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [AltsScalarKindsAligned,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
              exact ⟨bodyScalarKindsAligned_of_ins localKinds arm insA hIA
                  (fun p hp => hHit p (List.mem_append.mpr (.inl hp))),
                altsScalarKindsAligned_of_ins localKinds more insR hIR
                  (fun p hp => hHit p (List.mem_append.mpr (.inr hp)))⟩

end

/-- For any hygienic `ResetReuseBody` declaration lowered to `fn`, every scalar
declaration parameter AND every scalar `let`/`jp`-parameter binder in `body`
has its exact `(scalarKind s).abiKind` in `fn.params.toList ++ fn.locals.toList`. -/
theorem ResetReuseBody.localKinds_aligned
    {program : ImpureProgram} {decl : Spec.Decl} {body : Spec.Code} {b : Nat}
    {cached : Array Name} {fn : Fir.Wasm.Function}
    (chain : ResetReuseBody body b)
    (isCode : decl.value = .code body)
    (hygienic : ImpureHygiene.declHygienic decl = true)
    (lowered : lowerDecl program cached decl = .ok (some fn)) :
    (∀ p ∈ decl.params.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
      findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId = some (scalarKind s).abiKind) ∧
    BodyScalarKindsAligned (fn.params.toList ++ fn.locals.toList) body := by
  have hUniqueAll := ImpureHygiene.declHygienic_binderNamesUnique hygienic
  simp only [ImpureHygiene.declBinders, isCode, ImpureHygiene.BinderNamesUnique] at hUniqueAll
  have hSplit := List.pairwise_append.mp hUniqueAll
  have hParamsNodup : (decl.params.toList.map (·.fvarId.name)).Nodup := by
    have hP := hSplit.1
    simp only [ImpureHygiene.paramIds, List.pairwise_map] at hP
    exact List.pairwise_map.mpr hP
  have hBodyUnique : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders body) := hSplit.2.1
  have hDisjoint : ∀ p ∈ decl.params.toList, ∀ y ∈ ImpureHygiene.codeBinders body,
      p.fvarId.name ≠ y.name := by
    intro p hp y hy
    exact hSplit.2.2 p.fvarId (List.mem_map.mpr ⟨p, hp, rfl⟩) y hy
  have fields := Coverage.lowerDecl_code_success_fields
    (program := program) (decl := decl) (code := body) (function := fn)
    (cachedDeclarations := cached) (closureCandidates? := none) isCode
    (by simpa [lowerDecl] using lowered)
  obtain ⟨paramLocals, collected, refined, compiledBody, results,
    hParams, hCollect, hRefine, _, _, _, hFnParams, _, hFnLocals, _⟩ := fields
  have hRowsEq := addDeclarationParams_checkedRows (program := program) (declaration := decl) hParamsNodup
  rw [hParams] at hRowsEq
  cases hRows : checkedParamRows program decl decl.params.toList with
  | error e => simp [hRows, Except.map] at hRowsEq
  | ok rows =>
      simp only [hRows, Except.map, Except.ok.injEq] at hRowsEq
      have hParamEq : fn.params.toList = rows := by
        rw [hFnParams, hRowsEq, List.reverse_reverse]
      have hRowsNodup : (rows.map (·.fst.name)).Nodup := by
        rw [checkedParamRows_names hRows]; exact hParamsNodup
      constructor
      · intro p hp s hS
        obtain ⟨k, hK, hMem⟩ := checkedParamRows_mem_of_mem hRows hp
        have hEq := checkedDeclarationParamKind_of_scalar program decl p s hS
        rw [hK] at hEq; cases hEq
        rw [hParamEq]
        exact findLocalKind?_append_left (findLocalKind?_of_mem_nodup hRowsNodup hMem)
      · unfold collectLocals at hCollect
        cases hIns : collectLocalKindInsertions body with
        | error e => simp [hIns, bind, Except.bind] at hCollect
        | ok ins =>
            simp only [hIns, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hCollect
            unfold refineNamedCallLocalKinds at hRefine
            cases hUpd : collectEffectiveLocalKindUpdates program body with
            | error e => simp [hUpd, bind, Except.bind] at hRefine
            | ok upd =>
                simp only [hUpd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRefine
                have hInsSub := collectLocalKindInsertions_names_sublist body ins hIns
                have hInsUnique : (ins.map Prod.fst).Pairwise (fun l r => l.name ≠ r.name) :=
                  List.Pairwise.sublist hInsSub hBodyUnique
                have hColNodup : (collected.map (·.fst.name)).Nodup := by
                  rw [← hCollect]
                  exact applyLocalKindInsertions_names_nodup [] ins (by simp)
                have hRefNodup : (refined.map (·.fst.name)).Nodup := by
                  rw [← hRefine]
                  have go : ∀ (us : LocalKinds) (ls : LocalKinds),
                      (ls.map (·.fst.name)).Nodup →
                      ((applyEffectiveLocalKindUpdates ls us).map (·.fst.name)).Nodup := by
                    intro us
                    induction us with
                    | nil => intro ls h; exact h
                    | cons u us ihU =>
                        intro ls h
                        simp only [applyEffectiveLocalKindUpdates, List.foldl_cons]
                        exact ihU _ (by simpa [replaceLocalKind_names] using h)
                  exact go upd collected hColNodup
                have hHitCol : ∀ p ∈ ins, findLocalKind? collected p.fst = some p.snd := by
                  intro p hp
                  rw [← hCollect]
                  exact findLocalKind?_applyLocalKindInsertions_of_mem [] ins p.fst p.snd hInsUnique hp
                have hSameUpd : ∀ u ∈ upd, findLocalKind? collected u.fst = some u.snd :=
                  fun u hu => hHitCol u (resetReuse_effective_sub_insertions program chain ins upd hIns hUpd u hu)
                have hHitFn : ∀ p ∈ ins,
                    findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fst = some p.snd := by
                  intro p hp
                  have hInBinders : p.fst ∈ ImpureHygiene.codeBinders body :=
                    hInsSub.mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
                  have hAvoidParams : ∀ q ∈ fn.params.toList, q.fst.name ≠ p.fst.name := by
                    intro q hq
                    rw [hParamEq] at hq
                    have hNameMem : q.fst.name ∈ decl.params.toList.map (·.fvarId.name) := by
                      rw [← checkedParamRows_names hRows]
                      exact List.mem_map.mpr ⟨q, hq, rfl⟩
                    obtain ⟨param, hPMem, hPName⟩ := List.mem_map.mp hNameMem
                    rw [← hPName]
                    exact hDisjoint param hPMem p.fst hInBinders
                  rw [findLocalKind?_append_right hAvoidParams, hFnLocals,
                    findLocalKind?_reverse hRefNodup, ← hRefine,
                    findLocalKind?_applyEffective_eq_of_mem_same hSameUpd]
                  exact hHitCol p hp
                exact bodyScalarKindsAligned_of_ins (fn.params.toList ++ fn.locals.toList) chain ins hIns hHitFn

/- Non-`UInt8` local-kind alignment: every `let`-binder and `jp`-parameter in
`body` whose Impure LCNF type is not `UInt8` does not get `AbiKind.uint8`. -/
mutual

def BodyNonUInt8Aligned (localKinds : LocalKinds) : Spec.Code → Prop
  | .return _ | .jmp _ _ | .unreach _ => True
  | .let d tail =>
      (∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .scalar .uint8 →
        findLocalKind? localKinds d.fvarId ≠ some .uint8) ∧
      BodyNonUInt8Aligned localKinds tail
  | .jp jd k =>
      (∀ p ∈ jd.params.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .scalar .uint8 →
        findLocalKind? localKinds p.fvarId ≠ some .uint8) ∧
      BodyNonUInt8Aligned localKinds jd.value ∧
      BodyNonUInt8Aligned localKinds k
  | .cases cs => AltsNonUInt8Aligned localKinds cs.alts.toList
  | .oset _ _ _ tail | .uset _ _ _ tail | .sset _ _ _ _ _ tail
  | .setTag _ _ tail | .inc _ _ _ _ tail | .dec _ _ _ _ _ tail
  | .del _ tail => BodyNonUInt8Aligned localKinds tail
  | .fun _ _ h => nomatch h
termination_by c => sizeOf c
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases jd; simp_wf; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega
    | rcases cs with ⟨_, _, _, ⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega

def AltsNonUInt8Aligned (localKinds : LocalKinds) : List (LCNF.Alt .impure) → Prop
  | [] => True
  | alt :: rest =>
      BodyNonUInt8Aligned localKinds alt.getCode ∧ AltsNonUInt8Aligned localKinds rest
termination_by xs => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; omega)

end

mutual

private theorem bodyNonUInt8Aligned_of_ins (localKinds : LocalKinds) :
    ∀ {body b}, ResetReuseBody body b →
      ∀ ins, collectLocalKindInsertions body = .ok ins →
        (∀ p ∈ ins, findLocalKind? localKinds p.fst = some p.snd) →
        BodyNonUInt8Aligned localKinds body
  | _, _, .done _, _, _, _ => by simp [BodyNonUInt8Aligned]
  | _, _, .jmp _ _, _, _, _ => by simp [BodyNonUInt8Aligned]
  | _, _, @ResetReuseBody.literal d _ tail _ _ _ rest, ins, hI, hHit
  | _, _, @ResetReuseBody.enumCtor d _ tail _ _ _ _ _ rest, ins, hI, hHit
  | _, _, @ResetReuseBody.refCtor d _ _ tail _ _ _ rest, ins, hI, hHit
  | _, _, @ResetReuseBody.read d tail _ _ rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      cases hK : letValueKind d with
      | error e => simp [hK, bind, Except.bind] at hI
      | ok k =>
          cases hR : collectLocalKindInsertions tail with
          | error e => simp [hK, hR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hK, hR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [BodyNonUInt8Aligned]
              refine ⟨fun t hT hNe hEq => ?_,
                bodyNonUInt8Aligned_of_ins localKinds rest insR hR
                  (fun p hp => hHit p (List.mem_cons_of_mem _ hp))⟩
              have hFound := hHit (d.fvarId, k) (List.mem_cons_self ..)
              rw [hFound] at hEq
              exact letValueKind_ne_uint8 d t hT hNe hK (Option.some.inj hEq)
  | _, _, .inc rest, ins, hI, hHit
  | _, _, .dec rest, ins, hI, hHit
  | _, _, .oset rest, ins, hI, hHit
  | _, _, .uset rest, ins, hI, hHit
  | _, _, .sset rest, ins, hI, hHit
  | _, _, .setTag rest, ins, hI, hHit
  | _, _, .del rest, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyNonUInt8Aligned]
      exact bodyNonUInt8Aligned_of_ins localKinds rest ins hI hHit
  | _, _, .persistent skip rest, ins, hI, hHit => by
      cases skip <;> (
        simp only [collectLocalKindInsertions] at hI
        simp only [BodyNonUInt8Aligned]
        exact bodyNonUInt8Aligned_of_ins localKinds rest ins hI hHit)
  | _, _, .casesUInt8 altsOk, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      simp only [BodyNonUInt8Aligned]
      exact altsNonUInt8Aligned_of_ins localKinds altsOk ins hI hHit
  | _, _, @ResetReuseBody.jp jd k _ _ _ body cont, ins, hI, hHit => by
      simp only [collectLocalKindInsertions] at hI
      cases hP : collectJoinParamKindInsertions jd jd.params.toList with
      | error e => simp [hP, bind, Except.bind] at hI
      | ok pRows =>
          cases hIB : collectLocalKindInsertions jd.value with
          | error e => simp [hP, hIB, bind, Except.bind] at hI
          | ok insB =>
              cases hIK : collectLocalKindInsertions k with
              | error e => simp [hP, hIB, hIK, bind, Except.bind] at hI
              | ok insK =>
                  simp only [hP, hIB, hIK, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
                  subst ins
                  simp only [BodyNonUInt8Aligned]
                  refine ⟨?_,
                    bodyNonUInt8Aligned_of_ins localKinds body insB hIB
                      (fun p hp => hHit p (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hp))))),
                    bodyNonUInt8Aligned_of_ins localKinds cont insK hIK
                      (fun p hp => hHit p (List.mem_append.mpr (.inr hp)))⟩
                  intro p hp t hT hNe hEq
                  obtain ⟨pk, hK, hMem⟩ := collectJoinParamKindInsertions_mem hP hp
                  have hFound := hHit (p.fvarId, pk)
                    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hMem))))
                  rw [hFound] at hEq
                  exact checkedJoinParamKind_ne_uint8 jd p t hT hNe hK (Option.some.inj hEq)

private theorem altsNonUInt8Aligned_of_ins (localKinds : LocalKinds) :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ ins, collectLocalKindInsertionsAlts alts = .ok ins →
        (∀ p ∈ ins, findLocalKind? localKinds p.fst = some p.snd) →
        AltsNonUInt8Aligned localKinds alts
  | _, _, .nil, _, _, _ => by simp [AltsNonUInt8Aligned]
  | _, _, @ResetReuseAlts.ctor _ code rest _ _ _ _ arm more, ins, hI, hHit
  | _, _, @ResetReuseAlts.default code rest _ _ arm more, ins, hI, hHit => by
      simp only [collectLocalKindInsertionsAlts,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hI
      cases hIA : collectLocalKindInsertions code with
      | error e => simp [hIA, bind, Except.bind] at hI
      | ok insA =>
          cases hIR : collectLocalKindInsertionsAlts rest with
          | error e => simp [hIA, hIR, bind, Except.bind] at hI
          | ok insR =>
              simp only [hIA, hIR, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hI
              subst ins
              simp only [AltsNonUInt8Aligned,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
              exact ⟨bodyNonUInt8Aligned_of_ins localKinds arm insA hIA
                  (fun p hp => hHit p (List.mem_append.mpr (.inl hp))),
                altsNonUInt8Aligned_of_ins localKinds more insR hIR
                  (fun p hp => hHit p (List.mem_append.mpr (.inr hp)))⟩

end

theorem ResetReuseBody.localKinds_nonUInt8
    {program : ImpureProgram} {decl : Spec.Decl} {body : Spec.Code} {b : Nat}
    {cached : Array Name} {fn : Fir.Wasm.Function}
    (chain : ResetReuseBody body b)
    (isCode : decl.value = .code body)
    (hygienic : ImpureHygiene.declHygienic decl = true)
    (lowered : lowerDecl program cached decl = .ok (some fn)) :
    (∀ p ∈ decl.params.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .scalar .uint8 →
      findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some .uint8) ∧
    BodyNonUInt8Aligned (fn.params.toList ++ fn.locals.toList) body := by
  have hUniqueAll := ImpureHygiene.declHygienic_binderNamesUnique hygienic
  simp only [ImpureHygiene.declBinders, isCode, ImpureHygiene.BinderNamesUnique] at hUniqueAll
  have hSplit := List.pairwise_append.mp hUniqueAll
  have hParamsNodup : (decl.params.toList.map (·.fvarId.name)).Nodup := by
    have hP := hSplit.1
    simp only [ImpureHygiene.paramIds, List.pairwise_map] at hP
    exact List.pairwise_map.mpr hP
  have hBodyUnique : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders body) := hSplit.2.1
  have hDisjoint : ∀ p ∈ decl.params.toList, ∀ y ∈ ImpureHygiene.codeBinders body,
      p.fvarId.name ≠ y.name := by
    intro p hp y hy
    exact hSplit.2.2 p.fvarId (List.mem_map.mpr ⟨p, hp, rfl⟩) y hy
  have fields := Coverage.lowerDecl_code_success_fields
    (program := program) (decl := decl) (code := body) (function := fn)
    (cachedDeclarations := cached) (closureCandidates? := none) isCode
    (by simpa [lowerDecl] using lowered)
  obtain ⟨paramLocals, collected, refined, compiledBody, results,
    hParams, hCollect, hRefine, _, _, _, hFnParams, _, hFnLocals, _⟩ := fields
  have hRowsEq := addDeclarationParams_checkedRows (program := program) (declaration := decl) hParamsNodup
  rw [hParams] at hRowsEq
  cases hRows : checkedParamRows program decl decl.params.toList with
  | error e => simp [hRows, Except.map] at hRowsEq
  | ok rows =>
      simp only [hRows, Except.map, Except.ok.injEq] at hRowsEq
      have hParamEq : fn.params.toList = rows := by
        rw [hFnParams, hRowsEq, List.reverse_reverse]
      have hRowsNodup : (rows.map (·.fst.name)).Nodup := by
        rw [checkedParamRows_names hRows]; exact hParamsNodup
      constructor
      · intro p hp t hT hNe hEq
        obtain ⟨k, hK, hMem⟩ := checkedParamRows_mem_of_mem hRows hp
        have hFound : findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId = some k := by
          rw [hParamEq]
          exact findLocalKind?_append_left (findLocalKind?_of_mem_nodup hRowsNodup hMem)
        rw [hFound] at hEq
        exact checkedDeclarationParamKind_ne_uint8 program decl p t hT hNe hK (Option.some.inj hEq)
      · unfold collectLocals at hCollect
        cases hIns : collectLocalKindInsertions body with
        | error e => simp [hIns, bind, Except.bind] at hCollect
        | ok ins =>
            simp only [hIns, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hCollect
            unfold refineNamedCallLocalKinds at hRefine
            cases hUpd : collectEffectiveLocalKindUpdates program body with
            | error e => simp [hUpd, bind, Except.bind] at hRefine
            | ok upd =>
                simp only [hUpd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRefine
                have hInsSub := collectLocalKindInsertions_names_sublist body ins hIns
                have hInsUnique : (ins.map Prod.fst).Pairwise (fun l r => l.name ≠ r.name) :=
                  List.Pairwise.sublist hInsSub hBodyUnique
                have hColNodup : (collected.map (·.fst.name)).Nodup := by
                  rw [← hCollect]
                  exact applyLocalKindInsertions_names_nodup [] ins (by simp)
                have hRefNodup : (refined.map (·.fst.name)).Nodup := by
                  rw [← hRefine]
                  have go : ∀ (us : LocalKinds) (ls : LocalKinds),
                      (ls.map (·.fst.name)).Nodup →
                      ((applyEffectiveLocalKindUpdates ls us).map (·.fst.name)).Nodup := by
                    intro us
                    induction us with
                    | nil => intro ls h; exact h
                    | cons u us ihU =>
                        intro ls h
                        simp only [applyEffectiveLocalKindUpdates, List.foldl_cons]
                        exact ihU _ (by simpa [replaceLocalKind_names] using h)
                  exact go upd collected hColNodup
                have hHitCol : ∀ p ∈ ins, findLocalKind? collected p.fst = some p.snd := by
                  intro p hp
                  rw [← hCollect]
                  exact findLocalKind?_applyLocalKindInsertions_of_mem [] ins p.fst p.snd hInsUnique hp
                have hSameUpd : ∀ u ∈ upd, findLocalKind? collected u.fst = some u.snd :=
                  fun u hu => hHitCol u (resetReuse_effective_sub_insertions program chain ins upd hIns hUpd u hu)
                have hHitFn : ∀ p ∈ ins,
                    findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fst = some p.snd := by
                  intro p hp
                  have hInBinders : p.fst ∈ ImpureHygiene.codeBinders body :=
                    hInsSub.mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
                  have hAvoidParams : ∀ q ∈ fn.params.toList, q.fst.name ≠ p.fst.name := by
                    intro q hq
                    rw [hParamEq] at hq
                    have hNameMem : q.fst.name ∈ decl.params.toList.map (·.fvarId.name) := by
                      rw [← checkedParamRows_names hRows]
                      exact List.mem_map.mpr ⟨q, hq, rfl⟩
                    obtain ⟨param, hPMem, hPName⟩ := List.mem_map.mp hNameMem
                    rw [← hPName]
                    exact hDisjoint param hPMem p.fst hInBinders
                  rw [findLocalKind?_append_right hAvoidParams, hFnLocals,
                    findLocalKind?_reverse hRefNodup, ← hRefine,
                    findLocalKind?_applyEffective_eq_of_mem_same hSameUpd]
                  exact hHitCol p hp
                exact bodyNonUInt8Aligned_of_ins (fn.params.toList ++ fn.locals.toList) chain ins hIns hHitFn

/-! ### Runtime operations and host resolution -/

/-- Runtime operations that can be emitted by a `ResetReuseBody`. -/
inductive ResetReuseRuntimeOp : RuntimeOp → Prop where
  | allocCtor (info fields result) : ResetReuseRuntimeOp (.allocCtor info fields result)
  | objectProj (i result) : ResetReuseRuntimeOp (.objectProj i result)
  | usizeProj (i) : ResetReuseRuntimeOp (.usizeProj i)
  | scalarProj (i off result) (notUSize : result ≠ .usize) :
      ResetReuseRuntimeOp (.scalarProj i off result)
  | unbox (kind) : ResetReuseRuntimeOp (.unbox kind)
  | shared : ResetReuseRuntimeOp .isShared
  | inc (amount check) : ResetReuseRuntimeOp (.inc amount check)
  | dec (amount check known) : ResetReuseRuntimeOp (.dec amount check known)
  | objectSet (i field) : ResetReuseRuntimeOp (.objectSet i field)
  | usizeSet (i) : ResetReuseRuntimeOp (.usizeSet i)
  | scalarSet (width offset field) (notUSize : field ≠ .usize) :
      ResetReuseRuntimeOp (.scalarSet width offset field)
  | setTag (tag) : ResetReuseRuntimeOp (.setTag tag)
  | delete : ResetReuseRuntimeOp .delete
  | getTag : ResetReuseRuntimeOp .getTag

def onlyResetReuseRuntime : List Instruction → Prop
  | [] => True
  | .call (.runtime op) :: rest => ResetReuseRuntimeOp op ∧ onlyResetReuseRuntime rest
  | .block _ body :: rest => onlyResetReuseRuntime body ∧ onlyResetReuseRuntime rest
  | .loop _ body :: rest => onlyResetReuseRuntime body ∧ onlyResetReuseRuntime rest
  | .ifElse yes no :: rest =>
      onlyResetReuseRuntime yes ∧ onlyResetReuseRuntime no ∧ onlyResetReuseRuntime rest
  | _ :: rest => onlyResetReuseRuntime rest
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals omega

private theorem onlyResetReuseRuntime_append {xs ys : List Instruction}
    (hx : onlyResetReuseRuntime xs) (hy : onlyResetReuseRuntime ys) :
    onlyResetReuseRuntime (xs ++ ys) := by
  match xs with
  | [] => exact hy
  | inst :: rest =>
      cases inst with
      | call target =>
          cases target with
          | runtime op =>
              simp only [List.cons_append, onlyResetReuseRuntime] at hx ⊢
              exact ⟨hx.1, onlyResetReuseRuntime_append hx.2 hy⟩
          | declaration _ =>
              simp only [List.cons_append, onlyResetReuseRuntime] at hx ⊢
              exact onlyResetReuseRuntime_append hx hy
      | block _ body =>
          simp only [List.cons_append, onlyResetReuseRuntime] at hx ⊢
          exact ⟨hx.1, onlyResetReuseRuntime_append hx.2 hy⟩
      | loop _ body =>
          simp only [List.cons_append, onlyResetReuseRuntime] at hx ⊢
          exact ⟨hx.1, onlyResetReuseRuntime_append hx.2 hy⟩
      | ifElse yes no =>
          simp only [List.cons_append, onlyResetReuseRuntime] at hx ⊢
          exact ⟨hx.1, hx.2.1, onlyResetReuseRuntime_append hx.2.2 hy⟩
      | _ =>
          simp only [List.cons_append, onlyResetReuseRuntime] at hx ⊢
          exact onlyResetReuseRuntime_append hx hy

private theorem onlyResetReuseRuntime_of_no_runtime_call {xs : List Instruction}
    (h : ∀ i ∈ xs, (∀ op, i ≠ .call (.runtime op)) ∧
      (∀ l b, i ≠ .block l b) ∧ (∀ l b, i ≠ .loop l b) ∧ (∀ y n, i ≠ .ifElse y n)) :
    onlyResetReuseRuntime xs := by
  induction xs with
  | nil => simp [onlyResetReuseRuntime]
  | cons x xs ih =>
      have hx := h x (List.mem_cons_self ..)
      have hRest := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      cases x with
      | call target =>
          cases target with
          | runtime op => exact False.elim (hx.1 op rfl)
          | declaration _ => simpa [onlyResetReuseRuntime] using hRest
      | block l b => exact False.elim (hx.2.1 l b rfl)
      | loop l b => exact False.elim (hx.2.2.1 l b rfl)
      | ifElse y n => exact False.elim (hx.2.2.2 y n rfl)
      | _ => simpa [onlyResetReuseRuntime] using hRest

private theorem onlyResetReuseRuntime_compileJump
    {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array Spec.Arg}
    {code : List Instruction} (ok : compileJump ctx j args = .ok code) :
    onlyResetReuseRuntime code := by
  apply onlyResetReuseRuntime_of_no_runtime_call
  intro i hi
  have hJ := compileJump_all_isJumpInstr ok i hi
  cases i <;> first | exact False.elim hJ | exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private def ResetReuseRuntimeState (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  ∀ op ∈ state.1, ResetReuseRuntimeOp op

private theorem onlyResetReuseRuntime_fold_good (code : List Instruction)
    (allowed : onlyResetReuseRuntime code)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (good : ResetReuseRuntimeState state) :
    ResetReuseRuntimeState (code.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) := by
  cases code with
  | nil => simpa using good
  | cons instruction rest =>
      have restAllowed : onlyResetReuseRuntime rest := by
        cases instruction with
        | call target =>
            cases target with
            | declaration _ => simp_all [onlyResetReuseRuntime]
            | runtime _ => simp_all [onlyResetReuseRuntime]
        | _ => simp_all [onlyResetReuseRuntime]
      have afterHead : ResetReuseRuntimeState
          (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state instruction) := by
        cases instruction with
        | call target =>
            cases target with
            | runtime op =>
                simp [onlyResetReuseRuntime] at allowed
                have opAllowed : ResetReuseRuntimeOp op := allowed.1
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
            simp [onlyResetReuseRuntime] at allowed
            exact onlyResetReuseRuntime_fold_good body allowed.1 state good
        | loop _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyResetReuseRuntime] at allowed
            exact onlyResetReuseRuntime_fold_good body allowed.1 state good
        | ifElse yes no =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyResetReuseRuntime] at allowed
            have first := onlyResetReuseRuntime_fold_good yes allowed.1 state good
            exact onlyResetReuseRuntime_fold_good no allowed.2.1 _ first
        | _ => simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
      exact onlyResetReuseRuntime_fold_good rest restAllowed _ afterHead
termination_by sizeOf code
decreasing_by
  all_goals (subst_vars; simp_wf)
  all_goals omega

private theorem collectRuntimeOps_resetReuse_good {functions : Array Fir.Wasm.Function}
    (goodFunctions : ∀ fn ∈ functions, onlyResetReuseRuntime fn.body) :
    ∀ op ∈ Fir.Wasm.collectRuntimeOps functions, ResetReuseRuntimeOp op := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  rw [← Array.foldl_toList]
  let state0 : Array RuntimeOp × Std.HashSet RuntimeOp :=
    (#[], Std.HashSet.emptyWithCapacity functions.size)
  have stateGood : ResetReuseRuntimeState state0 := by
    intro op member; simp [state0] at member
  have go : ∀ rows : List Fir.Wasm.Function,
      (∀ fn ∈ rows, onlyResetReuseRuntime fn.body) →
      ∀ state, ResetReuseRuntimeState state →
        ResetReuseRuntimeState (rows.foldl (fun state fn =>
          fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) state) := by
    intro rows
    induction rows with
    | nil => intro _ state good; simpa using good
    | cons fn rest ih =>
        intro permitted state good
        have bodyGood := onlyResetReuseRuntime_fold_good fn.body
          (permitted fn (by simp)) state good
        have tailGood := ih
          (fun other member => permitted other (List.mem_cons_of_mem _ member))
          (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) bodyGood
        simpa only [List.foldl_cons] using tailGood
  have finalGood := go functions.toList (fun fn member => goodFunctions fn
    (Array.mem_toList_iff.mp member)) state0 stateGood
  simpa [state0, ResetReuseRuntimeState, Array.foldl_toList] using finalGood

private theorem check_let_tail_rr {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    (checked : Spec.Check.code g (.let d tail) = .ok ()) :
    ∃ t g', ImpureType.ofExpr? d.type = some t ∧
      Spec.Check.letDecl g t d.value = .ok () ∧
      Spec.Check.code g' tail = .ok () ∧
      (∀ x s, g'.get x = .ok (.scalar s) →
        (x = d.fvarId ∧ t = .scalar s) ∨ g.get x = .ok (.scalar s)) := by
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
          refine ⟨t, _, rfl, head, checked, ?_⟩
          intro x s hGet
          simp only [Spec.Check.Context.get] at hGet ⊢
          by_cases hEq : x = d.fvarId
          · subst x
            simp only [List.lookup, beq_self_eq_true, Except.ok.injEq] at hGet
            have hScalar : t = .scalar s := by
              unfold Spec.Check.produced at hGet
              cases hV : d.value with
              | ctor i _ =>
                  rw [hV] at hGet; simp [ImpureType.ofCtor] at hGet; split at hGet <;> cases hGet
              | pap _ _ => rw [hV] at hGet; cases hGet
              | box e _ =>
                  rw [hV] at hGet
                  cases hE : ImpureType.ofExpr? e with
                  | none => simp [hE] at hGet; exact hGet
                  | some bt =>
                      cases bt with
                      | scalar st => simp [hE] at hGet; split at hGet <;> cases hGet
                      | _ => simp [hE] at hGet; exact hGet
              | lit l =>
                  rw [hV] at hGet
                  cases l with
                  | nat n => simp at hGet; split at hGet <;> cases hGet
                  | _ => exact hGet
              | proj _ _ _ h | const _ _ h => nomatch h
              | reset _ _ | reuse _ _ _ _ | oproj _ _ | fap _ _ | fvar _ _ | uproj _ _
                | sproj _ _ _ | erased | unbox _ | isShared _ =>
                  rw [hV] at hGet; exact hGet
            exact .inl ⟨rfl, hScalar⟩
          · right
            simp only [List.lookup, beq_eq_false_iff_ne.mpr hEq] at hGet
            cases hV : d.value with
            | oproj _ y | uproj _ y | sproj _ _ y =>
                simp only [hV] at hGet
                by_cases hXY : x = y
                · subst hXY; simp [List.lookup] at hGet
                · simp only [List.lookup, beq_eq_false_iff_ne.mpr hXY] at hGet; exact hGet
            | proj _ _ _ h | const _ _ h => nomatch h
            | _ =>
                simp only [hV] at hGet
                exact hGet

private theorem check_sproj_not_usize_rr {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {i off : Nat} {x : FVarId} {ty : ScalarType}
    (rhs : d.value = .sproj i off x)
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

private theorem impureType_eq_of_beq {a b : ImpureType} (h : (a == b) = true) : a = b := by
  cases a with
  | scalar s1 =>
      cases b with
      | scalar s2 =>
          cases s1 <;> cases s2 <;> first | rfl | cases h
      | _ => cases h
  | _ => cases b <;> first | rfl | cases h

private theorem check_sset_inv_rr {g : Spec.Check.Context}
    {x : FVarId} {i off : Nat} {y : FVarId} {ty : Expr} {tail : Spec.Code}
    (checked : Spec.Check.code g (.sset x i off y ty tail) = .ok ()) :
    ∃ s : ScalarType, s ≠ .usize ∧ g.get y = .ok (.scalar s) ∧
      Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨t, hCls, checked⟩ := validator_bind_ok checked
  obtain ⟨tyY, hGetY, checked⟩ := validator_bind_ok checked
  obtain ⟨_, hReq, tailOk⟩ := validator_bind_ok checked
  have hB : (t.isScalar && (t != .scalar .usize) && (t == tyY)) = true := by
    unfold Spec.Check.requireThat at hReq
    split at hReq <;> [assumption; cases hReq]
  simp only [Bool.and_eq_true] at hB
  have hTyEq : t = tyY := impureType_eq_of_beq hB.2
  cases t with
  | scalar s =>
      refine ⟨s, ?_, ?_, tailOk⟩
      · intro h; subst h
        have hBad : (ImpureType.scalar ScalarType.usize != ImpureType.scalar ScalarType.usize) = false := by decide
        rw [hBad] at hB; exact Bool.false_ne_true hB.1.2
      · rw [hTyEq]; exact hGetY
  | _ => simp [ImpureType.isScalar] at hB

private theorem check_addParams_aligned {localKinds : LocalKinds} {g g' : Spec.Check.Context}
    {ps : Array (LCNF.Param .impure)}
    (hAdd : g.addParams ps = .ok g')
    (hPrev : CheckScalarKindsAligned localKinds g)
    (hPs : ∀ p ∈ ps.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
      findLocalKind? localKinds p.fvarId = some (scalarKind s).abiKind) :
    CheckScalarKindsAligned localKinds g' := by
  unfold Spec.Check.Context.addParams at hAdd
  obtain ⟨vars, hVars, hEq⟩ := validator_bind_ok hAdd
  simp only [pure, Except.pure, Except.ok.injEq] at hEq
  subst hEq
  rw [← Array.foldlM_toList] at hVars
  have go : ∀ (l : List (LCNF.Param .impure)) (vs res : List (FVarId × ImpureType)),
      (∀ x s, vs.lookup x = some (.scalar s) →
        findLocalKind? localKinds x = some (scalarKind s).abiKind) →
      (∀ p ∈ l, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
        findLocalKind? localKinds p.fvarId = some (scalarKind s).abiKind) →
      l.foldlM (fun vs p => do
        let t ← Spec.Check.classify p.type
        return (p.fvarId, t) :: vs) vs = .ok res →
      ∀ x s, res.lookup x = some (.scalar s) →
        findLocalKind? localKinds x = some (scalarKind s).abiKind := by
    intro l
    induction l with
    | nil => intro vs res hA _ hO; cases hO; exact hA
    | cons p rest ih =>
        intro vs res hA hL hO
        rw [List.foldlM_cons] at hO
        cases hT : Spec.Check.classify p.type with
        | error e => simp [hT, bind, Except.bind] at hO
        | ok t =>
            simp only [hT, bind, Except.bind, pure, Except.pure] at hO
            apply ih ((p.fvarId, t) :: vs) res _ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hO
            intro x s hLk
            by_cases hEq : x = p.fvarId
            · subst x
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hLk
              subst t
              have hOf : ImpureType.ofExpr? p.type = some (.scalar s) := by
                unfold Spec.Check.classify at hT
                cases hO' : ImpureType.ofExpr? p.type with
                | none => simp [hO'] at hT
                | some t' => simp [hO'] at hT; rw [hT]
              exact hL p (List.mem_cons_self ..) s hOf
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hEq] at hLk
              exact hA x s hLk
  have hRes := go ps.toList g.vars vars (fun x s hLk => by
    apply hPrev x s
    simp [Spec.Check.Context.get, hLk]) hPs hVars
  intro x s hGet
  simp only [Spec.Check.Context.get] at hGet
  cases hLk : vars.lookup x with
  | none => simp [hLk] at hGet
  | some t =>
      simp only [hLk, Except.ok.injEq] at hGet
      subst t
      exact hRes x s hLk

private theorem check_branch_aligned {localKinds : LocalKinds} {g : Spec.Check.Context}
    {x : FVarId} {tag : Nat} {isRef : Bool}
    (hG : CheckScalarKindsAligned localKinds g) :
    CheckScalarKindsAligned localKinds (g.branch x tag isRef) := by
  intro y s hGet
  simp only [Spec.Check.Context.branch, Spec.Check.Context.get] at hGet
  have h1 : ∀ (vs : List (FVarId × ImpureType)),
      (∀ z s', vs.lookup z = some (.scalar s') →
        findLocalKind? localKinds z = some (scalarKind s').abiKind) →
      (match (match g.tokens.lookup x, tag with
        | some owner, 0 => (owner, ImpureType.object) :: vs
        | _, _ => vs).lookup y with
      | some t => Except.ok t
      | none => Except.error "unbound variable") = .ok (.scalar s) →
      findLocalKind? localKinds y = some (scalarKind s).abiKind := by
    intro vs hVs hM
    cases hTok : g.tokens.lookup x with
    | none =>
        simp only [hTok] at hM
        cases hLk : vs.lookup y with
        | none => simp [hLk] at hM
        | some t => simp only [hLk, Except.ok.injEq] at hM; subst t; exact hVs y s hLk
    | some owner =>
        cases tag with
        | zero =>
            simp only [hTok] at hM
            by_cases hYO : y = owner
            · subst y; simp [List.lookup] at hM
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hYO] at hM
              cases hLk : vs.lookup y with
              | none => simp [hLk] at hM
              | some t => simp only [hLk, Except.ok.injEq] at hM; subst t; exact hVs y s hLk
        | succ _ =>
            simp only [hTok] at hM
            cases hLk : vs.lookup y with
            | none => simp [hLk] at hM
            | some t => simp only [hLk, Except.ok.injEq] at hM; subst t; exact hVs y s hLk
  apply h1 _ _ hGet
  intro z s' hLk
  split at hLk
  · by_cases hZX : z = x
    · subst z; simp [List.lookup] at hLk
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr hZX] at hLk
      exact hG z s' (by simp [Spec.Check.Context.get, hLk])
  · exact hG z s' (by simp [Spec.Check.Context.get, hLk])

private theorem check_jp_inv_rr {g : Spec.Check.Context}
    {jd : LCNF.FunDecl .impure} {k : Spec.Code}
    (checked : Spec.Check.code g (.jp jd k) = .ok ()) :
    ∃ gBody gBody' gCont,
      g.addParams jd.params = .ok gBody ∧
      (∀ x, gBody'.get x = gBody.get x) ∧
      Spec.Check.code gBody' jd.value = .ok () ∧
      Spec.Check.code gCont k = .ok () ∧
      (∀ x, gCont.get x = g.get x) := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨gBody, hAdd, checked⟩ := validator_bind_ok checked
  cases hV : Spec.Check.code gBody jd.value with
  | ok _ =>
      simp only [hV, pure, Except.pure, bind, Except.bind] at checked
      exact ⟨gBody, gBody, _, hAdd, fun _ => rfl, hV, checked, fun _ => rfl⟩
  | error first =>
      simp only [hV] at checked
      by_cases hReset : Spec.Check.resetParams jd.params = true
      · simp only [hReset, ↓reduceIte] at checked
        cases hList : jd.params.toList with
        | nil => simp [hList, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
        | cons x rest1 =>
            cases rest1 with
            | nil => simp [hList, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
            | cons b rest2 =>
                cases rest2 with
                | cons _ _ => simp [hList, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
                | nil =>
                    simp only [hList] at checked
                    cases hRef : Spec.Check.code { gBody with tokens := (b.fvarId, x.fvarId) :: gBody.tokens } jd.value with
                    | ok _ =>
                        simp only [hRef, pure, Except.pure, bind, Except.bind] at checked
                        exact ⟨gBody, { gBody with tokens := (b.fvarId, x.fvarId) :: gBody.tokens }, _,
                          hAdd, fun _ => rfl, hRef, checked, fun _ => rfl⟩
                    | error _ => simp [hRef, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
      · simp [hReset, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked

private theorem check_inc_tail_rr {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {tail : Spec.Code}
    (checked : Spec.Check.code g (.inc x amount check persistent tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_dec_tail_rr {g : Spec.Check.Context}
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

private theorem check_oset_tail_rr {g : Spec.Check.Context}
    {x : FVarId} {i : Nat} {arg : Spec.Arg} {tail : Spec.Code}
    (checked : Spec.Check.code g (.oset x i arg tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_uset_tail_rr {g : Spec.Check.Context}
    {x : FVarId} {i : Nat} {y : FVarId} {tail : Spec.Code}
    (checked : Spec.Check.code g (.uset x i y tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_setTag_tail_rr {g : Spec.Check.Context}
    {x : FVarId} {tag : Nat} {tail : Spec.Code}
    (checked : Spec.Check.code g (.setTag x tag tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_del_tail_rr {g : Spec.Check.Context}
    {x : FVarId} {tail : Spec.Code}
    (checked : Spec.Check.code g (.del x tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_cases_alts_rr {g : Spec.Check.Context}
    {cs : LCNF.Cases .impure}
    (checked : Spec.Check.code g (.cases cs) = .ok ()) :
    Spec.Check.alternatives g cs.discr none cs.alts.toList = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem onlyResetReuseRuntime_operands (raw : List Spec.Arg)
    {rest : List Instruction} (hb : onlyResetReuseRuntime rest) :
    onlyResetReuseRuntime (raw.map operand ++ rest) := by
  induction raw with
  | nil => exact hb
  | cons arg args ih =>
      cases arg with
      | erased =>
          simp only [List.map_cons, operand, List.cons_append, onlyResetReuseRuntime]
          exact ih
      | fvar _ =>
          simp only [List.map_cons, operand, List.cons_append, onlyResetReuseRuntime]
          exact ih
      | type _ hTy => nomatch hTy

mutual

theorem ResetReuseBody.only_runtime_ops :
    ∀ {body b}, ResetReuseBody body b →
      ∀ {g : Spec.Check.Context} {ctx : Fir.Wasm.Context} {code : List Instruction},
        Spec.Check.code g body = .ok () →
        CheckScalarKindsAligned ctx.localKinds g →
        BodyScalarKindsAligned ctx.localKinds body →
        compileCode ctx body = .ok code →
        onlyResetReuseRuntime code
  | _, _, .done _, _, _, _, _, _, _, compiled => by
      rw [return_compiled compiled]; simp [onlyResetReuseRuntime]
  | _, _, @ResetReuseBody.literal d lit tail _ rhs scalar rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      obtain ⟨t, g', hTy, _, tailChecked, hGet'⟩ := check_let_tail_rr checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨kind, _, _, valueEq⟩ := literal_compiled rhs valueCompiled
      have hG' : CheckScalarKindsAligned ctx.localKinds g' := by
        intro x s hGet
        rcases hGet' x s hGet with ⟨rfl, rfl⟩ | hOld
        · exact hBody.1 s hTy
        · exact hG x s hOld
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          rw [bodyEq, valueEq]
          simpa [onlyResetReuseRuntime, compileLiteral] using
            ResetReuseBody.only_runtime_ops rest tailChecked hG' hBody.2 restCompiled
  | _, _, .enumCtor rhs _ _ _ rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      obtain ⟨t, g', hTy, _, tailChecked, hGet'⟩ := check_let_tail_rr checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨kind, constructorCode⟩ := enum_compiled rhs valueCompiled
      have hG' : CheckScalarKindsAligned ctx.localKinds g' := by
        intro x s hGet
        rcases hGet' x s hGet with ⟨rfl, rfl⟩ | hOld
        · exact hBody.1 s hTy
        · exact hG x s hOld
      rw [bodyEq, constructorCode]
      simp [onlyResetReuseRuntime, ResetReuseRuntimeOp.allocCtor,
        ResetReuseBody.only_runtime_ops rest tailChecked hG' hBody.2 restCompiled]
  | _, _, .refCtor rhs _ rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      obtain ⟨t, g', hTy, _, tailChecked, hGet'⟩ := check_let_tail_rr checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨kinds, result, valueEq, _⟩ := compiled_constructor rhs valueCompiled
      have hG' : CheckScalarKindsAligned ctx.localKinds g' := by
        intro x s hGet
        rcases hGet' x s hGet with ⟨rfl, rfl⟩ | hOld
        · exact hBody.1 s hTy
        · exact hG x s hOld
      rw [bodyEq, valueEq, List.append_assoc, List.append_assoc, Array.toList_map]
      apply onlyResetReuseRuntime_operands
      simp only [List.cons_append, List.nil_append, onlyResetReuseRuntime]
      exact ⟨.allocCtor _ kinds result,
        ResetReuseBody.only_runtime_ops rest tailChecked hG' hBody.2 restCompiled⟩
  | _, _, .read kind rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      obtain ⟨checkedTy, g', typeFromCheck, headChecked, tailChecked, hGet'⟩ := check_let_tail_rr checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      have hG' : CheckScalarKindsAligned ctx.localKinds g' := by
        intro x s hGet
        rcases hGet' x s hGet with ⟨rfl, rfl⟩ | hOld
        · exact hBody.1 s typeFromCheck
        · exact hG x s hOld
      have restAllowed := ResetReuseBody.only_runtime_ops rest tailChecked hG' hBody.2 restCompiled
      cases kind with
      | object i x rhs _ =>
          obtain ⟨kResult, valueEq⟩ := projection_compiled rhs valueCompiled
          rw [bodyEq, valueEq]
          simp [onlyResetReuseRuntime, restAllowed, ResetReuseRuntimeOp.objectProj]
      | usize i x rhs =>
          rw [bodyEq, usize_compiled rhs valueCompiled]
          simp [onlyResetReuseRuntime, restAllowed, ResetReuseRuntimeOp.usizeProj]
      | scalar i off x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          have sameTy : checkedTy = .scalar scalarTy :=
            Option.some.inj (typeFromCheck.symm.trans scalarType)
          subst checkedTy
          have notUSize : scalarTy ≠ .usize := check_sproj_not_usize_rr rhs headChecked
          rw [bodyEq, scalar_compiled rhs scalarType valueCompiled]
          have laneNotUSize : (scalarKind scalarTy).abiKind ≠ .usize := by
            cases scalarTy <;> first
              | exact False.elim (notUSize rfl)
              | simp [scalarKind, BoxedScalarKind.abiKind]
          simp [onlyResetReuseRuntime, restAllowed, ResetReuseRuntimeOp.scalarProj, laneNotUSize]
      | unbox x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          rw [bodyEq, unbox_compiled rhs scalarType valueCompiled]
          simp [onlyResetReuseRuntime, restAllowed, ResetReuseRuntimeOp.unbox]
      | shared x rhs =>
          rw [bodyEq, shared_compiled rhs valueCompiled]
          simp [onlyResetReuseRuntime, restAllowed, ResetReuseRuntimeOp.shared]
  | _, _, .inc rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      have tailChecked := check_inc_tail_rr checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_inc_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyResetReuseRuntime, ResetReuseRuntimeOp.inc,
        ResetReuseBody.only_runtime_ops rest tailChecked hG hBody restCompiled]
  | _, _, .dec rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      have tailChecked := check_dec_tail_rr checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_dec_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyResetReuseRuntime, ResetReuseRuntimeOp.dec,
        ResetReuseBody.only_runtime_ops rest tailChecked hG hBody restCompiled]
  | _, _, .persistent skip rest, g, ctx, code, checked, hG, hBody, compiled => by
      have hL := Elided.lower skip (ctx := ctx)
      rw [hL] at compiled
      cases skip with
      | inc =>
          simp only [BodyScalarKindsAligned] at hBody
          exact ResetReuseBody.only_runtime_ops rest (check_inc_tail_rr checked) hG hBody compiled
      | dec =>
          simp only [BodyScalarKindsAligned] at hBody
          exact ResetReuseBody.only_runtime_ops rest (check_dec_tail_rr checked) hG hBody compiled
  | _, _, @ResetReuseBody.oset x i arg tail _ rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      have tailChecked := check_oset_tail_rr checked
      obtain ⟨fieldCode, fieldKind, restCode, hArg, restCompiled, bodyEq⟩ := compileCode_oset_inv compiled
      rw [bodyEq]
      simp only [List.cons_append, List.append_assoc, onlyResetReuseRuntime]
      have hArgOnly : onlyResetReuseRuntime fieldCode := by
        cases arg with
        | type _ h => nomatch h
        | erased =>
            simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hArg
            obtain ⟨rfl, rfl⟩ := hArg; simp [onlyResetReuseRuntime]
        | fvar y =>
            simp only [compileArg] at hArg
            cases hF : findLocalKind? ctx.localKinds y with
            | none => simp [hF] at hArg
            | some fk =>
                simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hArg
                obtain ⟨rfl, rfl⟩ := hArg; simp [onlyResetReuseRuntime]
      apply onlyResetReuseRuntime_append hArgOnly
      simp only [List.nil_append, onlyResetReuseRuntime]
      exact ⟨.objectSet i fieldKind,
        ResetReuseBody.only_runtime_ops rest tailChecked hG hBody restCompiled⟩
  | _, _, .uset rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      have tailChecked := check_uset_tail_rr checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_uset_inv compiled
      rw [bodyEq]
      simp [onlyResetReuseRuntime, ResetReuseRuntimeOp.usizeSet,
        ResetReuseBody.only_runtime_ops rest tailChecked hG hBody restCompiled]
  | _, _, .sset rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      obtain ⟨s, notUSize, hGetY, tailChecked⟩ := check_sset_inv_rr checked
      obtain ⟨fieldKind, restCode, hFindY, restCompiled, bodyEq⟩ := compileCode_sset_inv compiled
      have hKindEq : fieldKind = (scalarKind s).abiKind :=
        Option.some.inj (hFindY.symm.trans (hG _ s hGetY))
      have laneNotUSize : fieldKind ≠ .usize := by
        rw [hKindEq]
        cases s <;> first
          | exact False.elim (notUSize rfl)
          | simp [scalarKind, BoxedScalarKind.abiKind]
      rw [bodyEq]
      simp [onlyResetReuseRuntime, ResetReuseRuntimeOp.scalarSet _ _ _ laneNotUSize,
        ResetReuseBody.only_runtime_ops rest tailChecked hG hBody restCompiled]
  | _, _, .setTag rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      have tailChecked := check_setTag_tail_rr checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_setTag_inv compiled
      rw [bodyEq]
      simp [onlyResetReuseRuntime, ResetReuseRuntimeOp.setTag,
        ResetReuseBody.only_runtime_ops rest tailChecked hG hBody restCompiled]
  | _, _, .del rest, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      have tailChecked := check_del_tail_rr checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_del_inv compiled
      rw [bodyEq]
      simp [onlyResetReuseRuntime, ResetReuseRuntimeOp.delete,
        ResetReuseBody.only_runtime_ops rest tailChecked hG hBody restCompiled]
  | _, _, .casesUInt8 altsOk, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      have hAltsCheck := check_cases_alts_rr checked
      obtain ⟨fallback, hFb, hChain⟩ := compileCode_cases_inv compiled
      have hFbOnly := resetReuseAlts_fallback_only_runtime_ops altsOk hAltsCheck hG hBody hFb
      exact resetReuseAlts_chain_only_runtime_ops altsOk hAltsCheck hG hBody hFbOnly hChain
  | _, _, .jp _ body cont, g, ctx, code, checked, hG, hBody, compiled => by
      simp only [BodyScalarKindsAligned] at hBody
      obtain ⟨gBody, gBody', gCont, hAdd, hGetB', hBodyCheck, hContCheck, hGetC⟩ := check_jp_inv_rr checked
      obtain ⟨entryCode, bodyCode, hE, hB, rfl⟩ := compileCode_jp_inv compiled
      have hGBody : CheckScalarKindsAligned ctx.localKinds gBody :=
        check_addParams_aligned hAdd hG hBody.1
      have hGBody' : CheckScalarKindsAligned ctx.localKinds gBody' :=
        fun x s hGet => hGBody x s (by rw [← hGetB']; exact hGet)
      have hGCont : CheckScalarKindsAligned ctx.localKinds gCont :=
        fun x s hGet => hG x s (by rw [← hGetC]; exact hGet)
      simp only [onlyResetReuseRuntime]
      exact ⟨ResetReuseBody.only_runtime_ops (ctx := { ctx with joins := _ :: ctx.joins })
          cont hContCheck hGCont hBody.2.2 hE,
        ResetReuseBody.only_runtime_ops (ctx := { ctx with joins := _ :: ctx.joins })
          body hBodyCheck hGBody' hBody.2.1 hB⟩
  | _, _, .jmp _ _, _, _, _, _, _, _, compiled =>
      onlyResetReuseRuntime_compileJump (compileCode_jmp_inv compiled)

private theorem resetReuseAlts_fallback_only_runtime_ops :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ {g : Spec.Check.Context} {discr : FVarId} {fb : Option Nat}
        {ctx : Fir.Wasm.Context} {fallback : List Instruction},
        Spec.Check.alternatives g discr fb alts = .ok () →
        CheckScalarKindsAligned ctx.localKinds g →
        AltsScalarKindsAligned ctx.localKinds alts →
        compileCaseFallback ctx alts = .ok fallback →
        onlyResetReuseRuntime fallback
  | _, _, .nil, _, _, _, _, fallback, _, _, _, ok => by
      rw [compileCaseFallback_nil ok]; simp [onlyResetReuseRuntime]
  | _, _, .ctor _ _ _ more, g, discr, fb, ctx, fallback, checked, hG, hBody, ok => by
      simp only [AltsScalarKindsAligned,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hBody
      unfold Spec.Check.alternatives at checked
      obtain ⟨_, _, restChecked⟩ := validator_bind_ok checked
      exact resetReuseAlts_fallback_only_runtime_ops more restChecked hG hBody.2 (compileCaseFallback_ctor ok)
  | _, _, .default arm _, g, discr, fb, ctx, fallback, checked, hG, hBody, ok => by
      simp only [AltsScalarKindsAligned,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hBody
      unfold Spec.Check.alternatives at checked
      have ok' := compileCaseFallback_default ok
      cases fb with
      | none =>
          obtain ⟨_, armChecked, _⟩ := validator_bind_ok checked
          exact ResetReuseBody.only_runtime_ops arm armChecked hG hBody.1 ok'
      | some n =>
          obtain ⟨_, armChecked, _⟩ := validator_bind_ok checked
          exact ResetReuseBody.only_runtime_ops arm armChecked (check_branch_aligned hG) hBody.1 ok'

private theorem resetReuseAlts_chain_only_runtime_ops :
    ∀ {alts b}, ResetReuseAlts alts b →
      ∀ {g : Spec.Check.Context} {discr : FVarId} {fb : Option Nat}
        {ctx : Fir.Wasm.Context} {fallback code : List Instruction},
        Spec.Check.alternatives g discr fb alts = .ok () →
        CheckScalarKindsAligned ctx.localKinds g →
        AltsScalarKindsAligned ctx.localKinds alts →
        onlyResetReuseRuntime fallback →
        compileCaseChain ctx discr alts fallback = .ok code →
        onlyResetReuseRuntime code
  | _, _, .nil, _, _, _, _, _, _, _, _, _, hFb, ok => by
      unfold compileCaseChain compileCaseChainWith at ok
      rw [compileCaseChainWithM.eq_def] at ok
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok; exact hFb
  | _, _, .default _ more, g, discr, fb, ctx, fallback, code, checked, hG, hBody, hFb, ok => by
      simp only [AltsScalarKindsAligned,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hBody
      unfold Spec.Check.alternatives at checked
      obtain ⟨_, _, restChecked⟩ := validator_bind_ok checked
      unfold compileCaseChain compileCaseChainWith at ok
      rw [compileCaseChainWithM.eq_def] at ok
      exact resetReuseAlts_chain_only_runtime_ops more restChecked hG hBody.2 hFb ok
  | _, _, @ResetReuseAlts.ctor info armCode rest _ _ _ _ arm more, g, discr, fb, ctx, fallback, code, checked, hG, hBody, hFb, ok => by
      simp only [AltsScalarKindsAligned,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at hBody
      unfold Spec.Check.alternatives at checked
      obtain ⟨_, armChecked, restChecked⟩ := validator_bind_ok checked
      unfold compileCaseChain compileCaseChainWith at ok
      rw [compileCaseChainWithM.eq_def] at ok
      by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx discr) info = true
      · simp only [hFit, ↓reduceIte] at ok
        cases hThen : compileCode ctx armCode with
        | error e => simp [hThen, bind, Except.bind] at ok
        | ok thenBody =>
            simp only [hThen, bind, Except.bind] at ok
            cases hElse : compileCaseChainWithM (compileCode ctx)
                (caseDiscriminatorMode ctx discr) discr rest fallback with
            | error e => simp [hElse] at ok
            | ok elseBody =>
                simp only [hElse, pure, Except.pure, Except.ok.injEq] at ok
                subst code
                have hT := ResetReuseBody.only_runtime_ops arm armChecked (check_branch_aligned hG) hBody.1 hThen
                have hE := resetReuseAlts_chain_only_runtime_ops more restChecked hG hBody.2 hFb hElse
                cases caseDiscriminatorMode ctx discr <;>
                  simp [caseTagTest, caseTagEq, onlyResetReuseRuntime,
                    ResetReuseRuntimeOp.getTag, hT, hE]
      · simp only [hFit, Bool.not_false, throw, throwThe, MonadExceptOf.throw] at ok
        cases ok

end

private theorem ResetReuseRuntimeOp.concrete_resolves {operation : RuntimeOp}
    (allowed : ResetReuseRuntimeOp operation) (wellFormed : operation.abiWellFormed = true) :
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
      | object | tagged | tobject | erased | reuseToken =>
          simp [AbiKind.isScalar] at wellFormed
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
      | object | tagged | tobject | erased | reuseToken =>
          simp [AbiKind.isScalar] at wellFormed
  | shared =>
      refine ⟨FirTalos.Concrete.isSharedFn, rfl, ?_, ?_⟩ <;> rfl
  | inc amount check =>
      refine ⟨FirTalos.Concrete.incrementFn amount check, rfl, ?_, ?_⟩ <;> rfl
  | dec amount check known =>
      refine ⟨FirTalos.Concrete.decrementFn amount check known, rfl, ?_, ?_⟩ <;> rfl
  | objectSet index field =>
      change field.isObjectField = true at wellFormed
      cases field <;>
        simp_all [ConcreteRuntimeImportResolves, FirTalos.Concrete.hostFn?,
          Fir.Wasm.RuntimeOp.signature, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType,
          AbiKind.isObjectField, FirTalos.Concrete.objectSetFn]
  | usizeSet index =>
      refine ⟨FirTalos.Concrete.usizeSetFn index, rfl, ?_, ?_⟩ <;> rfl
  | scalarSet width offset field notUSize =>
      change field.isScalar = true at wellFormed
      cases field with
      | uint8 => exact ⟨FirTalos.Concrete.scalarSetFn width offset .uint8, rfl, rfl, rfl⟩
      | uint16 => exact ⟨FirTalos.Concrete.scalarSetFn width offset .uint16, rfl, rfl, rfl⟩
      | uint32 => exact ⟨FirTalos.Concrete.scalarSetFn width offset .uint32, rfl, rfl, rfl⟩
      | uint64 => exact ⟨FirTalos.Concrete.scalarSetFn width offset .uint64, rfl, rfl, rfl⟩
      | float32 => exact ⟨FirTalos.Concrete.scalarSetFn width offset .float32, rfl, rfl, rfl⟩
      | float => exact ⟨FirTalos.Concrete.scalarSetFn width offset .float, rfl, rfl, rfl⟩
      | usize => exact False.elim (notUSize rfl)
      | object | tagged | tobject | erased | reuseToken =>
          simp [AbiKind.isScalar] at wellFormed
  | setTag tag =>
      refine ⟨FirTalos.Concrete.setTagFn tag, rfl, ?_, ?_⟩ <;> rfl
  | delete =>
      refine ⟨FirTalos.Concrete.deleteFn, rfl, ?_, ?_⟩ <;> rfl
  | getTag =>
      refine ⟨FirTalos.Concrete.getTagFn, rfl, ?_, ?_⟩ <;> rfl

theorem ResetReuseProgram.resolved_hosts {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : ResetReuseProgram mod.program)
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
  have noOp : route lowered entries = .ok lowered := route_empty_rr loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  have checked := accepted.start.1
  have rows := lower_functions_of_success fragment.applicationFree sourceLowered
  have rowsList : List.filterMapM
      (lowerDecl mod.program (cachedDeclarationNames mod.program)) mod.program.decls.toList =
      .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  have goodFunctions : ∀ fn ∈ source.functions, onlyResetReuseRuntime fn.body := by
    intro fn fnMember
    obtain ⟨d, declMember, result⟩ := filterMapM_source_of_mem rowsList
      (by simpa using fnMember)
    have declarationMember : d ∈ mod.program.decls := Array.mem_toList_iff.mp declMember
    rcases fragment d declarationMember with ⟨_, code, b, isCode, chain⟩ | ⟨attr, isExtern⟩
    · have typed := (Spec.checkModule_sound checked).typed.declarations d declarationMember
      obtain ⟨ty, g, _typeEq, hAddParams, typedCode⟩ := typed
      rw [isCode] at typedCode
      have names := (Spec.checkModule_sound checked).typed.names
      have found := findDecl_of_nameUnique_mem names declarationMember rfl
      have unique := checkedModule_declarationParams_nodup checked found
      have hyg : ImpureHygiene.declHygienic d = true := by
        have hAll := (Spec.checkModule_sound checked).typed.hygiene
        exact Array.all_eq_true_iff_forall_mem.mp hAll d declarationMember
      obtain ⟨_order, compiled⟩ := regular_lower unique isCode result
      obtain ⟨hParamsAligned, hBodyAligned⟩ :=
        chain.localKinds_aligned isCode hyg result
      have hGAligned : CheckScalarKindsAligned (fn.params.toList ++ fn.locals.toList) g :=
        check_addParams_aligned hAddParams (fun _ _ h => by simp [Spec.Check.Context.get] at h) hParamsAligned
      exact chain.only_runtime_ops typedCode hGAligned hBodyAligned compiled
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
      obtain ⟨_, _, hOpsEq⟩ := (Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.2.1
      rw [← same, runtimeOps, hOpsEq, fragment.no_cache, addDeclaredCacheOps_empty] at m'
      exact m'
    exact (collectRuntimeOps_resetReuse_good goodFunctions operation inSource).concrete_resolves
      wellFormed
  exact FirTalos.Concrete.resolveHosts_ok_of_validated art.artifact.symbolic validated runtimeHosts

end FirTalos.HostedSteps
