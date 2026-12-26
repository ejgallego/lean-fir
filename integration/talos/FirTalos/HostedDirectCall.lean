import Batteries.Tactic.OpenPrivate
import FirTalos.HostedBalancedRC
import FirTalos.HostedCases
import Fir.Wasm.ValidateLaws

/-!
# Hosted Wave 4: Multi-Frame Internal Direct Calls (`fap`) & Cases

Establishes the module-level compilation table, tail-call invariance, host
resolution (including `getTag`), and exact multi-frame direct-call entry,
return, and multi-arm `cases` execution laws on the concrete Talos structured
hosted machine (`returnMachine`).

Key public theorems:
1. `DirectCallProgram.no_cache` & `DirectCallProgram.empty_initializers`:
   Direct-call programs with nonempty regular calls introduce no lazy caches.
2. `DirectCallBody.unchanged`: Every function in a `DirectCallProgram` is
   preserved verbatim by `Fir.Wasm.Emit.TailCall.rewriteFunction`.
3. `DirectCallProgram.resolved_hosts`: Concrete host resolution succeeds
   (covering allocation, projections, unbox, `isShared`, `inc`, `dec`, `getTag`).
4. `DirectCallProgram.internalFuncEntry`: Resolves every internal `.code`
   declaration `d` in `mod.program` to its exact symbolic and adapted Wasm
   function, call index, lowered body, parameter ordering, and validation flow.
5. `directCall_lowered`, `directCall_eval_args`, `directCall_enter`,
   `directCall_return_frame`, `directCall_return_top`: Full multi-frame
   direct-call entry and return preserving `LocalImage`, `KindSound`, `HeapRel`,
   and `AddrMap` extension across non-empty frame stacks.
6. `cases_step_exec`: Arbitrary-arity normalized `.cases` execution for both
   `.scalarUInt8` and `.objectTag` (`getTag`) discriminators with optional
   default arm and arbitrary enclosing frames.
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
open private routeOne from Fir.Wasm.Emit.CachedExport
open private hostedCompile_lower_and_route lower_functions_of_success filterMapM_source_of_mem
  findDecl_of_nameUnique_mem list_mapM_getElem? checkedParamRows addDeclarationParams_checkedRows
  from FirTalos.HostedBackend
open private validateOperations_ok_of_validateModule validateOperations_abiWellFormed
  validator_bind_ok from FirTalos.HostedReadResolver
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall
open private argument_slot bind_success from FirTalos.HostedEntry
open private validateFunctionWithIndex from Fir.Wasm.Validate
open private BalancedRCRuntimeOp.concrete_resolves from FirTalos.HostedBalancedRC
open private Fir.LeanIR.Spec.RC.bindList Fir.LeanIR.Spec.RC.bind_eq
  from Fir.LeanIR.Spec.OwnershipParams

/-! ## 1. Fragment syntax: multi-function direct calls, recursion, cases, and balanced RC -/

/-- A continuation that cannot compile to `[.localGet x, .ret]`, ensuring a
direct self-call `let x := fap self args; tail` is never rewritten by
`Fir.Wasm.Emit.TailCall.rewriteFunction`. -/
inductive NotDirectReturn (x : FVarId) : Spec.Code → Prop where
  | otherReturn {y : FVarId} (ne : y.name ≠ x.name) : NotDirectReturn x (.return y)
  | letBind {d : LCNF.LetDecl .impure} {k : Spec.Code} : NotDirectReturn x (.let d k)
  | inc {y : FVarId} {amount : Nat} {check : Bool} {k : Spec.Code} :
      NotDirectReturn x (.inc y amount check false k)
  | dec {y : FVarId} {amount : Nat} {check : Bool} {known : Option Nat} {k : Spec.Code} :
      NotDirectReturn x (.dec y amount check false known k)
  | cases {cs : LCNF.Cases .impure} (hasCtor : ∃ info c, .ctorAlt info c ∈ cs.alts.toList) :
      NotDirectReturn x (.cases cs)

mutual

/-- Function body grammar for Hosted Wave 4: combines all `BalancedRCBody`
operations with arbitrary multi-arm `cases` (scalar `UInt8` and object-tag)
and arbitrary internal direct calls (`fap`), including mutual recursion and
non-tail self-recursion. -/
inductive DirectCallBody (program : ImpureProgram) (selfName : Name) : Spec.Code → Prop where
  | done (x : FVarId) : DirectCallBody program selfName (.return x)
  | literal {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code}
      (value : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
      (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName (.let d tail)
  | enumCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code}
      (value : d.value = .ctor info #[]) (tag : info.isRef = false)
      (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName (.let d tail)
  | refCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
      {tail : Spec.Code}
      (value : d.value = .ctor info raw) (ref : info.isRef = true)
      (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName (.let d tail)
  | read {d : LCNF.LetDecl .impure} {tail : Spec.Code}
      (kind : ReadBinding d) (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName (.let d tail)
  | inc {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code}
      (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName (.inc x amount check false tail)
  | dec {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat}
      {tail : Spec.Code}
      (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName (.dec x amount check false known tail)
  | persistent {code tail : Spec.Code}
      (skip : Elided code tail) (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName code
  | directCall {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
      {tail : Spec.Code} {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
      (value : d.value = .fap callee args)
      (nonempty : args.isEmpty = false)
      (targetFound : program.findDecl? callee = some calleeDecl)
      (targetCode : calleeDecl.value = .code calleeBody)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (erasedArgs : ∀ (i : Nat) p a,
        calleeDecl.params[i]? = some p → args[i]? = some a →
        ImpureType.ofExpr? p.type = some .erased → a = .erased)
      (notSelfTail : callee ≠ selfName ∨ NotDirectReturn d.fvarId tail)
      (rest : DirectCallBody program selfName tail) :
      DirectCallBody program selfName (.let d tail)
  | cases {cs : LCNF.Cases .impure}
      (altsOk : ∀ alt ∈ cs.alts.toList, DirectCallAlt program selfName alt) :
      DirectCallBody program selfName (.cases cs)

inductive DirectCallAlt (program : ImpureProgram) (selfName : Name) :
    LCNF.Alt .impure → Prop where
  | ctor {info : LCNF.CtorInfo} {code : Spec.Code}
      (body : DirectCallBody program selfName code) :
      DirectCallAlt program selfName (.ctorAlt info code)
  | default {code : Spec.Code}
      (body : DirectCallBody program selfName code) :
      DirectCallAlt program selfName (.default code)

end

/-- Every `BalancedRCBody` is immediately a `DirectCallBody`. -/
theorem BalancedRCBody.toDirectCallBody {program : ImpureProgram} {selfName : Name}
    {body : Spec.Code} {count : Nat} (chain : BalancedRCBody body count) :
    DirectCallBody program selfName body := by
  induction chain with
  | done x => exact .done x
  | literal v s _ ih => exact .literal v s ih
  | enumCtor v t b k _ ih => exact .enumCtor v t b k ih
  | refCtor v r _ ih => exact .refCtor v r ih
  | read k _ ih => exact .read k ih
  | inc _ ih => exact .inc ih
  | dec _ ih => exact .dec ih
  | persistent s _ ih => exact .persistent s ih

/-- A multi-function module where every internal `.code` declaration is a
regular value-returning `DirectCallBody`. External declarations are allowed
in the module table (never called by `DirectCallBody`). -/
def DirectCallProgram (mod : Spec.Module) : Prop :=
  ∀ d ∈ mod.program.decls,
    ((mod.metaOf d.name).initClass = .regular ∧
      (∃ ty, ImpureType.ofExpr? d.type = some ty ∧ ty ≠ .erased ∧ ty ≠ .void) ∧
      ∃ body, d.value = .code body ∧ DirectCallBody mod.program d.name body) ∨
    (∃ attr, d.value = .extern attr)

/-! ## 2. Cache-freedom and empty initializers -/

mutual
theorem DirectCallBody.applies_nothing {program : ImpureProgram} {selfName : Name}
    {body : Spec.Code} (chain : DirectCallBody program selfName body) : ¬ Applies body := by
  match chain with
  | .done _ => intro h; cases h
  | .literal value _ rest | .enumCtor value _ _ _ rest | .refCtor value _ rest
  | .directCall value _ _ _ _ _ _ rest =>
    intro h
    cases h with
    | site rhs _ => rw [value] at rhs; cases rhs
    | «let» h => exact rest.applies_nothing h
  | .read kind rest =>
    intro h
    cases h with
    | site rhs _ => exact kind.no_site rhs
    | «let» h => exact rest.applies_nothing h
  | .inc rest | .dec rest =>
    intro h; cases h; exact rest.applies_nothing (by assumption)
  | .persistent skip rest => exact fun h => rest.applies_nothing (skip.applies h)
  | .cases altsOk =>
    intro h
    cases h with
    | arm mem h => exact (altsOk _ mem).applies_nothing h

theorem DirectCallAlt.applies_nothing {program : ImpureProgram} {selfName : Name}
    {alt : LCNF.Alt .impure} (chain : DirectCallAlt program selfName alt) :
    ¬ Applies alt.getCode := by
  match chain with
  | .ctor body | .default body => exact body.applies_nothing
end

theorem DirectCallProgram.applicationFree {mod : Spec.Module}
    (fragment : DirectCallProgram mod) : ApplicationFree mod.program := by
  intro d member code value
  rcases fragment d member with ⟨_, _, _, isCode, chain⟩ | ⟨_, isExtern⟩
  · rw [isCode] at value; cases value; exact chain.applies_nothing
  · rw [isExtern] at value; cases value

private theorem stable_fold_dc {α β : Type} {xs : Array α} {step : β → α → β} (s : β)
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

private theorem directCallBody_no_cache {program : ImpureProgram} {selfName : Name} :
    ∀ {body : Spec.Code}, DirectCallBody program selfName body →
      ∀ names, collectCachedCallsCode names body = names
  | _, .done _, names => by simp [collectCachedCallsCode]
  | _, .literal value _ rest, names => by
      simpa [collectCachedCallsCode, value] using directCallBody_no_cache rest names
  | _, .enumCtor value _ _ _ rest, names => by
      simpa [collectCachedCallsCode, value] using directCallBody_no_cache rest names
  | _, .refCtor value _ rest, names => by
      simpa [collectCachedCallsCode, value] using directCallBody_no_cache rest names
  | _, .read kind rest, names => by
      cases kind <;> simp [collectCachedCallsCode, *, directCallBody_no_cache rest names]
  | _, .inc rest, names => by
      simpa [collectCachedCallsCode] using directCallBody_no_cache rest names
  | _, .dec rest, names => by
      simpa [collectCachedCallsCode] using directCallBody_no_cache rest names
  | _, .persistent skip rest, names => by
      cases skip <;> simpa [collectCachedCallsCode] using directCallBody_no_cache rest names
  | _, .directCall value nonempty _ _ _ _ _ rest, names => by
      rw [collectCachedCallsCode_nonemptyFap names _ _ _ _ value nonempty]
      exact directCallBody_no_cache rest names
  | _, .cases (cs := cs) altsOk, names => by
      simp only [collectCachedCallsCode]
      apply stable_fold_dc names
      intro alt _
      exact directCallAlt_no_cache (altsOk alt.val (Array.mem_toList_iff.mpr alt.property)) names

private theorem directCallAlt_no_cache {program : ImpureProgram} {selfName : Name} :
    ∀ {alt : LCNF.Alt .impure}, DirectCallAlt program selfName alt →
      ∀ names, collectCachedCallsAlt names alt = names
  | _, .ctor hB, names => by simpa [collectCachedCallsAlt] using directCallBody_no_cache hB names
  | _, .default hB, names => by simpa [collectCachedCallsAlt] using directCallBody_no_cache hB names

end

theorem DirectCallProgram.no_cache {mod : Spec.Module}
    (fragment : DirectCallProgram mod) :
    cachedDeclarationNames mod.program = #[] := by
  unfold cachedDeclarationNames
  apply stable_fold_dc
  intro d member
  rcases fragment d member with ⟨_, _, body, value, hBody⟩ | ⟨_, value⟩
  · simp only [value]
    exact directCallBody_no_cache hBody #[]
  · simp [value]

private theorem route_empty_dc {source : Fir.Wasm.Module} (hNone : source.initializers = #[])
    (entries : Array Name) : route source entries = .ok source := by
  unfold route
  rw [← Array.foldlM_toList]
  generalize entries.toList = names
  induction names with
  | nil => rfl
  | cons name rest ih =>
      have skip : routeOne source name = .ok source := by
        simp [routeOne, hNone, pure, Except.pure]
      rw [List.foldlM_cons, skip]
      exact ih

theorem DirectCallProgram.empty_initializers {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : DirectCallProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) :
    art.artifact.symbolic.initializers = #[] := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, _runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_dc loweredEmpty entries
  have equal : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  rw [← equal]
  exact loweredEmpty

/-! ## 3. Direct-call lowering inversion and argument-instruction shape -/

/-- Every instruction emitted by `compileDeclarationArguments` is either an
erased constant `.i32Const .erased 0` or a local read `.localGet y`. -/
inductive DeclArgInst : Fir.Wasm.Instruction → Prop where
  | erased : DeclArgInst (.i32Const .erased 0)
  | localGet (y : FVarId) : DeclArgInst (.localGet y)

theorem compileArg_shape {ctx : Fir.Wasm.Context} {arg : Spec.Arg}
    {code : List Instruction} {k : AbiKind}
    (ok : compileArg ctx arg = .ok (code, k)) :
    (arg = .erased ∧ code = [.i32Const .erased 0] ∧ k = .erased) ∨
    (∃ y, arg = .fvar y ∧ code = [.localGet y] ∧ findLocalKind? ctx.localKinds y = some k) := by
  cases arg with
  | erased =>
      simp [compileArg] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact .inl ⟨rfl, rfl, rfl⟩
  | fvar y =>
      simp only [compileArg] at ok
      cases hFind : findLocalKind? ctx.localKinds y with
      | none => simp [hFind] at ok
      | some k' =>
          simp [hFind] at ok
          obtain ⟨rfl, rfl⟩ := ok
          exact .inr ⟨y, rfl, rfl, hFind⟩
  | type _ h => nomatch h

theorem compileDeclarationArgument_shape {ctx : Fir.Wasm.Context}
    {param : Spec.Param} {arg : Spec.Arg} {code : List Instruction} {k : AbiKind}
    (ok : compileDeclarationArgument ctx param arg = .ok (code, k)) :
    ∃ inst, code = [inst] ∧ DeclArgInst inst := by
  unfold compileDeclarationArgument at ok
  obtain ⟨⟨c, k'⟩, hArg, ok⟩ := bind_success ok
  obtain ⟨abi?, hAbi, ok⟩ := bind_success ok
  cases abi? with
  | none =>
      simp [pure, Except.pure] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨_, rfl, .erased⟩
  | some _ =>
      simp [pure, Except.pure] at ok
      obtain ⟨rfl, rfl⟩ := ok
      rcases compileArg_shape hArg with ⟨_, rfl, _⟩ | ⟨y, _, rfl, _⟩
      · exact ⟨_, rfl, .erased⟩
      · exact ⟨_, rfl, .localGet y⟩

theorem compileDeclarationArguments_all_declArgInst {ctx : Fir.Wasm.Context}
    {target : Spec.Decl} {args : Array Spec.Arg}
    {code : List Instruction} {kinds : Array AbiKind}
    (ok : compileDeclarationArguments ctx target args = .ok (code, kinds)) :
    ∀ inst ∈ code, DeclArgInst inst := by
  unfold compileDeclarationArguments at ok
  by_cases hSize : args.size = target.params.size
  · simp only [bne_iff_ne, ne_eq, hSize, not_true_eq_false, ↓reduceIte] at ok
    rw [← Array.foldlM_toList] at ok
    have go : ∀ (pairs : List (Spec.Param × Spec.Arg))
        (accCode : List Instruction) (accKinds : Array AbiKind)
        (outCode : List Instruction) (outKinds : Array AbiKind),
        (∀ i ∈ accCode, DeclArgInst i) →
        pairs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
          let expected ← checkedDeclarationParamKind ctx.program target pair.fst
          let (argument, actual) ← compileDeclarationArgument ctx pair.fst pair.snd
          unless actual.leanCompatible expected do
            throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
          return (acc.1 ++ argument, acc.2.push actual)) (accCode, accKinds) =
          .ok (outCode, outKinds) →
        ∀ i ∈ outCode, DeclArgInst i := by
      intro pairs
      induction pairs with
      | nil =>
          intro accCode accKinds outCode outKinds hAcc hFold
          simp [pure, Except.pure] at hFold
          obtain ⟨rfl, rfl⟩ := hFold
          exact hAcc
      | cons pair rest ih =>
          intro accCode accKinds outCode outKinds hAcc hFold
          rw [List.foldlM_cons] at hFold
          obtain ⟨mid, hStep, hRest⟩ := bind_success hFold
          obtain ⟨expected, _, hStep⟩ := bind_success hStep
          obtain ⟨⟨argCode, actual⟩, hArg, hStep⟩ := bind_success hStep
          by_cases hCompat : actual.leanCompatible expected = true
          · simp only [hCompat, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hStep
            subst mid
            obtain ⟨inst, rfl, hInst⟩ := compileDeclarationArgument_shape hArg
            apply ih (accCode ++ [inst]) (accKinds.push actual) outCode outKinds _ hRest
            intro i hi
            rcases List.mem_append.mp hi with hL | hR
            · exact hAcc i hL
            · simp only [List.mem_singleton] at hR; subst i; exact hInst
          · simp [hCompat, throw, throwThe, MonadExceptOf.throw] at hStep
    exact go (target.params.zip args).toList [] #[] code kinds (by simp) ok
  · have hNe : (args.size != target.params.size) = true := by simp [hSize]
    simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at ok

/-- Lowering inversion for a nonempty internal direct call `let d := fap callee args; tail`. -/
theorem directCall_lowered {ctx : Fir.Wasm.Context} {d : LCNF.LetDecl .impure}
    {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {code : List Instruction}
    (value : d.value = .fap callee args)
    (nonempty : args.isEmpty = false)
    (compiled : compileCode ctx (.let d tail) = .ok code) :
    ∃ calleeDecl argCode argKinds restCode,
      ctx.program.findDecl? callee = some calleeDecl ∧
      compileDeclarationArguments ctx calleeDecl args = .ok (argCode, argKinds) ∧
      compileCode ctx tail = .ok restCode ∧
      code = argCode ++ [.call (.declaration callee), .localSet d.fvarId] ++ restCode := by
  obtain ⟨valCode, restCode, hVal, hRest, rfl⟩ := compileCode_let_inv compiled
  unfold compileLetValue at hVal
  rw [value] at hVal
  obtain ⟨resultKind, _, hVal⟩ := bind_success hVal
  cases hFind : ctx.program.findDecl? callee with
  | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hVal
  | some calleeDecl =>
      simp only [hFind, nonempty, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hVal
      obtain ⟨⟨argCode, argKinds⟩, hArgs, hVal⟩ := bind_success hVal
      simp only [pure, Except.pure, Except.ok.injEq] at hVal
      subst valCode
      refine ⟨calleeDecl, argCode, argKinds, restCode, rfl, hArgs, hRest, ?_⟩
      simp [List.append_assoc]

/-! ## 4. Tail-call invariance (`containsDirectSelfTailCall = false`) -/

private theorem containsDirectSelfTailCall_declArgs (fn : Fir.Wasm.Function)
    {xs rest : List Instruction} (hArgs : ∀ i ∈ xs, DeclArgInst i)
    (hRest : containsDirectSelfTailCall fn rest = false) :
    containsDirectSelfTailCall fn (xs ++ rest) = false := by
  induction xs with
  | nil => exact hRest
  | cons i is ih =>
      have hHead : DeclArgInst i := hArgs i (by simp)
      have hTail : containsDirectSelfTailCall fn (is ++ rest) = false :=
        ih (fun j hj => hArgs j (List.mem_cons_of_mem _ hj))
      cases hHead with
      | erased => simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using hTail
      | localGet y => simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using hTail

private theorem containsDirectSelfTailCall_operands_dc (fn : Fir.Wasm.Function)
    (raw : List Spec.Arg) {rest : List Instruction}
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

private theorem compileCaseChainWithM_eq_ok_ctor_has_ifElse
    {ctx : Fir.Wasm.Context} {discr : FVarId} {fb : List Instruction}
    (alts : List (LCNF.Alt .impure)) (out : List Instruction)
    (hCtor : ∃ i c, .ctorAlt i c ∈ alts)
    (hChain : compileCaseChainWithM (compileCodeCore ctx)
      (caseDiscriminatorMode ctx discr) discr alts fb = some (.ok out)) :
    ∃ a b, Instruction.ifElse a b ∈ out := by
  induction alts generalizing out with
  | nil => obtain ⟨_, _, h⟩ := hCtor; cases h
  | cons a as ih =>
      obtain ⟨i0, c0, hM⟩ := hCtor
      cases a with
      | default _ =>
          rw [compileCaseChainWithM.eq_def] at hChain
          rcases List.mem_cons.mp hM with hEq' | hTail
          · cases hEq'
          · exact ih out ⟨i0, c0, hTail⟩ hChain
      | alt _ _ _ h => nomatch h
      | ctorAlt info' code' =>
          rw [compileCaseChainWithM.eq_def] at hChain
          dsimp only at hChain
          by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx discr) info' = true
          · simp only [hFit, ↓reduceIte] at hChain
            cases h1 : compileCodeCore ctx code' with
            | none =>
                rw [h1] at hChain
                simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
            | some r1 =>
                cases r1 with
                | error _ =>
                    rw [h1] at hChain
                    simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                    cases hChain
                | ok thenB =>
                    rw [h1] at hChain
                    cases h2 : compileCaseChainWithM (compileCodeCore ctx)
                        (caseDiscriminatorMode ctx discr) discr as fb with
                    | none =>
                        rw [h2] at hChain
                        simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                    | some r2 =>
                        cases r2 with
                        | error _ =>
                            rw [h2] at hChain
                            simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                            cases hChain
                        | ok elseB =>
                            rw [h2] at hChain
                            simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont,
                              ExceptT.mk, pure, ExceptT.pure] at hChain
                            have hOut := Except.ok.inj (Option.some.inj hChain)
                            rw [← hOut]
                            exact ⟨thenB, elseB, by simp⟩
          · simp [hFit, throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hChain
            cases hChain

private theorem notDirectReturn_not_localGet_ret {ctx : Fir.Wasm.Context}
    {x y : FVarId} {tail : Spec.Code} {restCode : List Instruction}
    (hNot : NotDirectReturn x tail)
    (hComp : compileCode ctx tail = .ok restCode)
    (hSame : y.name = x.name) :
    restCode ≠ [.localGet y, .ret] := by
  intro hEq
  cases hNot with
  | otherReturn ne =>
      have hRet := return_compiled hComp
      rw [hEq] at hRet
      cases hRet
      exact ne hSame
  | @letBind d _ =>
      obtain ⟨valCode, kCode, _, _, hCode⟩ := compileCode_let_inv hComp
      rw [hEq] at hCode
      have hMem : Instruction.localSet d.fvarId ∈ ([.localGet y, .ret] : List Instruction) := by
        rw [hCode]; simp
      simp at hMem
  | inc =>
      obtain ⟨kCode, _, hCode⟩ := compileCode_inc_nonPersistent_inv hComp
      rw [hEq] at hCode
      cases hCode
  | dec =>
      obtain ⟨kCode, _, hCode⟩ := compileCode_dec_nonPersistent_inv hComp
      rw [hEq] at hCode
      cases hCode
  | @cases cs hasCtor =>
      have hCore := finishCompileResult_eq_ok_iff.mp hComp
      rw [compileCodeCore.eq_def] at hCore
      simp only at hCore
      cases hFb : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
      | none => rw [hFb] at hCore; cases hCore
      | some fbRes =>
          cases fbRes with
          | error _ => rw [hFb] at hCore; cases hCore
          | ok fb =>
              rw [hFb] at hCore
              obtain ⟨a, b, hIf⟩ := compileCaseChainWithM_eq_ok_ctor_has_ifElse
                cs.alts.toList restCode hasCtor hCore
              rw [hEq] at hIf
              simp at hIf

private theorem containsDirectSelfTailCall_cases_chain (fn : Fir.Wasm.Function)
    {ctx : Fir.Wasm.Context} {discr : FVarId} {alts : List (LCNF.Alt .impure)}
    {fb out : List Instruction}
    (hFb : containsDirectSelfTailCall fn fb = false)
    (hAlts : ∀ info c, .ctorAlt info c ∈ alts → ∀ code, compileCode ctx c = .ok code →
      containsDirectSelfTailCall fn code = false)
    (hChain : compileCaseChainWithM (compileCodeCore ctx)
      (caseDiscriminatorMode ctx discr) discr alts fb = some (.ok out)) :
    containsDirectSelfTailCall fn out = false := by
  induction alts generalizing out with
  | nil =>
      rw [compileCaseChainWithM.eq_def] at hChain
      simp [pure, ExceptT.pure, ExceptT.mk] at hChain
      cases hChain; exact hFb
  | cons a as ih =>
      cases a with
      | default _ =>
          rw [compileCaseChainWithM.eq_def] at hChain
          exact ih (fun i c hm => hAlts i c (List.mem_cons_of_mem _ hm)) hChain
      | alt _ _ _ h => nomatch h
      | ctorAlt info c =>
          rw [compileCaseChainWithM.eq_def] at hChain
          dsimp only at hChain
          by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx discr) info = true
          · simp only [hFit, ↓reduceIte] at hChain
            cases h1 : compileCodeCore ctx c with
            | none =>
                rw [h1] at hChain
                simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
            | some r1 =>
                cases r1 with
                | error _ =>
                    rw [h1] at hChain
                    simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                    cases hChain
                | ok thenB =>
                    rw [h1] at hChain
                    cases h2 : compileCaseChainWithM (compileCodeCore ctx)
                        (caseDiscriminatorMode ctx discr) discr as fb with
                    | none =>
                        rw [h2] at hChain
                        simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                    | some r2 =>
                        cases r2 with
                        | error _ =>
                            rw [h2] at hChain
                            simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                            cases hChain
                        | ok elseB =>
                            rw [h2] at hChain
                            simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont,
                              ExceptT.mk, pure, ExceptT.pure] at hChain
                            have hOut := Except.ok.inj (Option.some.inj hChain)
                            subst out
                            have hThen := hAlts info c (by simp) thenB (finishCompileResult_eq_ok_iff.mpr h1)
                            have hElse := ih (fun i' c' hm => hAlts i' c' (List.mem_cons_of_mem _ hm)) h2
                            cases hMode : caseDiscriminatorMode ctx discr <;>
                              simp [caseTagTest, caseTagEq, containsDirectSelfTailCall,
                                instructionContainsDirectSelfTailCall, hThen, hElse]
          · simp [hFit, throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hChain
            cases hChain

section SelfTail
variable {program : ImpureProgram} (fn : Fir.Wasm.Function)

mutual

private theorem directCallBody_no_selfTail :
    ∀ {body : Spec.Code}, DirectCallBody program fn.name body →
      ∀ {ctx : Fir.Wasm.Context} {code : List Instruction},
        compileCode ctx body = .ok code → containsDirectSelfTailCall fn code = false
  | _, .done _, _, _, ok => by rw [return_compiled ok]; rfl
  | _, .literal (lit := lit) rhs scalar rest, _, _, ok => by
      obtain ⟨value, restC, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨k, _, _, rfl⟩ := literal_compiled rhs head
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          simpa [compileLiteral, containsDirectSelfTailCall,
            instructionContainsDirectSelfTailCall] using directCallBody_no_selfTail rest last
  | _, .enumCtor rhs _ _ _ rest, _, _, ok => by
      obtain ⟨value, restC, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨_, rfl⟩ := enum_compiled rhs head
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        directCallBody_no_selfTail rest last
  | _, .refCtor rhs _ rest, _, _, ok => by
      obtain ⟨value, restC, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨kinds, result, rfl, _⟩ := compiled_constructor rhs head
      rw [List.append_assoc, List.append_assoc, Array.toList_map]
      exact containsDirectSelfTailCall_operands_dc fn _ (by
        simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
          directCallBody_no_selfTail rest last)
  | _, .read kind rest, _, _, ok => by
      obtain ⟨value, restC, head, last, rfl⟩ := compileCode_let_inv ok
      obtain ⟨_, _, _, rfl⟩ := kind.lower head
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        directCallBody_no_selfTail rest last
  | _, .inc rest, _, _, ok => by
      obtain ⟨restC, last, rfl⟩ := compileCode_inc_nonPersistent_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        directCallBody_no_selfTail rest last
  | _, .dec rest, _, _, ok => by
      obtain ⟨restC, last, rfl⟩ := compileCode_dec_nonPersistent_inv ok
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        directCallBody_no_selfTail rest last
  | _, .persistent skip rest, _, _, ok => by
      rw [Elided.lower skip] at ok
      exact directCallBody_no_selfTail rest ok
  | _, .directCall (d := d) value nonempty _ _ _ _ notSelfTail rest, _, _, ok => by
      obtain ⟨calleeDecl, argCode, argKinds, restCode, _, hArgs, hRest, rfl⟩ :=
        directCall_lowered value nonempty ok
      rw [List.append_assoc]
      apply containsDirectSelfTailCall_declArgs fn (compileDeclarationArguments_all_declArgInst hArgs)
      have hTailNo : containsDirectSelfTailCall fn restCode = false :=
        directCallBody_no_selfTail rest hRest
      cases restCode with
      | nil => simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
      | cons i1 rs1 =>
          cases rs1 with
          | nil =>
              simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] at hTailNo ⊢
              exact hTailNo
          | cons i2 rs2 =>
              cases i1 with
              | localGet y =>
                  cases i2 with
                  | ret =>
                      cases rs2 with
                      | nil =>
                          simp only [List.cons_append, List.nil_append, containsDirectSelfTailCall,
                            Bool.and_eq_false_iff]
                          rcases notSelfTail with hNe | hNotRet
                          · left; left; exact beq_eq_false_iff_ne.mpr hNe
                          · by_cases hSame : d.fvarId.name = y.name
                            · exact False.elim (notDirectReturn_not_localGet_ret hNotRet hRest hSame.symm rfl)
                            · left; right
                              change (d.fvarId.name == y.name) = false
                              exact beq_eq_false_iff_ne.mpr hSame
                      | cons i3 rs3 =>
                          simp only [List.cons_append, List.nil_append, containsDirectSelfTailCall,
                            instructionContainsDirectSelfTailCall, Bool.false_or] at hTailNo ⊢
                          exact hTailNo
                  | _ =>
                      simp only [List.cons_append, List.nil_append, containsDirectSelfTailCall,
                        instructionContainsDirectSelfTailCall, Bool.false_or] at hTailNo ⊢
                      exact hTailNo
              | _ =>
                  simp only [List.cons_append, List.nil_append, containsDirectSelfTailCall,
                    instructionContainsDirectSelfTailCall, Bool.false_or] at hTailNo ⊢
                  exact hTailNo
  | _, .cases (cs := cs) altsOk, ctx, code, ok => by
      have hCore := finishCompileResult_eq_ok_iff.mp ok
      rw [compileCodeCore.eq_def] at hCore
      simp only at hCore
      cases hFb : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
      | none => rw [hFb] at hCore; cases hCore
      | some fbRes =>
          cases fbRes with
          | error _ => rw [hFb] at hCore; cases hCore
          | ok fb =>
              rw [hFb] at hCore
              have hFbNo : containsDirectSelfTailCall fn fb = false := by
                unfold compileCaseFallbackWithM at hFb
                cases hFind : cs.alts.toList.find? isDefaultAlt with
                | none =>
                    rw [hFind] at hFb
                    simp [pure, ExceptT.pure, ExceptT.mk] at hFb
                    cases hFb; rfl
                | some a =>
                    rw [hFind] at hFb
                    cases a with
                    | ctorAlt _ _ =>
                        simp [pure, ExceptT.pure, ExceptT.mk] at hFb
                        cases hFb; rfl
                    | alt _ _ _ h => nomatch h
                    | default c =>
                        have hMem : LCNF.Alt.default c ∈ cs.alts.toList := List.mem_of_find?_eq_some hFind
                        exact directCallAlt_no_selfTail (altsOk (.default c) hMem)
                          (finishCompileResult_eq_ok_iff.mpr hFb)
              exact containsDirectSelfTailCall_cases_chain fn hFbNo
                (fun info c hm code' hc' => directCallAlt_no_selfTail (altsOk (.ctorAlt info c) hm) hc')
                hCore

private theorem directCallAlt_no_selfTail :
    ∀ {alt : LCNF.Alt .impure}, DirectCallAlt program fn.name alt →
      ∀ {ctx : Fir.Wasm.Context} {code : List Instruction},
        compileCode ctx alt.getCode = .ok code → containsDirectSelfTailCall fn code = false
  | _, .ctor hB, _, _, ok => directCallBody_no_selfTail hB ok
  | _, .default hB, _, _, ok => directCallBody_no_selfTail hB ok

end

end SelfTail

theorem DirectCallBody.unchanged {program : ImpureProgram} {ctx : Fir.Wasm.Context}
    {fn : Fir.Wasm.Function} {body : Spec.Code}
    (hBody : DirectCallBody program fn.name body)
    (compiled : compileCode ctx body = .ok fn.body) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
  simp only [Fir.Wasm.Emit.TailCall.rewriteFunction,
    directCallBody_no_selfTail fn hBody compiled, Bool.not_false, ↓reduceIte]

/-! ## 5. Runtime operations and concrete host resolution (including `getTag`) -/

/-- Runtime operations that can be emitted by any `DirectCallBody` (all
`BalancedRCRuntimeOp` operations plus `getTag` for object-tag cases). -/
inductive DirectCallRuntimeOp : RuntimeOp → Prop where
  | balanced {op : RuntimeOp} (h : BalancedRCRuntimeOp op) : DirectCallRuntimeOp op
  | getTag : DirectCallRuntimeOp .getTag

def onlyDirectCallRuntime : List Instruction → Prop
  | [] => True
  | .call (.runtime op) :: rest => DirectCallRuntimeOp op ∧ onlyDirectCallRuntime rest
  | .block _ body :: rest => onlyDirectCallRuntime body ∧ onlyDirectCallRuntime rest
  | .loop _ body :: rest => onlyDirectCallRuntime body ∧ onlyDirectCallRuntime rest
  | .ifElse yes no :: rest =>
      onlyDirectCallRuntime yes ∧ onlyDirectCallRuntime no ∧ onlyDirectCallRuntime rest
  | _ :: rest => onlyDirectCallRuntime rest
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals omega

private theorem onlyDirectCallRuntime_declArgs {xs rest : List Instruction}
    (hArgs : ∀ i ∈ xs, DeclArgInst i) (hRest : onlyDirectCallRuntime rest) :
    onlyDirectCallRuntime (xs ++ rest) := by
  induction xs with
  | nil => exact hRest
  | cons i is ih =>
      have hHead := hArgs i (by simp)
      have hTail := ih (fun j hj => hArgs j (List.mem_cons_of_mem _ hj))
      cases hHead <;> simpa [onlyDirectCallRuntime] using hTail

private theorem onlyDirectCallRuntime_operands (raw : List Spec.Arg)
    {rest : List Instruction} (hb : onlyDirectCallRuntime rest) :
    onlyDirectCallRuntime (raw.map operand ++ rest) := by
  induction raw with
  | nil => exact hb
  | cons arg args ih =>
      cases arg with
      | erased => simp only [List.map_cons, operand, List.cons_append, onlyDirectCallRuntime]; exact ih
      | fvar y => simp only [List.map_cons, operand, List.cons_append, onlyDirectCallRuntime]; exact ih
      | type _ hTy => nomatch hTy

private def DirectCallRuntimeState (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  ∀ op ∈ state.1, DirectCallRuntimeOp op

private theorem onlyDirectCallRuntime_fold_good (code : List Instruction)
    (allowed : onlyDirectCallRuntime code)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (good : DirectCallRuntimeState state) :
    DirectCallRuntimeState (code.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) := by
  cases code with
  | nil => simpa using good
  | cons instruction rest =>
      have restAllowed : onlyDirectCallRuntime rest := by
        cases instruction with
        | call target => cases target <;> simp_all [onlyDirectCallRuntime]
        | _ => simp_all [onlyDirectCallRuntime]
      have afterHead : DirectCallRuntimeState
          (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state instruction) := by
        cases instruction with
        | call target =>
            cases target with
            | runtime op =>
                simp [onlyDirectCallRuntime] at allowed
                have opAllowed : DirectCallRuntimeOp op := allowed.1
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
            simp [onlyDirectCallRuntime] at allowed
            exact onlyDirectCallRuntime_fold_good body allowed.1 state good
        | loop _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyDirectCallRuntime] at allowed
            exact onlyDirectCallRuntime_fold_good body allowed.1 state good
        | ifElse yes no =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyDirectCallRuntime] at allowed
            have first := onlyDirectCallRuntime_fold_good yes allowed.1 state good
            exact onlyDirectCallRuntime_fold_good no allowed.2.1 _ first
        | _ => simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
      exact onlyDirectCallRuntime_fold_good rest restAllowed _ afterHead
termination_by sizeOf code
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals omega

private theorem collectRuntimeOps_directCall_good {functions : Array Fir.Wasm.Function}
    (goodFunctions : ∀ fn ∈ functions, onlyDirectCallRuntime fn.body) :
    ∀ op ∈ Fir.Wasm.collectRuntimeOps functions, DirectCallRuntimeOp op := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  rw [← Array.foldl_toList]
  let state0 : Array RuntimeOp × Std.HashSet RuntimeOp :=
    (#[], Std.HashSet.emptyWithCapacity functions.size)
  have stateGood : DirectCallRuntimeState state0 := by
    intro op member; simp [state0] at member
  have go : ∀ rows : List Fir.Wasm.Function,
      (∀ fn ∈ rows, onlyDirectCallRuntime fn.body) →
      ∀ state, DirectCallRuntimeState state →
        DirectCallRuntimeState (rows.foldl (fun state fn =>
          fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) state) := by
    intro rows
    induction rows with
    | nil => intro _ state good; simpa using good
    | cons fn rest ih =>
        intro permitted state good
        have bodyGood := onlyDirectCallRuntime_fold_good fn.body
          (permitted fn (by simp)) state good
        exact ih (fun other member => permitted other (List.mem_cons_of_mem _ member)) _ bodyGood
  have finalGood := go functions.toList (fun fn member => goodFunctions fn
    (Array.mem_toList_iff.mp member)) state0 stateGood
  simpa [state0, DirectCallRuntimeState, Array.foldl_toList] using finalGood

private theorem check_let_tail_dc {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    (checked : Spec.Check.code g (.let d tail) = .ok ()) :
    ∃ t g', ImpureType.ofExpr? d.type = some t ∧
      Spec.Check.letDecl g t d.value = .ok () ∧ Spec.Check.code g' tail = .ok () := by
  unfold Spec.Check.code at checked
  cases type : ImpureType.ofExpr? d.type with
  | none => simp [Spec.Check.classify, type, bind, Except.bind] at checked
  | some t =>
      have classified : Spec.Check.classify d.type = .ok t := by simp [Spec.Check.classify, type]
      rw [classified] at checked
      cases head : Spec.Check.letDecl g t d.value with
      | error _ => simp [head, bind, Except.bind] at checked
      | ok _ =>
          simp only [head, bind, Except.bind] at checked
          exact ⟨t, _, rfl, head, checked⟩

private theorem check_sproj_not_usize_dc {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {i off : Nat} {x : FVarId} {ty : ScalarType}
    (rhs : d.value = .sproj i off x)
    (head : Spec.Check.letDecl g (.scalar ty) d.value = .ok ()) : ty ≠ .usize := by
  intro equal; subst ty
  unfold Spec.Check.letDecl at head; rw [rhs] at head
  have different : (ImpureType.scalar ScalarType.usize !=
      ImpureType.scalar ScalarType.usize) = false := by decide
  cases heap : g.heap x <;>
    simp [heap, different, Spec.Check.requireThat, bind, Except.bind] at head

private theorem check_inc_tail_dc {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {tail : Spec.Code}
    (checked : Spec.Check.code g (.inc x amount check persistent tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_dec_tail_dc {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {known : Option Nat} {tail : Spec.Code}
    (checked : Spec.Check.code g (.dec x amount check persistent known tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  cases known with
  | none => exact checked
  | some _ => obtain ⟨_, _, checked⟩ := validator_bind_ok checked; exact checked

theorem check_cases_alts_dc {g : Spec.Check.Context} {cs : LCNF.Cases .impure}
    (checked : Spec.Check.code g (.cases cs) = .ok ()) :
    Spec.Check.normalized g cs.alts.toList = true ∧
    ∀ alt ∈ cs.alts.toList, ∃ g', Spec.Check.code g' alt.getCode = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, hNorm, checked⟩ := validator_bind_ok checked
  have normTrue : Spec.Check.normalized g cs.alts.toList = true := by
    unfold Spec.Check.requireThat at hNorm
    split at hNorm <;> simp_all
  refine ⟨normTrue, ?_⟩
  have go : ∀ (fb : Option Nat) (alts : List (LCNF.Alt .impure)),
      Spec.Check.alternatives g cs.discr fb alts = .ok () →
      ∀ alt ∈ alts, ∃ g', Spec.Check.code g' alt.getCode = .ok () := by
    intro fb alts
    induction alts generalizing fb with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
        intro hC alt hM
        cases a with
        | default c =>
            unfold Spec.Check.alternatives at hC
            obtain ⟨_, hHead, hTail⟩ := validator_bind_ok hC
            rcases List.mem_cons.mp hM with rfl | hT
            · exact ⟨_, hHead⟩
            · exact ih fb hTail alt hT
        | ctorAlt info c =>
            unfold Spec.Check.alternatives at hC
            obtain ⟨_, hHead, hTail⟩ := validator_bind_ok hC
            rcases List.mem_cons.mp hM with rfl | hT
            · exact ⟨g.branch cs.discr info.cidx info.isRef, hHead⟩
            · exact ih _ hTail alt hT
        | alt _ _ _ h => nomatch h
  exact go none cs.alts.toList checked

private theorem onlyDirectCallRuntime_cases_chain
    {ctx : Fir.Wasm.Context} {discr : FVarId} {alts : List (LCNF.Alt .impure)}
    {fb out : List Instruction}
    (hFb : onlyDirectCallRuntime fb)
    (hAlts : ∀ info c, .ctorAlt info c ∈ alts → ∀ code, compileCode ctx c = .ok code →
      onlyDirectCallRuntime code)
    (hChain : compileCaseChainWithM (compileCodeCore ctx)
      (caseDiscriminatorMode ctx discr) discr alts fb = some (.ok out)) :
    onlyDirectCallRuntime out := by
  induction alts generalizing out with
  | nil =>
      rw [compileCaseChainWithM.eq_def] at hChain
      simp [pure, ExceptT.pure, ExceptT.mk] at hChain
      cases hChain; exact hFb
  | cons a as ih =>
      cases a with
      | default _ =>
          rw [compileCaseChainWithM.eq_def] at hChain
          exact ih (fun i c hm => hAlts i c (List.mem_cons_of_mem _ hm)) hChain
      | alt _ _ _ h => nomatch h
      | ctorAlt info c =>
          rw [compileCaseChainWithM.eq_def] at hChain
          dsimp only at hChain
          by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx discr) info = true
          · simp only [hFit, ↓reduceIte] at hChain
            cases h1 : compileCodeCore ctx c with
            | none =>
                rw [h1] at hChain
                simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
            | some r1 =>
                cases r1 with
                | error _ =>
                    rw [h1] at hChain
                    simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                    cases hChain
                | ok thenB =>
                    rw [h1] at hChain
                    cases h2 : compileCaseChainWithM (compileCodeCore ctx)
                        (caseDiscriminatorMode ctx discr) discr as fb with
                    | none =>
                        rw [h2] at hChain
                        simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                    | some r2 =>
                        cases r2 with
                        | error _ =>
                            rw [h2] at hChain
                            simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                            cases hChain
                        | ok elseB =>
                            rw [h2] at hChain
                            simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont,
                              ExceptT.mk, pure, ExceptT.pure] at hChain
                            have hOut := Except.ok.inj (Option.some.inj hChain)
                            subst out
                            have hThen := hAlts info c (by simp) thenB (finishCompileResult_eq_ok_iff.mpr h1)
                            have hElse := ih (fun i' c' hm => hAlts i' c' (List.mem_cons_of_mem _ hm)) h2
                            cases hMode : caseDiscriminatorMode ctx discr <;>
                              simp [caseTagTest, caseTagEq, onlyDirectCallRuntime,
                                DirectCallRuntimeOp.getTag, hThen, hElse]
          · simp [hFit, throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hChain
            cases hChain

mutual

theorem DirectCallBody.only_runtime_ops {program : ImpureProgram} {selfName : Name} :
    ∀ {body : Spec.Code}, DirectCallBody program selfName body →
      ∀ {g : Spec.Check.Context} {ctx : Fir.Wasm.Context} {code : List Instruction},
        Spec.Check.code g body = .ok () →
        compileCode ctx body = .ok code →
        onlyDirectCallRuntime code
  | _, .done _, _, _, _, _, compiled => by
      rw [return_compiled compiled]; simp [onlyDirectCallRuntime]
  | _, .literal (lit := lit) rhs scalar rest, _, _, _, checked, compiled => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨kind, _, _, valueEq⟩ := literal_compiled rhs valueCompiled
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          rw [bodyEq, valueEq]
          simpa [onlyDirectCallRuntime, compileLiteral] using
            DirectCallBody.only_runtime_ops rest tailChecked restCompiled
  | _, .enumCtor rhs _ _ _ rest, _, _, _, checked, compiled => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨kind, constructorCode⟩ := enum_compiled rhs valueCompiled
      rw [bodyEq, constructorCode]
      simp [onlyDirectCallRuntime, DirectCallRuntimeOp.balanced, BalancedRCRuntimeOp.allocCtor,
        DirectCallBody.only_runtime_ops rest tailChecked restCompiled]
  | _, .refCtor (info := info) (raw := raw) rhs _ rest, _, _, _, checked, compiled => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨kinds, result, valueEq, _⟩ := compiled_constructor rhs valueCompiled
      rw [bodyEq, valueEq, List.append_assoc, List.append_assoc, Array.toList_map]
      apply onlyDirectCallRuntime_operands raw.toList
      simp only [List.cons_append, List.nil_append, onlyDirectCallRuntime]
      exact ⟨.balanced (.allocCtor info kinds result),
        DirectCallBody.only_runtime_ops rest tailChecked restCompiled⟩
  | _, .read kind rest, _, _, _, checked, compiled => by
      obtain ⟨checkedTy, _, typeFromCheck, headChecked, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      have restAllowed := DirectCallBody.only_runtime_ops rest tailChecked restCompiled
      cases kind with
      | object i x rhs kept =>
          obtain ⟨kResult, valueEq⟩ := projection_compiled rhs valueCompiled
          rw [bodyEq, valueEq]
          simp [onlyDirectCallRuntime, restAllowed, DirectCallRuntimeOp.balanced,
            BalancedRCRuntimeOp.objectProj]
      | usize i x rhs =>
          rw [bodyEq, usize_compiled rhs valueCompiled]
          simp [onlyDirectCallRuntime, restAllowed, DirectCallRuntimeOp.balanced,
            BalancedRCRuntimeOp.usizeProj]
      | scalar i off x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          have sameTy : checkedTy = .scalar scalarTy :=
            Option.some.inj (typeFromCheck.symm.trans scalarType)
          subst checkedTy
          have notUSize : scalarTy ≠ .usize := check_sproj_not_usize_dc rhs headChecked
          rw [bodyEq, scalar_compiled rhs scalarType valueCompiled]
          have laneNotUSize : (scalarKind scalarTy).abiKind ≠ .usize := by
            cases scalarTy <;> first | exact False.elim (notUSize rfl) | simp [scalarKind, BoxedScalarKind.abiKind]
          simp [onlyDirectCallRuntime, restAllowed, DirectCallRuntimeOp.balanced,
            BalancedRCRuntimeOp.scalarProj, laneNotUSize]
      | unbox x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          rw [bodyEq, unbox_compiled rhs scalarType valueCompiled]
          simp [onlyDirectCallRuntime, restAllowed, DirectCallRuntimeOp.balanced,
            BalancedRCRuntimeOp.unbox]
      | shared x rhs =>
          rw [bodyEq, shared_compiled rhs valueCompiled]
          simp [onlyDirectCallRuntime, restAllowed, DirectCallRuntimeOp.balanced,
            BalancedRCRuntimeOp.shared]
  | _, .inc rest, _, _, _, checked, compiled => by
      have tailChecked := check_inc_tail_dc checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_inc_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyDirectCallRuntime, DirectCallRuntimeOp.balanced, BalancedRCRuntimeOp.inc,
        DirectCallBody.only_runtime_ops rest tailChecked restCompiled]
  | _, .dec rest, _, _, _, checked, compiled => by
      have tailChecked := check_dec_tail_dc checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_dec_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyDirectCallRuntime, DirectCallRuntimeOp.balanced, BalancedRCRuntimeOp.dec,
        DirectCallBody.only_runtime_ops rest tailChecked restCompiled]
  | _, .persistent (tail := tail') skip rest, g, _, _, checked, compiled => by
      have tailChecked : Spec.Check.code g tail' = .ok () := by
        cases skip with
        | inc => exact check_inc_tail_dc checked
        | dec => exact check_dec_tail_dc checked
      rw [Elided.lower skip] at compiled
      exact DirectCallBody.only_runtime_ops rest tailChecked compiled
  | _, .directCall value nonempty _ _ _ _ _ rest, _, _, _, checked, compiled => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨calleeDecl, argCode, argKinds, restCode, _, hArgs, hRest, rfl⟩ :=
        directCall_lowered value nonempty compiled
      rw [List.append_assoc]
      apply onlyDirectCallRuntime_declArgs (compileDeclarationArguments_all_declArgInst hArgs)
      simp only [List.cons_append, List.nil_append, onlyDirectCallRuntime]
      exact DirectCallBody.only_runtime_ops rest tailChecked hRest
  | _, .cases (cs := cs) altsOk, g, ctx, code, checked, compiled => by
      obtain ⟨_, hAltsCheck⟩ := check_cases_alts_dc checked
      have hCore := finishCompileResult_eq_ok_iff.mp compiled
      rw [compileCodeCore.eq_def] at hCore
      simp only at hCore
      cases hFb : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
      | none => rw [hFb] at hCore; cases hCore
      | some fbRes =>
          cases fbRes with
          | error _ => rw [hFb] at hCore; cases hCore
          | ok fb =>
              rw [hFb] at hCore
              have hFbOk : onlyDirectCallRuntime fb := by
                unfold compileCaseFallbackWithM at hFb
                cases hFind : cs.alts.toList.find? isDefaultAlt with
                | none =>
                    rw [hFind] at hFb
                    simp [pure, ExceptT.pure, ExceptT.mk] at hFb
                    cases hFb; simp [onlyDirectCallRuntime]
                | some a =>
                    rw [hFind] at hFb
                    cases a with
                    | ctorAlt _ _ =>
                        simp [pure, ExceptT.pure, ExceptT.mk] at hFb
                        cases hFb; simp [onlyDirectCallRuntime]
                    | alt _ _ _ h => nomatch h
                    | default c =>
                        have hMem : LCNF.Alt.default c ∈ cs.alts.toList := List.mem_of_find?_eq_some hFind
                        obtain ⟨g', hG'⟩ := hAltsCheck (.default c) hMem
                        exact DirectCallAlt.only_runtime_ops (altsOk (.default c) hMem)
                          hG' (finishCompileResult_eq_ok_iff.mpr hFb)
              exact onlyDirectCallRuntime_cases_chain hFbOk
                (fun info c hm code' hc' => by
                  obtain ⟨g', hG'⟩ := hAltsCheck (.ctorAlt info c) hm
                  exact DirectCallAlt.only_runtime_ops (altsOk (.ctorAlt info c) hm) hG' hc')
                hCore

private theorem DirectCallAlt.only_runtime_ops {program : ImpureProgram} {selfName : Name} :
    ∀ {alt : LCNF.Alt .impure}, DirectCallAlt program selfName alt →
      ∀ {g : Spec.Check.Context} {ctx : Fir.Wasm.Context} {code : List Instruction},
        Spec.Check.code g alt.getCode = .ok () →
        compileCode ctx alt.getCode = .ok code →
        onlyDirectCallRuntime code
  | _, .ctor hB, _, _, _, hC, hComp => DirectCallBody.only_runtime_ops hB hC hComp
  | _, .default hB, _, _, _, hC, hComp => DirectCallBody.only_runtime_ops hB hC hComp

end

private theorem DirectCallRuntimeOp.concrete_resolves {operation : RuntimeOp}
    (allowed : DirectCallRuntimeOp operation) (wellFormed : operation.abiWellFormed = true) :
    ConcreteRuntimeImportResolves operation := by
  cases allowed with
  | balanced h => exact BalancedRCRuntimeOp.concrete_resolves h wellFormed
  | getTag =>
      refine ⟨FirTalos.Concrete.getTagFn, rfl, ?_, ?_⟩ <;> rfl

theorem DirectCallProgram.resolved_hosts {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : DirectCallProgram mod)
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
  have noOp : route lowered entries = .ok lowered := route_empty_dc loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  have checked := (accepted_start accepted).1
  have rows := lower_functions_of_success fragment.applicationFree sourceLowered
  have rowsList : List.filterMapM
      (lowerDecl mod.program (cachedDeclarationNames mod.program)) mod.program.decls.toList =
      .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  have goodFunctions : ∀ fn ∈ source.functions, onlyDirectCallRuntime fn.body := by
    intro fn fnMember
    obtain ⟨d, declMember, result⟩ := filterMapM_source_of_mem rowsList (by simpa using fnMember)
    have declarationMember : d ∈ mod.program.decls := Array.mem_toList_iff.mp declMember
    rcases fragment d declarationMember with ⟨_, _, code, isCode, hBody⟩ | ⟨_, isExtern⟩
    · have typed := (Spec.checkModule_sound checked).typed.declarations d declarationMember
      obtain ⟨ty, g, _typeEq, _params, typedCode⟩ := typed
      rw [isCode] at typedCode
      have names := (Spec.checkModule_sound checked).typed.names
      have found := findDecl_of_nameUnique_mem names declarationMember rfl
      have unique := checkedModule_declarationParams_nodup checked found
      obtain ⟨_order, compiled⟩ := regular_lower unique isCode result
      exact hBody.only_runtime_ops typedCode compiled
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
    exact (collectRuntimeOps_directCall_good goodFunctions operation inSource).concrete_resolves
      wellFormed
  exact FirTalos.Concrete.resolveHosts_ok_of_validated art.artifact.symbolic validated runtimeHosts

/-! ## 6. Whole-module internal function lookup table (`InternalFuncEntry`) -/

/-- Exact symbolic validation context for one function in a symbolic module. -/
def fnCheckContext (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function) : Fir.Wasm.CheckContext :=
  Fir.Wasm.validationContext source.checkIndex source fn

/-- Resolved compilation record for one internal `.code` declaration in a
compiled `DirectCallProgram`. -/
structure InternalFuncEntry (mod : Spec.Module) (art : HostedArtifact)
    (d : Spec.Decl) (body : Spec.Code) where
  idx : Nat
  fnSym : Fir.Wasm.Function
  fWasm : Wasm.Function
  calleeProg : Wasm.Program
  nameEq : fnSym.name = d.name
  symAt : art.symbolic.functions[idx]? = some fnSym
  findIdx : art.symbolic.functions.findIdx? (·.name == d.name) = some idx
  noImport : findImportTarget? art.symbolic (.declaration d.name) = none
  callId : callIndex? art.symbolic (.declaration d.name) = some (art.symbolic.imports.size + idx)
  noWasmImport : art.adapted.wasmModule.imports[art.symbolic.imports.size + idx]? = none
  funcAt : art.adapted.wasmModule.funcs[idx]? = some fWasm
  lowered : lowerDecl mod.program #[] d = .ok (some fnSym)
  adaptedFn : FirTalos.function art.symbolic fnSym = .ok fWasm
  compiled : compileCode (entryContext mod fnSym #[] none) body = .ok fnSym.body
  emitted : instructions art.symbolic fnSym [] fnSym.body = .ok calleeProg
  bodyEq : fWasm.body = calleeProg ++ functionTerminal art.symbolic fnSym
  paramOrder : fnSym.params.toList.map Prod.fst = d.params.toList.map (·.fvarId)
  numParams : fWasm.numParams = d.params.size
  resultsLen : fWasm.results.length = 1
  validated : ∃ flow, checkInstructions (fnCheckContext art.symbolic fnSym) (some []) fnSym.body = .ok flow

private theorem foldl_rewrite_unchanged (fns : Array Fir.Wasm.Function)
    (hUnch : ∀ fn ∈ fns, (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn) :
    (fns.foldl (init := (#[], 0)) fun (acc, cnt) fn =>
      let (fn', r) := Fir.Wasm.Emit.TailCall.rewriteFunction fn
      (acc.push fn', cnt + r)).1 = fns := by
  rw [← Array.foldl_toList]
  have go : ∀ (xs : List Fir.Wasm.Function) (acc : Array Fir.Wasm.Function) (cnt : Nat),
      (∀ fn ∈ xs, (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn) →
      (xs.foldl (fun (p : Array Fir.Wasm.Function × Nat) fn =>
        let (fn', r) := Fir.Wasm.Emit.TailCall.rewriteFunction fn
        (p.1.push fn', p.2 + r)) (acc, cnt)).1 = acc ++ xs.toArray := by
    intro xs
    induction xs with
    | nil => intro acc cnt _; simp
    | cons x rest ih =>
        intro acc cnt hU
        rw [List.foldl_cons]
        have hx := hU x (by simp)
        dsimp only
        rw [hx]
        rw [ih (acc.push x) (cnt + (Fir.Wasm.Emit.TailCall.rewriteFunction x).2)
          (fun f hf => hU f (List.mem_cons_of_mem _ hf))]
        simp
  have hRes := go fns.toList #[] 0 (fun f hf => hUnch f (Array.mem_toList_iff.mp hf))
  simpa using hRes

private theorem filterMapM_loop_exists_some {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {acc ys : List β} {a : α}
    (hOk : List.filterMapM.loop f xs acc = .ok ys) (hMem : a ∈ xs) :
    ∃ ob, f a = .ok ob ∧ ∀ b, ob = some b → b ∈ ys := by
  induction xs generalizing acc ys with
  | nil => cases hMem
  | cons x rest ih =>
      unfold List.filterMapM.loop at hOk
      cases hX : f x with
      | error _ => simp [hX, Bind.bind, Except.bind] at hOk
      | ok ox =>
          simp only [hX, Bind.bind, Except.bind] at hOk
          rcases List.mem_cons.mp hMem with rfl | hTail
          · refine ⟨ox, hX, fun b hb => ?_⟩
            subst ox
            -- Show every element of `acc` survives into `ys`
            have hAccIn : ∀ (zs : List α) (ac out : List β),
                List.filterMapM.loop f zs ac = .ok out → ∀ u ∈ ac, u ∈ out := by
              intro zs
              induction zs with
              | nil =>
                  intro ac out hL u hu
                  simp only [List.filterMapM.loop, pure, Except.pure, Except.ok.injEq] at hL
                  subst out; exact List.mem_reverse.mpr hu
              | cons z zs' ihZ =>
                  intro ac out hL u hu
                  unfold List.filterMapM.loop at hL
                  cases hZ : f z with
                  | error _ => simp [hZ, Bind.bind, Except.bind] at hL
                  | ok oz =>
                      simp only [hZ, Bind.bind, Except.bind] at hL
                      cases oz with
                      | none => exact ihZ ac out hL u hu
                      | some w => exact ihZ (w :: ac) out hL u (List.mem_cons_of_mem _ hu)
            exact hAccIn rest (b :: acc) ys hOk b (by simp)
          · cases ox with
            | none => exact ih hOk hTail
            | some y => exact ih hOk hTail

private theorem filterMapM_exists_some {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {a : α}
    (hOk : xs.filterMapM f = .ok ys) (hMem : a ∈ xs) :
    ∃ ob, f a = .ok ob ∧ ∀ b, ob = some b → b ∈ ys :=
  filterMapM_loop_exists_some (by simpa [List.filterMapM] using hOk) hMem

private theorem filterMapM_loop_names_nodup {α β ε : Type} {f : α → Except ε (Option β)}
    (nameA : α → Name) (nameB : β → Name)
    (hPres : ∀ a b, f a = .ok (some b) → nameB b = nameA a)
    {xs : List α} {acc ys : List β}
    (hNd : (xs.map nameA).Nodup)
    (hAccNd : (acc.map nameB).Nodup)
    (hDisj : ∀ a ∈ xs, ∀ b ∈ acc, nameA a ≠ nameB b)
    (hOk : List.filterMapM.loop f xs acc = .ok ys) :
    (ys.map nameB).Nodup := by
  induction xs generalizing acc ys with
  | nil =>
      simp only [List.filterMapM.loop, pure, Except.pure, Except.ok.injEq] at hOk
      subst ys; rw [List.map_reverse]; exact List.nodup_reverse.mpr hAccNd
  | cons x rest ih =>
      have hNdC := List.nodup_cons.mp hNd
      unfold List.filterMapM.loop at hOk
      cases hX : f x with
      | error _ => simp [hX, Bind.bind, Except.bind] at hOk
      | ok ox =>
          simp only [hX, Bind.bind, Except.bind] at hOk
          cases ox with
          | none =>
              exact ih hNdC.2 hAccNd (fun a ha b hb => hDisj a (List.mem_cons_of_mem _ ha) b hb) hOk
          | some y =>
              have hNy : nameB y = nameA x := hPres x y hX
              have hAccNd' : ((y :: acc).map nameB).Nodup := by
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, hAccNd⟩
                intro hIn
                obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hIn
                exact hDisj x (by simp) b hb (hNy.symm.trans hEq.symm)
              have hDisj' : ∀ a ∈ rest, ∀ b ∈ y :: acc, nameA a ≠ nameB b := by
                intro a ha b hb
                rcases List.mem_cons.mp hb with rfl | hb'
                · intro hEq
                  exact hNdC.1 (List.mem_map.mpr ⟨a, ha, hEq.trans hNy⟩)
                · exact hDisj a (List.mem_cons_of_mem _ ha) b hb'
              exact ih hNdC.2 hAccNd' hDisj' hOk

private theorem filterMapM_names_nodup {α β ε : Type} {f : α → Except ε (Option β)}
    (nameA : α → Name) (nameB : β → Name)
    (hPres : ∀ a b, f a = .ok (some b) → nameB b = nameA a)
    {xs : List α} {ys : List β}
    (hNd : (xs.map nameA).Nodup) (hOk : xs.filterMapM f = .ok ys) :
    (ys.map nameB).Nodup :=
  filterMapM_loop_names_nodup nameA nameB hPres hNd (by simp)
    (fun _ _ _ h => False.elim (List.not_mem_nil h))
    (by unfold List.filterMapM at hOk; exact hOk)

private theorem lowerDecl_code_isSome {program : ImpureProgram} {caches : Array Name}
    {d : Spec.Decl} {body : Spec.Code} {ob : Option Fir.Wasm.Function}
    (isCode : d.value = .code body) (hOk : lowerDecl program caches d = .ok ob) :
    ∃ fn, ob = some fn ∧ fn.name = d.name := by
  cases ob with
  | some fn =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hName, _, _, _, _⟩ :=
        Fir.Compiler.Coverage.lowerDecl_code_success_fields (closureCandidates? := none) isCode hOk
      exact ⟨fn, rfl, hName⟩
  | none =>
      unfold lowerDecl lowerDeclWithClosureCandidates at hOk
      rw [isCode] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      dsimp only at hOk
      cases hEff : effectiveDeclarationResultKind? d with
      | some kind =>
          rw [hEff] at hOk
          simp [Bind.bind, Except.bind, pure, Except.pure] at hOk
      | none =>
          rw [hEff] at hOk
          cases hRK : resultKinds d.type <;>
            simp [hRK, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk

private theorem lowerDecl_name_eq {program : ImpureProgram} {caches : Array Name}
    {d : Spec.Decl} {fn : Fir.Wasm.Function}
    (hOk : lowerDecl program caches d = .ok (some fn)) : fn.name = d.name := by
  cases hVal : d.value with
  | extern _ => simp [lowerDecl, lowerDeclWithClosureCandidates, hVal, pure, Except.pure] at hOk
  | code body =>
      obtain ⟨fn', hEq, hName⟩ := lowerDecl_code_isSome hVal hOk
      cases hEq; exact hName

private theorem lowerDecl_results_size_one {program : ImpureProgram} {caches : Array Name}
    {d : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function} {ty : ImpureType}
    (isCode : d.value = .code body)
    (hTy : ImpureType.ofExpr? d.type = some ty) (hNotVoid : ty ≠ .void)
    (hOk : lowerDecl program caches d = .ok (some fn)) :
    fn.results.size = 1 := by
  obtain ⟨_, _, _, _, results, _, _, _, _, hRes, _, _, hFnRes, _, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode
      (by simpa [Fir.Wasm.lowerDecl] using hOk)
  rw [hFnRes]
  cases hEff : Fir.Wasm.effectiveDeclarationResultKind? d with
  | some kind =>
      rw [hEff] at hRes
      simp only at hRes
      rw [hRes]; rfl
  | none =>
      rw [hEff] at hRes
      simp only at hRes
      have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type ty hTy
      have hSome : ∃ k, Fir.Wasm.impureTypeToAbiKind? ty = some k := by
        cases ty with
        | void => exact False.elim (hNotVoid rfl)
        | scalar s => cases s <;> exact ⟨_, rfl⟩
        | _ => exact ⟨_, rfl⟩
      obtain ⟨k, hK⟩ := hSome
      have hRK : Fir.Wasm.resultKinds d.type = .ok #[k] := by
        simp [Fir.Wasm.resultKinds, hAbi, hK, Bind.bind, Except.bind, pure, Except.pure]
      rw [hRK] at hRes
      cases hRes; rfl

private theorem validateFunction_checked {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    (hMem : fn ∈ source.functions) :
    ∃ flow, checkInstructions (fnCheckContext source fn) (some []) fn.body = .ok flow := by
  unfold Fir.Wasm.validateModule at hValid
  obtain ⟨_, _, hValid⟩ := bind_success hValid
  obtain ⟨_, _, hValid⟩ := bind_success hValid
  have hFoldOk : source.functions.toList.foldlM
      (fun (_ : PUnit) f => validateFunctionWithIndex source.checkIndex source f) () = .ok () := by
    rw [Array.foldlM_toList]
    simpa [Array.forM] using hValid
  have hForM : ∀ (xs : List Fir.Wasm.Function),
      xs.foldlM (fun (_ : PUnit) f => validateFunctionWithIndex source.checkIndex source f) () = .ok () →
      ∀ f ∈ xs, validateFunctionWithIndex source.checkIndex source f = .ok () := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
        intro hM f hf
        rw [List.foldlM_cons] at hM
        obtain ⟨u, hX, hRest⟩ := bind_success hM
        cases u
        rcases List.mem_cons.mp hf with rfl | hT
        · exact hX
        · exact ih hRest f hT
  have hFnOk := hForM source.functions.toList hFoldOk fn (Array.mem_toList_iff.mpr hMem)
  unfold validateFunctionWithIndex at hFnOk
  dsimp only at hFnOk
  split at hFnOk
  · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFnOk
  · split at hFnOk
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFnOk
    · obtain ⟨flow, hFlow, _⟩ := bind_success hFnOk
      exact ⟨flow, hFlow⟩

private theorem array_findIdx?_of_mem_nodup {α : Type} {p : α → Bool}
    {xs : Array α} {i : Nat} {x : α}
    (hAt : xs[i]? = some x) (hP : p x = true)
    (hUnique : ∀ j y, xs[j]? = some y → p y = true → j = i) :
    xs.findIdx? p = some i := by
  have hSome : (xs.findIdx? p).isSome = true := by
    rw [Array.findIdx?_isSome]
    exact Array.any_eq_true'.mpr ⟨x, Array.mem_of_getElem? hAt, hP⟩
  cases hF : xs.findIdx? p with
  | none => simp [hF] at hSome
  | some j =>
      obtain ⟨hj, hPj, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hF
      have hEq := hUnique j xs[j] (Array.getElem?_eq_getElem hj) hPj
      subst hEq; rfl

private theorem lowerWithClosureTargetFilter_imports_no_code_decl
    {program : ImpureProgram} {source : Fir.Wasm.Module}
    (hNames : program.NamesUnique)
    (hLower : Fir.Wasm.lower program = .ok source)
    {d : Spec.Decl} {body : Spec.Code}
    (hMem : d ∈ program.decls) (hCode : d.value = .code body) :
    findImportTarget? source (.declaration d.name) = none := by
  obtain ⟨declared, extImps, _, hExt, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp hLower
  dsimp only [loweredModule]
  generalize declared ++ _ = fns
  unfold findImportTarget?
  dsimp only
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro idx hIdx
  have hFacts := Array.findIdx?_eq_some_iff_getElem.mp hIdx
  have hImpLt : idx < ((collectRuntimeOps fns).mapIdx runtimeImport ++ extImps).size := hFacts.1
  have hImpMem : ((collectRuntimeOps fns).mapIdx runtimeImport ++ extImps)[idx]'hImpLt ∈
      (collectRuntimeOps fns).mapIdx runtimeImport ++ extImps := Array.getElem_mem hImpLt
  have hMatch : (((collectRuntimeOps fns).mapIdx runtimeImport ++ extImps)[idx]'hImpLt).declaration? =
      some d.name := by simpa using hFacts.2.1
  rcases Array.mem_append.mp hImpMem with hRt | hEx
  · obtain ⟨k, hk, hEq⟩ := Array.mem_iff_getElem.mp hRt
    rw [Array.getElem_mapIdx] at hEq
    rw [← hEq] at hMatch
    simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?] at hMatch
  · have hExtList := congrArg (Functor.map Array.toList) hExt
    rw [Array.toList_filterMapM] at hExtList
    dsimp only [Functor.map, Except.map] at hExtList
    obtain ⟨d', hd'Mem, hd'Ok⟩ := filterMapM_source_of_mem hExtList (Array.mem_toList_iff.mpr hEx)
    cases hVal' : d'.value with
    | code _ => simp [externalDeclarationRow, hVal', pure, Except.pure] at hd'Ok
    | extern attr =>
        simp only [externalDeclarationRow, hVal'] at hd'Ok
        cases hEI : externalImport d' with
        | error _ => simp [hEI, throw, throwThe, MonadExceptOf.throw] at hd'Ok
        | ok imp' =>
            simp only [hEI, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hd'Ok
            subst imp'
            have hDeclName : d'.name = d.name := by
              unfold externalImport at hEI
              obtain ⟨_, _, hEI⟩ := bind_success hEI
              simp only [pure, Except.pure, Except.ok.injEq] at hEI
              rw [← hEI] at hMatch
              simpa [Fir.Wasm.Import.declaration?] using hMatch
            have hFind1 := findDecl_of_nameUnique_mem hNames hMem rfl
            have hFind2 := findDecl_of_nameUnique_mem hNames (Array.mem_toList_iff.mp hd'Mem) hDeclName
            rw [hFind1] at hFind2
            cases hFind2
            rw [hCode] at hVal'; cases hVal'

/-- Build the complete internal function entry for any `.code` declaration `d`
in a compiled `DirectCallProgram`. -/
theorem DirectCallProgram.internalFuncEntry {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : DirectCallProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    {d : Spec.Decl} {body : Spec.Code}
    (hMem : d ∈ mod.program.decls) (isCode : d.value = .code body) :
    Nonempty (InternalFuncEntry mod art.artifact d body) := by
  have checked := (accepted_start accepted).1
  have names := (Spec.checkModule_sound checked).typed.names
  have found := findDecl_of_nameUnique_mem names hMem rfl
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, hImportsEq, _exports, hInitEq, _runtimeOps, _fns⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have noCache : cachedDeclarationNames mod.program = #[] := fragment.no_cache
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact noCache
  have loweredEmpty : lowered.initializers = #[] := hInitEq.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_dc loweredEmpty entries
  have symEq : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  have rows := lower_functions_of_success fragment.applicationFree sourceLowered
  rw [noCache] at rows
  have rowsList : mod.program.decls.toList.filterMapM (lowerDecl mod.program #[]) =
      .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  have allUnchanged : ∀ fn ∈ source.functions,
      (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
    intro fn fnMem
    obtain ⟨d', hd'Mem, hd'Res⟩ := filterMapM_source_of_mem rowsList (Array.mem_toList_iff.mpr fnMem)
    have hd'In : d' ∈ mod.program.decls := Array.mem_toList_iff.mp hd'Mem
    rcases fragment d' hd'In with ⟨_, _, b', isC', hB'⟩ | ⟨_, isE'⟩
    · have hFound' := findDecl_of_nameUnique_mem names hd'In rfl
      have hUniq' := checkedModule_declarationParams_nodup checked hFound'
      obtain ⟨_, hComp'⟩ := regular_lower hUniq' isC' hd'Res
      obtain ⟨fn', hSome', hName'⟩ := lowerDecl_code_isSome isC' hd'Res
      cases hSome'
      rw [← hName'] at hB'
      exact hB'.unchanged hComp'
    · simp [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates, isE',
        pure, Except.pure] at hd'Res
  have fnsEq : art.artifact.symbolic.functions = source.functions := by
    rw [← symEq, _fns]
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map]
      exact allUnchanged source.functions[i] (Array.getElem_mem hi2)
  have importsEq : art.artifact.symbolic.imports = source.imports := by
    rw [← symEq]; exact hImportsEq
  obtain ⟨ob, hLowerD, hInFns⟩ := filterMapM_exists_some rowsList (Array.mem_toList_iff.mpr hMem)
  obtain ⟨fnSym, rfl, hNameEq⟩ := lowerDecl_code_isSome isCode hLowerD
  have hFnMem : fnSym ∈ art.artifact.symbolic.functions := by
    rw [fnsEq]; exact Array.mem_toList_iff.mp (hInFns fnSym rfl)
  obtain ⟨idx, hIdxLt, hIdxEq⟩ := Array.mem_iff_getElem.mp hFnMem
  have hSymAt : art.artifact.symbolic.functions[idx]? = some fnSym := by
    rw [Array.getElem?_eq_getElem hIdxLt, hIdxEq]
  have hDeclNamesNodup : (mod.program.decls.toList.map (·.name)).Nodup := by
    have hPw : List.Pairwise (fun a b => a.name ≠ b.name) mod.program.decls.toList := by
      simpa [Fir.LeanIR.Program.NamesUnique] using names
    exact List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hPw)
  have hFnNamesNodup : (art.artifact.symbolic.functions.toList.map (·.name)).Nodup := by
    rw [fnsEq]
    exact filterMapM_names_nodup (·.name) (·.name) (fun _ _ h => lowerDecl_name_eq h)
      hDeclNamesNodup rowsList
  have hUniqueName : ∀ j y, art.artifact.symbolic.functions[j]? = some y →
      (y.name == d.name) = true → j = idx := by
    intro j y hAtJ hEqName
    have hYName : y.name = d.name := beq_iff_eq.mp hEqName
    have hAtIdx : (art.artifact.symbolic.functions.toList.map (·.name))[idx]? = some d.name := by
      simp [hSymAt, hNameEq]
    have hAtJ' : (art.artifact.symbolic.functions.toList.map (·.name))[j]? = some d.name := by
      simp [hAtJ, hYName]
    have hLtJ : j < (art.artifact.symbolic.functions.toList.map (·.name)).length :=
      (List.getElem?_eq_some_iff.mp hAtJ').1
    have hLtI : idx < (art.artifact.symbolic.functions.toList.map (·.name)).length :=
      (List.getElem?_eq_some_iff.mp hAtIdx).1
    have hEqElem : (art.artifact.symbolic.functions.toList.map (·.name))[j]'hLtJ =
        (art.artifact.symbolic.functions.toList.map (·.name))[idx]'hLtI := by
      have h1 := List.getElem?_eq_getElem hLtJ
      have h2 := List.getElem?_eq_getElem hLtI
      rw [h1] at hAtJ'; rw [h2] at hAtIdx
      exact Option.some.inj (hAtJ'.trans hAtIdx.symm)
    exact Fin.mk.inj (List.nodup_iff_injective_getElem.mp hFnNamesNodup
      (a₁ := ⟨j, hLtJ⟩) (a₂ := ⟨idx, hLtI⟩) hEqElem)
  have hFindIdx : art.artifact.symbolic.functions.findIdx? (·.name == d.name) = some idx :=
    array_findIdx?_of_mem_nodup hSymAt (by simp [hNameEq]) hUniqueName
  have hNoImport : findImportTarget? art.artifact.symbolic (.declaration d.name) = none := by
    have hSrc := lowerWithClosureTargetFilter_imports_no_code_decl names sourceLowered hMem isCode
    unfold findImportTarget? at hSrc ⊢
    rw [importsEq]; exact hSrc
  have hCallId : callIndex? art.artifact.symbolic (.declaration d.name) =
      some (art.artifact.symbolic.imports.size + idx) := by
    simp [callIndex?, hNoImport, findFunctionTarget?, hFindIdx, Option.orElse]
  have adapted := art.artifact.adaptedFromSource
  have impCount := adapt_preserves_import_count adapted
  have hNoWasmImp : art.artifact.adapted.wasmModule.imports[art.artifact.symbolic.imports.size + idx]? = none := by
    apply List.getElem?_eq_none
    rw [impCount]; omega
  obtain ⟨wasmFns, hMapped, hLayout⟩ := adapt_preserves_module_layout adapted
  have hAtList : art.artifact.symbolic.functions.toList[idx]? = some fnSym := by simpa using hSymAt
  obtain ⟨fWasm, hFuncAt, hAdaptedFn⟩ := list_mapM_getElem? hMapped hAtList
  have hFuncAtMod : art.artifact.adapted.wasmModule.funcs[idx]? = some fWasm := by
    rw [hLayout]; exact hFuncAt
  have hUniqParams := checkedModule_declarationParams_nodup checked found
  obtain ⟨hParamOrder, hCompiled⟩ := regular_lower hUniqParams isCode hLowerD
  have hAdaptedFnCopy := hAdaptedFn
  unfold FirTalos.function at hAdaptedFnCopy
  cases hEmitted : instructions art.artifact.symbolic fnSym [] fnSym.body with
  | error _ => simp [hEmitted, Bind.bind, Except.bind] at hAdaptedFnCopy
  | ok calleeProg =>
      simp only [hEmitted, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdaptedFnCopy
      have hBodyEq : fWasm.body = calleeProg ++ functionTerminal art.artifact.symbolic fnSym := by
        rw [← hAdaptedFnCopy]
      have hNumParams : fWasm.numParams = d.params.size := by
        have hLen := congrArg List.length hParamOrder
        simp only [List.length_map, Array.length_toList] at hLen
        rw [← hAdaptedFnCopy]
        simp [Wasm.Function.numParams, hLen]
      rcases fragment d hMem with ⟨_, ⟨ty, hTy, _, hNotVoid⟩, _, _, _⟩ | ⟨_, hExt⟩
      · have hResSize : fnSym.results.size = 1 :=
          lowerDecl_results_size_one isCode hTy hNotVoid hLowerD
        have hResLen : fWasm.results.length = 1 := by
          rw [← hAdaptedFnCopy]; simpa using hResSize
        have hValFlow := validateFunction_checked (adapt_source_valid adapted) hFnMem
        exact ⟨⟨idx, fnSym, fWasm, calleeProg, hNameEq, hSymAt, hFindIdx, hNoImport, hCallId,
          hNoWasmImp, hFuncAtMod, hLowerD, hAdaptedFn, hCompiled, hEmitted, hBodyEq,
          hParamOrder, hNumParams, hResLen, hValFlow⟩⟩
      · rw [isCode] at hExt; cases hExt

/-! ## 7. `ValueMatchesKind`, `KindSound`, and `HeapRel.readTag` -/

/-- Exact runtime-value classification matching a Wasm `AbiKind`. -/
def ValueMatchesKind (k : AbiKind) (v : Spec.Value .bits32) : Prop :=
  match k with
  | .uint8 => ∃ u : UInt8, v = .scalar (.uint8 u)
  | .uint16 => ∃ u : UInt16, v = .scalar (.uint16 u)
  | .uint32 => ∃ u : UInt32, v = .scalar (.uint32 u)
  | .uint64 => ∃ u : UInt64, v = .scalar (.uint64 u)
  | .usize => ∃ u : Spec.USizeVal .bits32, v = .scalar (.usize u)
  | .float32 => ∃ u : UInt32, v = .scalar (.float32 u)
  | .float => ∃ u : UInt64, v = .scalar (.float u)
  | .object | .tagged | .tobject | .erased => (∃ obj, v = .object obj) ∨ v = .erased
  | .reuseToken => True

theorem valueMatchesKind_of_leanCompatible_iff {k1 k2 : AbiKind} {v : Spec.Value .bits32}
    (hCompat : k1.leanCompatible k2 = true) :
    ValueMatchesKind k1 v ↔ ValueMatchesKind k2 v := by
  cases k1 <;> cases k2 <;>
    simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at hCompat <;>
    rfl

theorem valueMatchesKind_of_leanCompatible {actual declared : AbiKind} {v : Spec.Value .bits32}
    (hCompat : actual.leanCompatible declared = true)
    (hDecl : ValueMatchesKind declared v) :
    ValueMatchesKind actual v :=
  (valueMatchesKind_of_leanCompatible_iff hCompat).mpr hDecl

theorem valueMatchesKind_of_matchesType {ty : ImpureType} {k : AbiKind} {v : Spec.Value .bits32}
    (hAbi : Fir.Wasm.impureTypeToAbiKind? ty = some k)
    (hMatch : v.matchesType ty = true) :
    ValueMatchesKind k v := by
  cases ty with
  | void => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi
  | erased =>
      simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst k
      cases v with
      | erased => exact .inr rfl
      | object obj => exact .inl ⟨obj, rfl⟩
      | scalar sv => cases sv <;> simp [Spec.Value.matchesType, Spec.ScalarValue.type] at hMatch <;> contradiction
  | object =>
      simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst k
      cases v with
      | object obj => exact .inl ⟨obj, rfl⟩
      | erased => exact .inr rfl
      | scalar sv => cases sv <;> simp [Spec.Value.matchesType, Spec.ScalarValue.type] at hMatch <;> contradiction
  | tagged =>
      simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst k
      cases v with
      | object obj => exact .inl ⟨obj, rfl⟩
      | erased => exact .inr rfl
      | scalar sv => cases sv <;> simp [Spec.Value.matchesType, Spec.ScalarValue.type] at hMatch <;> contradiction
  | tobject =>
      simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst k
      cases v with
      | object obj => exact .inl ⟨obj, rfl⟩
      | erased => exact .inr rfl
      | scalar sv => cases sv <;> simp [Spec.Value.matchesType, Spec.ScalarValue.type] at hMatch <;> contradiction
  | scalar s =>
      cases v with
      | scalar sv =>
          have hST : sv.type = s := by
            simp only [Spec.Value.matchesType] at hMatch
            cases s <;> cases sv <;> first | rfl | contradiction
          subst hST
          cases sv <;> simp [Fir.Wasm.impureTypeToAbiKind?, Spec.ScalarValue.type] at hAbi <;>
            subst k <;> exact ⟨_, rfl⟩
      | object obj =>
          cases obj <;> cases s <;> simp [Spec.Value.matchesType] at hMatch <;> contradiction
      | erased =>
          cases s <;> simp [Spec.Value.matchesType, ImpureType.isObjectField] at hMatch <;> contradiction

/-- Every binding present in the source scope agrees with its compiled `AbiKind`. -/
def KindSound (localKinds : LocalKinds) (sc : Spec.Scope .bits32) : Prop :=
  ∀ {x v k}, sc.get x = .ok v → findLocalKind? localKinds x = some k → ValueMatchesKind k v

theorem KindSound.boundScope {localKinds : LocalKinds} {sc : Spec.Scope .bits32}
    {x : FVarId} {v : Spec.Value .bits32}
    (hSound : KindSound localKinds sc)
    (hX : ∀ k, findLocalKind? localKinds x = some k → ValueMatchesKind k v) :
    KindSound localKinds (Spec.boundScope sc x v) := by
  intro y w k hGet hKind
  by_cases hEq : y = x
  · subst y
    simp [Spec.boundScope, Spec.Scope.get, Spec.need] at hGet
    subst w
    exact hX k hKind
  · have hOld : sc.get y = .ok w := by
      simpa [Spec.boundScope, Spec.Scope.get, List.lookup, beq_eq_false_iff_ne.mpr hEq] using hGet
    exact hSound hOld hKind

/-- Entering any lowered declaration establishes `KindSound` for all parameters. -/
theorem lowerDecl_param_kindSound {mod : Spec.Module} {decl : Spec.Decl}
    {body : Spec.Code} {fn : Fir.Wasm.Function} {vs : Array (Spec.Value .bits32)}
    {env : Spec.Env .bits32} {ty : ImpureType}
    (hUnique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (isCode : decl.value = .code body)
    (hLower : lowerDecl mod.program #[] decl = .ok (some fn))
    (hBind : Spec.bindParams [] decl.params vs = .ok env) :
    KindSound (fn.params.toList ++ fn.locals.toList) { env := env, result := some ty } := by
  obtain ⟨paramLocals, _, bodyLocalsRef, _, _, hAddParams, _, _, _, _, _, hFnParams, _, hFnLocals, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode
      (by simpa [Fir.Wasm.lowerDecl] using hLower)
  rw [addDeclarationParams_checkedRows hUnique] at hAddParams
  cases hRows : checkedParamRows mod.program decl decl.params.toList with
  | error _ => simp [hRows, Except.map] at hAddParams
  | ok rows =>
      simp only [hRows, Except.map, Except.ok.injEq] at hAddParams
      subst paramLocals
      have hSizeEq : decl.params.size = vs.size := (Spec.RC.bindParams_typed hBind).1
      rw [Fir.LeanIR.Spec.RC.bind_eq [] hSizeEq] at hBind
      have hMemStep : ∀ (ps : List Spec.Param) (vsL : List (Spec.Value .bits32))
          (rs : LocalKinds) (acc out : Spec.Env .bits32),
          checkedParamRows mod.program decl ps = .ok rs →
          ps.length = vsL.length →
          Fir.LeanIR.Spec.RC.bindList acc ps vsL = .ok out →
          ∀ {x v}, (x, v) ∈ out →
            (x, v) ∈ acc ∨ (∃ k, (x, k) ∈ rs ∧ ValueMatchesKind k v) := by
        intro ps
        induction ps with
        | nil =>
            intro vsL rs acc out _ hLen hFold x v hMem
            cases vsL with
            | nil => simp [Fir.LeanIR.Spec.RC.bindList] at hFold; subst out; exact .inl hMem
            | cons _ _ => simp at hLen
        | cons p ps ih =>
            intro vsL rs acc out hR hLen hFold x v hMem
            cases vsL with
            | nil => simp at hLen
            | cons a as =>
                unfold checkedParamRows at hR
                rw [List.mapM_cons] at hR
                obtain ⟨⟨idP, kP'⟩, hKPBind, hR⟩ := bind_success hR
                obtain ⟨kP, hKP, hIdEq⟩ := bind_success hKPBind
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hIdEq
                obtain ⟨rfl, rfl⟩ := hIdEq
                obtain ⟨rs', hRs', hREq⟩ := bind_success hR
                simp only [pure, Except.pure, Except.ok.injEq] at hREq
                subst rs
                simp only [Fir.LeanIR.Spec.RC.bindList] at hFold
                obtain ⟨tP, hTP, hFold⟩ := bind_success hFold
                obtain ⟨vP, hVP, hFold⟩ := bind_success hFold
                have hTyP : ImpureType.ofExpr? p.type = some tP := by
                  unfold Spec.need at hTP; split at hTP <;> cases hTP; assumption
                have hValKP : ValueMatchesKind kP vP := by
                  unfold checkedDeclarationParamKind checkedAbiKind? at hKP
                  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? p.type tP hTyP] at hKP
                  cases hAbi : Fir.Wasm.impureTypeToAbiKind? tP with
                  | none =>
                      simp only [hAbi, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at hKP
                      subst kP
                      have hVoid : tP = .void := by
                        cases tP with
                        | void => rfl
                        | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi
                        | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi
                      subst tP
                      unfold Spec.checkedValue at hVP
                      have hVCond : (ImpureType.void == .erased || ImpureType.void == .void) = true := rfl
                      rw [hVCond] at hVP
                      simp only [↓reduceIte] at hVP
                      obtain ⟨_, _, hVP⟩ := bind_success hVP
                      cases hVP; exact .inr rfl
                  | some kT =>
                      simp only [hAbi, pure, Except.pure, Bind.bind, Except.bind] at hKP
                      have hValKT : ValueMatchesKind kT vP := by
                        unfold Spec.checkedValue at hVP
                        split at hVP
                        · rename_i hCond
                          obtain ⟨_, _, hVP⟩ := bind_success hVP
                          cases hVP
                          cases tP with
                          | erased => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst kT; exact .inr rfl
                          | void => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi
                          | scalar s => cases s <;> cases hCond
                          | _ => cases hCond
                        · obtain ⟨_, hEns, hVP⟩ := bind_success hVP
                          cases hVP
                          have hMatch : a.matchesType tP = true := by
                            unfold Spec.ensure at hEns; split at hEns <;> simp_all
                          exact valueMatchesKind_of_matchesType hAbi hMatch
                      by_cases hEr : erasedOnlyParameter mod.program decl p = true
                      · simp only [hEr, ↓reduceIte, Except.ok.injEq] at hKP; subst kP
                        have hCarr : erasedParameterCarrierType p.type = true := by
                          unfold erasedOnlyParameter at hEr
                          exact (Bool.and_eq_true _ _ |>.mp hEr).1
                        have hTObj : tP = .tobject ∨ tP = .tagged := by
                          generalize p.type = e at hTyP hCarr
                          unfold ImpureType.ofExpr? at hTyP
                          split at hTyP <;> cases hTyP <;> first
                            | exact .inl rfl
                            | exact .inr rfl
                            | exact False.elim (by cases hCarr)
                        rcases hTObj with rfl | rfl <;>
                          (simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst kT; exact hValKT)
                      · simp only [hEr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hKP; subst kP
                        exact hValKT
                rcases ih as rs' ((p.fvarId, vP) :: acc) out hRs'
                    (by simpa using hLen) hFold hMem with hAcc | ⟨k', hInRs', hVM⟩
                · rcases List.mem_cons.mp hAcc with hHead | hOld
                  · cases hHead; exact .inr ⟨kP, by simp, hValKP⟩
                  · exact .inl hOld
                · exact .inr ⟨k', List.mem_cons_of_mem _ hInRs', hVM⟩
      have hRowsNames : rows.map (·.fst.name) = decl.params.toList.map (·.fvarId.name) := by
        have hOrd := parameter_order hUnique (by
          rw [addDeclarationParams_checkedRows hUnique, hRows]; rfl)
        rw [List.reverse_reverse] at hOrd
        have h1 : rows.map (fun r => r.fst.name) = (rows.map Prod.fst).map (·.name) := by
          simp [List.map_map, Function.comp]
        have h2 : decl.params.toList.map (fun p => p.fvarId.name) =
            (decl.params.toList.map (·.fvarId)).map (·.name) := by
          simp [List.map_map, Function.comp]
        rw [h1, h2, hOrd]
      have hRowsNodup : (rows.map fun r => r.fst.name).Nodup := by
        rw [hRowsNames]; exact hUnique
      have hFindInRows : ∀ {x k1 k2} {extra : LocalKinds},
          (x, k1) ∈ rows → findLocalKind? (rows ++ extra) x = some k2 → k1 = k2 := by
        intro x k1 k2 extra hM hF
        generalize hL : rows = rs at hM hF hRowsNodup
        clear hL hRowsNames hUnique hRows
        induction rs with
        | nil => cases hM
        | cons r rest ih =>
            have hNdC := List.nodup_cons.mp hRowsNodup
            rcases List.mem_cons.mp hM with rfl | hT
            · simp [findLocalKind?] at hF; exact hF
            · have hNe : r.fst.name ≠ x.name := by
                intro hEq; exact hNdC.1 (List.mem_map.mpr ⟨(x, k1), hT, hEq.symm⟩)
              simp only [List.cons_append, findLocalKind?, beq_eq_false_iff_ne.mpr hNe] at hF
              exact ih hT hF hNdC.2
      intro x v k hGet hKind
      have hLook := Spec.need_ok hGet
      have hMem : (x, v) ∈ env := by
        obtain ⟨l, r, hEq, _⟩ := List.lookup_eq_some_iff.mp hLook
        dsimp only at hEq
        rw [hEq]; simp
      rcases hMemStep decl.params.toList vs.toList rows [] env hRows
          (by simpa using hSizeEq) hBind hMem with hEmpty | ⟨k1, hInRows, hVM⟩
      · cases hEmpty
      · rw [hFnParams, hFnLocals] at hKind
        have hKind' : findLocalKind? (rows ++ bodyLocalsRef.reverse) x = some k := by
          simpa [List.reverse_reverse] using hKind
        have hEqK := hFindInRows hInRows hKind'
        subst hEqK; exact hVM

/-- Exact `readTag` refinement for `HeapRel` on any `SpecObjectRel` value. -/
theorem HeapRel.readTag_of_discriminator {tables : ClosureTables}
    {h : Spec.Heap .bits32} {mem : MemoryState} {am : AddrMap}
    {w : Word32} {v : Spec.Value .bits32} {tag : Nat}
    (hRel : HeapRel tables h mem am)
    (hObj : SpecObjectRel am w v)
    (hDiscr : Spec.discriminator h v = .ok tag) :
    readTag mem w = .ok (UInt64.ofNat tag) ∧ (UInt64.ofNat tag).toNat = tag := by
  cases hObj with
  | erased => simp [Spec.discriminator] at hDiscr
  | tagged p b =>
      simp only [Spec.discriminator, Except.ok.injEq] at hDiscr
      subst tag
      have hLt : p < UInt64.size := Nat.lt_of_le_of_lt b (by decide)
      refine ⟨?_, by simp [Nat.mod_eq_of_lt hLt]⟩
      unfold readTag
      rw [Word32.classify_encodeImmediate p b]
      simp [pure, Except.pure]
  | heap l addr hMap hIsHeap =>
      simp only [Spec.discriminator] at hDiscr
      obtain ⟨c, hCtor, hTagEq⟩ := bind_success hDiscr
      simp only [pure, Except.pure, Except.ok.injEq] at hTagEq
      subst tag
      unfold Spec.ctorAt at hCtor
      obtain ⟨loc', hLoc, hCtor⟩ := bind_success hCtor
      simp only [Spec.Value.loc?, Spec.need, Except.ok.injEq] at hLoc
      subst loc'
      obtain ⟨cell, hLiveExec, hCtor⟩ := bind_success hCtor
      unfold Spec.live at hLiveExec
      obtain ⟨cell', hAtNeed, hLiveExec⟩ := bind_success hLiveExec
      have hCellAt : h[l]? = some cell' := by
        unfold Spec.need at hAtNeed; split at hAtNeed <;> cases hAtNeed; assumption
      obtain ⟨_, hLiveEns, hLiveRet⟩ := bind_success hLiveExec
      simp only [pure, Except.pure, Except.ok.injEq] at hLiveRet
      subst cell'
      have hLive : cell.live = true := by
        unfold Spec.ensure at hLiveEns; split at hLiveEns <;> simp_all
      cases hObjEq : cell.object with
      | ctor c' =>
          simp only [hObjEq, pure, Except.pure, Except.ok.injEq] at hCtor
          subst c'
          obtain ⟨addr', hMap', _, hdr, hRead, _, _, hObjRel⟩ := hRel.live l cell hCellAt hLive
          rw [hMap] at hMap'; cases hMap'
          simp only [SpecHeap.ObjectRel, hObjEq] at hObjRel
          obtain ⟨hdr', hRead', hKind, _, _, hAux0, _⟩ := hObjRel.header
          rw [hRead] at hRead'; cases hRead'
          have hTagLt : c.tag < UInt64.size := by
            rw [← hAux0]; exact Nat.lt_trans hdr.aux0.toNat_lt_size (by decide)
          refine ⟨?_, by simp [UInt64.toNat, UInt64.ofNat, Nat.mod_eq_of_lt hTagLt]⟩
          unfold readTag
          rw [hIsHeap]
          have hCtorEq : (ObjectKind.constructor == ObjectKind.constructor) = true := rfl
          simp [liftMemory, hRead, hKind, hCtorEq, ← hAux0, Bind.bind, Except.bind, pure, Except.pure]
      | _ => simp [hObjEq, throw, throwThe, MonadExceptOf.throw] at hCtor

/-! ## 8. Symbolic validation preservation & `getTag` object-kind extraction -/

theorem checkInstructions_cons_ok {ctx : CheckContext} {s : Option OperandStack}
    {i : Instruction} {is : List Instruction} {flow : Flow}
    (h : checkInstructions ctx s (i :: is) = .ok flow) :
    ∃ f1 f2, checkInstruction ctx s i = .ok f1 ∧
      checkInstructions ctx f1.fallthrough is = .ok f2 ∧
      flow = { fallthrough := f2.fallthrough, branches := f1.branches ++ f2.branches } := by
  simp only [checkInstructions] at h
  obtain ⟨f1, h1, h⟩ := bind_success h
  obtain ⟨f2, h2, h⟩ := bind_success h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact ⟨f1, f2, h1, h2, h.symm⟩

theorem checkInstructions_append (ctx : CheckContext) (s : Option OperandStack)
    (a b : List Instruction) :
    checkInstructions ctx s (a ++ b) =
      (do
        let fa ← checkInstructions ctx s a
        let fb ← checkInstructions ctx fa.fallthrough b
        return { fallthrough := fb.fallthrough, branches := fa.branches ++ fb.branches }) := by
  induction a generalizing s with
  | nil =>
      simp only [List.nil_append, checkInstructions, pure, Except.pure, Bind.bind, Except.bind]
      cases checkInstructions ctx s b with
      | error _ => rfl
      | ok fb => rfl
  | cons i is ih =>
      simp only [List.cons_append, checkInstructions, Bind.bind, Except.bind]
      cases checkInstruction ctx s i with
      | error _ => rfl
      | ok fi =>
          dsimp only
          rw [ih fi.fallthrough]
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          cases checkInstructions ctx fi.fallthrough is with
          | error _ => rfl
          | ok fis =>
              dsimp only
              cases checkInstructions ctx fis.fallthrough b with
              | error _ => rfl
              | ok fb =>
                  simp [List.append_assoc]

/-- Any straight-line instruction list producing `[k]` followed by `.localSet y`
leaves an empty operand stack `some []` before the continuation `rest`. -/
theorem checkInstructions_let_rest {ctx : CheckContext} {y : FVarId}
    {valCode restCode : List Instruction} {flow : Flow}
    (hVal : ∀ (s : OperandStack) (f : Flow),
      checkInstructions ctx (some s) valCode = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]))
    (hOk : checkInstructions ctx (some []) (valCode ++ [.localSet y] ++ restCode) = .ok flow) :
    ∃ flow', checkInstructions ctx (some []) restCode = .ok flow' := by
  rw [checkInstructions_append] at hOk
  obtain ⟨fPre, hFPre, hOk⟩ := bind_success hOk
  obtain ⟨fRest, hFRest, _⟩ := bind_success hOk
  rw [checkInstructions_append] at hFPre
  obtain ⟨fVal, hFVal, hFPre⟩ := bind_success hFPre
  obtain ⟨fSet, hFSet, hPreEq⟩ := bind_success hFPre
  simp only [pure, Except.pure, Except.ok.injEq] at hPreEq
  obtain ⟨k, hFall⟩ := hVal [] fVal hFVal
  rw [hFall] at hFSet
  obtain ⟨f1, f2, h1, h2, rfl⟩ := checkInstructions_cons_ok hFSet
  rw [symbolicValidatorLocalSet] at h1
  cases hLk : ctx.localKind? y with
  | none => simp [hLk] at h1
  | some ky =>
      simp only [hLk, List.nil_append] at h1
      cases hPop : popKinds ctx.function.name [k] [ky] with
      | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at h1
      | ok rem =>
          have hRemEmpty : rem = [] := by
            unfold popKinds at hPop
            simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
              List.take_zero] at hPop
            split at hPop
            · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
            · simp [throw, throwThe, MonadExceptOf.throw] at hPop
          subst rem
          simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map, Except.ok.injEq] at h1
          subst f1
          simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at h2
          subst f2
          have hPreFall : fPre.fallthrough = some [] := by rw [← hPreEq]
          rw [hPreFall] at hFRest
          exact ⟨fRest, hFRest⟩

theorem checkInstructions_declArgs_push {ctx : CheckContext} {xs : List Instruction}
    (hArgs : ∀ i ∈ xs, DeclArgInst i) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions ctx (some s) xs = .ok f →
      ∃ ks, ks.length = xs.length ∧ f.fallthrough = some (s ++ ks) := by
  induction xs with
  | nil =>
      intro s f hOk
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hOk
      subst f; exact ⟨[], rfl, by simp⟩
  | cons i is ih =>
      intro s f hOk
      have hHead := hArgs i (by simp)
      have hTail := ih (fun j hj => hArgs j (List.mem_cons_of_mem _ hj))
      obtain ⟨fi, fis, hFi, hFis, rfl⟩ := checkInstructions_cons_ok hOk
      have hFallI : ∃ k, fi.fallthrough = some (s ++ [k]) := by
        cases hHead with
        | erased =>
            have hVT : (AbiKind.erased.valueType == ValueType.i32) = true := rfl
            simp only [checkInstruction, hVT, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFi
            subst fi; exact ⟨.erased, rfl⟩
        | localGet y =>
            rw [symbolicValidatorLocalGet] at hFi
            cases hLk : ctx.localKind? y with
            | none => simp [hLk] at hFi
            | some k => simp only [hLk, Except.ok.injEq] at hFi; subst fi; exact ⟨k, rfl⟩
      obtain ⟨k, hFallK⟩ := hFallI
      rw [hFallK] at hFis
      obtain ⟨ks, hLen, hFallRest⟩ := hTail (s ++ [k]) fis hFis
      exact ⟨k :: ks, by simp [hLen], by simpa [List.append_assoc] using hFallRest⟩

theorem checkInstructions_call_single_result {ctx : CheckContext} {target : CallTarget}
    {s : OperandStack} {f : Flow} {sig : Signature}
    (hSig : ctx.callSignature? target = some sig) (hRes : sig.results.size = 1)
    (hOk : checkInstructions ctx (some s) [.call target] = .ok f) :
    ∃ k, f.fallthrough = some (s.take (s.length - sig.params.size) ++ [k]) := by
  obtain ⟨f1, f2, hF1, hF2, rfl⟩ := checkInstructions_cons_ok hOk
  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hF2
  subst f2
  rw [symbolicValidatorCall, hSig] at hF1
  cases hPop : popKinds ctx.function.name s sig.params.toList with
  | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hF1
  | ok rem =>
      have hRemEq : rem = s.take (s.length - sig.params.size) := by
        unfold popKinds at hPop
        by_cases hLt : s.length < sig.params.size
        · simp [hLt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hPop
        · simp only [Array.length_toList, hLt, ↓reduceIte] at hPop
          split at hPop
          · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
          · simp [throw, throwThe, MonadExceptOf.throw] at hPop
      simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map, Except.ok.injEq] at hF1
      subst f1
      have hResList : ∃ k, sig.results.toList = [k] := by
        cases hL : sig.results.toList with
        | nil => have := congrArg List.length hL; simp [hRes] at this
        | cons k ks =>
            cases ks with
            | nil => exact ⟨k, rfl⟩
            | cons _ _ => have := congrArg List.length hL; simp [hRes] at this
      obtain ⟨k, hK⟩ := hResList
      exact ⟨k, by simp [hRemEq, hK]⟩

theorem checkInstructions_unary_void_rest {ctx : CheckContext} {x : FVarId} {op : RuntimeOp}
    {rest : List Instruction} {flow : Flow}
    (hSig : ctx.callSignature? (.runtime op) = some { params := #[.tobject], results := #[] })
    (hOk : checkInstructions ctx (some []) (.localGet x :: .call (.runtime op) :: rest) = .ok flow) :
    ∃ flow', checkInstructions ctx (some []) rest = .ok flow' := by
  obtain ⟨f1, fTail1, hF1, hTail1, _⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : ctx.localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1
      subst f1
      obtain ⟨f2, fRest, hF2, hFRest, _⟩ := checkInstructions_cons_ok hTail1
      rw [symbolicValidatorCall, hSig] at hF2
      simp only [Option.map, List.nil_append] at hF2
      cases hPop : popKinds ctx.function.name [kx] [.tobject] with
      | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hF2
      | ok rem =>
          have hRem : rem = [] := by
            unfold popKinds at hPop
            simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
              List.take_zero] at hPop
            split at hPop
            · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
            · simp [throw, throwThe, MonadExceptOf.throw] at hPop
          subst rem
          simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map, Except.ok.injEq] at hF2
          subst f2
          exact ⟨fRest, by simpa using hFRest⟩

/-- For any duplicate-free local list `xs`, the pre-indexed `HashMap` built by
`validationContext` agrees with `findLocalKind? xs`. -/
theorem foldl_insert_localKind_eq_findLocalKind?
    (xs : LocalKinds) (hNodup : (xs.map fun r => r.fst.name).Nodup)
    (init : Std.HashMap Name AbiKind) (x : FVarId)
    (hInit : ∀ r ∈ xs, init.get? r.fst.name = none) :
    (xs.foldl (fun (m : Std.HashMap Name AbiKind) (p : FVarId × AbiKind) =>
      m.insert p.1.name p.2) init).get? x.name =
      match findLocalKind? xs x with
      | some k => some k
      | none => init.get? x.name := by
  induction xs generalizing init with
  | nil => simp [findLocalKind?]
  | cons r rs ih =>
      obtain ⟨y, ky⟩ := r
      have hNdC := List.nodup_cons.mp hNodup
      rw [List.foldl_cons]
      have hInitNext : ∀ r' ∈ rs, (init.insert y.name ky).get? r'.fst.name = none := by
        intro r' hr'
        have hNe : y.name ≠ r'.fst.name := fun hEq =>
          hNdC.1 (List.mem_map.mpr ⟨r', hr', hEq.symm⟩)
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
          beq_eq_false_iff_ne.mpr hNe, ← Std.HashMap.get?_eq_getElem?]
        exact hInit r' (List.mem_cons_of_mem _ hr')
      rw [ih hNdC.2 (init.insert y.name ky) hInitNext]
      by_cases hEq : y.name = x.name
      · have hNotInRs : findLocalKind? rs x = none := by
          have go : ∀ (zs : LocalKinds), x.name ∉ zs.map (·.fst.name) → findLocalKind? zs x = none := by
            intro zs
            induction zs with
            | nil => intro _; rfl
            | cons z zs' ihZ =>
                intro hNot
                simp only [List.map_cons, List.mem_cons, not_or] at hNot
                simp [findLocalKind?, beq_eq_false_iff_ne.mpr (Ne.symm hNot.1), ihZ hNot.2]
          exact go rs (hEq ▸ hNdC.1)
        simp only [findLocalKind?, hEq, beq_self_eq_true, ↓reduceIte, hNotInRs]
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true]
        simp
      · simp only [findLocalKind?, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
        cases findLocalKind? rs x with
        | some k => rfl
        | none =>
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
              beq_eq_false_iff_ne.mpr hEq, ← Std.HashMap.get?_eq_getElem?]
            simp

/-- If `[.localGet x, .call (.runtime .getTag), .i64Const .uint64 _, .i64Eq, .ifElse t e]`
passes symbolic validation from `some []`, then `x` has an object-like `AbiKind`
and both `t` and `e` pass symbolic validation from `some []`. -/
theorem checkInstructions_objectTag_ifElse {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {x : FVarId} {c : UInt64} {thenB elseB : List Instruction} {flow : Flow}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hOk : checkInstructions (fnCheckContext source fn) (some [])
      [.localGet x, .call (.runtime .getTag), .i64Const .uint64 c, .i64Eq,
        .ifElse thenB elseB] = .ok flow) :
    (∃ k, findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some k ∧ k.isObjectLike = true) ∧
    (∃ ft, checkInstructions (fnCheckContext source fn) (some []) thenB = .ok ft) ∧
    (∃ fe, checkInstructions (fnCheckContext source fn) (some []) elseB = .ok fe) := by
  let ctx := fnCheckContext source fn
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  obtain ⟨f1, ft1, hF1, hT1, _⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : ctx.localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1
      subst f1
      obtain ⟨f2, ft2, hF2, hT2, _⟩ := checkInstructions_cons_ok hT1
      rw [symbolicValidatorCall] at hF2
      cases hSig : ctx.callSignature? (.runtime .getTag) with
      | none => simp [hSig] at hF2
      | some sig =>
          rw [hSig] at hF2
          have hSigEq : sig = RuntimeOp.getTag.signature := by
            simp only [ctx, fnCheckContext, validationContext, CheckContext.callSignature?,
              CheckIndex.callSignature?] at hSig
            split at hSig <;> simp_all
          subst sig
          simp only [RuntimeOp.signature, Option.map, List.nil_append] at hF2
          cases hPop : popKinds ctx.function.name [kx] [.tobject] with
          | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hF2
          | ok rem =>
              have hObjLike : kx.isObjectLike = true ∧ rem = [] := by
                unfold popKinds at hPop
                simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
                  List.take_zero, List.drop_zero] at hPop
                by_cases hM : stackMatches [kx] [.tobject] = true
                · simp only [hM, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPop
                  have hCompat : kx.leanCompatible .tobject = true := by
                    simpa [stackMatches] using hM
                  have hObj : kx.isObjectLike = true := by
                    cases kx <;> simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at hCompat ⊢
                  exact ⟨hObj, hPop.symm⟩
                · simp [hM, throw, throwThe, MonadExceptOf.throw] at hPop
              obtain ⟨hObj, rfl⟩ := hObjLike
              simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
                Functor.map, Except.map, Except.ok.injEq] at hF2
              subst f2
              obtain ⟨f3, ft3, hF3, hT3, _⟩ := checkInstructions_cons_ok hT2
              have hVT64 : (AbiKind.uint64.valueType == ValueType.i64) = true := rfl
              simp only [checkInstruction, hVT64, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF3
              subst f3
              obtain ⟨f4, ft4, hF4, hT4, _⟩ := checkInstructions_cons_ok hT3
              have hF4Fall : f4.fallthrough = some [.uint32] := by
                have hEval4 : checkInstruction ctx (some [.uint64, .uint64]) .i64Eq =
                    .ok { fallthrough := some [.uint32] } := rfl
                simp only [Option.map, List.nil_append, List.cons_append] at hF4
                rw [hEval4] at hF4
                cases hF4; rfl
              rw [hF4Fall] at hT4
              obtain ⟨f5, _, hF5, _, _⟩ := checkInstructions_cons_ok hT4
              simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind,
                popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines] at hF5
              obtain ⟨ft, hFt, hF5⟩ := bind_success hF5
              obtain ⟨fe, hFe, _⟩ := bind_success hF5
              have hFindLk : findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some kx := by
                simp only [ctx, fnCheckContext, validationContext, CheckContext.localKind?] at hLk
                rw [← Array.foldl_toList, Array.toList_append] at hLk
                rw [foldl_insert_localKind_eq_findLocalKind? _ hNodup _ x (fun _ _ => by
                  rw [Std.HashMap.get?_eq_getElem?]; simp)] at hLk
                cases hF : findLocalKind? (fn.params.toList ++ fn.locals.toList) x with
                | some k => rw [hF] at hLk; exact hLk
                | none => rw [hF] at hLk; rw [Std.HashMap.get?_eq_getElem?] at hLk; simp at hLk
              exact ⟨⟨kx, hFindLk, hObj⟩, ⟨ft, hFt⟩, ⟨fe, hFe⟩⟩

/-- If `[.localGet x, .i32Const .uint8 _, .i32Eq, .ifElse t e]` passes symbolic
validation from `some []`, both `t` and `e` pass symbolic validation from `some []`. -/
theorem checkInstructions_scalarUInt8_ifElse {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {x : FVarId} {c : UInt32} {thenB elseB : List Instruction} {flow : Flow}
    (hOk : checkInstructions (fnCheckContext source fn) (some [])
      [.localGet x, .i32Const .uint8 c, .i32Eq, .ifElse thenB elseB] = .ok flow) :
    (∃ ft, checkInstructions (fnCheckContext source fn) (some []) thenB = .ok ft) ∧
    (∃ fe, checkInstructions (fnCheckContext source fn) (some []) elseB = .ok fe) := by
  let ctx := fnCheckContext source fn
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  obtain ⟨f1, ft1, hF1, hT1, _⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : ctx.localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1
      subst f1
      obtain ⟨f2, ft2, hF2, hT2, _⟩ := checkInstructions_cons_ok hT1
      have hVT8 : (AbiKind.uint8.valueType == ValueType.i32) = true := rfl
      simp only [checkInstruction, hVT8, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF2
      subst f2
      obtain ⟨f3, ft3, hF3, hT3, _⟩ := checkInstructions_cons_ok hT2
      have hF3Fall : f3.fallthrough = some [.uint32] := by
        simp only [Option.map, List.nil_append, List.cons_append] at hF3
        cases kx with
        | uint8 =>
            have hEval3 : checkInstruction ctx (some [.uint8, .uint8]) .i32Eq =
                .ok { fallthrough := some [.uint32] } := rfl
            rw [hEval3] at hF3; cases hF3; rfl
        | _ =>
            simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
              Functor.map, Except.map, AbiKind.valueType, AbiKind.refines,
              List.length_cons, List.length_nil,
              throw, throwThe, MonadExceptOf.throw] at hF3
            cases hF3
      rw [hF3Fall] at hT3
      obtain ⟨f4, _, hF4, _, _⟩ := checkInstructions_cons_ok hT3
      simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind,
        popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines] at hF4
      obtain ⟨ft, hFt, hF4⟩ := bind_success hF4
      obtain ⟨fe, hFe, _⟩ := bind_success hF4
      exact ⟨⟨ft, hFt⟩, ⟨fe, hFe⟩⟩

/-! ## 9. Multi-Frame Direct Call Entry & Return -/

/-- Every frame in a list is a structured `.label` frame (introduced by `.cases`). -/
def AllLabels : List StructuredWasmFrame → Prop
  | [] => True
  | .label _ _ _ :: rest => AllLabels rest
  | _ :: _ => False

theorem AllLabels.append {a b : List StructuredWasmFrame}
    (ha : AllLabels a) (hb : AllLabels b) : AllLabels (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons f fs ih =>
      cases f <;> first | exact False.elim ha | exact ih ha

/-- Unwinding any prefix of `.label` frames during a Wasm `.returning [w]`. -/
theorem directCall_unwind_labels
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {w : Wasm.Value} {labelFrames restFrames : List StructuredWasmFrame}
    {time : Nat}
    (hLabels : AllLabels labelFrames)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .returning [w], labelFrames ++ restFrames⟩) :
    atTime (returnMachine cache trap wm env) initial (time + labelFrames.length) =
      .inr ⟨store, .returning [w], restFrames⟩ := by
  induction labelFrames generalizing time with
  | nil => simpa using hAt
  | cons f fs ih =>
      cases f with
      | label _ _ _ =>
          have hStep : atTime (returnMachine cache trap wm env) initial (time + 1) =
              .inr ⟨store, .returning [w], fs ++ restFrames⟩ := by
            rw [atTime_succ, hAt]
            rfl
          have hDone := ih hLabels hStep
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDone
      | _ => exact False.elim hLabels

/-- Top-level return from a compiled function with any number of enclosing
`.label` frames (from `.cases`). -/
theorem directCall_return_top
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {i : Nat} {c : ConcreteValue}
    {outer : Wasm.Program} {labelFrames : List StructuredWasmFrame} {time : Nat}
    (hLabels : AllLabels labelFrames)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (.localGet i :: .ret :: outer), labelFrames⟩)
    (hLoad : ls.get i = some (physicalOfLane c.toLaneValue))
    (hEmpty : ls.values = []) :
    atTime (returnMachine cache trap wm env) initial (time + labelFrames.length + 4) =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
  have hGet : Wasm.execOne 1 wm store ls (.localGet i) env =
      .Fallthrough store { ls with values := [physicalOfLane c.toLaneValue] } := by
    simp only [Wasm.execOne.eq_def, hLoad, hEmpty]
  have hAtRet : atTime (returnMachine cache trap wm env) initial (time + 2) =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue], labelFrames ++ []⟩ := by
    rw [atTime_succ, atTime_succ, hAt]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, hGet, List.append_nil]
  have hUnwound := directCall_unwind_labels hLabels hAtRet
  have hFinal : atTime (returnMachine cache trap wm env) initial (time + 2 + labelFrames.length + 2) =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
    rw [atTime_succ, atTime_succ, hUnwound]
    simp only [returnMachine, targetStepWithTerminal, readReturn, returnedLane_physical]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hFinal

/-- Multi-frame return from a callee back into a caller frame:
unwinds callee `.label` frames, pops the `.call 1 [] callerLs (.localSet yIdx :: callerRest)`
frame, executes `.localSet yIdx`, updates `LocalImage` and `KindSound`, and
resumes `callerRest` with `restFrames` intact! -/
theorem directCall_return_frame
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {calleeLs callerLs : Wasm.Locals} {retIdx yIdx : Nat}
    {c : ConcreteValue} {v : Spec.Value .bits32}
    {amSaved am : AddrMap}
    {callerSc : Spec.Scope .bits32} {y : FVarId} {callerFn : Fir.Wasm.Function}
    {calleeOuter callerRest : Wasm.Program}
    {calleeLabels restFrames : List StructuredWasmFrame} {time : Nat}
    (hLabels : AllLabels calleeLabels)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running calleeLs (.localGet retIdx :: .ret :: calleeOuter),
        calleeLabels ++ (.call 1 [] callerLs (.localSet yIdx :: callerRest) :: restFrames)⟩)
    (hLoad : calleeLs.get retIdx = some (physicalOfLane c.toLaneValue))
    (hEmpty : calleeLs.values = [])
    (hExt : amSaved.Extends am)
    (hVal : SpecValueRel am c v)
    (hSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
    (hCallerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs) :
    ∃ out : Wasm.Locals,
      Nonempty (LocalImage am (Spec.boundScope callerSc y v) (fun _ => True) callerFn out) ∧
      out.values = [] ∧
      atTime (returnMachine cache trap wm env) initial (time + calleeLabels.length + 4) =
        .inr ⟨store, .running out callerRest, restFrames⟩ := by
  have hGet : Wasm.execOne 1 wm store calleeLs (.localGet retIdx) env =
      .Fallthrough store { calleeLs with values := [physicalOfLane c.toLaneValue] } := by
    simp only [Wasm.execOne.eq_def, hLoad, hEmpty]
  have hAtRet : atTime (returnMachine cache trap wm env) initial (time + 2) =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue],
        calleeLabels ++ (.call 1 [] callerLs (.localSet yIdx :: callerRest) :: restFrames)⟩ := by
    rw [atTime_succ, atTime_succ, hAt]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, hGet]
  have hUnwound := directCall_unwind_labels hLabels hAtRet
  -- Pop `.call 1 [] callerLs (.localSet yIdx :: callerRest)`
  have hPopped : atTime (returnMachine cache trap wm env) initial (time + 2 + calleeLabels.length + 1) =
      .inr ⟨store, .running { callerLs with values := [physicalOfLane c.toLaneValue] }
        (.localSet yIdx :: callerRest), restFrames⟩ := by
    rw [atTime_succ, hUnwound]
    simp [returnMachine, targetStepWithTerminal]
  -- Execute `.localSet yIdx`
  have hValid : yIdx < callerLs.params.length + callerLs.locals.length := by
    have hLt := findFVar?_lt_length hSlot
    simpa [hCallerImage.shape] using hLt
  let inputLs : Wasm.Locals := { callerLs with values := [physicalOfLane c.toLaneValue] }
  obtain ⟨updated, hSetOk⟩ := locals_set?_exists (locals := inputLs)
    (value := physicalOfLane c.toLaneValue) hValid
  have hSetExec : Wasm.execOne 1 wm store inputLs (.localSet yIdx) env =
      .Fallthrough store { updated with values := [] } := by
    simp only [Wasm.execOne.eq_def, inputLs, hSetOk]
  have hDone : atTime (returnMachine cache trap wm env) initial (time + 2 + calleeLabels.length + 2) =
      .inr ⟨store, .running { updated with values := [] } callerRest, restFrames⟩ := by
    rw [atTime_succ, hPopped]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, inputLs] at hSetExec ⊢
    rw [hSetExec]
  have hLens := locals_lengths_of_set? hSetOk
  have hUpd : LocalUpdate callerLs { updated with values := [] } yIdx (physicalOfLane c.toLaneValue) := by
    have hU := localUpdate_of_set? hSetOk
    exact ⟨hU.1, fun {j} hj => hU.2 hj⟩
  let img' := hCallerImage.assign hSlot hExt hVal hUpd hLens.1 hLens.2
  refine ⟨{ updated with values := [] },
    ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩, rfl, ?_⟩
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDone

private theorem array_mapM_toList_ok {α β ε : Type} {f : α → Except ε β}
    {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) :
    xs.toList.mapM f = .ok ys.toList := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hL : xs.toList.mapM f with
  | error _ => simp [hL] at h
  | ok zs =>
      simp only [hL, Functor.map, Except.map, Except.ok.injEq] at h
      subst ys; simp

/-- Execute compiled declaration arguments on `returnMachine`, pushing the
exact `ConcreteValue` list matching `Spec.bindParams` onto the caller stack. -/
theorem directCall_eval_args
    {mod : Spec.Module} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {calleeDecl : Spec.Decl} {args : Array Spec.Arg}
    {argCode : List Instruction} {argKinds : Array AbiKind} {argProg rest : Wasm.Program}
    {sc : Spec.Scope .bits32} {am : AddrMap} {ls : Wasm.Locals}
    {rawVals : Array (Spec.Value .bits32)} {calleeEnv : Spec.Env .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {frames : List StructuredWasmFrame} {time : Nat}
    (hArgsComp : compileDeclarationArguments (entryContext mod fn #[] none) calleeDecl args =
      .ok (argCode, argKinds))
    (hArgsEmit : instructions source fn labels argCode = .ok argProg)
    (hImage : LocalImage am sc (fun _ => True) fn ls)
    (hEmpty : ls.values = [])
    (hRaw : args.mapM sc.arg = .ok rawVals)
    (hBind : Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv)
    (hErased : ∀ (i : Nat) p a,
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → a = .erased)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (argProg ++ rest), frames⟩) :
    ∃ (cs : List ConcreteValue) (boundVals : List (Spec.Value .bits32)),
      cs.length = calleeDecl.params.size ∧
      boundVals.length = calleeDecl.params.size ∧
      calleeEnv = (Spec.RC.pairs calleeDecl.params.toList boundVals).reverse ∧
      TraceRel (SpecValueRel am) cs.toArray boundVals.toArray ∧
      atTime (returnMachine cache trap wm env) initial (time + calleeDecl.params.size) =
        .inr ⟨store, .running
          { ls with values := (cs.map fun c => physicalOfLane c.toLaneValue).reverse }
          rest, frames⟩ := by
  have hMapList : args.toList.mapM sc.arg = .ok rawVals.toList := array_mapM_toList_ok hRaw
  have hSizeRaw : args.size = rawVals.size := by
    have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
        xs.mapM sc.arg = .ok ys → xs.length = ys.length := by
      intro xs
      induction xs with
      | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
      | cons a as ih =>
          intro ys h
          rw [List.mapM_cons] at h
          obtain ⟨v, _, h⟩ := bind_success h
          obtain ⟨vs, hVs, hEq⟩ := bind_success h
          simp only [pure, Except.pure, Except.ok.injEq] at hEq
          subst ys; simp [ih vs hVs]
    simpa using go args.toList rawVals.toList hMapList
  have hSizeParam : calleeDecl.params.size = rawVals.size := (Spec.RC.bindParams_typed hBind).1
  have hSizeArgs : args.size = calleeDecl.params.size := hSizeRaw.trans hSizeParam.symm
  rw [Fir.LeanIR.Spec.RC.bind_eq [] hSizeParam] at hBind
  unfold compileDeclarationArguments at hArgsComp
  simp only [bne_iff_ne, ne_eq, hSizeArgs, not_true_eq_false, ↓reduceIte] at hArgsComp
  rw [← Array.foldlM_toList] at hArgsComp
  have evalOne : ∀ (p : Spec.Param) (a : Spec.Arg) (rawV boundV : Spec.Value .bits32)
      (t : ImpureType) (c1 : List Instruction) (k1 : AbiKind) (p1 tailP : Wasm.Program)
      (curVals : List Wasm.Value) (curTime : Nat),
      compileDeclarationArgument (entryContext mod fn #[] none) p a = .ok (c1, k1) →
      instructions source fn labels c1 = .ok p1 →
      sc.arg a = .ok rawV →
      ImpureType.ofExpr? p.type = some t →
      Spec.checkedValue rawV t = .ok boundV →
      (t = .erased → a = .erased) →
      atTime (returnMachine cache trap wm env) initial curTime =
        .inr ⟨store, .running { ls with values := curVals } (p1 ++ tailP), frames⟩ →
      ∃ c : ConcreteValue, SpecValueRel am c boundV ∧
        atTime (returnMachine cache trap wm env) initial (curTime + 1) =
          .inr ⟨store, .running { ls with values := physicalOfLane c.toLaneValue :: curVals }
            tailP, frames⟩ := by
    intro p a rawV boundV t c1 k1 p1 tailP curVals curTime hComp hEmit hArg hTy hChk hEr hCur
    unfold compileDeclarationArgument at hComp
    obtain ⟨⟨argC, argK⟩, hCompileA, hComp⟩ := bind_success hComp
    obtain ⟨abi?, hAbiChk, hComp⟩ := bind_success hComp
    have hAbiEq : checkedAbiKind? p.type = .ok (Fir.Wasm.impureTypeToAbiKind? t) := by
      unfold checkedAbiKind?
      rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? p.type t hTy]
      rfl
    rw [hAbiEq] at hAbiChk
    cases hAbiChk
    cases hImpAbi : Fir.Wasm.impureTypeToAbiKind? t with
    | none =>
        have hTVoid : t = .void := by
          cases t with
          | void => rfl
          | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hImpAbi
          | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hImpAbi
        subst hTVoid
        simp only [hImpAbi, pure, Except.pure, Except.ok.injEq] at hComp
        obtain ⟨rfl, rfl⟩ := hComp
        simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at hEmit
        subst p1
        have hBoundEr : boundV = .erased := by
          unfold Spec.checkedValue at hChk
          have hFlag : (ImpureType.void == .erased || ImpureType.void == .void) = true := rfl
          simp only [hFlag, ↓reduceIte] at hChk
          obtain ⟨_, _, hChk⟩ := bind_success hChk
          simp only [pure, Except.pure, Except.ok.injEq] at hChk; exact hChk.symm
        subst boundV
        refine ⟨.word32 Word32.zero, .erased, ?_⟩
        rw [atTime_succ, hCur]
        simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def,
          ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
    | some kParam =>
        simp only [hImpAbi, pure, Except.pure, Except.ok.injEq] at hComp
        obtain ⟨rfl, rfl⟩ := hComp
        have hNotVoid : t ≠ .void := by intro h; subst h; simp [Fir.Wasm.impureTypeToAbiKind?] at hImpAbi
        by_cases hIsEr : t = .erased
        · subst hIsEr
          have hAEr := hEr rfl
          subst a
          rcases compileArg_shape hCompileA with ⟨_, rfl, _⟩ | ⟨_, hBad, _, _⟩
          · simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at hEmit
            subst p1
            have hBoundEr : boundV = .erased := by
              unfold Spec.checkedValue at hChk
              have hFlag : (ImpureType.erased == .erased || ImpureType.erased == .void) = true := rfl
              simp only [hFlag, ↓reduceIte] at hChk
              obtain ⟨_, _, hChk⟩ := bind_success hChk
              simp only [pure, Except.pure, Except.ok.injEq] at hChk; exact hChk.symm
            subst boundV
            refine ⟨.word32 Word32.zero, .erased, ?_⟩
            rw [atTime_succ, hCur]
            simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def,
              ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
          · cases hBad
        · have hUnmasked : (t == .erased || t == .void) = false := by
            cases t with
            | erased => exact False.elim (hIsEr rfl)
            | void => exact False.elim (hNotVoid rfl)
            | scalar s => cases s <;> rfl
            | _ => rfl
          have hBoundEq : boundV = rawV := by
            unfold Spec.checkedValue at hChk
            simp only [hUnmasked, Bool.false_eq_true, ↓reduceIte] at hChk
            obtain ⟨_, _, hChk⟩ := bind_success hChk
            simp only [pure, Except.pure, Except.ok.injEq] at hChk; exact hChk.symm
          subst boundV
          rcases compileArg_shape hCompileA with ⟨rfl, rfl, _⟩ | ⟨y, rfl, rfl, _⟩
          · simp only [Spec.Scope.arg, Except.ok.injEq] at hArg
            subst rawV
            simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at hEmit
            subst p1
            refine ⟨.word32 Word32.zero, .erased, ?_⟩
            rw [atTime_succ, hCur]
            simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def,
              ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
          · obtain ⟨c, hLoc, hRel⟩ := hImage.reads trivial hArg
            obtain ⟨idx, hSlot, hPhys⟩ := hImage.physical hLoc
            simp only [instructions, instruction_localGet hSlot, Bind.bind, Except.bind,
              pure, Except.pure, Except.ok.injEq] at hEmit
            subst p1
            have hGetCur : ({ ls with values := curVals } : Wasm.Locals).get idx =
                some (physicalOfLane c.toLaneValue) := hPhys
            have hExec : Wasm.execOne 1 wm store { ls with values := curVals } (.localGet idx) env =
                .Fallthrough store { ls with values := physicalOfLane c.toLaneValue :: curVals } := by
              simp only [Wasm.execOne.eq_def, hGetCur]
            refine ⟨c, hRel, ?_⟩
            rw [atTime_succ, hCur]
            simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal,
              hostedAtomic, ↓reduceIte, hExec]
  have hStepList : ∀ (ps : List Spec.Param) (as : List Spec.Arg) (rvs : List (Spec.Value .bits32))
      (accCode outCode : List Instruction) (accKinds outKinds : Array AbiKind)
      (accEnv : Spec.Env .bits32) (accCs : List ConcreteValue) (accBs : List (Spec.Value .bits32))
      (remProg : Wasm.Program) (curTime : Nat),
      ps.length = as.length →
      as.length = rvs.length →
      as.mapM sc.arg = .ok rvs →
      (ps.zip as).foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
        let expected ← checkedDeclarationParamKind mod.program calleeDecl pair.fst
        let (argument, actual) ← compileDeclarationArgument (entryContext mod fn #[] none) pair.fst pair.snd
        unless actual.leanCompatible expected do
          throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
        return (acc.1 ++ argument, acc.2.push actual)) (accCode, accKinds) = .ok (outCode, outKinds) →
      (∃ remCode, outCode = accCode ++ remCode ∧ instructions source fn labels remCode = .ok remProg) →
      Fir.LeanIR.Spec.RC.bindList accEnv ps rvs = .ok calleeEnv →
      (∀ (j : Nat) p a, ps[j]? = some p → as[j]? = some a →
        ImpureType.ofExpr? p.type = some .erased → a = .erased) →
      atTime (returnMachine cache trap wm env) initial curTime =
        .inr ⟨store, .running { ls with values := (accCs.map fun c => physicalOfLane c.toLaneValue).reverse }
          (remProg ++ rest), frames⟩ →
      ∃ (cs : List ConcreteValue) (bs : List (Spec.Value .bits32)),
        cs.length = ps.length ∧ bs.length = ps.length ∧
        calleeEnv = (Spec.RC.pairs ps bs).reverse ++ accEnv ∧
        List.Forall₂ (SpecValueRel am) cs bs ∧
        atTime (returnMachine cache trap wm env) initial (curTime + ps.length) =
          .inr ⟨store, .running
            { ls with values := ((accCs ++ cs).map fun c => physicalOfLane c.toLaneValue).reverse }
            rest, frames⟩ := by
    intro ps
    induction ps with
    | nil =>
        intro as rvs accCode outCode accKinds outKinds accEnv accCs accBs remProg curTime
          hL1 hL2 _ hFold hEmit hB _ hCur
        cases as with
        | cons _ _ => simp at hL1
        | nil =>
            cases rvs with
            | cons _ _ => simp at hL2
            | nil =>
                simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure,
                  Except.ok.injEq] at hFold
                obtain ⟨rfl, rfl⟩ := hFold
                obtain ⟨remCode, hRemEq, hRemEmit⟩ := hEmit
                have hRemNil : remCode = [] := by
                  have hLenEq := congrArg List.length hRemEq
                  simp only [List.length_append, Nat.left_eq_add] at hLenEq
                  exact List.eq_nil_of_length_eq_zero hLenEq
                subst remCode
                simp only [instructions, pure, Except.pure, Except.ok.injEq] at hRemEmit
                subst remProg
                simp only [Fir.LeanIR.Spec.RC.bindList, Except.ok.injEq] at hB
                subst calleeEnv
                exact ⟨[], [], rfl, rfl, by simp [Spec.RC.pairs], .nil, by simpa using hCur⟩
    | cons p ps ih =>
        intro as rvs accCode outCode accKinds outKinds accEnv accCs accBs remProg curTime
          hL1 hL2 hMap hFold hEmit hB hEr hCur
        cases as with
        | nil => simp at hL1
        | cons a as' =>
            cases rvs with
            | nil => simp at hL2
            | cons rv rvs' =>
                rw [List.mapM_cons] at hMap
                obtain ⟨rv', hArgA, hMap⟩ := bind_success hMap
                obtain ⟨rvs'', hMapRest, hMapEq⟩ := bind_success hMap
                simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq] at hMapEq
                obtain ⟨hRvEq, hRvsEq⟩ := hMapEq
                subst hRvEq; subst hRvsEq
                rw [List.zip_cons_cons, List.foldlM_cons] at hFold
                obtain ⟨mid, hMid, hFoldRest⟩ := bind_success hFold
                obtain ⟨expected, _, hMid⟩ := bind_success hMid
                obtain ⟨⟨c1, k1⟩, hComp1, hMid⟩ := bind_success hMid
                by_cases hCompat : k1.leanCompatible expected = true
                · simp only [hCompat, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hMid
                  subst mid
                  simp only [Fir.LeanIR.Spec.RC.bindList] at hB
                  obtain ⟨t, hNeedT, hB⟩ := bind_success hB
                  obtain ⟨bv, hChkV, hBRest⟩ := bind_success hB
                  have hTyP : ImpureType.ofExpr? p.type = some t := by
                    unfold Spec.need at hNeedT; split at hNeedT <;> cases hNeedT; assumption
                  have hPrefix : ∃ tailCode, outCode = (accCode ++ c1) ++ tailCode := by
                    have goP : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction)
                        (ak ok : Array AbiKind),
                        prs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
                          let expected ← checkedDeclarationParamKind mod.program calleeDecl pair.fst
                          let (argument, actual) ← compileDeclarationArgument (entryContext mod fn #[] none) pair.fst pair.snd
                          unless actual.leanCompatible expected do
                            throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
                          return (acc.1 ++ argument, acc.2.push actual)) (ac, ak) = .ok (oc, ok) →
                        ∃ suf, oc = ac ++ suf := by
                      intro prs
                      induction prs with
                      | nil => intro ac oc ak ok h; simp [pure, Except.pure] at h; obtain ⟨rfl, _⟩ := h; exact ⟨[], by simp⟩
                      | cons pr prs' ihP =>
                          intro ac oc ak ok h
                          rw [List.foldlM_cons] at h
                          obtain ⟨m, hm, hr⟩ := bind_success h
                          obtain ⟨exp', _, hm⟩ := bind_success hm
                          obtain ⟨⟨c', k'⟩, _, hm⟩ := bind_success hm
                          by_cases hC' : k'.leanCompatible exp' = true
                          · simp only [hC', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
                            subst m
                            obtain ⟨suf, hSuf⟩ := ihP _ _ _ _ hr
                            exact ⟨c' ++ suf, by simpa [List.append_assoc] using hSuf⟩
                          · simp [hC', throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hm
                    exact goP (ps.zip as') (accCode ++ c1) outCode (accKinds.push k1) outKinds hFoldRest
                  obtain ⟨tailCode, hOutTail⟩ := hPrefix
                  obtain ⟨remCode, hRemEq, hRemEmit⟩ := hEmit
                  have hRemSplit : remCode = c1 ++ tailCode := by
                    have h1 : accCode ++ remCode = accCode ++ (c1 ++ tailCode) := by
                      rw [← hRemEq, hOutTail, List.append_assoc]
                    exact List.append_cancel_left h1
                  rw [hRemSplit] at hRemEmit
                  obtain ⟨p1, tailProg, hEmit1, hEmitTail, rfl⟩ := split_program hRemEmit
                  rw [List.append_assoc] at hCur
                  obtain ⟨c, hRelC, hAfter1⟩ := evalOne p a rv' bv t c1 k1 p1 (tailProg ++ rest)
                    (accCs.map fun c => physicalOfLane c.toLaneValue).reverse curTime
                    hComp1 hEmit1 hArgA hTyP hChkV (fun ht => hEr 0 p a rfl rfl (by rw [hTyP, ht])) hCur
                  have hStack1 : physicalOfLane c.toLaneValue ::
                      (accCs.map fun c => physicalOfLane c.toLaneValue).reverse =
                      ((accCs ++ [c]).map fun c => physicalOfLane c.toLaneValue).reverse := by
                    simp [List.map_append, List.reverse_append]
                  rw [hStack1] at hAfter1
                  obtain ⟨cs', bs', hLCs, hLBs, hEnvEq, hF2, hEnd⟩ :=
                    ih as' rvs'' (accCode ++ c1) outCode (accKinds.push k1) outKinds
                      ((p.fvarId, bv) :: accEnv) (accCs ++ [c]) (accBs ++ [bv]) tailProg (curTime + 1)
                      (by simpa using hL1) (by simpa using hL2) hMapRest hFoldRest
                      ⟨tailCode, hOutTail, hEmitTail⟩ hBRest
                      (fun j p' a' hp ha => hEr (j + 1) p' a' hp ha) hAfter1
                  refine ⟨c :: cs', bv :: bs', by simp [hLCs], by simp [hLBs], ?_, .cons hRelC hF2, ?_⟩
                  · rw [hEnvEq]; simp [Spec.RC.pairs, List.reverse_cons, List.append_assoc]
                  · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hEnd
                · simp [hCompat, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hMid
  have hLsEq : { ls with values := (([] : List ConcreteValue).map
      fun c => physicalOfLane c.toLaneValue).reverse } = ls := by
    cases ls; simp only at hEmpty; subst hEmpty; rfl
  have hAt0 : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running { ls with values := (([] : List ConcreteValue).map
        fun c => physicalOfLane c.toLaneValue).reverse } (argProg ++ rest), frames⟩ := by
    rw [hLsEq]; exact hAt
  have hArgsComp' : (calleeDecl.params.toList.zip args.toList).foldlM
      (fun (acc : List Instruction × Array AbiKind) pair => do
        let expected ← checkedDeclarationParamKind mod.program calleeDecl pair.fst
        let (argument, actual) ← compileDeclarationArgument (entryContext mod fn #[] none) pair.fst pair.snd
        unless actual.leanCompatible expected do
          throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
        return (acc.1 ++ argument, acc.2.push actual)) ([], #[]) = .ok (argCode, argKinds) := by
    simpa [entryContext, Array.toList_zip] using hArgsComp
  obtain ⟨cs, bs, hLCs, hLBs, hEnvEq, hF2, hEnd⟩ :=
    hStepList calleeDecl.params.toList args.toList rawVals.toList [] argCode #[] argKinds [] [] []
      argProg time (by simpa using hSizeArgs.symm) (by simpa using hSizeRaw) hMapList
      hArgsComp' ⟨argCode, rfl, hArgsEmit⟩ hBind
      (fun j p a hp ha => hErased j p a (by simpa using hp) (by simpa using ha)) hAt0
  have hTraceRel : TraceRel (SpecValueRel am) cs.toArray bs.toArray := by
    have go : ∀ {xs : List ConcreteValue} {ys : List (Spec.Value .bits32)},
        List.Forall₂ (SpecValueRel am) xs ys → TraceRel (SpecValueRel am) xs.toArray ys.toArray := by
      intro xs ys h
      refine ⟨by simpa using h.length_eq, ?_⟩
      intro i hi1 hi2
      have hGet := (List.forall₂_iff_get.mp h).2 i (by simpa using hi1) (by simpa using hi2)
      simpa using hGet
    exact go hF2
  exact ⟨cs, bs, by simpa using hLCs, by simpa using hLBs, by simpa using hEnvEq, hTraceRel,
    by simpa using hEnd⟩

/-- Helper: build `LocalImage` for callee parameters directly from `Spec.RC.pairs`
and `TraceRel (SpecValueRel am)`. -/
theorem callee_entry_locals {am : AddrMap} {decl : Spec.Decl} {fn : Fir.Wasm.Function}
    {source : Fir.Wasm.Module} {fWasm : Wasm.Function} {ty : ImpureType}
    {cs : List ConcreteValue} {bs : List (Spec.Value .bits32)}
    (order : fn.params.toList.map Prod.fst = decl.params.toList.map (·.fvarId))
    (unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (lenBs : bs.length = decl.params.size)
    (argsRel : TraceRel (SpecValueRel am) cs.toArray bs.toArray)
    (adapted : FirTalos.function source fn = .ok fWasm) :
    Nonempty (LocalImage am
      { env := (Spec.RC.pairs decl.params.toList bs).reverse, result := some ty }
      (fun _ => True) fn
      (fWasm.toLocals (cs.map fun c => physicalOfLane c.toLaneValue))) := by
  refine ⟨⟨fun x => (findFVar? (fn.params.toList ++ fn.locals.toList) x).bind (fun i => cs[i]?),
    ?_, ?_, ?_⟩⟩
  · have len : fWasm.locals.length = fn.locals.size := by
      unfold FirTalos.function at adapted
      cases prog : instructions source fn [] fn.body <;>
        simp [prog, Bind.bind, Except.bind, pure, Except.pure] at adapted
      subst fWasm; simp
    have count := congrArg List.length order
    simp only [List.length_map, Array.length_toList] at count
    have lenCs : cs.length = decl.params.size := by
      have h1 : cs.length = bs.length := by simpa using argsRel.1
      exact h1.trans lenBs
    simp only [Wasm.Function.toLocals, List.length_map, len, count, lenCs]
  · intro x v _ get
    obtain ⟨l, r, look, _⟩ := List.lookup_eq_some_iff.mp (Spec.need_ok get)
    dsimp only at look
    have mem : (x, v) ∈ Spec.RC.pairs decl.params.toList bs := by
      rw [← List.mem_reverse, look]; simp
    obtain ⟨_, i, slot, read⟩ := argument_slot (extra := fn.locals.toList) order unique mem
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp read
    have hBound : i < cs.length := by
      have h1 : cs.length = bs.length := by simpa using argsRel.1
      omega
    refine ⟨cs[i]'hBound, by simp [slot, hBound], ?_⟩
    have hRel := argsRel.2 i (by simpa using hBound) (by simpa using hi)
    simpa [List.getElem_toArray] using hRel
  · intro x c get
    obtain ⟨i, slot, read⟩ := Option.bind_eq_some_iff.mp get
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨i, slot, by simp [Wasm.Function.toLocals, hi]⟩

/-- Full multi-frame direct call entry (`let d := fap callee args; tail`):
advances `Spec` by 2 steps (`evalLet` + `invoke`) and `returnMachine` by
`calleeDecl.params.size + 1` steps (argument evaluation + `.call id`),
entering `calleeFn` with `LocalImage` and `KindSound`, and pushing the
exact caller `.call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ outer))`
frame matching `Spec.Frame.bind sc d.fvarId ty tail`! -/
theorem directCall_enter
    {mod : Spec.Module} {art : HostedArtifact}
    {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
    {tail : Spec.Code} {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    {calleeTy : ImpureType} {letTy : ImpureType}
    {code : List Instruction} {program outer : Wasm.Program}
    {sc : Spec.Scope .bits32} {am : AddrMap} {ls : Wasm.Locals}
    {rt : Spec.Runtime .bits32} {sFrames : List (Spec.Frame .bits32)}
    {rawVals : Array (Spec.Value .bits32)} {calleeEnv : Spec.Env .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {env : Wasm.HostEnv Host} {initial : StructuredWasmState Host}
    {store : Wasm.Store Host} {wFrames : List StructuredWasmFrame} {time : Nat}
    (hEntry : InternalFuncEntry mod art calleeDecl calleeBody)
    (hValue : d.value = .fap callee args)
    (hNonempty : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hDeclName : calleeDecl.name = callee)
    (hRegular : (mod.metaOf callee).initClass = .regular)
    (hCalleeCode : calleeDecl.value = .code calleeBody)
    (hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy)
    (hLetTy : ImpureType.ofExpr? d.type = some letTy)
    (hUniqueCallee : (calleeDecl.params.toList.map fun p => p.fvarId.name).Nodup)
    (hCompiled : compileCode (entryContext mod callerFn #[] none) (.let d tail) = .ok code)
    (hEmitted : instructions art.symbolic callerFn callerLabels code = .ok program)
    (hImage : LocalImage am sc (fun _ => True) callerFn ls)
    (hEmpty : ls.values = [])
    (hRaw : args.mapM sc.arg = .ok rawVals)
    (hBind : Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv)
    (hErased : ∀ (i : Nat) p a,
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → a = .erased)
    (hAt : atTime (returnMachine cache trap art.adapted.wasmModule env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ (restCode : List Instruction) (restProg : Wasm.Program)
      (yIdx : Nat) (calleeLs callerLsAtCall : Wasm.Locals),
      compileCode (entryContext mod callerFn #[] none) tail = .ok restCode ∧
      instructions art.symbolic callerFn callerLabels restCode = .ok restProg ∧
      findFVar? (callerFn.params.toList ++ callerFn.locals.toList) d.fvarId = some yIdx ∧
      Nonempty (LocalImage am sc (fun _ => True) callerFn callerLsAtCall) ∧
      Nonempty (LocalImage am { env := calleeEnv, result := some calleeTy } (fun _ => True)
        hEntry.fnSym calleeLs) ∧
      calleeLs.values = [] ∧
      KindSound (hEntry.fnSym.params.toList ++ hEntry.fnSym.locals.toList)
        { env := calleeEnv, result := some calleeTy } ∧
      (∀ (oracle : Spec.ExternalOracle .bits32),
        Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc (.let d tail), sFrames, rt⟩ =
          .inr ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ ∧
        Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ =
          .inr ⟨.code { env := calleeEnv, result := some calleeTy } calleeBody,
            .bind sc d.fvarId letTy tail :: sFrames, rt⟩) ∧
      atTime (returnMachine cache trap art.adapted.wasmModule env) initial
        (time + calleeDecl.params.size + 1) =
        .inr ⟨store, .running calleeLs (hEntry.calleeProg ++ functionTerminal art.symbolic hEntry.fnSym),
          .call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ outer)) :: wFrames⟩ := by
  obtain ⟨calleeDecl', argCode, argKinds, restCode, hFind', hArgsComp, hRestComp, rfl⟩ :=
    directCall_lowered hValue hNonempty hCompiled
  have hSameDecl : calleeDecl' = calleeDecl := Option.some.inj (hFind'.symm.trans hFind)
  subst calleeDecl'
  rw [List.append_assoc] at hEmitted
  obtain ⟨argProg, afterArgs, hArgsEmit, hAfterEmit, rfl⟩ := split_program hEmitted
  obtain ⟨callSetProg, restProg, hCallSetEmit, hRestEmit, rfl⟩ := split_program hAfterEmit
  -- Adapt `[.call (.declaration callee), .localSet d.fvarId]`
  have hCallId : callIndex? art.symbolic (.declaration callee) =
      some (art.symbolic.imports.size + hEntry.idx) := by
    rw [← hDeclName]; exact hEntry.callId
  have hCallSetShape : ∃ yIdx,
      findFVar? (callerFn.params.toList ++ callerFn.locals.toList) d.fvarId = some yIdx ∧
      callSetProg = [.call (art.symbolic.imports.size + hEntry.idx), .localSet yIdx] := by
    simp only [instructions, instruction, hCallId, Bind.bind, Except.bind, pure, Except.pure] at hCallSetEmit
    cases hY : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) d.fvarId with
    | none => simp [hY, throw, throwThe, MonadExceptOf.throw] at hCallSetEmit
    | some yIdx =>
        simp only [hY, Except.ok.injEq] at hCallSetEmit
        exact ⟨yIdx, rfl, hCallSetEmit.symm⟩
  obtain ⟨yIdx, hYSlot, rfl⟩ := hCallSetShape
  -- Execute argument loads
  rw [List.append_assoc, List.append_assoc] at hAt
  obtain ⟨cs, bs, hLCs, hLBs, hEnvEq, hTraceRel, hAfterArgs⟩ :=
    directCall_eval_args hArgsComp hArgsEmit hImage hEmpty hRaw hBind hErased hAt
  -- Execute `.call (art.symbolic.imports.size + hEntry.idx)`
  let callerLsAtCall : Wasm.Locals :=
    { ls with values := (cs.map fun c => physicalOfLane c.toLaneValue).reverse }
  have hImpCount := adapt_preserves_import_count art.adaptedFromSource
  have hSubIdx : art.symbolic.imports.size + hEntry.idx - art.adapted.wasmModule.imports.length =
      hEntry.idx := by rw [hImpCount]; omega
  have hNoWasmImp : art.adapted.wasmModule.imports[art.symbolic.imports.size + hEntry.idx]? = none :=
    hEntry.noWasmImport
  have hTakeArgs : (callerLsAtCall.values.take hEntry.fWasm.numParams).reverse =
      cs.map fun c => physicalOfLane c.toLaneValue := by
    have hLen : (cs.map fun c => physicalOfLane c.toLaneValue).reverse.length =
        hEntry.fWasm.numParams := by
      simp [hLCs, hEntry.numParams]
    simp only [callerLsAtCall, ← hLen, List.take_length, List.reverse_reverse]
  have hDropArgs : callerLsAtCall.values.drop hEntry.fWasm.numParams = [] := by
    have hLen : (cs.map fun c => physicalOfLane c.toLaneValue).reverse.length =
        hEntry.fWasm.numParams := by
      simp [hLCs, hEntry.numParams]
    simp only [callerLsAtCall, ← hLen, List.drop_length]
  let calleeLs : Wasm.Locals :=
    hEntry.fWasm.toLocals (cs.map fun c => physicalOfLane c.toLaneValue)
  have hAfterCall : atTime (returnMachine cache trap art.adapted.wasmModule env) initial
      (time + calleeDecl.params.size + 1) =
      .inr ⟨store, .running calleeLs (hEntry.calleeProg ++ functionTerminal art.symbolic hEntry.fnSym),
        .call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ outer)) :: wFrames⟩ := by
    rw [atTime_succ, hAfterArgs]
    change returnMachine cache trap art.adapted.wasmModule env (time + calleeDecl.params.size)
      ⟨store, .running callerLsAtCall
        (.call (art.symbolic.imports.size + hEntry.idx) :: .localSet yIdx :: (restProg ++ outer)),
        wFrames⟩ = _
    simp only [returnMachine, targetStepWithTerminal, hNoWasmImp, hSubIdx, hEntry.funcAt,
      hTakeArgs, hDropArgs, hEntry.resultsLen, hEntry.bodyEq, calleeLs]
  have hCallerAtCallImg : LocalImage am sc (fun _ => True) callerFn callerLsAtCall :=
    { locals := hImage.locals, shape := hImage.shape, reads := hImage.reads, physical := hImage.physical }
  have hCalleeImg : Nonempty (LocalImage am { env := calleeEnv, result := some calleeTy }
      (fun _ => True) hEntry.fnSym calleeLs) := by
    rw [hEnvEq]
    exact callee_entry_locals hEntry.paramOrder hUniqueCallee hLBs hTraceRel hEntry.adaptedFn
  have hCalleeKind : KindSound (hEntry.fnSym.params.toList ++ hEntry.fnSym.locals.toList)
      { env := calleeEnv, result := some calleeTy } :=
    lowerDecl_param_kindSound (ty := calleeTy) hUniqueCallee hCalleeCode
      hEntry.lowered hBind
  -- Source steps (oracle-independent!)
  have hRawNonempty : rawVals.isEmpty = false := by
    have hMapList := array_mapM_toList_ok hRaw
    have hSz1 : args.size = rawVals.size := by
      have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
          xs.mapM sc.arg = .ok ys → xs.length = ys.length := by
        intro xs; induction xs with
        | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
        | cons _ _ ih =>
            intro ys h; rw [List.mapM_cons] at h
            obtain ⟨_, _, h⟩ := bind_success h
            obtain ⟨vs, hVs, hEq⟩ := bind_success h
            simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst ys; simp [ih vs hVs]
      simpa using go args.toList rawVals.toList hMapList
    simpa [Array.isEmpty, ← hSz1] using hNonempty
  refine ⟨restCode, restProg, yIdx, calleeLs, callerLsAtCall,
    hRestComp, hRestEmit, hYSlot, ⟨hCallerAtCallImg⟩, hCalleeImg, rfl, hCalleeKind, ?_, hAfterCall⟩
  intro oracle
  constructor
  · simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, hLetTy, Spec.need,
      hValue, hRaw, Bind.bind, Except.bind, pure, Except.pure]
  · simp [Spec.step, Spec.advance, Spec.invoke, hFind, hBind, hCalleeTy, hRegular,
      hRawNonempty, hCalleeCode, Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]

/-! ## 10. Multi-arm normalized `.cases` step (both `scalarUInt8` and `objectTag`) -/

/-- Execute one `objectTag` case comparison (`local.get`, `call getTag`,
`i64.const`, `i64.eq`, `if`) in 5 steps on `returnMachine`. -/
theorem objectTag_test_exec
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {reuse : FirTalos.Concrete.Hosting} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {store : Wasm.Store Host} {ls : Wasm.Locals}
    {discrIdx getTagIdx : Nat} {w : Word32} {actualTag expectedTag : UInt64}
    {thenBody elseBody rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (hGetTag : callIndex? source (.runtime .getTag) = some getTagIdx)
    (hFound : ls.get discrIdx = some (.i32 (UInt32.ofNat w.value)))
    (hRead : readTag store.host.runtime.heap w = .ok actualTag)
    (hReady : clearFailure store = store)
    {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap} {v : Spec.Value .bits32}
    (heap : Fir.Compiler.Primitives.MemRel reuse tables h store.host.runtime.heap am)
    (val : SpecValueRel am (.word32 w) v) {n : Nat}
    (object : ∀ s, v ≠ .scalar s) (tag : Spec.discriminator h v = .ok n) :
    atTime (returnMachine cache trap target.wasmModule hosts.env)
      ⟨store, .running ls
        ([.localGet discrIdx, .call getTagIdx, .constI64 expectedTag, .eqI64,
          .iff 0 0 thenBody elseBody] ++ rest), frames⟩ 5 =
      .inr ⟨store, .running ls
        (if actualTag = expectedTag then thenBody else elseBody),
        .label 0 ls.values rest :: frames⟩ := by
  let machine := returnMachine cache trap target.wasmModule hosts.env
  let s0 : StructuredWasmState Host :=
    ⟨store, .running ls
      ([.localGet discrIdx, .call getTagIdx, .constI64 expectedTag, .eqI64,
        .iff 0 0 thenBody elseBody] ++ rest), frames⟩
  let s1 : StructuredWasmState Host :=
    ⟨store, .running { ls with values := .i32 (UInt32.ofNat w.value) :: ls.values }
      (.call getTagIdx :: .constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest), frames⟩
  let s2 : StructuredWasmState Host :=
    ⟨store, .running { ls with values := .i64 actualTag :: ls.values }
      (.constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest), frames⟩
  let s3 : StructuredWasmState Host :=
    ⟨store, .running { ls with values := .i64 expectedTag :: .i64 actualTag :: ls.values }
      (.eqI64 :: .iff 0 0 thenBody elseBody :: rest), frames⟩
  let s4 : StructuredWasmState Host :=
    ⟨store, .running { ls with values := .i32 (if actualTag = expectedTag then 1 else 0) :: ls.values }
      (.iff 0 0 thenBody elseBody :: rest), frames⟩
  let s5 : StructuredWasmState Host :=
    ⟨store, .running ls (if actualTag = expectedTag then thenBody else elseBody),
      .label 0 ls.values rest :: frames⟩
  have hInvoke : getTagFn.invoke store [.i32 (UInt32.ofNat w.value)] = .Return [.i64 actualTag] store := by
    simp only [getTagFn, getTagStep, hReady, Word32.ofUInt32_ofNat_value, hRead]
  have hExec0 : Wasm.execOne 1 target.wasmModule store ls (.localGet discrIdx) hosts.env =
      .Fallthrough store { ls with values := .i32 (UInt32.ofNat w.value) :: ls.values } := by
    simp only [Wasm.execOne.eq_def, hFound]
  obtain ⟨_, hCallStep⟩ := return_step (args := [.i32 (UInt32.ofNat w.value)])
    (results := [.i64 actualTag]) hostedAtomic (fun s => s.host.runtime.trace)
    (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
    adapted resolved hGetTag (hf := reuse.wrap .getTag getTagFn) ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans rfl) rfl rfl
    ((FirTalos.Concrete.Hosting.wrap_getTag heap val object tag).trans hInvoke) ls ls.values
    (.constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest) frames
  have hExec2 : Wasm.execOne 1 target.wasmModule store
      { ls with values := .i64 actualTag :: ls.values } (.constI64 expectedTag) hosts.env =
      .Fallthrough store { ls with values := .i64 expectedTag :: .i64 actualTag :: ls.values } := by
    simp [Wasm.execOne.eq_def]
  have hExec3 : Wasm.execOne 1 target.wasmModule store
      { ls with values := .i64 expectedTag :: .i64 actualTag :: ls.values } .eqI64 hosts.env =
      .Fallthrough store
        { ls with values := .i32 (if actualTag = expectedTag then 1 else 0) :: ls.values } := by
    simp [Wasm.execOne.eq_def]
  have step0 : machine 0 s0 = .inr s1 := by
    simp [machine, s0, s1, returnMachine, targetStepWithTerminal, hostedAtomic, hExec0]
  have step1 : machine 1 s1 = .inr s2 := by
    simpa [machine, s1, s2, returnMachine] using hCallStep 1
  have step2 : machine 2 s2 = .inr s3 := by
    simp [machine, s2, s3, returnMachine, targetStepWithTerminal, hostedAtomic, hExec2]
  have step3 : machine 3 s3 = .inr s4 := by
    simp [machine, s3, s4, returnMachine, targetStepWithTerminal, hostedAtomic, hExec3]
  have step4 : machine 4 s4 = .inr s5 := by
    by_cases hHit : actualTag = expectedTag <;>
      simp [machine, s4, s5, returnMachine, targetStepWithTerminal, hHit]
  change atTime machine s0 5 = .inr s5
  have a1 : atTime machine s0 1 = .inr s1 := by rw [atTime_succ, atTime_zero]; exact step0
  have a2 : atTime machine s0 2 = .inr s2 := by rw [atTime_succ, a1]; exact step1
  have a3 : atTime machine s0 3 = .inr s3 := by rw [atTime_succ, a2]; exact step2
  have a4 : atTime machine s0 4 = .inr s4 := by rw [atTime_succ, a3]; exact step3
  rw [atTime_succ, a4]; exact step4

/-- Helper: advance `atTime` by composing a prefix reachability with a
time-invariant local step sequence. -/
theorem atTime_compose_returnMachine
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial mid final : StructuredWasmState Host} {t k : Nat}
    (hPre : atTime (returnMachine cache trap wm env) initial t = .inr mid)
    (hSuf : atTime (returnMachine cache trap wm env) mid k = .inr final) :
    atTime (returnMachine cache trap wm env) initial (t + k) = .inr final := by
  induction k generalizing final with
  | zero => cases hSuf; exact hPre
  | succ k ih =>
      rw [atTime_succ] at hSuf
      cases hPrev : atTime (returnMachine cache trap wm env) mid k with
      | inl _ => rw [hPrev] at hSuf; cases hSuf
      | inr s =>
          rw [hPrev] at hSuf
          rw [Nat.add_succ, atTime_succ, ih hPrev]
          exact success_at_time hSuf (t + k)

end FirTalos.HostedSteps
