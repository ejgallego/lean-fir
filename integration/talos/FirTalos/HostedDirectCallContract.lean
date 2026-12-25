import Batteries.Tactic.OpenPrivate
import FirTalos.HostedDirectCall
import Fir.LeanIR.InterpreterExamples

/-!
# Hosted Wave 4: Universally Quantified Multi-Function `MeetsContract` & Witnesses

Composes `HostedDirectCall` with `HostedBalancedRC`, `HostedReads`,
`HostedDecrement`, `HostedConstructors`, and `HostedCases` into a universally
quantified `MeetsContract (hostedModel services)` theorem for multi-function
`DirectCallProgram` modules with:
- arbitrary finite internal direct-call chains (`fap`) across non-empty frame stacks,
- arbitrary non-tail self-recursion and mutual recursion,
- arbitrary multi-arm normalized `.cases` (`scalarUInt8` and `objectTag` via `getTag`),
- full `BalancedRCBody` operations (checked/unchecked nonpersistent `inc`/`dec`,
  persistent `inc`/`dec`, heap-allocating and immediate constructors, scalar
  literals, projections, unbox, `isShared`),
- terminating runs, genuine heap exhaustion cuts (`ValidCut` + `NoExhaustionWithinHeadroom`),
  and silently diverging recursive runs.

Also provides four concrete executable witnesses proved directly as instances
of `DirectCallProgram.meetsContract` / `DirectCallProgram.behavior`:
1. Two-function helper call (`callerWrap` → `helperWrap`) with heap allocation and RC (`MeetsContract`),
2. Strict-ownership recursive countdown & heap accumulator (`countdownWrap`) with
   `scalarUInt8` `.cases`, non-tail self-recursion, and heap allocation (`MeetsContract`),
3. Diverging mutual recursion (`ping` ↔ `pong`, `MeetsContract`),
4. Arbitrary-depth recursive linked-chain copy (`copyChain`) with `getTag` `.cases`,
   `oproj`, `inc`/`dec`, heap allocation, and non-tail self-recursion (`DirectCallProgram.behavior`).
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private Fir.LeanIR.Spec.RC.bindList Fir.LeanIR.Spec.RC.bind_eq from Fir.LeanIR.Spec.OwnershipParams
open private split_program Elided.lower from FirTalos.HostedContinuation
open private return_compiled return_source return_adapted from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private load_constructor from FirTalos.HostedConstructors
open private alloc_return from FirTalos.HostedAllocation
open private no_fields from FirTalos.HostedInline
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private bind_success from FirTalos.HostedEntry
open private findDecl_of_nameUnique_mem from FirTalos.HostedBackend
open private validateFunctionWithIndex validateModuleShapeWithIndex
  firstDuplicateIndexed? firstDuplicateIndexed?_none_nodup insertDeclarationCall from Fir.Wasm.Validate
open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower
open private validator_bind_ok from FirTalos.HostedReadResolver
open private PersistentPreserved persistentPreserved_refl persistentPreserved_trans
  persistentPreserved_alloc persistentPreserved_retains persistentPreserved_release
  genuineCaches_of_persistentPreserved NoFail noFail_pure noFail_bind noFail_need
  noFail_ensure noFail_live noFail_ctorAt noFail_checkedValue noFail_continueLet
  noFail_scopeArg noFail_arrayMapM noFail_tag noFail_scalarRead noFail_unbox
  noFail_releaseAt spec_stopped step_ret_nil_stops from FirTalos.HostedBalancedRC

/-! ## 1. `localsNodup`, `callSignature?`, `KindSound` preservation, and symbolic validation -/

theorem validateFunction_localsNodup {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    (hMem : fn ∈ source.functions) :
    ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup := by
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
  cases hDup : firstDuplicateIndexed? ((fn.params ++ fn.locals).map fun x => x.1) with
  | some dup =>
      simp only [hDup, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFnOk
      cases hFnOk
  | none =>
      have hFVarNd : ((fn.params ++ fn.locals).map fun x => x.1).toList.Nodup :=
        firstDuplicateIndexed?_none_nodup _ hDup
      have hMapEq : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name) =
          (((fn.params ++ fn.locals).map fun x => x.1).toList.map FVarId.name) := by
        simp [Array.toList_map, Array.toList_append, List.map_map]; rfl
      rw [hMapEq]
      exact hFVarNd.map fun a b h => by cases a; cases b; cases h; rfl

theorem validateModule_functionsNodup {source : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule source = .ok ()) :
    (source.functions.toList.map (·.name)).Nodup := by
  unfold Fir.Wasm.validateModule at hValid
  obtain ⟨_, hShape, _⟩ := bind_success hValid
  unfold validateModuleShapeWithIndex at hShape
  dsimp only at hShape
  cases hDup : firstDuplicateIndexed? (source.functions.map (·.name)) with
  | some _ =>
      rw [hDup] at hShape
      simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hShape
  | none =>
      have hNd := firstDuplicateIndexed?_none_nodup _ hDup
      simpa [Array.toList_map] using hNd

theorem fnCheckContext_localKind?_eq {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (x : FVarId) :
    (fnCheckContext source fn).localKind? x =
      findLocalKind? (fn.params.toList ++ fn.locals.toList) x := by
  simp only [fnCheckContext, validationContext, CheckContext.localKind?]
  rw [← Array.foldl_toList, Array.toList_append]
  rw [foldl_insert_localKind_eq_findLocalKind? _ hNodup _ x (fun _ _ => by
    rw [Std.HashMap.get?_eq_getElem?]; simp)]
  cases findLocalKind? (fn.params.toList ++ fn.locals.toList) x with
  | some k => rfl
  | none => rw [Std.HashMap.get?_eq_getElem?]; simp

theorem fnCheckContext_callSignature?_decl {source : Fir.Wasm.Module}
    {callerFn calleeFn : Fir.Wasm.Function} {name : Name}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    (hNoImport : findImportTarget? source (.declaration name) = none)
    (hMem : calleeFn ∈ source.functions)
    (hName : calleeFn.name = name) :
    (fnCheckContext source callerFn).callSignature? (.declaration name) =
      some calleeFn.signature := by
  have hFnNd := validateModule_functionsNodup hValid
  have hImpNone : ∀ imp ∈ source.imports.toList, imp.declaration? ≠ some name := by
    intro imp hM hEq
    have hIn : imp ∈ source.imports := Array.mem_toList_iff.mp hM
    have hAny : (source.imports.findIdx? (fun i => i.declaration? == some name)).isSome = true := by
      rw [Array.findIdx?_isSome]
      exact Array.any_eq_true'.mpr ⟨imp, hIn, by simp [hEq]⟩
    unfold findImportTarget? at hNoImport
    simp [hNoImport] at hAny
  have hAfterImports :
      (source.imports.foldl
        (init := Std.HashMap.emptyWithCapacity (source.imports.size + source.functions.size))
        fun calls import_ =>
          match import_.declaration? with
          | some n => insertDeclarationCall calls n import_.signature
          | none => calls).get? name = none := by
    rw [← Array.foldl_toList]
    have go : ∀ (imps : List Fir.Wasm.Import) (m : Std.HashMap Name Signature),
        (∀ imp ∈ imps, imp.declaration? ≠ some name) → m.get? name = none →
        (imps.foldl (fun calls import_ =>
          match import_.declaration? with
          | some n => insertDeclarationCall calls n import_.signature
          | none => calls) m).get? name = none := by
      intro imps
      induction imps with
      | nil => intro _ _ hm; exact hm
      | cons imp rest ih =>
          intro m hAll hm
          rw [List.foldl_cons]
          apply ih _ (fun i hi => hAll i (List.mem_cons_of_mem _ hi))
          cases hD : imp.declaration? with
          | none => exact hm
          | some n =>
              have hNe : n ≠ name := fun hEq => hAll imp (by simp) (by rw [hD, hEq])
              unfold insertDeclarationCall
              dsimp only
              by_cases hC : m.contains n = true
              · rw [ite_eq_left hC]; exact hm
              · rw [ite_eq_right hC]
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
                  beq_eq_false_iff_ne.mpr hNe, ← Std.HashMap.get?_eq_getElem?]
                simpa using hm
    exact go source.imports.toList _ hImpNone (by rw [Std.HashMap.get?_eq_getElem?]; simp)
  have hFoldFns : ∀ (fns : List Fir.Wasm.Function) (m : Std.HashMap Name Signature),
      (fns.map (·.name)).Nodup → calleeFn ∈ fns → m.get? name = none →
      (fns.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) m).get? name =
        some calleeFn.signature := by
    intro fns
    induction fns with
    | nil => intro _ _ h; cases h
    | cons f rest ih =>
        intro m hNd hM hm
        have hNdC := List.nodup_cons.mp hNd
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hM with rfl | hT
        · have hNotCont : m.contains calleeFn.name = false := by
            rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hName, hm]
            rfl
          have hIns : (insertDeclarationCall m calleeFn.name calleeFn.signature).get? name =
              some calleeFn.signature := by
            unfold insertDeclarationCall
            rw [hName] at hNotCont
            rw [Std.HashMap.get?_eq_getElem?, hName, hNotCont]
            simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert,
              beq_self_eq_true]
          have hStay : ∀ (rs : List Fir.Wasm.Function) (m' : Std.HashMap Name Signature),
              m'.get? name = some calleeFn.signature →
              (rs.foldl (fun calls g => insertDeclarationCall calls g.name g.signature) m').get? name =
                some calleeFn.signature := by
            intro rs
            induction rs with
            | nil => intro _ h; exact h
            | cons g gs ihG =>
                intro m' hm'
                rw [List.foldl_cons]
                apply ihG
                unfold insertDeclarationCall
                by_cases hC : m'.contains g.name = true
                · rw [ite_eq_left hC]; exact hm'
                · rw [ite_eq_right hC]
                  have hNe : g.name ≠ name := by
                    intro hEq; rw [hEq] at hC
                    have hT' : m'.contains name = true := by
                      rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hm']
                      rfl
                    exact hC hT'
                  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
                    beq_eq_false_iff_ne.mpr hNe, ← Std.HashMap.get?_eq_getElem?]
                  simpa using hm'
          exact hStay rest _ hIns
        · have hNe : f.name ≠ name := fun hEq =>
            hNdC.1 (List.mem_map.mpr ⟨calleeFn, hT, hName.trans hEq.symm⟩)
          apply ih _ hNdC.2 hT
          unfold insertDeclarationCall
          by_cases hC : m.contains f.name = true
          · rw [ite_eq_left hC]; exact hm
          · rw [ite_eq_right hC]
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
              beq_eq_false_iff_ne.mpr hNe, ← Std.HashMap.get?_eq_getElem?]
            simpa using hm
  simp only [fnCheckContext, validationContext, CheckContext.callSignature?,
    CheckIndex.callSignature?, Module.checkIndex]
  rw [← Array.foldl_toList]
  exact hFoldFns source.functions.toList _ hFnNd (Array.mem_toList_iff.mpr hMem) hAfterImports

theorem KindSound.bind {locals : LocalKinds} {sc : Spec.Scope .bits32}
    {y : FVarId} {v : Spec.Value .bits32}
    (hKS : KindSound locals sc)
    (hVal : ∀ k, findLocalKind? locals y = some k → ValueMatchesKind k v) :
    KindSound locals (Spec.boundScope sc y v) := by
  intro x w k hGet hKind
  have hLook := Spec.need_ok hGet
  simp only [Spec.boundScope, List.lookup] at hLook
  by_cases hEq : (x == y) = true
  · simp only [hEq, Option.some.injEq] at hLook
    subst w
    have hXY : x = y := beq_iff_eq.mp hEq
    subst hXY
    exact hVal k hKind
  · simp only [hEq] at hLook
    exact hKS (by simp [Spec.Scope.get, Spec.need, hLook]) hKind

theorem checkInstructions_let_rest_kind {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {y : FVarId} {valCode restCode : List Instruction} {flow : Flow}
    {P : AbiKind → Prop}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hVal : ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContext source fn) (some s) valCode = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ P k)
    (hOk : checkInstructions (fnCheckContext source fn) (some [])
      (valCode ++ [.localSet y] ++ restCode) = .ok flow) :
    ∃ k ky flow', P k ∧
      findLocalKind? (fn.params.toList ++ fn.locals.toList) y = some ky ∧
      k.leanCompatible ky = true ∧
      checkInstructions (fnCheckContext source fn) (some []) restCode = .ok flow' := by
  let ctx := fnCheckContext source fn
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  rw [checkInstructions_append] at hOk
  obtain ⟨fPre, hFPre, hOk⟩ := bind_success hOk
  obtain ⟨fRest, hFRest, _⟩ := bind_success hOk
  rw [checkInstructions_append] at hFPre
  obtain ⟨fVal, hFVal, hFPre⟩ := bind_success hFPre
  obtain ⟨fSet, hFSet, hPreEq⟩ := bind_success hFPre
  simp only [pure, Except.pure, Except.ok.injEq] at hPreEq
  obtain ⟨k, hFall, hPk⟩ := hVal [] fVal hFVal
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
          have hCompatAndRem : k.leanCompatible ky = true ∧ rem = [] := by
            unfold popKinds at hPop
            simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
              List.take_zero, List.drop_zero] at hPop
            by_cases hM : stackMatches [k] [ky] = true
            · simp only [hM, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPop
              exact ⟨by simpa [stackMatches] using hM, hPop.symm⟩
            · simp [hM, throw, throwThe, MonadExceptOf.throw] at hPop
          obtain ⟨hCompat, rfl⟩ := hCompatAndRem
          simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map, Except.ok.injEq] at h1
          subst f1
          simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at h2
          subst f2
          have hPreFall : fPre.fallthrough = some [] := by rw [← hPreEq]
          rw [hPreFall] at hFRest
          have hFindY : findLocalKind? (fn.params.toList ++ fn.locals.toList) y = some ky := by
            rw [← fnCheckContext_localKind?_eq hNodup]; exact hLk
          exact ⟨k, ky, fRest, hPk, hFindY, hCompat, hFRest⟩

theorem checkInstructions_scalarUInt8_discr_kind {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {x : FVarId} {c : UInt32} {thenB elseB : List Instruction} {flow : Flow}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hOk : checkInstructions (fnCheckContext source fn) (some [])
      [.localGet x, .i32Const .uint8 c, .i32Eq, .ifElse thenB elseB] = .ok flow) :
    findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some .uint8 := by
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
      obtain ⟨f3, _, hF3, _, _⟩ := checkInstructions_cons_ok hT2
      simp only [Option.map, List.nil_append, List.cons_append] at hF3
      cases kx with
      | uint8 => rw [← fnCheckContext_localKind?_eq hNodup]; exact hLk
      | _ =>
          simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map, AbiKind.valueType, AbiKind.refines,
            List.length_cons, List.length_nil,
            throw, throwThe, MonadExceptOf.throw] at hF3
          cases hF3

theorem lowerDecl_resultKind_sound {program : ImpureProgram} {decl : Spec.Decl}
    {body : Spec.Code} {fn : Fir.Wasm.Function} {ty : ImpureType}
    (isCode : decl.value = .code body)
    (hTy : ImpureType.ofExpr? decl.type = some ty)
    (hKept : ty ≠ .erased ∧ ty ≠ .void)
    (hLower : lowerDecl program #[] decl = .ok (some fn)) :
    ∃ kRet, fn.results = #[kRet] ∧
      ∀ ky v, kRet.leanCompatible ky = true → v.matchesType ty = true → ValueMatchesKind ky v := by
  obtain ⟨_, _, _, _, results, _, _, _, _, hRes, _, _, hFnRes, _, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields (closureCandidates? := none) isCode hLower
  have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type ty hTy
  have hSome : ∃ kDecl, Fir.Wasm.impureTypeToAbiKind? ty = some kDecl := by
    cases ty with
    | void => exact False.elim (hKept.2 rfl)
    | erased => exact False.elim (hKept.1 rfl)
    | scalar s => cases s <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  obtain ⟨kDecl, hKDecl⟩ := hSome
  have hResCompat : ∃ kRet, results = #[kRet] ∧ kRet.leanCompatible kDecl = true := by
    cases hEff : Fir.Wasm.effectiveDeclarationResultKind? decl with
    | none =>
        rw [hEff] at hRes
        have hRK : Fir.Wasm.resultKinds decl.type = .ok #[kDecl] := by
          simp [Fir.Wasm.resultKinds, hAbi, hKDecl, Bind.bind, Except.bind, pure, Except.pure]
        rw [hRK] at hRes; cases hRes
        exact ⟨kDecl, rfl, by cases kDecl <;> rfl⟩
    | some kEff =>
        rw [hEff] at hRes
        simp only at hRes
        refine ⟨kEff, hRes, ?_⟩
        unfold Fir.Wasm.effectiveDeclarationResultKind? at hEff
        rw [hAbi, hKDecl] at hEff
        simp only [Bind.bind, Option.bind] at hEff
        by_cases hTo : (kDecl != .tobject) = true
        · simp only [hTo, ↓reduceIte, pure, Option.some.injEq] at hEff
          subst kEff; cases kDecl <;> rfl
        · have hIsTo : kDecl = .tobject := by cases kDecl <;> simp_all
          subst kDecl
          simp only [hTo, Bool.false_eq_true, ↓reduceIte, isCode] at hEff
          cases hP : declaredParameterKinds? decl with
          | none => simp [hP] at hEff; subst kEff; rfl
          | some ls =>
              simp only [hP] at hEff
              cases hA : straightLineResultKind? ls body with
              | none => simp [hA] at hEff; subst kEff; rfl
              | some act =>
                  simp only [hA] at hEff
                  by_cases hRef : act.refines .tobject = true
                  · simp only [hRef, ↓reduceIte, Option.some.injEq] at hEff
                    subst kEff
                    cases act <;> simp [AbiKind.refines, AbiKind.leanCompatible, AbiKind.isObjectLike] at hRef ⊢
                  · simp only [hRef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEff
                    subst kEff; rfl
  obtain ⟨kRet, rfl, hRetCompat⟩ := hResCompat
  refine ⟨kRet, hFnRes, ?_⟩
  intro ky v hCompat hMatch
  have hVMDecl := valueMatchesKind_of_matchesType hKDecl hMatch
  have hVMRet := (valueMatchesKind_of_leanCompatible_iff hRetCompat).mpr hVMDecl
  exact (valueMatchesKind_of_leanCompatible_iff hCompat).mp hVMRet

private theorem checkInstructions_runtimeCall_sig {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {op : RuntimeOp} {s : OperandStack} {f : Flow}
    (hOk : checkInstructions (fnCheckContext source fn) (some s) [.call (.runtime op)] = .ok f) :
    (fnCheckContext source fn).callSignature? (.runtime op) = some op.signature := by
  obtain ⟨f1, _, hF1, _, _⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorCall] at hF1
  cases hSig : (fnCheckContext source fn).callSignature? (.runtime op) with
  | none => simp [hSig] at hF1
  | some sig =>
      simp only [fnCheckContext, validationContext, CheckContext.callSignature?,
        CheckIndex.callSignature?] at hSig ⊢
      split at hSig <;> simp_all

private theorem checkInstructions_call_exact_result {ctx : CheckContext} {target : CallTarget}
    {s : OperandStack} {f : Flow} {sig : Signature} {kRes : AbiKind}
    (hSig : ctx.callSignature? target = some sig) (hRes : sig.results = #[kRes])
    (hOk : checkInstructions ctx (some s) [.call target] = .ok f) :
    f.fallthrough = some (s.take (s.length - sig.params.size) ++ [kRes]) := by
  obtain ⟨f1, f2, hF1, hF2, rfl⟩ := checkInstructions_cons_ok hOk
  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hF2; subst f2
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
      simp only [hPop, hRes, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map, Except.ok.injEq] at hF1
      subst f1
      simp [hRemEq]

private theorem checkInstructions_unary_runtime_push {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {x : FVarId} {op : RuntimeOp} {kRes p : AbiKind}
    (hSig : op.signature = { params := #[p], results := #[kRes] }) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContext source fn) (some s)
        [.localGet x, .call (.runtime op)] = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = kRes := by
  intro s f hOk
  obtain ⟨f1, ft1, hF1, hT1, rfl⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : (fnCheckContext source fn).localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1; subst f1
      simp only [Option.map] at hT1
      have hCallSig := checkInstructions_runtimeCall_sig (s := s ++ [kx]) hT1
      have hFall := checkInstructions_call_exact_result hCallSig (kRes := kRes) (by simp [hSig]) hT1
      rw [hSig] at hFall
      have hTake : (s ++ [kx]).take ((s ++ [kx]).length - 1) = s := by simp
      exact ⟨kRes, by simpa [hTake] using hFall, rfl⟩

private theorem checkInstructions_literal_push {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {lit : LCNF.LitValue} {k : AbiKind} (scalar : ¬∃ p, RuntimeLiteral lit p) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContext source fn) (some s) (compileLiteral k lit) = .ok f →
      ∃ k', f.fallthrough = some (s ++ [k']) ∧
        (match lit with
         | .uint8 _ => k' = .uint8
         | .uint16 _ => k' = .uint16
         | .uint32 _ => k' = .uint32
         | .uint64 _ => k' = .uint64
         | .usize _ => k' = .usize
         | _ => False) := by
  intro s f hOk
  cases lit with
  | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
  | str s' => exact False.elim (scalar ⟨_, .str s'⟩)
  | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
      simp only [compileLiteral] at hOk
      obtain ⟨f1, f2, hF1, hF2, rfl⟩ := checkInstructions_cons_ok hOk
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hF2; subst f2
      simp only [checkInstruction, AbiKind.valueType,
        show (ValueType.i32 == ValueType.i32) = true from rfl,
        show (ValueType.i64 == ValueType.i64) = true from rfl,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF1
      subst f1
      exact ⟨_, rfl, rfl⟩

private theorem checkInstructions_allocCtor_push {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {kinds : Array AbiKind} {result : AbiKind}
    (hSz : kinds.size = raw.size) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContext source fn) (some s)
        ((raw.map operand).toList ++ [.call (.runtime (.allocCtor info kinds result))]) = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = result := by
  intro s f hOk
  have hOpArgs : ∀ i ∈ (raw.map operand).toList, DeclArgInst i := by
    intro i hi
    rw [Array.toList_map] at hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    cases a with
    | erased => exact .erased
    | fvar y => exact .localGet y
    | type _ h => nomatch h
  rw [checkInstructions_append] at hOk
  obtain ⟨fArgs, hFArgs, hOk⟩ := bind_success hOk
  obtain ⟨fCall, hFCall, hEq⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hEq
  obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_declArgs_push hOpArgs s fArgs hFArgs
  rw [hFallArgs] at hFCall
  have hCallSig := checkInstructions_runtimeCall_sig hFCall
  have hFall := checkInstructions_call_exact_result hCallSig (kRes := result) (by rfl) hFCall
  have hLenEq : ks.length = kinds.size := by simpa [hSz] using hLenKs
  refine ⟨result, ?_, rfl⟩
  rw [← hEq]
  simpa [RuntimeOp.signature, List.length_append, hLenEq, Nat.add_sub_cancel, List.take_left] using hFall

private theorem letValueKind_of_matchesType {d : LCNF.LetDecl .impure} {k : AbiKind}
    {t : ImpureType} {v : Spec.Value .bits32}
    (hLVK : Fir.Wasm.checkedAbiKind d.type = .ok k)
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hNotVoid : t ≠ .void) (hNotErased : t ≠ .erased)
    (hMatch : v.matchesType t = true) :
    ValueMatchesKind k v := by
  unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVK
  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type t hTy] at hLVK
  have hAbiSome : ∃ k', Fir.Wasm.impureTypeToAbiKind? t = some k' := by
    cases t with
    | void => exact False.elim (hNotVoid rfl)
    | erased => exact False.elim (hNotErased rfl)
    | scalar s => cases s <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  obtain ⟨k', hK'⟩ := hAbiSome
  rw [hK'] at hLVK
  simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLVK
  subst hLVK
  exact valueMatchesKind_of_matchesType hK' hMatch

private theorem letValueKind_of_compileLetValue {ctx : Fir.Wasm.Context}
    {d : LCNF.LetDecl .impure} {code : List Instruction}
    (hComp : compileLetValue ctx d = .ok code) :
    ∃ k, Fir.Wasm.letValueKind d = .ok k := by
  unfold compileLetValue at hComp
  obtain ⟨k, hK, _⟩ := bind_success hComp
  exact ⟨k, hK⟩

private theorem evalLet_bound_matchesType
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    {t : ImpureType} {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hKept : t ≠ .erased ∧ t ≠ .void)
    (hStep : Spec.step mod policy oracle ⟨.code sc (.let d tail), sFrames, rt⟩ =
      .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := h' }⟩)
    (hNotCall : (∃ l, d.value = .lit l) ∨ (∃ info raw, d.value = .ctor info raw) ∨ ReadBinding d) :
    v.matchesType t = true := by
  have hEval := evalLet_of_step (st := ⟨.code sc (.let d tail), sFrames, rt⟩) rfl hStep
  unfold Spec.evalLet at hEval
  simp only [hTy, Spec.need, Bind.bind, Except.bind] at hEval
  have finish : ∀ {h'' : Spec.Heap .bits32} {w : Spec.Value .bits32},
      Spec.continueLet { control := .code sc (.let d tail), frames := sFrames, rt := { rt with heap := h'' } }
        sc d.fvarId t tail w =
        .ok ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := h' }⟩ →
      v.matchesType t = true := by
    intro h'' w hc
    unfold Spec.continueLet Spec.checkedValue at hc
    have hCond : (t == .erased || t == .void) = false := by
      cases t <;> first | exact False.elim (hKept.1 rfl) | exact False.elim (hKept.2 rfl) | rfl
    simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨w', hChk, hEq⟩ := bind_success hc
    obtain ⟨_, hEns, hWEq⟩ := bind_success hChk
    cases hWEq
    simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq,
      Spec.Control.code.injEq, Spec.Scope.mk.injEq, Spec.boundScope, List.cons.injEq,
      Prod.mk.injEq] at hEq
    have hWEq' : w = v := hEq.1.1.1.1.2
    subst w
    unfold Spec.ensure at hEns; split at hEns <;> simp_all
  rcases hNotCall with ⟨l, rhs⟩ | ⟨info, raw, rhs⟩ | kind
  · rw [rhs] at hEval; obtain ⟨⟨_, _⟩, _, hEval⟩ := bind_success hEval; exact finish hEval
  · rw [rhs] at hEval
    obtain ⟨_, _, hEval⟩ := bind_success hEval
    split at hEval
    · obtain ⟨_, _, hEval⟩ := bind_success hEval
      exact finish hEval
    · obtain ⟨_, _, hEval⟩ := bind_success hEval
      exact finish hEval
  · cases kind with
    | object _ _ rhs _ =>
        rw [rhs] at hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        exact finish hEval
    | usize _ _ rhs =>
        rw [rhs] at hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        exact finish hEval
    | scalar _ _ _ rhs _ =>
        rw [rhs] at hEval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            exact finish hEval
        | _ => simp [throw] at hEval
    | unbox _ rhs _ =>
        rw [rhs] at hEval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            exact finish hEval
        | _ => simp [throw] at hEval
    | shared _ rhs =>
        rw [rhs] at hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        exact finish hEval

/-! ## 2. Multi-frame source progress & `Spec.Check` helpers -/

private theorem check_cases_normalized_and_alts {g : Spec.Check.Context}
    {cs : LCNF.Cases .impure}
    (checked : Spec.Check.code g (.cases cs) = .ok ()) :
    Spec.Check.normalized g cs.alts.toList = true ∧
    ∀ alt ∈ cs.alts.toList, ∃ g', Spec.Check.code g' alt.getCode = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, hNorm, checked⟩ := validator_bind_ok checked
  have hNormTrue : Spec.Check.normalized g cs.alts.toList = true := by
    unfold Spec.Check.requireThat at hNorm
    split at hNorm
    · rename_i hAll; exact (Bool.and_eq_true _ _ |>.mp hAll).2
    · cases hNorm
  have go : ∀ (alts : List (LCNF.Alt .impure)) (fb : Option Nat),
      Spec.Check.alternatives g cs.discr fb alts = .ok () →
      ∀ alt ∈ alts, ∃ g', Spec.Check.code g' alt.getCode = .ok () := by
    intro alts
    induction alts with
    | nil => intro _ _ _ h; cases h
    | cons a rest ih =>
        intro fb hA alt hMem
        cases a with
        | alt _ _ _ h => nomatch h
        | ctorAlt i b =>
            unfold Spec.Check.alternatives at hA
            obtain ⟨_, hHead, hTail⟩ := validator_bind_ok hA
            rcases List.mem_cons.mp hMem with rfl | hR
            · exact ⟨_, hHead⟩
            · exact ih _ hTail alt hR
        | default b =>
            unfold Spec.Check.alternatives at hA
            obtain ⟨_, hHead, hTail⟩ := validator_bind_ok hA
            rcases List.mem_cons.mp hMem with rfl | hR
            · exact ⟨_, hHead⟩
            · exact ih _ hTail alt hR
  exact ⟨hNormTrue, go cs.alts.toList none checked⟩

private theorem check_let_tail_dc' {g : Spec.Check.Context}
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

private theorem check_inc_tail_dc' {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {tail : Spec.Code}
    (checked : Spec.Check.code g (.inc x amount check persistent tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_dec_tail_dc' {g : Spec.Check.Context}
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

private theorem progress_of_runCode_noFail_frames
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {body : Spec.Code} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, sFrames, rt⟩)
    (nf : NoFail (Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, sFrames, rt⟩ sc body)) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc body, sFrames, rt⟩ = .inr next := by
  cases hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, sFrames, rt⟩ sc body with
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

private theorem noFail_discriminator (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.discriminator h v) := by
  unfold Spec.discriminator
  cases v with
  | erased => intro _ e; cases e
  | scalar sv =>
      cases sv with
      | uint8 _ => exact noFail_pure _
      | _ => intro _ e; cases e
  | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_pure _
      | heap _ => exact noFail_bind (noFail_ctorAt _ _) fun _ => noFail_pure _

private theorem cases_progress_frames
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {cs : LCNF.Cases .impure} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atCases : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.cases cs), sFrames, rt⟩) :
    ∃ discr tag alt,
      sc.get cs.discr = .ok discr ∧
      Spec.discriminator rt.heap discr = .ok tag ∧
      cs.alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some alt ∧
      (∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o ⟨.code sc (.cases cs), sFrames, rt⟩ =
        .inr ⟨.code sc alt.getCode, sFrames, rt⟩) := by
  have hProg : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.cases cs), sFrames, rt⟩ = .inr next := by
    apply progress_of_runCode_noFail_frames safe traceEq atCases
    dsimp only [Spec.runCode]
    refine noFail_bind (noFail_need _) fun discr =>
      noFail_bind (noFail_discriminator _ _) fun tag =>
      noFail_bind (noFail_need _) fun alt => ?_
    cases alt with
    | alt _ _ _ h => nomatch h
    | default _ => exact noFail_pure _
    | ctorAlt info _ =>
        dsimp only
        split
        · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
        · exact noFail_pure _
  obtain ⟨next, hStep⟩ := hProg
  have hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc (.cases cs), sFrames, rt⟩ sc (.cases cs) = .ok next := by
    unfold Spec.step Spec.advance at hStep
    dsimp only at hStep
    cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
        ⟨.code sc (.cases cs), sFrames, rt⟩ sc (.cases cs) with
    | error e => rw [hR] at hStep; cases e <;> simp [bind, Except.bind] at hStep
    | ok m => rw [hR] at hStep; simp [bind, Except.bind, pure, Except.pure] at hStep; subst m; rfl
  have hRunOrig := hRun
  simp only [Spec.runCode] at hRun
  obtain ⟨discr, hGet, hRun⟩ := bind_success hRun
  obtain ⟨tag, hDiscr, hRun⟩ := bind_success hRun
  obtain ⟨alt, hAltNeed, hRun⟩ := bind_success hRun
  have hFind : cs.alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some alt := by
    unfold Spec.need at hAltNeed; split at hAltNeed <;> cases hAltNeed; assumption
  have hNextEq : next = ⟨.code sc alt.getCode, sFrames, rt⟩ := by
    cases alt with
    | alt _ _ _ h => nomatch h
    | default _ => simp [pure, Except.pure] at hRun; exact hRun.symm
    | ctorAlt info _ =>
        dsimp only at hRun
        split at hRun
        · obtain ⟨_, _, hRun⟩ := bind_success hRun
          simp [pure, Except.pure] at hRun; exact hRun.symm
        · simp [pure, Except.pure] at hRun; exact hRun.symm
  subst next
  refine ⟨discr, tag, alt, hGet, hDiscr, hFind, ?_⟩
  intro o
  simp [Spec.step, Spec.advance, hRunOrig, bind, Except.bind, pure, Except.pure]

private theorem directCall_progress_frames
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
    {tail : Spec.Code} {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atCall : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (hValue : d.value = .fap callee args)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hRegular : (mod.metaOf callee).initClass = .regular)
    (hCalleeCode : calleeDecl.value = .code calleeBody) :
    ∃ letTy rawVals calleeTy calleeEnv,
      ImpureType.ofExpr? d.type = some letTy ∧
      args.mapM sc.arg = .ok rawVals ∧
      ImpureType.ofExpr? calleeDecl.type = some calleeTy ∧
      Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv := by
  have hProg1 : ∃ mid, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr mid := by
    apply progress_of_runCode_noFail_frames safe traceEq atCall
    dsimp only [Spec.runCode]
    unfold Spec.evalLet
    rw [hValue]
    exact noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg sc) args) fun _ => noFail_pure _
  obtain ⟨mid, hStep1⟩ := hProg1
  have hRun1 : Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc (.let d tail), sFrames, rt⟩ sc d tail = .ok mid := by
    unfold Spec.step Spec.advance at hStep1
    simp only [Spec.runCode] at hStep1
    cases hE : Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
        ⟨.code sc (.let d tail), sFrames, rt⟩ sc d tail with
    | error e => rw [hE] at hStep1; cases e <;> simp [bind, Except.bind] at hStep1
    | ok m => rw [hE] at hStep1; simp [bind, Except.bind, pure, Except.pure] at hStep1; subst m; rfl
  unfold Spec.evalLet at hRun1
  rw [hValue] at hRun1
  obtain ⟨letTy, hLetNeed, hRun1⟩ := bind_success hRun1
  have hLetTy : ImpureType.ofExpr? d.type = some letTy := by
    unfold Spec.need at hLetNeed; split at hLetNeed <;> cases hLetNeed; assumption
  obtain ⟨rawVals, hRaw, hMidEq⟩ := bind_success hRun1
  simp only [pure, Except.pure, Except.ok.injEq] at hMidEq
  subst mid
  have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) =
      .inr ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ := by
    rw [Spec.atTime, atCall]; exact hStep1
  have hNoFailInvoke : NoFail (Spec.invoke mod oracle
      ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ callee rawVals) := by
    unfold Spec.invoke
    simp only [hFind, hRegular, hCalleeCode, Spec.need, Bind.bind, Except.bind]
    refine noFail_bind ?_ fun _ =>
      noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
    intro why eq
    cases hEqSz : (calleeDecl.params.size == rawVals.size) with
    | false =>
        unfold Spec.bindParams at eq
        simp [hEqSz, Spec.ensure, Bind.bind, Except.bind] at eq
    | true =>
        have hSz : calleeDecl.params.size = rawVals.size := beq_iff_eq.mp hEqSz
        rw [Fir.LeanIR.Spec.RC.bind_eq [] hSz] at eq
        have go : ∀ (ps : List Spec.Param) (vs : List (Spec.Value .bits32)) (acc : Spec.Env .bits32),
            NoFail (Fir.LeanIR.Spec.RC.bindList acc ps vs) := by
          intro ps
          induction ps with
          | nil => intro vs acc; cases vs with | nil => exact noFail_pure _ | cons _ _ => intro _ h; cases h
          | cons p ps' ih =>
              intro vs acc
              cases vs with
              | nil => intro _ h; cases h
              | cons v vs' =>
                  simp only [Fir.LeanIR.Spec.RC.bindList]
                  exact noFail_bind (noFail_need _) fun _ =>
                    noFail_bind (noFail_checkedValue _ _) fun _ => ih vs' _
        exact go calleeDecl.params.toList rawVals.toList [] why eq
  cases hInv : Spec.invoke mod oracle
      ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ callee rawVals with
  | error err =>
      cases err with
      | failure why => exact False.elim (hNoFailInvoke why hInv)
      | invalid =>
          have wrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 2) = .inl (.goesWrong input.rt.trace) := by
            rw [Spec.atTime, hAt1]
            simp [Spec.step, Spec.advance, hInv, traceEq, bind, Except.bind]
          exact False.elim (safe (n + 2) wrong)
  | ok _ =>
      unfold Spec.invoke at hInv
      simp only [hFind, hRegular, hCalleeCode, Spec.need, Bind.bind, Except.bind] at hInv
      obtain ⟨calleeEnv, hBind, hInv⟩ := bind_success hInv
      obtain ⟨calleeTy, hCTyNeed, hInv⟩ := bind_success hInv
      have hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy := by
        cases hO : ImpureType.ofExpr? calleeDecl.type with
        | none => rw [hO] at hCTyNeed; cases hCTyNeed
        | some t => rw [hO] at hCTyNeed; cases hCTyNeed; rfl
      exact ⟨letTy, rawVals, calleeTy, calleeEnv, hLetTy, hRaw, hCalleeTy, hBind⟩

private theorem return_frame_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32}
    {callerSc : Spec.Scope .bits32} {y : FVarId} {letTy : ImpureType}
    {tail : Spec.Code} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atRet : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.ret v, .bind callerSc y letTy tail :: sFrames, rt⟩)
    (hKept : letTy ≠ .erased ∧ letTy ≠ .void) :
    v.matchesType letTy = true ∧
    ∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o
      ⟨.ret v, .bind callerSc y letTy tail :: sFrames, rt⟩ =
      .inr ⟨.code (Spec.boundScope callerSc y v) tail, sFrames, rt⟩ := by
  have hCond : (letTy == .erased || letTy == .void) = false := by
    cases letTy <;> first | exact False.elim (hKept.1 rfl) | exact False.elim (hKept.2 rfl) | rfl
  cases hMatch : v.matchesType letTy with
  | false =>
      have wrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong input.rt.trace) := by
        rw [Spec.atTime, atRet]
        simp [Spec.step, Spec.advance, Spec.continueLet, Spec.checkedValue, hCond, hMatch,
          Spec.ensure, traceEq, bind, Except.bind]
      exact False.elim (safe (n + 1) wrong)
  | true =>
      refine ⟨rfl, ?_⟩
      intro o
      simp [Spec.step, Spec.advance, Spec.continueLet, Spec.checkedValue, hCond, hMatch,
        Spec.ensure, Spec.boundScope, bind, Except.bind, pure, Except.pure]

private theorem enum_source_frames
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (ctor : d.value = .ctor info #[]) (tag : info.isRef = false)
    (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
    (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩) :
    ∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o ⟨.code sc (.let d tail), sFrames, rt⟩ =
      .inr ⟨.code (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))) tail, sFrames, rt⟩ := by
  intro o
  specialize safe (n + 1)
  rw [Spec.atTime, sourceAt] at safe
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

private theorem skip_step_frames {body tail : Spec.Code}
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (skip : Elided body tail)
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, sFrames, rt⟩) :
    ∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o ⟨.code sc body, sFrames, rt⟩ =
      .inr ⟨.code sc tail, sFrames, rt⟩ := by
  intro o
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

/-! ## 3. Multi-arm normalized `.cases` execution (`scalarUInt8` and `objectTag`) -/

private theorem normalized_default_tail {g : Spec.Check.Context}
    {b : Spec.Code} {rest : List (LCNF.Alt .impure)}
    (hNorm : Spec.Check.normalized g (.default b :: rest) = true) : rest = [] := by
  unfold Spec.Check.normalized at hNorm
  simp only [Spec.Check.normalized.go] at hNorm
  cases rest with
  | nil => rfl
  | cons _ _ => simp at hNorm

private theorem normalized_cons_ctor {g : Spec.Check.Context}
    {info : LCNF.CtorInfo} {b : Spec.Code} {rest : List (LCNF.Alt .impure)}
    (hNorm : Spec.Check.normalized g (.ctorAlt info b :: rest) = true) :
    Spec.Check.normalized g rest = true := by
  have go : ∀ (seen1 seen2 : List Nat) (alts : List (LCNF.Alt .impure)),
      (∀ x ∈ seen2, x ∈ seen1) →
      Spec.Check.normalized.go g seen1 alts = true →
      Spec.Check.normalized.go g seen2 alts = true := by
    intro seen1 seen2 alts
    induction alts generalizing seen1 seen2 with
    | nil => intro _ _; rfl
    | cons a rs ih =>
        intro hSub hGo
        cases a with
        | alt _ _ _ h => nomatch h
        | default _ => simpa [Spec.Check.normalized.go] using hGo
        | ctorAlt i _ =>
            simp only [Spec.Check.normalized.go, Bool.and_eq_true, Bool.not_eq_true'] at hGo ⊢
            refine ⟨⟨?_, hGo.1.2⟩, ih (i.cidx :: seen1) (i.cidx :: seen2) ?_ hGo.2⟩
            · cases hC : seen2.contains i.cidx with
              | false => rfl
              | true =>
                  have hIn1 : i.cidx ∈ seen1 := hSub i.cidx (List.contains_iff_mem.mp hC)
                  have hTrue1 : seen1.contains i.cidx = true := List.contains_iff_mem.mpr hIn1
                  rw [hTrue1] at hGo; cases hGo.1.1
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hSub x hx')
  unfold Spec.Check.normalized at hNorm ⊢
  simp only [Spec.Check.normalized.go, Bool.and_eq_true] at hNorm
  exact go [info.cidx] [] rest (fun _ h => False.elim (List.not_mem_nil h)) hNorm.2

/-- Execute ANY normalized multi-arm `.cases cs` (both `.scalarUInt8` and
`.objectTag` via `getTag`, with arbitrary constructor arms and optional
trailing `.default` arm, under arbitrary enclosing frames). -/
theorem cases_step_exec
    {mod : Spec.Module} {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {fn : Fir.Wasm.Function} {labels : LabelContext}
    {cs : LCNF.Cases .impure} {g : Spec.Check.Context}
    {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
    {am : AddrMap} {tables : ClosureTables}
    {discr : Spec.Value .bits32} {tag : Nat} {chosenAlt : LCNF.Alt .impure}
    {code : List Instruction} {program outer : Wasm.Program}
    {ls : Wasm.Locals} {store : Wasm.Store Host}
    {curLabels restWasm : List StructuredWasmFrame}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {initial : StructuredWasmState Host} {time : Nat} {flow : Flow}
    (hResolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hNorm : Spec.Check.normalized g cs.alts.toList = true)
    (hCompiled : compileCode (entryContext mod fn #[] none) (.cases cs) = .ok code)
    (hEmitted : instructions art.symbolic fn labels code = .ok program)
    (hChecked : checkInstructions (fnCheckContext art.symbolic fn) (some []) code = .ok flow)
    (hImage : LocalImage am sc (fun _ => True) fn ls)
    (_hEmpty : ls.values = [])
    (hKindSound : KindSound (fn.params.toList ++ fn.locals.toList) sc)
    (hHeap : HeapRel tables rt.heap store.host.runtime.heap am)
    (hReady : clearFailure store = store)
    (hGet : sc.get cs.discr = .ok discr)
    (hDiscr : Spec.discriminator rt.heap discr = .ok tag)
    (hFind : cs.alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some chosenAlt)
    (hAt : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), curLabels ++ restWasm⟩) :
    ∃ (branchCode : List Instruction) (branchProg : Wasm.Program)
      (branchLabels : LabelContext) (branchOuter : Wasm.Program)
      (extraLabels : List StructuredWasmFrame) (steps : Nat),
      compileCode (entryContext mod fn #[] none) chosenAlt.getCode = .ok branchCode ∧
      instructions art.symbolic fn branchLabels branchCode = .ok branchProg ∧
      (∃ bf, checkInstructions (fnCheckContext art.symbolic fn) (some []) branchCode = .ok bf) ∧
      AllLabels extraLabels ∧
      (steps > 0 ∨ sizeOf chosenAlt.getCode < sizeOf (LCNF.Code.cases cs)) ∧
      atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + steps) =
        .inr ⟨store, .running ls (branchProg ++ branchOuter),
          (extraLabels ++ curLabels) ++ restWasm⟩ := by
  let ctx := entryContext mod fn #[] none
  have hAdapted : CodeAdapted ctx art.symbolic fn labels (.cases cs) program :=
    ⟨code, hCompiled, hEmitted⟩
  obtain ⟨fallback, hFbComp, chainSym, hChainComp, hChainEmit⟩ :=
    FirTalos.Concrete.CodeAdapted.cases_eq hAdapted
  have hChainSymEq : chainSym = code := by
    have hCore := Fir.Wasm.finishCompileResult_eq_ok_iff.mp hCompiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at hCore
    simp only at hCore
    cases hFbM : Fir.Wasm.compileCaseFallbackWithM (Fir.Wasm.compileCodeCore ctx) cs.alts.toList with
    | none => rw [hFbM] at hCore; cases hCore
    | some r =>
        cases r with
        | error _ => rw [hFbM] at hCore; cases hCore
        | ok fb' =>
            rw [hFbM] at hCore
            have hFb'Ok := FirTalos.Concrete.compileCaseFallback_eq_ok_of_core hFbM
            have hFbEq : fb' = fallback := Except.ok.inj (hFb'Ok.symm.trans hFbComp)
            subst fb'
            have hCh'Ok := FirTalos.Concrete.compileCaseChain_eq_ok_of_core hCore
            exact Except.ok.inj (hChainComp.symm.trans hCh'Ok)
  subst chainSym
  have hFindList : cs.alts.toList.find?
      (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some chosenAlt := by
    simpa [Array.find?_toList] using hFind
  have walk : ∀ (alts : List (LCNF.Alt .impure))
      (curLbls : LabelContext) (curSym : List Instruction) (curProg curOuter : Wasm.Program)
      (accLabels : List StructuredWasmFrame) (curTime : Nat) (curFlow : Flow),
      Spec.Check.normalized g alts = true →
      Fir.Wasm.compileCaseFallback ctx alts = .ok fallback →
      Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode ctx)
        (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr alts fallback =
        .ok curSym →
      instructions art.symbolic fn curLbls curSym = .ok curProg →
      checkInstructions (fnCheckContext art.symbolic fn) (some []) curSym = .ok curFlow →
      alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some chosenAlt →
      AllLabels accLabels →
      atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial curTime =
        .inr ⟨store, .running ls (curProg ++ curOuter), (accLabels ++ curLabels) ++ restWasm⟩ →
      ∃ (branchCode : List Instruction) (branchProg : Wasm.Program)
        (branchLabels : LabelContext) (branchOuter : Wasm.Program)
        (extraLabels : List StructuredWasmFrame) (steps : Nat),
        compileCode ctx chosenAlt.getCode = .ok branchCode ∧
        instructions art.symbolic fn branchLabels branchCode = .ok branchProg ∧
        (∃ bf, checkInstructions (fnCheckContext art.symbolic fn) (some []) branchCode = .ok bf) ∧
        AllLabels extraLabels ∧
        (steps > 0 ∨ chosenAlt.getCode = match alts with | [.default b] => b | _ => chosenAlt.getCode) ∧
        atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (curTime + steps) =
          .inr ⟨store, .running ls (branchProg ++ branchOuter),
            (extraLabels ++ curLabels) ++ restWasm⟩ := by
    intro alts
    induction alts with
    | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ hF; simp at hF
    | cons alt rest ih =>
        intro curLbls curSym curProg curOuter accLabels curTime curFlow
          hN hFb hCh hEm hChk hF hAll hCur
        cases alt with
        | alt _ _ _ h => nomatch h
        | default b =>
            have hRestNil : rest = [] := normalized_default_tail hN
            subst rest
            simp only [List.find?_cons_of_pos, Option.some.injEq] at hF
            subst chosenAlt
            have hFbB : compileCode ctx b = .ok fallback := by
              unfold Fir.Wasm.compileCaseFallback at hFb
              rw [Fir.Wasm.compileCaseFallbackWithM.eq_def] at hFb
              simpa [Fir.Wasm.isDefaultAlt] using hFb
            have hSymEq : curSym = fallback := by
              rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
              dsimp only at hCh
              rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
              exact (Except.ok.inj hCh).symm
            subst curSym
            exact ⟨fallback, curProg, curLbls, curOuter, accLabels, 0,
              hFbB, hEm, ⟨curFlow, hChk⟩, hAll, .inr rfl, hCur⟩
        | ctorAlt info arm =>
            have hFbRest : Fir.Wasm.compileCaseFallback ctx rest = .ok fallback := by
              unfold Fir.Wasm.compileCaseFallback at hFb ⊢
              rw [Fir.Wasm.compileCaseFallbackWithM.eq_def] at hFb ⊢
              simpa [Fir.Wasm.isDefaultAlt] using hFb
            have hNRest : Spec.Check.normalized g rest = true := normalized_cons_ctor hN
            have hChainAdapted : CaseChainAdapted ctx art.symbolic fn curLbls cs.discr
                (.ctorAlt info arm :: rest) fallback curProg := ⟨curSym, hCh, hEm⟩
            cases hMode : Fir.Wasm.caseDiscriminatorMode ctx cs.discr with
            | scalarUInt8 =>
                have hChUnf := hCh
                rw [Fir.Wasm.compileCaseChainWithM.eq_def, hMode] at hChUnf
                simp only [Fir.Wasm.caseConstructorTagFits] at hChUnf
                cases hFit : Fir.Wasm.constructorTagFitsUInt8 info with
                | false =>
                    simp [hFit, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
                      MonadExceptOf.throw, Bind.bind, Except.bind] at hChUnf
                | true =>
                    simp only [hFit, ↓reduceIte] at hChUnf
                    obtain ⟨thenSym, hThenComp, hChUnf⟩ := bind_success hChUnf
                    obtain ⟨elseSym, hElseComp, hSymEq⟩ := bind_success hChUnf
                    simp only [pure, Except.pure, Except.ok.injEq] at hSymEq
                    subst curSym
                    have hDisKind := checkInstructions_scalarUInt8_discr_kind hNodup hChk
                    obtain ⟨⟨ft, hThenChk⟩, ⟨fe, hElseChk⟩⟩ :=
                      checkInstructions_scalarUInt8_ifElse hChk
                    obtain ⟨u, rfl⟩ := hKindSound hGet hDisKind
                    have hTagEq : tag = u.toNat := by
                      simpa [Spec.discriminator] using hDiscr.symm
                    subst tag
                    obtain ⟨thenProg, elseProg, discrIdx, hThenAd, hElseAd, hDiscrSlot, rfl⟩ :=
                      FirTalos.Concrete.CaseChainAdapted.scalarUInt8Constructor_eq hMode hFit hChainAdapted
                    obtain ⟨cVal, hLocC, hValRel⟩ := hImage.reads trivial hGet
                    cases hValRel with
                    | uint8 _ =>
                        obtain ⟨slot, hSlotEq, hPhys⟩ := hImage.physical hLocC
                        have hIdxSame : slot = discrIdx := Option.some.inj (hSlotEq.symm.trans hDiscrSlot)
                        subst slot
                        have hLsGet : ls.get discrIdx = some (.i32 (UInt32.ofNat u.toNat)) := by
                          simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt8_value] using hPhys
                        have hStep4 := scalarUInt8_test_exec hostedAtomic
                          (fun s => s.host.runtime.trace) (readReturn cache)
                          (classifyHeapTrap (viewEvents id) trap)
                          art.adapted.wasmModule hosts.env
                          (fun _ => rfl) (fun _ => rfl) rfl
                          (store := store)
                          (actual := UInt32.ofNat u.toNat) (tag := UInt32.ofNat info.cidx)
                          (thenBody := thenProg) (elseBody := elseProg) (rest := curOuter)
                          (frames := (accLabels ++ curLabels) ++ restWasm) hLsGet
                        have hAt4 := atTime_compose_returnMachine hCur hStep4
                        have hInfoLt : info.cidx < UInt32.size :=
                          Nat.lt_of_lt_of_le (of_decide_eq_true hFit) (by decide)
                        have hULt : u.toNat < UInt32.size :=
                          Nat.lt_of_lt_of_le u.toNat_lt (by decide)
                        have hEqIff : UInt32.ofNat u.toNat = UInt32.ofNat info.cidx ↔ info.cidx = u.toNat := by
                          constructor
                          · intro h
                            have hN := congrArg UInt32.toNat h
                            simp [Nat.mod_eq_of_lt hInfoLt] at hN
                            exact hN.symm
                          · intro h; rw [h]
                        by_cases hHit : info.cidx = u.toNat
                        · have hHit32 : UInt32.ofNat u.toNat = UInt32.ofNat info.cidx := hEqIff.mpr hHit
                          simp only [hHit32, ↓reduceIte] at hAt4
                          simp only [List.find?_cons, hHit, beq_self_eq_true, Option.some.injEq] at hF
                          subst chosenAlt
                          obtain ⟨ts', hTs'C, hTs'E⟩ := hThenAd
                          have hTsSame : ts' = thenSym := Except.ok.inj (hTs'C.symm.trans hThenComp)
                          subst ts'
                          exact ⟨thenSym, thenProg, none :: curLbls, [],
                            .label 0 ls.values curOuter :: accLabels, 4,
                            hThenComp, hTs'E, ⟨ft, hThenChk⟩, hAll, .inl (by omega),
                            by simpa [List.cons_append] using hAt4⟩
                        · have hMiss32 : UInt32.ofNat u.toNat ≠ UInt32.ofNat info.cidx :=
                            fun h => hHit (hEqIff.mp h)
                          simp only [hMiss32, ↓reduceIte] at hAt4
                          have hBeqFalse : (info.cidx == u.toNat) = false := beq_eq_false_iff_ne.mpr hHit
                          simp only [List.find?_cons, hBeqFalse] at hF
                          obtain ⟨es', hEs'C, hEs'E⟩ := hElseAd
                          rw [← hMode] at hElseComp
                          have hEsSame : es' = elseSym := Except.ok.inj (hEs'C.symm.trans hElseComp)
                          subst es'
                          obtain ⟨bc, bp, bl, bo, el, st, h1, h2, h3, h4, _, h6⟩ :=
                            ih (none :: curLbls) elseSym elseProg []
                              (.label 0 ls.values curOuter :: accLabels) (curTime + 4) fe
                              hNRest hFbRest hElseComp hEs'E hElseChk hF hAll
                              (by simpa [List.cons_append] using hAt4)
                          exact ⟨bc, bp, bl, bo, el, 4 + st, h1, h2, h3, h4, .inl (by omega),
                            by rw [← Nat.add_assoc]; exact h6⟩
            | objectTag =>
                have hChUnf := hCh
                rw [Fir.Wasm.compileCaseChainWithM.eq_def, hMode] at hChUnf
                simp only [Fir.Wasm.caseConstructorTagFits] at hChUnf
                cases hFit : Fir.Wasm.constructorTagFitsUInt64 info with
                | false =>
                    simp [hFit, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
                      MonadExceptOf.throw, Bind.bind, Except.bind] at hChUnf
                | true =>
                    simp only [hFit, ↓reduceIte] at hChUnf
                    obtain ⟨thenSym, hThenComp, hChUnf⟩ := bind_success hChUnf
                    obtain ⟨elseSym, hElseComp, hSymEq⟩ := bind_success hChUnf
                    simp only [pure, Except.pure, Except.ok.injEq] at hSymEq
                    subst curSym
                    obtain ⟨⟨kDis, hDisKind, hDisObjLike⟩, ⟨ft, hThenChk⟩, ⟨fe, hElseChk⟩⟩ :=
                      checkInstructions_objectTag_ifElse hNodup hChk
                    have hVM := hKindSound hGet hDisKind
                    have hDisNotScalar : ∀ sv, discr ≠ .scalar sv := by
                      intro sv hEq; subst discr
                      cases kDis <;>
                        simp [AbiKind.isObjectLike, ValueMatchesKind] at hDisObjLike hVM
                    obtain ⟨thenProg, elseProg, discrIdx, getTagIdx, hThenAd, hElseAd,
                      hDiscrSlot, hGetTagIdx, rfl⟩ :=
                      FirTalos.Concrete.CaseChainAdapted.objectConstructor_eq hMode hFit hChainAdapted
                    obtain ⟨cVal, hLocC, hValRel⟩ := hImage.reads trivial hGet
                    cases cVal with
                    | word64 _ => cases hValRel with | uint64 => exact False.elim (hDisNotScalar _ rfl)
                    | float32 _ => cases hValRel with | float32 => exact False.elim (hDisNotScalar _ rfl)
                    | float64 _ => cases hValRel with | float => exact False.elim (hDisNotScalar _ rfl)
                    | word32 w =>
                        have hObjRel := hValRel.toObjectRel hDisNotScalar
                        obtain ⟨hReadTag, hTag64ToNat⟩ :=
                          HeapRel.readTag_of_discriminator hHeap hObjRel hDiscr
                        obtain ⟨slot, hSlotEq, hPhys⟩ := hImage.physical hLocC
                        have hIdxSame : slot = discrIdx := Option.some.inj (hSlotEq.symm.trans hDiscrSlot)
                        subst slot
                        have hLsGet : ls.get discrIdx = some (.i32 (UInt32.ofNat w.value)) := by
                          simpa [ConcreteValue.toLaneValue, physicalOfLane] using hPhys
                        have hStep5 := objectTag_test_exec (cache := cache) (trap := trap)
                          art.adaptedFromSource hResolved hGetTagIdx hLsGet hReadTag hReady
                          (Fir.Compiler.Primitives.MemRel.plain hHeap) hValRel hDisNotScalar hDiscr
                          (expectedTag := UInt64.ofNat info.cidx)
                          (thenBody := thenProg) (elseBody := elseProg) (rest := curOuter)
                          (frames := (accLabels ++ curLabels) ++ restWasm)
                        have hAt5 := atTime_compose_returnMachine hCur hStep5
                        have hInfoLt : info.cidx < UInt64.size := of_decide_eq_true hFit
                        have hEqIff : UInt64.ofNat tag = UInt64.ofNat info.cidx ↔ info.cidx = tag := by
                          constructor
                          · intro h
                            have hN := congrArg UInt64.toNat h
                            have hMod : (UInt64.ofNat info.cidx).toNat = info.cidx := by
                              simp [UInt64.toNat, UInt64.ofNat, Nat.mod_eq_of_lt hInfoLt]
                            rw [hTag64ToNat, hMod] at hN
                            exact hN.symm
                          · intro h; rw [h]
                        by_cases hHit : info.cidx = tag
                        · have hHit64 : UInt64.ofNat tag = UInt64.ofNat info.cidx := hEqIff.mpr hHit
                          simp only [hHit64, ↓reduceIte] at hAt5
                          simp only [List.find?_cons, hHit, beq_self_eq_true, Option.some.injEq] at hF
                          subst chosenAlt
                          obtain ⟨ts', hTs'C, hTs'E⟩ := hThenAd
                          have hTsSame : ts' = thenSym := Except.ok.inj (hTs'C.symm.trans hThenComp)
                          subst ts'
                          exact ⟨thenSym, thenProg, none :: curLbls, [],
                            .label 0 ls.values curOuter :: accLabels, 5,
                            hThenComp, hTs'E, ⟨ft, hThenChk⟩, hAll, .inl (by omega),
                            by simpa [List.cons_append] using hAt5⟩
                        · have hMiss64 : UInt64.ofNat tag ≠ UInt64.ofNat info.cidx :=
                            fun h => hHit (hEqIff.mp h)
                          simp only [hMiss64, ↓reduceIte] at hAt5
                          have hBeqFalse : (info.cidx == tag) = false := beq_eq_false_iff_ne.mpr hHit
                          simp only [List.find?_cons, hBeqFalse] at hF
                          obtain ⟨es', hEs'C, hEs'E⟩ := hElseAd
                          rw [← hMode] at hElseComp
                          have hEsSame : es' = elseSym := Except.ok.inj (hEs'C.symm.trans hElseComp)
                          subst es'
                          obtain ⟨bc, bp, bl, bo, el, st, h1, h2, h3, h4, _, h6⟩ :=
                            ih (none :: curLbls) elseSym elseProg []
                              (.label 0 ls.values curOuter :: accLabels) (curTime + 5) fe
                              hNRest hFbRest hElseComp hEs'E hElseChk hF hAll
                              (by simpa [List.cons_append] using hAt5)
                          exact ⟨bc, bp, bl, bo, el, 5 + st, h1, h2, h3, h4, .inl (by omega),
                            by rw [← Nat.add_assoc]; exact h6⟩
  obtain ⟨bc, bp, bl, bo, el, st, h1, h2, h3, h4, hProg, h6⟩ :=
    walk cs.alts.toList labels code program outer [] time flow
      hNorm hFbComp hChainComp hChainEmit hChecked hFindList trivial (by simpa using hAt)
  refine ⟨bc, bp, bl, bo, el, st, h1, h2, h3, h4, ?_, h6⟩
  rcases hProg with hPos | _
  · exact .inl hPos
  · right
    have hMem : chosenAlt ∈ cs.alts.toList := List.mem_of_find?_eq_some hFindList
    have hSizeAlt : sizeOf chosenAlt.getCode < sizeOf chosenAlt := by
      cases chosenAlt <;> simp [LCNF.Alt.getCode]
    have hSizeList : sizeOf chosenAlt < sizeOf cs.alts.toList := List.sizeOf_lt_of_mem hMem
    have hSizeCs : sizeOf cs.alts.toList < sizeOf (LCNF.Code.cases cs) := by
      rcases cs with ⟨_, _, _, ⟨alts⟩⟩; simp [LCNF.Cases.alts]; omega
    omega

/-! ## 4. Multi-frame `refCtor` execution (or genuine heap exhaustion cut) -/

private theorem refCtor_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {n time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (ctor : d.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    (∃ v out mem am',
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := sFrames } ∧
      (∃ obj, v = .object obj) ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧
      HeapRel tables next.rt.heap mem am' ∧
      (WithinCharge store.host.runtime.heap rt.heap → WithinCharge mem next.rt.heap) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + (raw.size + 2)) = .inr ⟨replaceHeap store mem, .running out outer, wFrames⟩) ∨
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
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target
        hosts store outer wFrames accepted admissible entryArgs owned reached rfl ctor ref step
        compiled emitted image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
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
        (fun _ => rfl) outer wFrames
    have atCall := load initial time targetAt
    have done := times initial (time + raw.size) atCall
    rw [show time + raw.size + 2 = time + (raw.size + 2) by omega] at done
    let img' := image.assign found ext val update pars locals
    refine ⟨alloc.2, out, mem, am', ?_, ⟨.heap rt.heap.size, rfl⟩, ?_, ext, ?_, ?_,
      ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩, values, done⟩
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
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target
        hosts store outer wFrames accepted admissible entryArgs owned reached rfl ctor ref step
        compiled emitted image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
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

/-! ## 5. Multi-frame stack relation (`FrameStackRel`) and machine state invariant -/

/-- Exact correspondence between a `Spec` continuation frame stack
(`List (Spec.Frame .bits32)`) and the Talos structured machine's saved
call/label frame stack (`List StructuredWasmFrame`), parameterized by the
current `AddrMap` and the current callee's Wasm return `AbiKind`. -/
inductive FrameStackRel (mod : Spec.Module) (art : HostedArtifact) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | nil {am : AddrMap} {retKind : AbiKind} :
      FrameStackRel mod art [] [] am retKind
  | cons {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerSc : Spec.Scope .bits32} {y : FVarId} {letTy callerResTy : ImpureType}
      {yIdx : Nat} {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {calleeRetKind callerRetKind ky : AbiKind}
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerDC : DirectCallBody mod.program callerDecl.name tail)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerResEq : callerSc.result = some callerResTy)
      (callerResKept : callerResTy ≠ .erased ∧ callerResTy ≠ .void)
      (callerLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
      (callerCompiled : compileCode (entryContext mod callerFn #[] none) tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked : ∃ flow,
        checkInstructions (fnCheckContext art.symbolic callerFn) (some []) restCode = .ok flow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : calleeRetKind.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerLabelsAll : AllLabels callerCurLabels)
      (amExt : amSaved.Extends am)
      (tailStack : FrameStackRel mod art sRest wRest amSaved callerRetKind) :
      FrameStackRel mod art
        (.bind callerSc y letTy tail :: sRest)
        (.call 1 [] callerLs (.localSet yIdx :: (restProg ++ callerOuter)) ::
          (callerCurLabels ++ wRest))
        am calleeRetKind

/-- O(1) `AddrMap` monotonicity of `FrameStackRel`. -/
theorem FrameStackRel.mono {mod : Spec.Module} {art : HostedArtifact}
    {sFrames : List (Spec.Frame .bits32)} {wFrames : List StructuredWasmFrame}
    {am am' : AddrMap} {retKind : AbiKind}
    (hStack : FrameStackRel mod art sFrames wFrames am retKind)
    (hExt : am.Extends am') :
    FrameStackRel mod art sFrames wFrames am' retKind := by
  cases hStack with
  | nil => exact .nil
  | cons a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 amExt tailStack =>
      exact .cons a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
        (amExt.trans hExt) tailStack

/-- Complete matched execution checkpoint for a `DirectCallProgram` across an
arbitrary call stack (`sFrames` ↔ `wFrames`). -/
structure DirectCallStateRel
    (mod : Spec.Module) (entry : Name) (art : HostedArtifact)
    (tables : ClosureTables) (hosts : FirTalos.Concrete.ResolvedHosts)
    (oracle : Spec.ExternalOracle .bits32)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (input : SourceInput) (init : TargetInit) (am0 : AddrMap)
    (initial : StructuredWasmState Host) where
  n : Nat
  time : Nat
  decl : Spec.Decl
  declBody : Spec.Code
  fn : Fir.Wasm.Function
  labels : LabelContext
  sc : Spec.Scope .bits32
  body : Spec.Code
  sFrames : List (Spec.Frame .bits32)
  rt : Spec.Runtime .bits32
  am : AddrMap
  store : Wasm.Store Host
  ls : Wasm.Locals
  code : List Instruction
  prog : Wasm.Program
  outer : Wasm.Program
  curLabels : List StructuredWasmFrame
  restWasm : List StructuredWasmFrame
  resTy : ImpureType
  retKind : AbiKind
  declMem : decl ∈ mod.program.decls
  declCode : decl.value = .code declBody
  dcBody : DirectCallBody mod.program decl.name body
  checkCode : ∃ g, Spec.Check.code g body = .ok ()
  resEq : sc.result = some resTy
  resKept : resTy ≠ .erased ∧ resTy ≠ .void
  retSound : ∀ ky' v, retKind.leanCompatible ky' = true →
    v.matchesType resTy = true → ValueMatchesKind ky' v
  compiled : compileCode (entryContext mod fn #[] none) body = .ok code
  emitted : instructions art.symbolic fn labels code = .ok prog
  validated : ∃ flow, checkInstructions (fnCheckContext art.symbolic fn) (some []) code = .ok flow
  nodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup
  image : LocalImage am sc (fun _ => True) fn ls
  emptyStack : ls.values = []
  kindSound : KindSound (fn.params.toList ++ fn.locals.toList) sc
  allLabels : AllLabels curLabels
  stackRel : FrameStackRel mod art sFrames restWasm am retKind
  sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
    (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, sFrames, rt⟩
  oracleIndep : ∀ o₂ j, j ≤ n →
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂
      (Spec.start mod entry input.args input.rt) j =
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) j
  sourceTraceWorld : ∀ j, j ≤ n → ∀ s,
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) j = .inr s →
    s.rt.trace = input.rt.trace ∧ s.rt.world = input.rt.world
  traceEq : rt.trace = input.rt.trace
  worldEq : rt.world = input.rt.world
  globalsEq : rt.globals = input.rt.globals
  persPres : PersistentPreserved input.rt.heap rt.heap
  amExt : am0.Extends am
  heapRel : HeapRel tables rt.heap store.host.runtime.heap am
  descriptors : store.host.closureDescriptors = tables.descriptors
  ready : clearFailure store = store
  storeTrace : store.host.runtime.trace = #[]
  storeWorld : store.host.runtime.world = init.world
  chargeKeep : WithinCharge init.state.mem input.rt.heap →
    WithinCharge store.host.runtime.heap rt.heap
  targetAt : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial time =
    .inr ⟨store, .running ls (prog ++ outer), curLabels ++ restWasm⟩

/-! ## 6. Single-step 3-way simulation theorem (`directCall_step`) -/

inductive DirectCallStepOutcome
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (st : DirectCallStateRel mod entry art tables hosts oracle cache trap input init am0 initial) :
    Type where
  | topReturn
      (finalN finalTime : Nat) (finalRt : Spec.Runtime .bits32)
      (v : Spec.Value .bits32) (c : ConcreteValue) (am' : AddrMap)
      (finalStore : Wasm.Store Host)
      (hSrc : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN = .inr ⟨.ret v, [], finalRt⟩)
      (hTr : finalRt.trace = input.rt.trace)
      (hW : finalRt.world = input.rt.world)
      (hGl : finalRt.globals = input.rt.globals)
      (hPers : PersistentPreserved input.rt.heap finalRt.heap)
      (hExt : am0.Extends am')
      (hHeap : HeapRel tables finalRt.heap finalStore.host.runtime.heap am')
      (hVal : SpecValueRel am' c v)
      (hTerm : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial finalTime =
        .inl (.terminates #[] init.world ⟨⟨finalStore.host.runtime.heap, cache finalStore⟩, c⟩)) :
      DirectCallStepOutcome st
  | exhaustion
      (failAt : Nat) (witness : ExhaustionWitness)
      (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) art.adapted.wasmModule hosts.env
        initial failAt)
      (hNoRoom : WithinCharge init.state.mem input.rt.heap →
        ∀ o₂, ¬ SmallRun mod o₂ entry input)
      (hIdx : witness.stepIndex = failAt)
      (hClass : classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
        .exhausted #[] init.world witness)
      (hLive : ∃ s, atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial failAt = .inr s)
      (hStop : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted #[] init.world witness)) :
      DirectCallStepOutcome st
  | next
      (st' : DirectCallStateRel mod entry art tables hosts oracle cache trap input init am0 initial)
      (hN : st.n < st'.n)
      (hTimeGe : st.time ≤ st'.time)
      (hProg : st.time < st'.time ∨ sizeOf st'.body < sizeOf st.body) :
      DirectCallStepOutcome st

private theorem oracleIndep_step1
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {s next : Spec.State .bits32}
    (hPrev : ∀ o₂ j, j ≤ n →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂ (Spec.start mod entry input.args input.rt) j =
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) j)
    (hAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr s)
    (hStep : ∀ o₂, Spec.step mod (Spec.stickyRcPolicy .bits32) o₂ s = .inr next) :
    ∀ o₂ j, j ≤ n + 1 →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂ (Spec.start mod entry input.args input.rt) j =
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) j := by
  intro o₂ j hj
  rcases Nat.eq_or_lt_of_le hj with rfl | hLt
  · rw [Spec.atTime, Spec.atTime, hPrev o₂ n (Nat.le_refl _), hAt]
    exact (hStep o₂).trans (hStep oracle).symm
  · exact hPrev o₂ j (Nat.lt_succ_iff.mp hLt)

private theorem sourceTraceWorld_step1
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {s next : Spec.State .bits32}
    (hPrev : ∀ j, j ≤ n → ∀ u,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) j = .inr u →
      u.rt.trace = input.rt.trace ∧ u.rt.world = input.rt.world)
    (hAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr s)
    (hStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle s = .inr next)
    (hTr : next.rt.trace = input.rt.trace) (hW : next.rt.world = input.rt.world) :
    ∀ j, j ≤ n + 1 → ∀ u,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) j = .inr u →
      u.rt.trace = input.rt.trace ∧ u.rt.world = input.rt.world := by
  intro j hj u hu
  rcases Nat.eq_or_lt_of_le hj with rfl | hLt
  · rw [Spec.atTime, hAt] at hu; dsimp only at hu; rw [hStep] at hu; cases hu; exact ⟨hTr, hW⟩
  · exact hPrev j (Nat.lt_succ_iff.mp hLt) u hu

private theorem step_code_oracle_indep
    {mod : Spec.Module} {sc : Spec.Scope .bits32} {body : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    {o₁ o₂ : Spec.ExternalOracle .bits32} :
    Spec.step mod (Spec.stickyRcPolicy .bits32) o₁ ⟨.code sc body, sFrames, rt⟩ =
    Spec.step mod (Spec.stickyRcPolicy .bits32) o₂ ⟨.code sc body, sFrames, rt⟩ := by
  simp [Spec.step, Spec.advance]

/-- Every matched state `DirectCallStateRel` takes one verified simulation step
into `topReturn`, `exhaustion`, or the next matched checkpoint `next`. -/
theorem directCall_step
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (fragment : DirectCallProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (safe : NoLocalFault mod entry oracle input)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial) :
    Nonempty (DirectCallStepOutcome st) := by
  have hValidatedMod := adapt_source_valid art.artifact.adaptedFromSource
  have hCheckedMod := (accepted_start accepted).1
  rcases st with ⟨n, time, decl, declBody, fn, labels, sc, body, sFrames, rt, am, store, ls,
    code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode, dcBody, checkCode,
    resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
    allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
    persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
  cases dcBody with
  | done x =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .return x, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode, .done x, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hProg : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.return x), st.sFrames, st.rt⟩ = .inr next := by
        apply progress_of_runCode_noFail_frames safe st.traceEq st.sourceAt
        dsimp only [Spec.runCode]
        refine noFail_bind (noFail_need _) fun v => ?_
        cases st.sc.result with
        | none => exact noFail_pure _
        | some t => exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _
      obtain ⟨next, hStep⟩ := hProg
      have hRetInfo : ∃ v, st.sc.get x = .ok v ∧
          v.matchesType st.resTy = true ∧
          next = ⟨.ret v, st.sFrames, st.rt⟩ := by
        have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
            ⟨.code st.sc (.return x), st.sFrames, st.rt⟩ = .ok (.inr next) := by
          unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
        simp only [Spec.advance, Spec.runCode] at hRun
        obtain ⟨_, hRun, hDone⟩ := bind_success hRun
        cases hDone
        obtain ⟨v, hGet, hRun⟩ := bind_success hRun
        rw [st.resEq] at hRun
        have hCond : (st.resTy == .erased || st.resTy == .void) = false := by
          dsimp only [st]
          cases hR : resTy <;>
            first | exact False.elim (resKept.1 hR) | exact False.elim (resKept.2 hR) | rfl
        simp only [Spec.checkedValue, hCond, Bool.false_eq_true, ↓reduceIte] at hRun
        obtain ⟨_, hCheck, hRun⟩ := bind_success hRun
        obtain ⟨_, hEns, hCheck⟩ := bind_success hCheck
        cases hCheck; cases hRun
        have hMatch : v.matchesType st.resTy = true := by
          unfold Spec.ensure at hEns; split at hEns <;> simp_all
        exact ⟨v, hGet, hMatch, rfl⟩
      obtain ⟨v, hGet, hVMatches, hNextEq⟩ := hRetInfo
      obtain ⟨c, hLocC, hValRel⟩ := st.image.reads trivial hGet
      obtain ⟨xIdx, hXSlot, hXPhys⟩ := st.image.physical hLocC
      have hCodeRet : st.code = [.localGet x, .ret] := return_compiled st.compiled
      have hProgRet : st.prog = [.localGet xIdx, .ret] := return_adapted (hCodeRet ▸ st.emitted) hXSlot
      have hAtRet1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.ret v, st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, st.sourceAt]; dsimp only [st] at hStep ⊢; rw [hStep, hNextEq]
      have hOIndep1 := oracleIndep_step1 st.oracleIndep st.sourceAt
        (fun o₂ => by rw [step_code_oracle_indep (o₁ := o₂) (o₂ := oracle), hStep, hNextEq])
      have hTW1 := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
        (by rw [hStep, hNextEq]) st.traceEq st.worldEq
      cases stackRel with
      | nil =>
          have hTargetAt := st.targetAt
          rw [hProgRet, List.append_nil] at hTargetAt
          have hTerm := directCall_return_top (c := c) st.allLabels hTargetAt hXPhys st.emptyStack
          rw [st.storeTrace, st.storeWorld] at hTerm
          exact ⟨.topReturn (n + 1) (time + curLabels.length + 4) rt v c am store
            hAtRet1 traceEq worldEq globalsEq persPres amExt heapRel hValRel hTerm⟩
      | @cons sRest wRest callerDecl callerBody tail callerFn callerLabels callerSc y letTy
          callerResTy yIdx restCode restProg callerOuter callerLs callerCurLabels amSaved _ _
          callerRetKind ky hCMem hCCode hCDC hCCheck hCResEq hCResKept hCLetKept hCComp hCEmit
          hCRestChk hCYSlot hCYKind hCCompat hCNodup hCRetSound hCImg hCKS hCLblsAll hAmSavedExt
          hTailStack =>
          obtain ⟨_, hStepPop⟩ := return_frame_progress safe traceEq hAtRet1 hCLetKept
          have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 2) =
              .inr ⟨.code (Spec.boundScope callerSc y v) tail, sRest, rt⟩ := by
            rw [Spec.atTime, hAtRet1]; exact hStepPop oracle
          have hOIndep2 := oracleIndep_step1 hOIndep1 hAtRet1 hStepPop
          have hTW2 := sourceTraceWorld_step1 hTW1 hAtRet1 (hStepPop oracle) traceEq worldEq
          have hTargetAt := st.targetAt
          rw [hProgRet] at hTargetAt
          obtain ⟨callerOut, ⟨hCallerImg'⟩, hCallerEmpty, hTargetNext⟩ :=
            directCall_return_frame (c := c) allLabels hTargetAt hXPhys emptyStack
              hAmSavedExt hValRel hCYSlot hCImg
          have hValKy : ∀ k', findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some k' →
              ValueMatchesKind k' v := by
            intro k' hk'
            rw [hCYKind] at hk'; cases hk'
            exact retSound ky v hCCompat hVMatches
          exact ⟨.next
            { n := n + 2
              time := time + curLabels.length + 4
              decl := callerDecl, declBody := callerBody, fn := callerFn, labels := callerLabels
              sc := Spec.boundScope callerSc y v, body := tail, sFrames := sRest, rt := rt
              am := am, store := store, ls := callerOut
              code := restCode, prog := restProg, outer := callerOuter
              curLabels := callerCurLabels, restWasm := wRest
              resTy := callerResTy, retKind := callerRetKind
              declMem := hCMem, declCode := hCCode, dcBody := hCDC, checkCode := hCCheck
              resEq := hCResEq, resKept := hCResKept, retSound := hCRetSound
              compiled := hCComp, emitted := hCEmit, validated := hCRestChk, nodup := hCNodup
              image := hCallerImg', emptyStack := hCallerEmpty
              kindSound := KindSound.bind hCKS hValKy, allLabels := hCLblsAll
              stackRel := hTailStack.mono hAmSavedExt
              sourceAt := hAtRet2, oracleIndep := hOIndep2, sourceTraceWorld := hTW2
              traceEq := traceEq, worldEq := worldEq, globalsEq := globalsEq
              persPres := persPres, amExt := amExt, heapRel := heapRel
              descriptors := descriptors, ready := ready
              storeTrace := storeTrace, storeWorld := storeWorld
              chargeKeep := chargeKeep, targetAt := hTargetNext }
            (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
  | @literal d lit tail rhs scalar rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .let d tail, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .literal rhs scalar rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hProg : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next := by
        apply progress_of_runCode_noFail_frames safe st.traceEq st.sourceAt
        dsimp only [Spec.runCode, st]; unfold Spec.evalLet; rw [rhs]
        refine noFail_bind (noFail_need _) fun _ => noFail_bind ?_ (fun _ => noFail_continueLet _ _ _ _ _ _)
        cases lit with
        | nat k => exact False.elim (scalar ⟨_, .nat k⟩)
        | str s => exact False.elim (scalar ⟨_, .str s⟩)
        | _ => exact noFail_pure _
      obtain ⟨next, hStep⟩ := hProg
      obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv st.compiled
      obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
      obtain ⟨kind, v, hLitValCode, _, valueEq, stepEq⟩ := step_literal rhs rfl hStep head
      rw [hLitValCode] at part
      obtain ⟨idx, inst, c, heapEq, valRel, found, hPartEq, push⟩ := scalar_shape st.am scalar valueEq part
      rw [heapEq] at stepEq
      have valid := findFVar?_lt_length found
      rw [show (st.fn.params.toList ++ st.fn.locals.toList).length =
        st.ls.params.length + st.ls.locals.length by simpa using st.image.shape] at valid
      let pushed := { st.ls with values := physicalOfLane c.toLaneValue :: st.ls.values }
      obtain ⟨out, setOk⟩ := locals_set?_exists (locals := pushed)
        (value := physicalOfLane c.toLaneValue) valid
      have pushStep : ∀ k, returnMachine cache trap art.artifact.adapted.wasmModule hosts.env k
          ⟨st.store, .running st.ls (inst :: .localSet idx :: (last ++ st.outer)), st.curLabels ++ st.restWasm⟩ =
          .inr ⟨st.store, .running pushed (.localSet idx :: (last ++ st.outer)), st.curLabels ++ st.restWasm⟩ := by
        have hP := Push.step hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
          (classifyHeapTrap (viewEvents id) trap) (initial := st.store) push
          (fun _ => rfl) (fun _ => rfl) art.artifact.adapted.wasmModule hosts.env st.ls
          (.localSet idx :: (last ++ st.outer)) (st.curLabels ++ st.restWasm)
        exact hP.2
      have setExec : Wasm.execOne 1 art.artifact.adapted.wasmModule st.store pushed (.localSet idx) hosts.env =
          .Fallthrough st.store { out with values := st.ls.values } := by
        simp only [Wasm.execOne.eq_def, pushed, setOk]
      have hTargetAt := st.targetAt
      rw [hProgEq, hPartEq, List.append_assoc] at hTargetAt
      have hLater : atTime (returnMachine cache trap art.artifact.adapted.wasmModule hosts.env)
          initial (st.time + 2) =
          .inr ⟨st.store, .running { out with values := st.ls.values } (last ++ st.outer),
            st.curLabels ++ st.restWasm⟩ := by
        rw [atTime_succ, atTime_succ, hTargetAt]
        dsimp only; simp only [List.cons_append, List.nil_append]
        rw [pushStep st.time]; dsimp only
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, setExec]
      have lengths := locals_lengths_of_set? setOk
      have changed := localUpdate_of_set? setOk
      let out' : Wasm.Locals := { out with values := st.ls.values }
      have imgOut : LocalImage st.am (Spec.boundScope st.sc d.fvarId v) (fun _ => True) st.fn out' := by
        let img' := st.image.assign found (.refl _) valRel changed lengths.1 lengths.2
        exact {
          locals := img'.locals
          shape := img'.shape
          reads := fun _ get => img'.reads (.inr trivial) get
          physical := fun h => img'.physical h
        }
      obtain ⟨flow0, hVal0⟩ := st.validated
      rw [hCodeEq, hLitValCode] at hVal0
      obtain ⟨kP, ky, flowRest, hKP, hFindY, hCompatY, hValRest⟩ :=
        checkInstructions_let_rest_kind st.nodup (checkInstructions_literal_push scalar) hVal0
      have hValKind : ValueMatchesKind kP v := by
        cases lit with
        | nat k => exact False.elim (scalar ⟨_, .nat k⟩)
        | str s => exact False.elim (scalar ⟨_, .str s⟩)
        | uint8 u =>
            simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
            rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
        | uint16 u =>
            simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
            rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
        | uint32 u =>
            simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
            rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
        | uint64 u =>
            simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
            rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
        | usize u =>
            simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
            rw [← valueEq.2, hKP]; exact ⟨_, rfl⟩
      have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
          ValueMatchesKind k' v := by
        intro k' hk'; rw [hFindY] at hk'; cases hk'
        exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hValKind
      obtain ⟨g0, hChk0⟩ := st.checkCode
      obtain ⟨_, g', _, _, hChkRest⟩ := check_let_tail_dc' hChk0
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, st.sourceAt]; dsimp only [st] at hStep ⊢; rw [hStep, stepEq]; rfl
      have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt
        (fun o₂ => by rw [step_code_oracle_indep (o₁ := o₂) (o₂ := oracle), hStep, stepEq])
      have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
        (by rw [hStep, stepEq]) st.traceEq st.worldEq
      exact ⟨.next
        { st with
          n := st.n + 1, time := st.time + 2
          sc := Spec.boundScope st.sc d.fvarId v, body := tail
          ls := out', code := restCode, prog := last
          dcBody := rest, checkCode := ⟨g', hChkRest⟩
          compiled := compiledRest, emitted := emittedRest, validated := ⟨flowRest, hValRest⟩
          image := imgOut, emptyStack := st.emptyStack
          kindSound := KindSound.bind st.kindSound hValKy
          sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW'
          targetAt := hLater }
        (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
  | @enumCtor d info tail rhs tag bound keptDecl rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .let d tail, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .enumCtor rhs tag bound keptDecl rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hStepAll := enum_source_frames rhs tag bound keptDecl safe st.traceEq st.sourceAt
      obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv st.compiled
      obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
      obtain ⟨kEnum, hValEq⟩ := enum_compiled rhs head
      have invoke := enum_call tag bound st.store kEnum
      rw [st.ready] at invoke
      rw [hValEq] at part
      obtain ⟨idx, out, found, write, pars, locals, stackEq, _, run⟩ := call_set (args := [])
        hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
        (classifyHeapTrap (viewEvents id) trap) art.artifact.adaptedFromSource resolved part
        (hf := allocCtorFn info #[] kEnum) rfl rfl rfl invoke st.ls st.image.shape (fun _ => rfl)
        (last ++ st.outer) (st.curLabels ++ st.restWasm)
      have hTargetAt := st.targetAt
      rw [hProgEq, List.append_assoc] at hTargetAt
      have hLater := run initial st.time hTargetAt
      let img' := st.image.assign found (.refl _) (.tagged info.cidx bound) write pars locals
      have imgOut : LocalImage st.am (Spec.boundScope st.sc d.fvarId (.object (.tagged info.cidx bound)))
          (fun _ => True) st.fn out :=
        { img' with reads := fun _ get => img'.reads (.inr trivial) get }
      obtain ⟨flow0, hVal0⟩ := st.validated
      rw [hCodeEq, hValEq] at hVal0
      have hPushEnum : ∀ (s : OperandStack) (f : Flow),
          checkInstructions (fnCheckContext art.artifact.symbolic st.fn) (some s)
            [.call (.runtime (.allocCtor info #[] kEnum))] = .ok f →
          ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = kEnum := by
        intro s f hOk
        have hSig := checkInstructions_runtimeCall_sig hOk
        have hFall := checkInstructions_call_exact_result hSig (kRes := kEnum) (by rfl) hOk
        exact ⟨kEnum, by simpa [RuntimeOp.signature] using hFall, rfl⟩
      obtain ⟨kP, ky, flowRest, hKP, hFindY, hCompatY, hValRest⟩ :=
        checkInstructions_let_rest_kind st.nodup hPushEnum hVal0
      subst kP
      obtain ⟨g0, hChk0⟩ := st.checkCode
      obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
      have hLVKEnum : Fir.Wasm.checkedAbiKind d.type = .ok kEnum := by
        unfold compileLetValue at head
        obtain ⟨k', hK', head⟩ := bind_success head
        rw [rhs] at head
        dsimp only at head
        split at head
        · obtain ⟨⟨argsC, kindsC⟩, hCA, hEq⟩ := bind_success head
          simp only [pure, Except.pure, Except.ok.injEq] at hEq
          have hEmptyArgs : argsC = [] ∧ kindsC = #[] := by
            simp [compileArgs, pure, Except.pure] at hCA; exact hCA
          obtain ⟨rfl, rfl⟩ := hEmptyArgs
          rw [hValEq] at hEq
          cases hEq
          simpa [Fir.Wasm.letValueKind, rhs] using hK'
        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at head
      have hMatchEnum := evalLet_bound_matchesType hTyDecl (keptDecl tDecl hTyDecl)
        (hStepAll oracle) (.inr (.inl ⟨info, #[], rhs⟩))
      have hVMEnum := letValueKind_of_matchesType hLVKEnum hTyDecl
        (keptDecl tDecl hTyDecl).2 (keptDecl tDecl hTyDecl).1 hMatchEnum
      have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
          ValueMatchesKind k' (.object (.tagged info.cidx bound)) := by
        intro k' hk'; rw [hFindY] at hk'; cases hk'
        exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVMEnum
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.code (Spec.boundScope st.sc d.fvarId (.object (.tagged info.cidx bound))) tail,
            st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, st.sourceAt]; exact hStepAll oracle
      have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt hStepAll
      have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
        (hStepAll oracle) st.traceEq st.worldEq
      exact ⟨.next
        { st with
          n := st.n + 1, time := st.time + 2
          sc := Spec.boundScope st.sc d.fvarId (.object (.tagged info.cidx bound)), body := tail
          ls := out, code := restCode, prog := last
          dcBody := rest, checkCode := ⟨g', hChkRest⟩
          compiled := compiledRest, emitted := emittedRest, validated := ⟨flowRest, hValRest⟩
          image := imgOut, emptyStack := stackEq.trans st.emptyStack
          kindSound := KindSound.bind st.kindSound hValKy
          sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW'
          targetAt := hLater }
        (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
  | @refCtor d info raw tail rhs ref rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .let d tail, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .refCtor rhs ref rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hProg : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next := by
        apply progress_of_runCode_noFail_frames safe st.traceEq st.sourceAt
        dsimp only [Spec.runCode, st]; unfold Spec.evalLet; rw [rhs]
        refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_ensure _ _) fun _ => ?_
        simp only [ref, ↓reduceIte]
        exact noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) raw) fun _ =>
          noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
      obtain ⟨next, hStep⟩ := hProg
      obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv st.compiled
      obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
      have hTargetAt := st.targetAt
      rw [hProgEq, List.append_assoc] at hTargetAt
      rcases refCtor_step_exec_frames accepted admissible entryArgs owned st.sourceAt rhs ref hStep
        head part st.image art.artifact.adaptedFromSource resolved st.heapRel hTargetAt with
        ⟨v, out, mem, am', nextEq, ⟨obj, hvObj⟩, persStep, ext, postHeap, keepCharge, ⟨img'⟩, stackEq, later⟩ |
        ⟨failAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
      · obtain ⟨kinds, kResult, hCtorCode, hSzKinds⟩ := compiled_constructor rhs head
        obtain ⟨flow0, hVal0⟩ := st.validated
        rw [hCodeEq, hCtorCode] at hVal0
        obtain ⟨kP, ky, flowRest, hKP, hFindY, hCompatY, hValRest⟩ :=
          checkInstructions_let_rest_kind st.nodup (checkInstructions_allocCtor_push hSzKinds) hVal0
        subst kP
        obtain ⟨g0, hChk0⟩ := st.checkCode
        obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
        have hLVKCtor : Fir.Wasm.checkedAbiKind d.type = .ok kResult := by
          unfold compileLetValue at head
          obtain ⟨k', hK', head⟩ := bind_success head
          rw [rhs] at head; dsimp only at head
          split at head
          · obtain ⟨⟨argsC, kindsC⟩, _, hEq⟩ := bind_success head
            simp only [pure, Except.pure, Except.ok.injEq] at hEq
            rw [hCtorCode] at hEq
            have hLast := congrArg List.getLast? hEq
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq, Instruction.call.injEq,
              CallTarget.runtime.injEq, RuntimeOp.allocCtor.injEq] at hLast
            rw [← hLast.2.2]
            simpa [Fir.Wasm.letValueKind, rhs] using hK'
          · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at head
        have hValKResult : ValueMatchesKind kResult v := by
          by_cases hEr : tDecl = .erased
          · unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVKCtor
            rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl, hEr] at hLVKCtor
            simp only [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at hLVKCtor
            rw [← hLVKCtor]; exact .inl ⟨obj, hvObj⟩
          · have hNotVoid : tDecl ≠ .void := by
              intro hV
              unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVKCtor
              rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl, hV] at hLVKCtor
              simp [Fir.Wasm.impureTypeToAbiKind?, throw, throwThe, MonadExceptOf.throw,
                Bind.bind, Except.bind] at hLVKCtor
            have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
                .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames,
                  { st.rt with heap := next.rt.heap }⟩ := by rw [hStep, nextEq]
            have hM := evalLet_bound_matchesType hTyDecl ⟨hEr, hNotVoid⟩
              hStepEq (.inr (.inl ⟨info, raw, rhs⟩))
            exact letValueKind_of_matchesType hLVKCtor hTyDecl hNotVoid hEr hM
        have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
            ValueMatchesKind k' v := by
          intro k' hk'; rw [hFindY] at hk'; cases hk'
          exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hValKResult
        have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames,
              { st.rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, st.sourceAt]; dsimp only [st] at hStep ⊢; rw [hStep, nextEq]
        have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt
          (fun o₂ => by rw [step_code_oracle_indep (o₁ := o₂) (o₂ := oracle), hStep, nextEq])
        have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
          (by rw [hStep, nextEq]) st.traceEq st.worldEq
        exact ⟨.next
          { st with
            n := st.n + 1, time := st.time + (raw.size + 2)
            sc := Spec.boundScope st.sc d.fvarId v, body := tail
            rt := { st.rt with heap := next.rt.heap }
            am := am', store := replaceHeap st.store mem, ls := out
            code := restCode, prog := last
            dcBody := rest, checkCode := ⟨g', hChkRest⟩
            compiled := compiledRest, emitted := emittedRest, validated := ⟨flowRest, hValRest⟩
            image := img', emptyStack := stackEq.trans st.emptyStack
            kindSound := KindSound.bind st.kindSound hValKy
            stackRel := st.stackRel.mono ext
            sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW'
            persPres := persistentPreserved_trans st.persPres persStep
            amExt := st.amExt.trans ext, heapRel := postHeap
            ready := rfl
            chargeKeep := fun b => keepCharge (st.chargeKeep b)
            targetAt := later }
          (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
      · rw [st.storeTrace, st.storeWorld] at classified stopped
        refine ⟨.exhaustion failAt witness cut ?_ idxEq classified live stopped⟩
        intro hWithin o₂ hSmall
        have hNextAtOracle : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inr next := by
          rw [Spec.atTime, st.sourceAt]; exact hStep
        have hNextAtO2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inr next := by
          rw [oracleIndep_step1 st.oracleIndep st.sourceAt
            (fun o' => by rw [step_code_oracle_indep (o₁ := o') (o₂ := oracle)]; exact hStep)
            o₂ (st.n + 1) (Nat.le_refl _)]
          exact hNextAtOracle
        have hSmallBound := hSmall.heap hNextAtO2
        exact noRoom (st.chargeKeep hWithin)
          (Nat.le_trans (Nat.add_le_add_left hSmallBound heapBase)
            (by decide : heapBase + floorBytes ≤ wordModulus))
  | @read d tail kind rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .let d tail, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .read kind rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hProg : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next := by
        apply progress_of_runCode_noFail_frames safe st.traceEq st.sourceAt
        dsimp only [st]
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
      obtain ⟨next, hStep⟩ := hProg
      obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv st.compiled
      obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
      have hTargetAt := st.targetAt
      rw [hProgEq, List.append_assoc] at hTargetAt
      have imported : ImportedCallObservationLaw art.artifact.adapted.wasmModule hosts.env :=
        resolvedImportedCallObservationLaw art.artifact.adaptedFromSource resolved
          (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
      have law := targetTraceStepLaw (terminal := readReturn cache)
        (classifyTrap := classifyHeapTrap (viewEvents id) trap) imported
      have seg : ∃ advance : SegmentAdvance
          (target := localMachine (readReturn cache) trap imported)
          (ReadAfter ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d.fvarId tail st.am
            (fun _ => True) st.fn st.store st.ls (last ++ st.outer) (st.curLabels ++ st.restWasm))
          next st.time ⟨st.store, .running st.ls (first ++ (last ++ st.outer)), st.curLabels ++ st.restWasm⟩,
          advance.segment.last = st.time + 3 := by
        cases kind with
        | object i x rhs keptD =>
            exact object_projection_segment (reuse := .frontier) rhs keptD rfl hStep head part trivial st.heapRel st.image
              art.artifact.adaptedFromSource resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              law (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
        | usize i x rhs =>
            exact usize_projection_segment (reuse := .frontier) rhs rfl hStep head part trivial st.heapRel st.image
              art.artifact.adaptedFromSource resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              law (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
        | scalar i off x rhs _ =>
            exact scalar_projection_segment (reuse := .frontier) rhs rfl hStep head part trivial st.heapRel st.image
              art.artifact.adaptedFromSource resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              law (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
        | unbox x rhs _ =>
            exact unbox_segment (reuse := .frontier) rhs rfl hStep head part trivial st.heapRel st.image
              art.artifact.adaptedFromSource resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              law (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
        | shared x rhs =>
            exact isShared_segment (reuse := .frontier) rhs rfl hStep head part trivial st.heapRel st.image
              art.artifact.adaptedFromSource resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              law (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
      obtain ⟨adv, len⟩ := seg
      have atEnd : atTime (returnMachine cache trap art.artifact.adapted.wasmModule hosts.env)
          initial adv.segment.last = .inr (adv.segment.states adv.segment.last) := by
        let interval := RankedAdvance.ofSegment (target := localMachine (readReturn cache) trap imported)
          (st := ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩) (rank := codeRank) adv
        have go : ∀ k, st.time ≤ k → k ≤ interval.last →
            atTime (returnMachine cache trap art.artifact.adapted.wasmModule hosts.env) initial k =
              .inr (interval.states k) := by
          intro k le
          induction le with
          | refl => intro _; rw [interval.starts, hTargetAt]
          | @step j le ihK =>
              intro endIdx
              rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
              exact interval.follows j le endIdx
        exact go interval.last interval.mono (Nat.le_refl _)
      obtain ⟨v, out, nextEq, pcEq, framesEq, stackEq, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
      have rebuild : adv.segment.states adv.segment.last =
          ⟨st.store, .running out (last ++ st.outer), st.curLabels ++ st.restWasm⟩ := by
        cases hS : adv.segment.states adv.segment.last with
        | mk s c f =>
            rw [hS] at pcEq framesEq storeEq
            dsimp only at pcEq framesEq storeEq
            subst c f; rw [storeEq.trans st.ready]
      rw [rebuild, len] at atEnd
      obtain ⟨flow0, hVal0⟩ := st.validated
      rw [hCodeEq] at hVal0
      obtain ⟨g0, hChk0⟩ := st.checkCode
      obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
      have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
          .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
        rw [hStep, nextEq]
      -- Validate continuation & `ValueMatchesKind` for all 5 `ReadBinding` forms
      have hValAndKind : ∃ flowRest,
          checkInstructions (fnCheckContext art.artifact.symbolic st.fn) (some []) restCode = .ok flowRest ∧
          ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
            ValueMatchesKind k' v := by
        cases kind with
        | object i x rhs keptD =>
            obtain ⟨kRes, hVCode⟩ := projection_compiled rhs head
            rw [hVCode] at hVal0
            obtain ⟨kP, ky, flowRest, hKP, hFindY, hCompatY, hValRest⟩ :=
              checkInstructions_let_rest_kind st.nodup
                (checkInstructions_unary_runtime_push (op := .objectProj i kRes) (kRes := kRes)
                  (p := .tobject) rfl) hVal0
            subst kP
            have hLVK : Fir.Wasm.checkedAbiKind d.type = .ok kRes := by
              unfold compileLetValue at head
              obtain ⟨k', hK', head⟩ := bind_success head
              rw [rhs] at head; obtain ⟨⟨_, _⟩, _, hEq⟩ := bind_success head
              simp only [pure, Except.pure, Except.ok.injEq] at hEq
              rw [hVCode] at hEq; cases hEq
              simpa [Fir.Wasm.letValueKind, rhs] using hK'
            have hM := evalLet_bound_matchesType hTyDecl (keptD tDecl hTyDecl) hStepEq
              (.inr (.inr (.object i x rhs keptD)))
            have hVM := letValueKind_of_matchesType hLVK hTyDecl
              (keptD tDecl hTyDecl).2 (keptD tDecl hTyDecl).1 hM
            refine ⟨flowRest, hValRest, fun k' hk' => ?_⟩
            rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
        | usize i x rhs =>
            rw [usize_compiled rhs head] at hVal0
            obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest⟩ :=
              checkInstructions_let_rest_kind st.nodup
                (checkInstructions_unary_runtime_push (op := .usizeProj i) (kRes := .usize)
                  (p := .tobject) rfl) hVal0
            have hIsUSize : tDecl = .scalar .usize := by
              unfold compileLetValue Fir.Wasm.letValueKind Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at head
              rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl] at head
              cases hA : Fir.Wasm.impureTypeToAbiKind? tDecl with
              | none =>
                  simp [hA, rhs, Bind.bind, Except.bind, throw, throwThe,
                    MonadExceptOf.throw] at head
              | some k' =>
                  simp only [hA, rhs, Bind.bind, Except.bind, pure, Except.pure] at head
                  obtain ⟨⟨_, _⟩, _, head⟩ := bind_success head
                  split at head
                  · rename_i hEqU
                    have hKU : k' = .usize := beq_iff_eq.mp hEqU
                    subst k'
                    cases tDecl with
                    | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hA; rfl
                    | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hA
                  · simp [throw, throwThe, MonadExceptOf.throw] at head
            subst hIsUSize
            have hM := evalLet_bound_matchesType hTyDecl ⟨by decide, by decide⟩ hStepEq
              (.inr (.inr (.usize i x rhs)))
            have hVM : ValueMatchesKind .usize v := valueMatchesKind_of_matchesType rfl hM
            refine ⟨flowRest, hValRest, fun k' hk' => ?_⟩
            rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
        | scalar i off x rhs scalarShape =>
            obtain ⟨sTy, hSTy⟩ := scalarShape
            have hSameT : tDecl = .scalar sTy := Option.some.inj (hTyDecl.symm.trans hSTy)
            subst hSameT
            rw [scalar_compiled rhs hSTy head] at hVal0
            obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest⟩ :=
              checkInstructions_let_rest_kind st.nodup
                (checkInstructions_unary_runtime_push
                  (op := .scalarProj i off (scalarKind sTy).abiKind)
                  (kRes := (scalarKind sTy).abiKind) (p := .tobject) rfl) hVal0
            have hM := evalLet_bound_matchesType hTyDecl
              ⟨(by intro h; cases h), (by intro h; cases h)⟩ hStepEq
              (.inr (.inr (.scalar i off x rhs ⟨sTy, hSTy⟩)))
            have hAbiS : Fir.Wasm.impureTypeToAbiKind? (.scalar sTy) = some (scalarKind sTy).abiKind := by
              cases sTy <;> rfl
            have hVM := valueMatchesKind_of_matchesType hAbiS hM
            refine ⟨flowRest, hValRest, fun k' hk' => ?_⟩
            rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
        | unbox x rhs scalarShape =>
            obtain ⟨sTy, hSTy⟩ := scalarShape
            have hSameT : tDecl = .scalar sTy := Option.some.inj (hTyDecl.symm.trans hSTy)
            subst hSameT
            rw [unbox_compiled rhs hSTy head] at hVal0
            obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest⟩ :=
              checkInstructions_let_rest_kind st.nodup
                (checkInstructions_unary_runtime_push
                  (op := .unbox (scalarKind sTy).abiKind)
                  (kRes := (scalarKind sTy).abiKind) (p := .tobject) rfl) hVal0
            have hM := evalLet_bound_matchesType hTyDecl
              ⟨(by intro h; cases h), (by intro h; cases h)⟩ hStepEq
              (.inr (.inr (.unbox x rhs ⟨sTy, hSTy⟩)))
            have hAbiS : Fir.Wasm.impureTypeToAbiKind? (.scalar sTy) = some (scalarKind sTy).abiKind := by
              cases sTy <;> rfl
            have hVM := valueMatchesKind_of_matchesType hAbiS hM
            refine ⟨flowRest, hValRest, fun k' hk' => ?_⟩
            rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
        | shared x rhs =>
            rw [shared_compiled rhs head] at hVal0
            obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest⟩ :=
              checkInstructions_let_rest_kind st.nodup
                (checkInstructions_unary_runtime_push (op := .isShared) (kRes := .uint8)
                  (p := .tobject) rfl) hVal0
            have hIsU8 : tDecl = .scalar .uint8 := by
              unfold compileLetValue Fir.Wasm.letValueKind Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at head
              rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl] at head
              cases hA : Fir.Wasm.impureTypeToAbiKind? tDecl with
              | none =>
                  simp [hA, rhs, Bind.bind, Except.bind, throw, throwThe,
                    MonadExceptOf.throw] at head
              | some k' =>
                  simp only [hA, rhs, Bind.bind, Except.bind, pure, Except.pure] at head
                  obtain ⟨⟨_, _⟩, _, head⟩ := bind_success head
                  split at head
                  · rename_i hEq8
                    have hK8 : k' = .uint8 := beq_iff_eq.mp hEq8
                    subst k'
                    cases tDecl with
                    | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hA; rfl
                    | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hA
                  · simp [throw, throwThe, MonadExceptOf.throw] at head
            subst hIsU8
            have hM := evalLet_bound_matchesType hTyDecl ⟨by decide, by decide⟩ hStepEq
              (.inr (.inr (.shared x rhs)))
            have hVM : ValueMatchesKind .uint8 v := valueMatchesKind_of_matchesType rfl hM
            refine ⟨flowRest, hValRest, fun k' hk' => ?_⟩
            rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
      obtain ⟨flowRest, hValRest, hValKy⟩ := hValAndKind
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, st.sourceAt]; exact hStepEq
      have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt
        (fun o₂ => by rw [step_code_oracle_indep (o₁ := o₂) (o₂ := oracle)]; exact hStepEq)
      have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
        hStepEq st.traceEq st.worldEq
      exact ⟨.next
        { st with
          n := st.n + 1, time := st.time + 3
          sc := Spec.boundScope st.sc d.fvarId v, body := tail
          ls := out, code := restCode, prog := last
          dcBody := rest, checkCode := ⟨g', hChkRest⟩
          compiled := compiledRest, emitted := emittedRest, validated := ⟨flowRest, hValRest⟩
          image := { updated with reads := fun _ get => updated.reads (.inr trivial) get }
          emptyStack := stackEq.trans st.emptyStack
          kindSound := KindSound.bind st.kindSound hValKy
          sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW'
          targetAt := atEnd }
        (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
  | @inc x amount check tail rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .inc x amount check false tail, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .inc rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hProg : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.inc x amount check false tail), st.sFrames, st.rt⟩ = .inr next := by
        apply progress_of_runCode_noFail_frames safe st.traceEq st.sourceAt
        simp only [Spec.runCode]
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
      obtain ⟨next, hStep⟩ := hProg
      obtain ⟨value, get, retained, nextEq⟩ := source_inc_step' rfl hStep
      have persStep : PersistentPreserved st.rt.heap next.rt.heap :=
        persistentPreserved_retains retained
      have nonScalar := nonScalar_of_retains retained
      obtain ⟨restCode, compiledRest, hCodeEq⟩ := compileCode_inc_nonPersistent_inv st.compiled
      obtain ⟨first, last, emitFirst, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
      obtain ⟨cv, localVal, relVal⟩ := st.image.reads trivial get
      cases cv with
      | word64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
      | float32 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
      | float64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
      | word32 a =>
          have objRel := relVal.toObjectRel nonScalar
          obtain ⟨idx, found, phys⟩ := st.image.physical localVal
          have loadX : ∀ i, findFVar? (st.fn.params.toList ++ st.fn.locals.toList) x = some i →
              st.ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
            intro i found'
            cases Option.some.inj (found'.symm.trans found)
            simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
          obtain ⟨mem, invoke, cursor, postHeap⟩ := incrementStep_of_objectRel st.heapRel objRel retained
          have done := exec_unary_void_call (op := .inc amount check) (hf := incrementFn amount check)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ st.outer) (frames := st.curLabels ++ st.restWasm)
            art.artifact.adaptedFromSource resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
          have hTargetAt := st.targetAt
          rw [hProgEq, List.append_assoc] at hTargetAt
          have hLater := atTime_compose_returnMachine hTargetAt done
          obtain ⟨flow0, hVal0⟩ := st.validated
          rw [hCodeEq] at hVal0
          have hCallSigInc : (fnCheckContext art.artifact.symbolic st.fn).callSignature?
              (.runtime (.inc amount check)) = some { params := #[.tobject], results := #[] } := by
            obtain ⟨_, ft1, _, hT1, _⟩ := checkInstructions_cons_ok hVal0
            obtain ⟨f2, _, hF2, _, _⟩ := checkInstructions_cons_ok hT1
            rw [symbolicValidatorCall] at hF2
            cases hS : (fnCheckContext art.artifact.symbolic st.fn).callSignature?
                (.runtime (.inc amount check)) with
            | none => simp [hS] at hF2
            | some sig =>
                simp only [fnCheckContext, validationContext, CheckContext.callSignature?,
                  CheckIndex.callSignature?] at hS ⊢
                by_cases hC : art.artifact.symbolic.checkIndex.runtimeCalls.contains
                    (RuntimeOp.inc amount check) = true
                · simp only [hC, ↓reduceIte] at hS ⊢; cases hS; rfl
                · simp [hC] at hS
          obtain ⟨flowRest, hValRest⟩ := checkInstructions_unary_void_rest hCallSigInc hVal0
          obtain ⟨g0, hChk0⟩ := st.checkCode
          have hChkRest := check_inc_tail_dc' hChk0
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, st.sourceAt]; dsimp only [st] at hStep ⊢; rw [hStep, nextEq]
          have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt
            (fun o₂ => by rw [step_code_oracle_indep (o₁ := o₂) (o₂ := oracle), hStep, nextEq])
          have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
            (by rw [hStep, nextEq]) st.traceEq st.worldEq
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 2
              body := tail, rt := { st.rt with heap := next.rt.heap }
              store := replaceHeap st.store mem
              code := restCode, prog := last
              dcBody := rest, checkCode := ⟨g0, hChkRest⟩
              compiled := compiledRest, emitted := emittedRest, validated := ⟨flowRest, hValRest⟩
              sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW'
              persPres := persistentPreserved_trans st.persPres persStep
              heapRel := postHeap, ready := rfl
              chargeKeep := fun b => by
                have hb := st.chargeKeep b
                unfold WithinCharge at hb ⊢
                change mem.heapCursor ≤ _
                rw [cursor, heapBytes_retains retained]; exact hb
              targetAt := hLater }
            (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
  | @dec x amount check known tail rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .dec x amount check false known tail, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .dec rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hProg : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.dec x amount check false known tail), st.sFrames, st.rt⟩ = .inr next := by
        apply progress_of_runCode_noFail_frames safe st.traceEq st.sourceAt
        simp only [Spec.runCode]
        refine noFail_bind (noFail_ensure _ _) fun _ =>
          noFail_bind (noFail_need _) fun v => noFail_bind ?_ (fun _ => noFail_pure _)
        unfold Spec.release
        cases known with
        | none =>
            dsimp only; split
            · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
            · exact noFail_releaseAt _ _ _
        | some k =>
            dsimp only
            refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c => ?_
            cases c.object with
            | ctor _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
            | _ => intro _ h; cases h
      obtain ⟨next, hStep⟩ := hProg
      obtain ⟨rfl, value, get, released, nextEq⟩ := source_dec_step rfl hStep
      have persStep : PersistentPreserved st.rt.heap next.rt.heap :=
        persistentPreserved_release released
      have nonScalar := nonScalar_of_release released
      obtain ⟨restCode, compiledRest, hCodeEq⟩ := compileCode_dec_nonPersistent_inv st.compiled
      obtain ⟨first, last, emitFirst, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
      obtain ⟨cv, localVal, relVal⟩ := st.image.reads trivial get
      cases cv with
      | word64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
      | float32 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
      | float64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
      | word32 a =>
          have objRel := relVal.toObjectRel nonScalar
          obtain ⟨idx, found, phys⟩ := st.image.physical localVal
          have loadX : ∀ i, findFVar? (st.fn.params.toList ++ st.fn.locals.toList) x = some i →
              st.ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
            intro i found'
            cases Option.some.inj (found'.symm.trans found)
            simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
          obtain ⟨mem, invoke, cursor, postHeap⟩ :=
            decrementStep_of_objectRel st.heapRel st.descriptors objRel released
          have done := exec_unary_void_call (op := .dec 1 check known)
            (hf := decrementFn 1 check known)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ st.outer) (frames := st.curLabels ++ st.restWasm)
            art.artifact.adaptedFromSource resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
          have hTargetAt := st.targetAt
          rw [hProgEq, List.append_assoc] at hTargetAt
          have hLater := atTime_compose_returnMachine hTargetAt done
          obtain ⟨flow0, hVal0⟩ := st.validated
          rw [hCodeEq] at hVal0
          have hCallSigDec : (fnCheckContext art.artifact.symbolic st.fn).callSignature?
              (.runtime (.dec 1 check known)) = some { params := #[.tobject], results := #[] } := by
            obtain ⟨_, ft1, _, hT1, _⟩ := checkInstructions_cons_ok hVal0
            obtain ⟨f2, _, hF2, _, _⟩ := checkInstructions_cons_ok hT1
            rw [symbolicValidatorCall] at hF2
            cases hS : (fnCheckContext art.artifact.symbolic st.fn).callSignature?
                (.runtime (.dec 1 check known)) with
            | none => simp [hS] at hF2
            | some sig =>
                simp only [fnCheckContext, validationContext, CheckContext.callSignature?,
                  CheckIndex.callSignature?] at hS ⊢
                by_cases hC : art.artifact.symbolic.checkIndex.runtimeCalls.contains
                    (RuntimeOp.dec 1 check known) = true
                · simp only [hC, ↓reduceIte] at hS ⊢; cases hS; rfl
                · simp [hC] at hS
          obtain ⟨flowRest, hValRest⟩ := checkInstructions_unary_void_rest hCallSigDec hVal0
          obtain ⟨g0, hChk0⟩ := st.checkCode
          have hChkRest := check_dec_tail_dc' hChk0
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, st.sourceAt]; dsimp only [st] at hStep ⊢; rw [hStep, nextEq]
          have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt
            (fun o₂ => by rw [step_code_oracle_indep (o₁ := o₂) (o₂ := oracle), hStep, nextEq])
          have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
            (by rw [hStep, nextEq]) st.traceEq st.worldEq
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 2
              body := tail, rt := { st.rt with heap := next.rt.heap }
              store := replaceHeap st.store mem
              code := restCode, prog := last
              dcBody := rest, checkCode := ⟨g0, hChkRest⟩
              compiled := compiledRest, emitted := emittedRest, validated := ⟨flowRest, hValRest⟩
              sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW'
              persPres := persistentPreserved_trans st.persPres persStep
              heapRel := postHeap, ready := rfl
              chargeKeep := fun b => by
                have hb := st.chargeKeep b
                unfold WithinCharge at hb ⊢
                change mem.heapCursor ≤ _
                rw [cursor, heapBytes_release released]; exact hb
              targetAt := hLater }
            (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
  | @persistent _ tail skip rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, body, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .persistent skip rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hStepAll := skip_step_frames skip safe traceEq sourceAt
      have hCompRest : compileCode (entryContext mod st.fn #[] none) tail = .ok st.code := by
        rw [← Elided.lower skip]; exact st.compiled
      obtain ⟨g0, hChk0⟩ := st.checkCode
      have hChkRest : Spec.Check.code g0 tail = .ok () := by
        cases skip with
        | inc => exact check_inc_tail_dc' hChk0
        | dec => exact check_dec_tail_dc' hChk0
      have hSizeLt : sizeOf tail < sizeOf st.body := by
        dsimp only [st]
        cases skip <;> simp
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.code st.sc tail, st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, st.sourceAt]; exact hStepAll oracle
      have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt hStepAll
      have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
        (hStepAll oracle) st.traceEq st.worldEq
      exact ⟨.next
        { st with
          n := st.n + 1, body := tail
          dcBody := rest, checkCode := ⟨g0, hChkRest⟩
          compiled := hCompRest
          sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW' }
        (by dsimp only [st]; omega) (Nat.le_refl _) (.inr hSizeLt)⟩
  | @directCall d callee args tail calleeDecl calleeBody hValue hNonempty hFind hCalleeCode
      hLetKept hErased hNotTail rest =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .let d tail, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .directCall hValue hNonempty hFind hCalleeCode hLetKept hErased hNotTail rest, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      have hCalleeMem : calleeDecl ∈ mod.program.decls := by
        simpa [Program.findDecl?] using Array.mem_of_find?_eq_some hFind
      have hCalleeName : calleeDecl.name = callee := by
        have hP := Array.find?_some hFind; simpa using hP
      rcases fragment calleeDecl hCalleeMem with
        ⟨hCalleeReg, ⟨cTy, hCTy, hCTyKept⟩, cBody', hCCode', hCalleeDC⟩ | ⟨_, hExt⟩
      · rw [hCalleeCode] at hCCode'; cases hCCode'
        rw [hCalleeName] at hCalleeReg
        obtain ⟨letTy, rawVals, calleeTy, calleeEnv, hLetTy, hRaw, hCalleeTy, hBind⟩ :=
          directCall_progress_frames safe st.traceEq st.sourceAt hValue hFind hCalleeReg hCalleeCode
        have hSameCTy : calleeTy = cTy := Option.some.inj (hCalleeTy.symm.trans hCTy)
        subst hSameCTy
        have hEntryNE := fragment.internalFuncEntry art accepted hCalleeMem hCalleeCode
        let hEntry := Classical.choice hEntryNE
        have hUniqueCallee := checkedModule_declarationParams_nodup hCheckedMod hFind
        obtain ⟨restCode, restProg, yIdx, calleeLs, callerLsAtCall,
          hRestComp, hRestEmit, hYSlot, ⟨hCallerAtCallImg⟩, ⟨hCalleeImg⟩,
          hCalleeEmpty, hCalleeKS, hSrcSteps, hAfterCall⟩ :=
          directCall_enter hEntry hValue hNonempty hFind hCalleeName hCalleeReg hCalleeCode
            hCalleeTy hLetTy hUniqueCallee st.compiled st.emitted st.image st.emptyStack
            hRaw hBind hErased st.targetAt
        -- Extract validation for caller continuation + callee return kind compatibility!
        obtain ⟨calleeDecl', argCode, argKinds, restCode', hFind', hArgsComp, hRestComp', hCodeEq⟩ :=
          directCall_lowered hValue hNonempty st.compiled
        have hSameCD : calleeDecl' = calleeDecl := Option.some.inj (hFind'.symm.trans hFind)
        subst calleeDecl'
        have hSameRC : restCode' = restCode := Except.ok.inj (hRestComp'.symm.trans hRestComp)
        subst restCode'
        obtain ⟨calleeRetKind, hCalleeResEq, hCalleeRetSound⟩ :=
          lowerDecl_resultKind_sound hCalleeCode hCalleeTy hCTyKept hEntry.lowered
        have hCalleeFnMem : hEntry.fnSym ∈ art.artifact.symbolic.functions :=
          Array.mem_of_getElem? hEntry.symAt
        have hCalleeSig : (fnCheckContext art.artifact.symbolic st.fn).callSignature?
            (.declaration callee) = some hEntry.fnSym.signature := by
          rw [← hCalleeName]
          exact fnCheckContext_callSignature?_decl hValidatedMod hEntry.noImport hCalleeFnMem hEntry.nameEq
        have hArgsAllInst := compileDeclarationArguments_all_declArgInst hArgsComp
        have hArgsLen : argCode.length = calleeDecl.params.size := by
          unfold compileDeclarationArguments at hArgsComp
          by_cases hNe : (args.size != calleeDecl.params.size) = true
          · simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hArgsComp
          · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hArgsComp
            have hRawSize : args.size = calleeDecl.params.size := by
              simpa [bne_iff_ne] using hNe
            -- Every parameter produces 1 instruction in `compileDeclarationArgument`
            have goLen : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction)
                (ak ok : Array AbiKind),
                prs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
                  let expected ← checkedDeclarationParamKind (entryContext mod st.fn #[] none).program
                    calleeDecl pair.fst
                  let (argument, actual) ← compileDeclarationArgument (entryContext mod st.fn #[] none)
                    pair.fst pair.snd
                  unless actual.leanCompatible expected do
                    throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
                  return (acc.1 ++ argument, acc.2.push actual)) (ac, ak) = .ok (oc, ok) →
                oc.length = ac.length + prs.length := by
              intro prs
              induction prs with
              | nil => intro ac oc ak ok h; simp [pure, Except.pure] at h; obtain ⟨rfl, _⟩ := h; simp
              | cons pr prs' ih =>
                  intro ac oc ak ok h
                  rw [List.foldlM_cons] at h
                  obtain ⟨m, hm, hr⟩ := bind_success h
                  obtain ⟨exp', _, hm⟩ := bind_success hm
                  obtain ⟨⟨c1, k1⟩, hComp1, hm⟩ := bind_success hm
                  by_cases hC' : k1.leanCompatible exp' = true
                  · simp only [hC', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
                    subst m
                    have h1Len : c1.length = 1 := by
                      obtain ⟨_, rfl, _⟩ := compileDeclarationArgument_shape hComp1; rfl
                    have hRestL := ih _ _ _ _ hr
                    simp [h1Len] at hRestL; simp only [List.length_cons]; omega
                  · simp [hC', throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hm
            rw [← Array.foldlM_toList] at hArgsComp
            have hL := goLen (calleeDecl.params.zip args).toList [] argCode #[] argKinds hArgsComp
            simp [Array.toList_zip, hRawSize] at hL; exact hL
        have hPushCall : ∀ (s : OperandStack) (f : Flow),
            checkInstructions (fnCheckContext art.artifact.symbolic st.fn) (some s)
              (argCode ++ [.call (.declaration callee)]) = .ok f →
            ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = calleeRetKind := by
          intro s f hOk
          rw [checkInstructions_append] at hOk
          obtain ⟨fArgs, hFArgs, hOk⟩ := bind_success hOk
          obtain ⟨fCall, hFCall, hEq⟩ := bind_success hOk
          simp only [pure, Except.pure, Except.ok.injEq] at hEq
          obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_declArgs_push hArgsAllInst s fArgs hFArgs
          rw [hFallArgs] at hFCall
          have hFall := checkInstructions_call_exact_result hCalleeSig (kRes := calleeRetKind)
            (by simp [Function.signature, hCalleeResEq]) hFCall
          have hParamsSz : hEntry.fnSym.signature.params.size = calleeDecl.params.size := by
            have hO := congrArg List.length hEntry.paramOrder
            simp [Function.signature] at hO ⊢; exact hO
          have hTake : (s ++ ks).take ((s ++ ks).length - hEntry.fnSym.signature.params.size) = s := by
            rw [hParamsSz, List.length_append, hLenKs, hArgsLen, Nat.add_sub_cancel, List.take_left]
          rw [hTake] at hFall
          refine ⟨calleeRetKind, ?_, rfl⟩
          rw [← hEq]; exact hFall
        obtain ⟨flow0, hVal0⟩ := st.validated
        rw [hCodeEq] at hVal0
        have hValAssoc : checkInstructions (fnCheckContext art.artifact.symbolic st.fn) (some [])
            ((argCode ++ [.call (.declaration callee)]) ++ [.localSet d.fvarId] ++ restCode) = .ok flow0 := by
          simpa [List.append_assoc] using hVal0
        obtain ⟨kP, ky, flowRest, hKP, hFindY, hCompatY, hValRest⟩ :=
          checkInstructions_let_rest_kind st.nodup hPushCall hValAssoc
        subst kP
        obtain ⟨g0, hChk0⟩ := st.checkCode
        obtain ⟨_, g', _, _, hChkRest⟩ := check_let_tail_dc' hChk0
        have hTypedCallee := (Spec.checkModule_sound hCheckedMod).typed.declarations calleeDecl hCalleeMem
        obtain ⟨_, gCallee, _, _, hChkCallee⟩ := hTypedCallee
        rw [hCalleeCode] at hChkCallee
        have hCalleeNodup := validateFunction_localsNodup hValidatedMod hCalleeFnMem
        have hStep1 := (hSrcSteps oracle).1
        have hStep2 := (hSrcSteps oracle).2
        have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.call callee rawVals, .bind st.sc d.fvarId letTy tail :: st.sFrames, st.rt⟩ := by
          rw [Spec.atTime, st.sourceAt]; exact hStep1
        have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inr ⟨.code { env := calleeEnv, result := some calleeTy } calleeBody,
              .bind st.sc d.fvarId letTy tail :: st.sFrames, st.rt⟩ := by
          rw [Spec.atTime, hAt1]; exact hStep2
        have hOIndep1 := oracleIndep_step1 st.oracleIndep st.sourceAt (fun o => (hSrcSteps o).1)
        have hOIndep2 := oracleIndep_step1 hOIndep1 hAt1 (fun o => (hSrcSteps o).2)
        have hTW1 := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt hStep1 st.traceEq st.worldEq
        have hTW2 := sourceTraceWorld_step1 hTW1 hAt1 hStep2 st.traceEq st.worldEq
        exact ⟨.next
          { n := st.n + 2
            time := st.time + calleeDecl.params.size + 1
            decl := calleeDecl, declBody := calleeBody, fn := hEntry.fnSym, labels := []
            sc := { env := calleeEnv, result := some calleeTy }, body := calleeBody
            sFrames := .bind st.sc d.fvarId letTy tail :: st.sFrames, rt := st.rt
            am := st.am, store := st.store, ls := calleeLs
            code := hEntry.fnSym.body, prog := hEntry.calleeProg
            outer := functionTerminal art.artifact.symbolic hEntry.fnSym
            curLabels := []
            restWasm := .call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ st.outer)) ::
              (st.curLabels ++ st.restWasm)
            resTy := calleeTy, retKind := calleeRetKind
            declMem := hCalleeMem, declCode := hCalleeCode, dcBody := hCalleeDC
            checkCode := ⟨gCallee, hChkCallee⟩
            resEq := rfl, resKept := hCTyKept, retSound := hCalleeRetSound
            compiled := hEntry.compiled, emitted := hEntry.emitted
            validated := hEntry.validated, nodup := hCalleeNodup
            image := hCalleeImg, emptyStack := hCalleeEmpty, kindSound := hCalleeKS
            allLabels := trivial
            stackRel := .cons st.declMem st.declCode rest ⟨g', hChkRest⟩
              st.resEq st.resKept (hLetKept letTy hLetTy) hRestComp hRestEmit ⟨flowRest, hValRest⟩
              hYSlot hFindY hCompatY st.nodup st.retSound hCallerAtCallImg st.kindSound
              st.allLabels (.refl _) st.stackRel
            sourceAt := hAt2, oracleIndep := hOIndep2, sourceTraceWorld := hTW2
            traceEq := st.traceEq, worldEq := st.worldEq, globalsEq := st.globalsEq
            persPres := st.persPres, amExt := st.amExt, heapRel := st.heapRel
            descriptors := st.descriptors, ready := st.ready
            storeTrace := st.storeTrace, storeWorld := st.storeWorld
            chargeKeep := st.chargeKeep, targetAt := hAfterCall }
          (by dsimp only [st]; omega) (by dsimp only [st]; omega) (.inl (by dsimp only [st]; omega))⟩
      · rw [hCalleeCode] at hExt; cases hExt
  | @cases cs altsOk =>
      let st : DirectCallStateRel mod entry art.artifact tables hosts oracle cache trap input init am0 initial :=
        ⟨n, time, decl, declBody, fn, labels, sc, .cases cs, sFrames, rt, am, store, ls,
         code, prog, outer, curLabels, restWasm, resTy, retKind, declMem, declCode,
         .cases altsOk, checkCode,
         resEq, resKept, retSound, compiled, emitted, validated, nodup, image, emptyStack, kindSound,
         allLabels, stackRel, sourceAt, oracleIndep, sourceTraceWorld, traceEq, worldEq, globalsEq,
         persPres, amExt, heapRel, descriptors, ready, storeTrace, storeWorld, chargeKeep, targetAt⟩
      obtain ⟨discr, tag, chosenAlt, hGet, hDiscr, hFind, hStepAll⟩ :=
        cases_progress_frames safe st.traceEq st.sourceAt
      obtain ⟨g0, hChk0⟩ := st.checkCode
      obtain ⟨hNorm, hAltsChk⟩ := check_cases_normalized_and_alts hChk0
      obtain ⟨flow0, hVal0⟩ := st.validated
      obtain ⟨branchCode, branchProg, branchLabels, branchOuter, extraLabels, steps,
        hBComp, hBEmit, hBVal, hExtraLbls, hProgOrSize, hAfterCases⟩ :=
        cases_step_exec resolved st.nodup hNorm st.compiled st.emitted hVal0
          st.image st.emptyStack st.kindSound st.heapRel st.ready hGet hDiscr hFind st.targetAt
      have hAltMem : chosenAlt ∈ cs.alts.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hFind)
      have hAltDC : DirectCallBody mod.program st.decl.name chosenAlt.getCode := by
        cases hA : altsOk chosenAlt hAltMem with
        | ctor hB => exact hB
        | default hB => exact hB
      have hAltChk := hAltsChk chosenAlt hAltMem
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.code st.sc chosenAlt.getCode, st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, st.sourceAt]; exact hStepAll oracle
      have hOIndep' := oracleIndep_step1 st.oracleIndep st.sourceAt hStepAll
      have hTW' := sourceTraceWorld_step1 st.sourceTraceWorld st.sourceAt
        (hStepAll oracle) st.traceEq st.worldEq
      exact ⟨.next
        { st with
          n := st.n + 1, time := st.time + steps
          body := chosenAlt.getCode
          labels := branchLabels, code := branchCode, prog := branchProg, outer := branchOuter
          curLabels := extraLabels ++ st.curLabels
          dcBody := hAltDC, checkCode := hAltChk
          compiled := hBComp, emitted := hBEmit, validated := hBVal
          allLabels := hExtraLbls.append st.allLabels
          sourceAt := hAtNext, oracleIndep := hOIndep', sourceTraceWorld := hTW'
          targetAt := hAfterCases }
        (by dsimp only [st]; omega) (by dsimp only [st]; omega) (by
          rcases hProgOrSize with hPos | hSz
          · exact .inl (by dsimp only [st]; omega)
          · exact .inr hSz)⟩

/-! ## 7. Empty-trace source world lemma & 3-way simulation trichotomy -/

private theorem spec_atTime_empty_publicTrace_world
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {n : Nat} {s : Spec.State .bits32}
    (_hInitEmpty : st.rt.trace = #[])
    (hAt : Spec.atTime mod policy oracle st n = .inr s)
    (hPubEmpty : (Spec.publicTrace mod s.rt.trace).size = 0) :
    s.rt.world = st.rt.world := by
  induction n generalizing s with
  | zero => cases hAt; rfl
  | succ k ih =>
      rw [Spec.atTime] at hAt
      cases hPrev : Spec.atTime mod policy oracle st k with
      | inl _ => rw [hPrev] at hAt; cases hAt
      | inr prev =>
          rw [hPrev] at hAt
          rcases Spec.step_records hAt with ⟨hTrEq, hWEq⟩ | ⟨e, hPush, _⟩
          · rw [hTrEq] at hPubEmpty
            exact hWEq.trans (ih hPrev hPubEmpty)
          · have hPubNil : Spec.publicTrace mod s.rt.trace = #[] :=
              Array.eq_empty_of_size_eq_zero hPubEmpty
            have hFilter : (prev.rt.trace.push e).filter (Spec.isPublic mod) = #[] := by
              simpa [Spec.publicTrace, hPush] using hPubNil
            rw [Array.filter_push] at hFilter
            by_cases hPubE : Spec.isPublic mod e = true
            · simp [hPubE] at hFilter
            · have hPrivE : Spec.isPublic mod e = false := by
                cases h : Spec.isPublic mod e <;> simp_all
              simp only [hPrivE, Bool.false_eq_true, ↓reduceIte] at hFilter
              have hWorldStep := (Spec.step_private_world hAt hPush hPrivE).symm
              have hPrevPub : (Spec.publicTrace mod prev.rt.trace).size = 0 := by
                simp [Spec.publicTrace, hFilter]
              exact hWorldStep.trans (ih hPrev hPrevPub)

private theorem spec_runs_empty_publicTrace_world
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {raw : Spec.Outcome .bits32}
    (hInitEmpty : st.rt.trace = #[])
    (hRuns : Spec.Runs mod policy oracle st raw) :
    match Spec.publicBehavior mod st.rt.world raw with
    | .terminates sTr sW _ => sTr.size = 0 → sW = st.rt.world
    | .definedFail sTr sW _ => sTr.size = 0 → sW = st.rt.world
    | .silentDiverges sTr sW => sTr.size = 0 → sW = st.rt.world
    | .exhausted sTr sW _ => sTr.size = 0 → sW = st.rt.world
    | _ => True := by
  have stepOutWorld : ∀ {s : Spec.State .bits32} {b : Spec.Outcome .bits32},
      Spec.step mod policy oracle s = .inl b →
      match b with
      | .terminates tr w _ => tr = s.rt.trace ∧ w = s.rt.world
      | .definedFail tr w _ => tr = s.rt.trace ∧ w = s.rt.world
      | .exhausted tr w _ => tr = s.rt.trace ∧ w = s.rt.world
      | .silentDiverges tr w => tr = s.rt.trace ∧ w = s.rt.world
      | .goesWrong _ => True
      | .reacts _ => False := by
    intro s b hStep
    unfold Spec.step at hStep
    cases hAdv : Spec.advance mod policy oracle s with
    | error err =>
        rw [hAdv] at hStep
        cases err <;> cases hStep <;> trivial
    | ok res =>
        rw [hAdv] at hStep
        cases res with
        | inr _ => cases hStep
        | inl b' =>
            cases hStep
            unfold Spec.advance at hAdv
            cases hCtrl : s.control <;> simp only [hCtrl] at hAdv
            case code =>
              obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
            case apply =>
              obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
            case call =>
              obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
            case «initialize» =>
              obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
            case ret =>
              cases hFr : s.frames with
              | nil =>
                  simp only [hFr] at hAdv
                  obtain ⟨w, _, hAdv⟩ := bind_success hAdv
                  cases hAdv; exact ⟨rfl, rfl⟩
              | cons top rest =>
                  simp only [hFr] at hAdv
                  cases top <;> dsimp only at hAdv <;>
                    first | cases hAdv | (obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv)
  cases hRuns with
  | @finite k _ hStop =>
      -- Find the first step `m` where `atTime` transitions from `.inr s` to `.inl raw`
      have hEx : ∃ m s, Spec.atTime mod policy oracle st m = .inr s ∧
          Spec.step mod policy oracle s = .inl raw := by
        induction k with
        | zero => simp [Spec.atTime] at hStop
        | succ m ih =>
            rw [Spec.atTime] at hStop
            cases hP : Spec.atTime mod policy oracle st m with
            | inl b => rw [hP] at hStop; cases hStop; exact ih hP
            | inr s => rw [hP] at hStop; exact ⟨m, s, hP, hStop⟩
      obtain ⟨m, s, hAtS, hStepOut⟩ := hEx
      have hSW := stepOutWorld hStepOut
      cases raw with
      | terminates tr w _ | definedFail tr w _ | silentDiverges tr w =>
          simp only [Spec.publicBehavior]
          intro hZ; rw [hSW.1] at hZ; rw [hSW.2]
          exact spec_atTime_empty_publicTrace_world hInitEmpty hAtS hZ
      | exhausted _ _ e => exact Empty.elim e
      | goesWrong _ => simp only [Spec.publicBehavior]
      | reacts _ => exact False.elim hSW
  | @silent states tr w hPath hSettles =>
      simp only [Spec.publicBehavior]
      intro hZ
      obtain ⟨cut, hCut⟩ := hSettles
      obtain ⟨hTrEq, hWEq⟩ := hCut cut (Nat.le_refl _)
      rw [← hWEq]
      exact spec_atTime_empty_publicTrace_world hInitEmpty (hPath.atTime_eq cut) (hTrEq.symm ▸ hZ)
  | @reactive states events hPath hEmits =>
      by_cases hInf : Spec.InfinitelyPublic mod events
      · rw [Spec.publicBehavior_reacts _ hInf]; trivial
      · obtain ⟨cut, _, _, hPubEq⟩ := Spec.publicBehavior_silent st.rt.world hInf
        rw [hPubEq]
        intro hZero
        -- Show `Spec.worldAt st.rt.world events cut = st.rt.world` when `publicPrefix = #[]`
        have hAllPriv : ∀ i, i < cut → Spec.isPublic mod (events i) = false := by
          intro i hi
          have hNil : Spec.publicPrefix mod events cut = #[] := Array.eq_empty_of_size_eq_zero hZero
          unfold Spec.publicPrefix Spec.publicTrace at hNil
          by_contra hNotF
          have hPubT : Spec.isPublic mod (events i) = true := by
            cases h : Spec.isPublic mod (events i) <;> simp_all
          have hIn : events i ∈ (Array.ofFn fun j : Fin cut => events j).filter (Spec.isPublic mod) :=
            Array.mem_filter.mpr ⟨Array.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩, hPubT⟩
          rw [hNil] at hIn; simp at hIn
        have hWorldAt : ∀ c, c ≤ cut → Spec.worldAt st.rt.world events c = st.rt.world := by
          intro c hc
          induction c with
          | zero => rfl
          | succ j ih =>
              have hPrivJ : Spec.isPublic mod (events j) = false := hAllPriv j (by omega)
              -- Find the first step `m` where `(states m).rt.trace.size` reaches `j + 1`
              obtain ⟨k, hk⟩ := hEmits.2 j
              have hFindStep : ∃ m, (states m).rt.trace.size = j ∧
                  (states (m + 1)).rt.trace.size = j + 1 := by
                have hStart0 : (states 0).rt.trace.size = 0 := by rw [hPath.start, hInitEmpty]; rfl
                have go : ∀ m, (states m).rt.trace.size > j →
                    ∃ r < m, (states r).rt.trace.size = j ∧ (states (r + 1)).rt.trace.size = j + 1 := by
                  intro m
                  induction m with
                  | zero => omega
                  | succ m' ihM =>
                      intro hGt
                      rcases Spec.step_records (hPath.follows m') with ⟨hTrEq, _⟩ | ⟨e, hPush, _⟩
                      · rw [hTrEq] at hGt
                        obtain ⟨r, hr, h1, h2⟩ := ihM hGt
                        exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
                      · rw [hPush, Array.size_push] at hGt
                        by_cases hEqJ : (states m').rt.trace.size = j
                        · exact ⟨m', Nat.lt_succ_self _, hEqJ, by rw [hPush, Array.size_push, hEqJ]⟩
                        · obtain ⟨r, hr, h1, h2⟩ := ihM (by omega)
                          exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
                obtain ⟨r, _, h1, h2⟩ := go k hk
                exact ⟨r, h1, h2⟩
              obtain ⟨m, hSzM, hSzM1⟩ := hFindStep
              rcases Spec.step_records (hPath.follows m) with ⟨hTrEq, _⟩ | ⟨e, hPush, hWE⟩
              · rw [hTrEq] at hSzM1; omega
              · have hEvAt := hEmits.1 (m + 1) j (by omega)
                simp only [hPush, Array.getElem?_push, hSzM, ↓reduceIte,
                  Option.some.injEq] at hEvAt
                subst e
                have hPrivW := Spec.step_private_world (hPath.follows m) hPush hPrivJ
                have hPrevPub : (Spec.publicTrace mod (states m).rt.trace).size = 0 := by
                  have hF : ((states m).rt.trace.filter (Spec.isPublic mod)).size = 0 := by
                    by_contra hPos
                    have hGt : 0 < ((states m).rt.trace.filter (Spec.isPublic mod)).size :=
                      Nat.pos_of_ne_zero hPos
                    have hMem : ((states m).rt.trace.filter (Spec.isPublic mod))[0]'hGt ∈
                        (states m).rt.trace.filter (Spec.isPublic mod) := Array.getElem_mem hGt
                    obtain ⟨hIn, hPub⟩ := Array.mem_filter.mp hMem
                    obtain ⟨idx, hIdxLt, hIdxEq⟩ := Array.mem_iff_getElem.mp hIn
                    have hEvI := hEmits.1 m idx hIdxLt
                    rw [Array.getElem?_eq_getElem hIdxLt, hIdxEq, Option.some.injEq] at hEvI
                    rw [hEvI, hAllPriv idx (by omega)] at hPub; cases hPub
                  simpa [Spec.publicTrace] using hF
                have hPrevW := spec_atTime_empty_publicTrace_world hInitEmpty
                  (hPath.atTime_eq m) hPrevPub
                simp only [Spec.worldAt, ← hWE, ← hPrivW, hPrevW]
        exact hWorldAt cut (Nat.le_refl _)

/-- Build the initial `DirectCallStateRel` at `(n = 2, time = 0)` for any
regular entry in a `DirectCallProgram`. -/
private theorem directCall_init_state
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    {services : HostServices} {tgt : TargetOracle}
    (fragment : DirectCallProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (_selected : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f)
    (translated : FirTalos.function art.artifact.symbolic art.exportSymbol.symbolicFunction = .ok f)
    (tablesEq : tables = ClosureTables.ofModule art.artifact.symbolic)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle (HeapRel tables)
      HostedAbiMatches art.abi input)
    (_world : init.world = input.rt.world)
    (related : StateRel (HeapRel tables) am0 input.rt init.state input.base init.hostAddrs)
    (args : TraceRel (SpecValueRel am0) init.args input.args) :
    Nonempty (DirectCallStateRel mod entry art.artifact tables hosts oracle
      (fun _ => init.state.caches) (services.trap tgt) input init am0
      (entryFrame (entryStore art.artifact init (services.externals tgt)) f init)) := by
  have hCheckedMod := (accepted_start accepted).1
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hDeclName : decl.name = entry := by
    have hP := Array.find?_some found; simpa using hP
  have hDC : DirectCallBody mod.program decl.name body := by
    rcases fragment decl hDeclMem with ⟨_, _, b', hC', hB'⟩ | ⟨_, hE⟩
    · rw [isCode] at hC'; cases hC'; exact hB'
    · rw [isCode] at hE; cases hE
  obtain ⟨d', lookup, inputs⟩ := legal.args.params
  rw [found] at lookup; cases lookup
  obtain ⟨t', result, entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [repr] at result; cases result
  have hUnique := checkedModule_declarationParams_nodup hCheckedMod found
  have hEntryNE := fragment.internalFuncEntry art accepted hDeclMem isCode
  let hEntry := Classical.choice hEntryNE
  -- Relate `art.exportSymbol.symbolicFunction` with `hEntry.fnSym`
  have hExportLower : lowerDecl mod.program #[] decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
    have hNoCache := fragment.no_cache
    obtain ⟨_, d0, raw, lookup0, lowered0, row0⟩ := hostedCompiled_origin art hCheckedMod
    rw [found] at lookup0; cases lookup0
    rw [hNoCache] at lowered0
    have free := CacheArity.regular_not_cached mod entry hCheckedMod found regular
    obtain ⟨_, hComp0⟩ := regular_lower hUnique isCode lowered0
    have hName0 : raw.name = decl.name := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hN0, _, _, _, _⟩ :=
        Fir.Compiler.Coverage.lowerDecl_code_success_fields (closureCandidates? := none) isCode lowered0
      exact hN0
    have hDCRaw : DirectCallBody mod.program raw.name body := by rw [hName0]; exact hDC
    rw [row0 free, hDCRaw.unchanged hComp0]
    exact lowered0
  have hSameSym : art.exportSymbol.symbolicFunction = hEntry.fnSym := by
    have hEq := hExportLower.symm.trans hEntry.lowered
    exact Option.some.inj (Except.ok.inj hEq)
  have hFnMem : art.exportSymbol.symbolicFunction ∈ art.artifact.symbolic.functions := by
    rw [hSameSym]; exact Array.mem_of_getElem? hEntry.symAt
  have hValidatedMod := adapt_source_valid art.artifact.adaptedFromSource
  have hNodup := validateFunction_localsNodup hValidatedMod hFnMem
  obtain ⟨retKind, hRetEq, hRetSound⟩ := lowerDecl_resultKind_sound isCode repr kept hExportLower
  obtain ⟨order, compiled⟩ := regular_lower hUnique isCode hExportLower
  obtain ⟨image⟩ := entry_locals (ty := ty) order hUnique inputs args translated
  have hTypedDecl := (Spec.checkModule_sound hCheckedMod).typed.declarations decl hDeclMem
  obtain ⟨_, g0, _, _, hChk0⟩ := hTypedDecl
  rw [isCode] at hChk0
  have hBindEntry : Spec.bindParams [] decl.params input.args =
      .ok (Spec.RC.pairs decl.params.toList input.args.toList).reverse :=
    inputs.bind
  have hKS : KindSound
      (art.exportSymbol.symbolicFunction.params.toList ++ art.exportSymbol.symbolicFunction.locals.toList)
      (entryScope decl input ty) :=
    lowerDecl_param_kindSound hUnique isCode hExportLower hBindEntry
  have hProgEq : ∃ codeProg,
      instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
        art.exportSymbol.symbolicFunction.body = .ok codeProg ∧
      f.body = codeProg ++ functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction := by
    unfold FirTalos.function at translated
    cases hP : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
        art.exportSymbol.symbolicFunction.body with
    | error _ => simp [hP, Bind.bind, Except.bind] at translated
    | ok codeProg =>
        simp only [hP, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at translated
        exact ⟨codeProg, rfl, by rw [← translated]⟩
  obtain ⟨codeProg, hEmitted, hBodyEq⟩ := hProgEq
  have hValFlow : ∃ flow,
      checkInstructions (fnCheckContext art.artifact.symbolic art.exportSymbol.symbolicFunction)
        (some []) art.exportSymbol.symbolicFunction.body = .ok flow := by
    rw [hSameSym]; exact hEntry.validated
  have hOracleIndep2 : ∀ o₂ j, j ≤ 2 →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂
        (Spec.start mod entry input.args input.rt) j =
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) j := by
    intro o₂ j hj
    have hInit := (accepted_start accepted).2
    match j with
    | 0 => rfl
    | 1 => simp [Spec.atTime, Spec.start, hInit, Spec.step, Spec.advance, Spec.initNext,
        bind, Except.bind, pure, Except.pure]
    | 2 =>
        obtain ⟨t2, r2, e2⟩ := regular_start (oracle := o₂) accepted found regular isCode inputs
        rw [repr] at r2; cases r2
        exact e2.trans entered.symm
  have hTW2 : ∀ j, j ≤ 2 → ∀ s,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) j = .inr s →
      s.rt.trace = input.rt.trace ∧ s.rt.world = input.rt.world := by
    intro j hj s hs
    have hInit := (accepted_start accepted).2
    match j with
    | 0 => cases hs; exact ⟨rfl, rfl⟩
    | 1 =>
        have h1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) 1 =
            .inr ⟨.call entry input.args, [], input.rt⟩ := by
          simp [Spec.atTime, Spec.start, hInit, Spec.step, Spec.advance, Spec.initNext,
            bind, Except.bind, pure, Except.pure]
        rw [h1] at hs; cases hs; exact ⟨rfl, rfl⟩
    | 2 => rw [entered] at hs; cases hs; exact ⟨rfl, rfl⟩
  let store0 := entryStore art.artifact init (services.externals tgt)
  have hTarget0 : atTime
      (returnMachine (fun _ => init.state.caches) (services.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame store0 f init) 0 =
      .inr ⟨store0, .running (entryLocals f init)
        (codeProg ++ functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction),
        [] ++ []⟩ := by
    simp [atTime_zero, entryFrame, entryLocals, hBodyEq]
  exact ⟨
    { n := 2, time := 0
      decl := decl, declBody := body, fn := art.exportSymbol.symbolicFunction, labels := []
      sc := entryScope decl input ty, body := body, sFrames := [], rt := input.rt
      am := am0, store := store0
      ls := entryLocals f init
      code := art.exportSymbol.symbolicFunction.body, prog := codeProg
      outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction
      curLabels := [], restWasm := []
      resTy := ty, retKind := retKind
      declMem := hDeclMem, declCode := isCode, dcBody := hDC, checkCode := ⟨g0, hChk0⟩
      resEq := rfl, resKept := kept, retSound := hRetSound
      compiled := compiled, emitted := hEmitted, validated := hValFlow, nodup := hNodup
      image := image, emptyStack := rfl, kindSound := hKS, allLabels := trivial
      stackRel := .nil
      sourceAt := entered, oracleIndep := hOracleIndep2, sourceTraceWorld := hTW2
      traceEq := rfl, worldEq := rfl, globalsEq := rfl
      persPres := persistentPreserved_refl _, amExt := .refl _, heapRel := related.heap
      descriptors := by rw [tablesEq]; rfl
      ready := rfl, storeTrace := rfl, storeWorld := rfl
      chargeKeep := id, targetAt := hTarget0 }⟩

/-- **3-way behavior trichotomy for any regular entry in a `DirectCallProgram`.**
Requires only Tier-1 ownership (`Accepted`) and `NoLocalFault`: every safe run
either (1) terminates in both source and target with matching values and heaps,
(2) hits a genuine heap-exhaustion `ValidCut` ruled out by `WithinCharge + SmallRun`,
or (3) silently diverges in both source and target with `#[]` trace and unchanged
`world`. -/
theorem DirectCallProgram.behavior
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType} {tables : ClosureTables}
    {hosts : FirTalos.Concrete.ResolvedHosts} {input : SourceInput} {init : TargetInit}
    (fragment : DirectCallProgram mod)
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
    (∃ (finalN : Nat) (finalRt : Spec.Runtime .bits32) (v : Spec.Value .bits32)
        (c : ConcreteValue) (am : AddrMap) (finalStore : Wasm.Store Host),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN = .inr ⟨.ret v, [], finalRt⟩ ∧
      finalRt.trace = #[] ∧ finalRt.world = input.rt.world ∧ finalRt.globals = input.rt.globals ∧
      (∀ (l : Spec.Location) (cell : Spec.HeapCell .bits32),
        input.rt.heap[l]? = some cell → cell.live = true → cell.persistent = true →
        finalRt.heap[l]? = some cell) ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ∃ am', am.Extends am' ∧
        HeapRel tables finalRt.heap finalStore.host.runtime.heap am' ∧
        SpecValueRel am' c v ∧
        ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
          out = .terminates #[] input.rt.world
            ⟨⟨⟨finalStore.host.runtime.heap, init.state.caches⟩, c⟩, init.hostAddrs⟩) ∨
    (∃ witness,
      (WithinCharge init.state.mem input.rt.heap → ∀ o₂, ¬ SmallRun mod o₂ entry input) ∧
      (hostedModel services).ValidCut tgt art.artifact art.exportSymbol init
        #[] input.rt.world witness ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .exhausted #[] input.rt.world witness) ∨
    (SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.silentDiverges #[] input.rt.world) ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .silentDiverges #[] input.rt.world) := by
  obtain ⟨_, _, f, selected, translated⟩ := compiled_function art
  obtain ⟨world, am0, related, args⟩ := start
  let store0 := entryStore art.artifact init (services.externals tgt)
  let initFrame := entryFrame store0 f init
  let stepper := localStepper art.artifact init hosts (services.trap tgt)
  obtain ⟨st0⟩ := directCall_init_state (hosts := hosts) (services := services) (tgt := tgt)
    fragment art accepted found regular isCode repr kept selected translated tablesEq
    legal world related args
  -- Inductive trace of checkpoints
  let Done :=
    Sum
      { p : Nat × Nat × Spec.Runtime .bits32 × Spec.Value .bits32 × ConcreteValue × AddrMap × Wasm.Store Host //
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) p.1 = .inr ⟨.ret p.2.2.2.1, [], p.2.2.1⟩ ∧
        p.2.2.1.trace = input.rt.trace ∧ p.2.2.1.world = input.rt.world ∧
        p.2.2.1.globals = input.rt.globals ∧
        PersistentPreserved input.rt.heap p.2.2.1.heap ∧
        am0.Extends p.2.2.2.2.2.1 ∧
        HeapRel tables p.2.2.1.heap p.2.2.2.2.2.2.host.runtime.heap p.2.2.2.2.2.1 ∧
        SpecValueRel p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.2.1 ∧
        atTime stepper initFrame p.2.1 =
          .inl (.terminates #[] init.world
            ⟨⟨p.2.2.2.2.2.2.host.runtime.heap, init.state.caches⟩, p.2.2.2.2.1⟩) }
      { q : Nat × ExhaustionWitness //
        (WithinCharge init.state.mem input.rt.heap → ∀ o₂, ¬ SmallRun mod o₂ entry input) ∧
        q.2.stepIndex = q.1 ∧
        (∃ cut : ValidCut (classifyHeapTrap (viewEvents id) (services.trap tgt))
            art.artifact.adapted.wasmModule hosts.env initFrame q.1,
          classifyHeapTrap (viewEvents id) (services.trap tgt) q.1 cut.trapStore =
            .exhausted #[] init.world q.2) ∧
        (∃ s, atTime stepper initFrame q.1 = .inr s) ∧
        atTime stepper initFrame (q.1 + 1) = .inl (.exhausted #[] init.world q.2) }
  let St := DirectCallStateRel mod entry art.artifact tables hosts oracle
    (fun _ => init.state.caches) (services.trap tgt) input init am0 initFrame
  let advance : Sum Done St → Sum Done St
    | .inl done => .inl done
    | .inr cur =>
        match Classical.choice (directCall_step fragment art accepted admissible resolved safe legal.args legal.owned cur) with
        | .topReturn fn' ft' frt fv fc fam fstore h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
            .inl (.inl ⟨(fn', ft', frt, fv, fc, fam, fstore), h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
        | .exhaustion fAt wit cut hNo hIdx hCl hLv hSt =>
            .inl (.inr ⟨(fAt, wit), hNo, hIdx, ⟨cut, hCl⟩, hLv, hSt⟩)
        | .next cur' _ _ _ => .inr cur'
  let seq : Nat → Sum Done St := fun k => Nat.rec (.inr st0) (fun _ acc => advance acc) k
  rcases Classical.em (∃ (k : Nat) (done : Done), seq k = .inl done) with hStop | hNever
  · obtain ⟨k, done, _⟩ := hStop
    rcases done with ⟨⟨finalN, finalTime, finalRt, v, c, am', finalStore⟩,
        hSrc, hTr, hW, hGl, hPers, hExt, hHeap, hVal, hTerm⟩ |
      ⟨⟨failAt, witness⟩, hNoRoom, hIdx, ⟨cut, hClass⟩, hLive, hStopAt⟩
    · left
      refine ⟨finalN, finalRt, v, c, am0, finalStore, hSrc, hTr.trans legal.trace, hW, hGl, hPers,
        related, am', hExt, hHeap, hVal, ?_⟩
      intro out
      rw [hostedModel.behaves_empty services tgt art resolved empty,
        localBehaves_iff_terminal resolved selected hTerm]
      simp [filterMapEvents, keepHost, world]
    · right; left
      rw [world] at hClass hStopAt
      rcases witness with ⟨res, op, stepIdx, req, room, lt⟩
      dsimp only at hIdx; subst stepIdx
      refine ⟨⟨res, op, failAt, req, room, lt⟩, hNoRoom, ?_, ?_⟩
      · refine ⟨by simp [initializeInstance_empty empty, entryStore, initialStore, initialHost], ?_, ?_⟩
        · intro hosts' f' hRes hSel
          cases resolved.symm.trans hRes
          rw [selected] at hSel; cases hSel
          rw [initializeInstance_empty empty, readInstance_empty empty]
          exact hLive
        · have hCutEq : initializeInstance art.artifact init (services.externals tgt) = store0 :=
            initializeInstance_empty empty
          generalize hInitStore : initializeInstance art.artifact init (services.externals tgt) =
            stInit at hCutEq ⊢
          cases hCutEq
          exact ⟨hosts, _, #[], resolved, selected, cut, hClass, by simp⟩
      · intro out
        rw [hostedModel.behaves_empty services tgt art resolved empty,
          localBehaves_iff_terminal resolved selected hStopAt]
        simp [filterMapEvents, keepHost]
  · right; right
    have hAlive : ∀ k, ∃ cur : St, seq k = .inr cur := by
      intro k
      cases hK : seq k with
      | inl d => exact False.elim (hNever ⟨k, d, hK⟩)
      | inr cur => exact ⟨cur, rfl⟩
    let S : Nat → St := fun k => (hAlive k).choose
    have hSeqS : ∀ k, seq k = .inr (S k) := fun k => (hAlive k).choose_spec
    have hStepProg : ∀ k, (S k).n < (S (k + 1)).n ∧ (S k).time ≤ (S (k + 1)).time ∧
        ((S k).time < (S (k + 1)).time ∨ sizeOf (S (k + 1)).body < sizeOf (S k).body) := by
      intro k
      have hNextEq : advance (seq k) = seq (k + 1) := rfl
      rw [hSeqS k, hSeqS (k + 1)] at hNextEq
      dsimp only [advance] at hNextEq
      cases hOut : Classical.choice (directCall_step fragment art accepted admissible resolved safe
          legal.args legal.owned (S k)) with
      | topReturn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hOut] at hNextEq; cases hNextEq
      | exhaustion _ _ _ _ _ _ _ _ => rw [hOut] at hNextEq; cases hNextEq
      | next cur' hN hTGe hProg =>
          rw [hOut] at hNextEq
          have hEq : cur' = S (k + 1) := Sum.inr.inj hNextEq
          subst cur'; exact ⟨hN, hTGe, hProg⟩
    -- 1. Source diverges silently with `#[]` and `input.rt.world`
    have hNGe : ∀ k, k ≤ (S k).n := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := (hStepProg k).1; omega
    have hSrcLive : ∀ m, ∃ s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) m = .inr s := by
      intro m
      cases hM : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) m with
      | inr s => exact ⟨s, rfl⟩
      | inl b =>
          have hSt := spec_stopped hM (hNGe m)
          rw [(S m).sourceAt] at hSt; cases hSt
    let sStates : Nat → Spec.State .bits32 := fun m => (hSrcLive m).choose
    have hSAt : ∀ m, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) m = .inr (sStates m) :=
      fun m => (hSrcLive m).choose_spec
    have hSPath : Spec.Path mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) sStates := by
      refine ⟨(Sum.inr.inj (hSAt 0)).symm, fun m => ?_⟩
      have h1 := hSAt (m + 1)
      rw [Spec.atTime, hSAt m] at h1
      exact h1
    have hSSettles : Spec.Settles sStates #[] input.rt.world := by
      refine ⟨0, fun m _ => ?_⟩
      obtain ⟨hTr, hW⟩ := (S m).sourceTraceWorld m (hNGe m) (sStates m) (hSAt m)
      exact ⟨hTr.trans legal.trace, hW⟩
    have hSrcSilent : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.silentDiverges #[] input.rt.world) := by
      refine ⟨legal.trace, .silentDiverges #[] input.rt.world, .silent hSPath hSSettles, ?_⟩
      simp [Spec.publicTrace]
    -- 2. Target diverges silently with `#[]` and `init.world = input.rt.world`
    have hTimeStrictlyIncreases : ∀ k, ∃ k', k < k' ∧ (S k).time < (S k').time := by
      intro k
      suffices h : ∀ (sz : Nat) (j : Nat), sizeOf (S j).body = sz →
          ∃ k', j < k' ∧ (S j).time < (S k').time from h _ k rfl
      intro sz
      induction sz using Nat.strongRecOn with
      | ind sz ih =>
          intro j hSz
          rcases (hStepProg j).2.2 with hTLt | hBodyLt
          · exact ⟨j + 1, Nat.lt_succ_self j, hTLt⟩
          · obtain ⟨k', hGt, hTLt'⟩ := ih (sizeOf (S (j + 1)).body) (hSz ▸ hBodyLt) (j + 1) rfl
            exact ⟨k', by omega, Nat.lt_of_le_of_lt (hStepProg j).2.1 hTLt'⟩
    have hTimeUnbounded : ∀ t, ∃ k, t ≤ (S k).time := by
      intro t
      induction t with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ t ih =>
          obtain ⟨k, hk⟩ := ih
          obtain ⟨k', _, hLt⟩ := hTimeStrictlyIncreases k
          exact ⟨k', by omega⟩
    have hTgtLive : ∀ t, ∃ s, atTime stepper initFrame t = .inr s := by
      intro t
      cases hT : atTime stepper initFrame t with
      | inr s => exact ⟨s, rfl⟩
      | inl b =>
          obtain ⟨k, hk⟩ := hTimeUnbounded t
          have hSt := GenericTargetMachine.stopped hT hk
          dsimp only [stepper, localStepper] at hSt
          rw [(S k).targetAt] at hSt; cases hSt
    let tStates : Nat → StructuredWasmState Host := fun t => (hTgtLive t).choose
    have hTAt : ∀ t, atTime stepper initFrame t = .inr (tStates t) := fun t => (hTgtLive t).choose_spec
    have hTPath : GenericTargetMachine.Path stepper initFrame tStates := by
      refine ⟨(Sum.inr.inj (hTAt 0)).symm, fun t => ?_⟩
      have h1 := hTAt (t + 1)
      rw [atTime_succ, hTAt t] at h1
      exact h1
    have imported : ImportedCallObservationLaw art.artifact.adapted.wasmModule hosts.env :=
      resolvedImportedCallObservationLaw art.artifact.adaptedFromSource resolved
        (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
    have law := targetTraceStepLaw (terminal := readReturn (fun _ => init.state.caches))
      (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap tgt)) imported
    have hTSettles : PathSettles hostedTrace hostedWorld tStates #[] init.world := by
      refine ⟨0, fun t _ => ?_⟩
      obtain ⟨k, hk⟩ := hTimeUnbounded t
      have hExt0t := hTPath.extendsTrace hostedTrace hostedWorld law (Nat.zero_le t)
      have hExttk := hTPath.extendsTrace hostedTrace hostedWorld law hk
      have hAtK : tStates (S k).time = ⟨(S k).store, .running (S k).ls ((S k).prog ++ (S k).outer),
          (S k).curLabels ++ (S k).restWasm⟩ := Sum.inr.inj ((hTAt (S k).time).symm.trans (S k).targetAt)
      have hTraceK : hostedTrace (tStates (S k).time) = #[] := by
        rw [hAtK]; exact (S k).storeTrace
      have hTrace0 : hostedTrace (tStates 0) = #[] := by
        rw [hTPath.start]; rfl
      have hWorld0 : hostedWorld (tStates 0) = init.world := by
        rw [hTPath.start]; rfl
      have hSzEq : (hostedTrace (tStates 0)).size = (hostedTrace (tStates t)).size := by
        have h1 := hExt0t.1
        have h2 := hExttk.1
        rw [hTrace0] at h1 ⊢
        rw [hTraceK] at h2
        simp only [Array.size_empty] at h1 h2 ⊢
        omega
      obtain ⟨hTrEq, hWEq⟩ := hExt0t.2.2 hSzEq
      exact ⟨hTrEq.trans hTrace0, hWEq.trans hWorld0⟩
    have hTgtRun : TraceRuns stepper hostedTrace hostedWorld initFrame (.silentDiverges #[] init.world) :=
      .silent hTPath hTSettles
    refine ⟨hSrcSilent, ?_⟩
    intro out
    rw [hostedModel.behaves_empty services tgt art resolved empty]
    constructor
    · rintro ⟨hs, g, b, eq, row, run, rfl⟩
      cases resolved.symm.trans eq
      rw [selected] at row; cases row
      have hSameB : b = .silentDiverges #[] init.world :=
        uniqueWithOutcome
          (fun {_} {p} {_} {_} {_} h1 h2 => traceOutcome_unique p hostedTrace hostedWorld law h1 h2)
          run hTgtRun
      subst b
      simp [filterMapEvents, keepHost, world]
    · intro hOut; subst out
      refine ⟨hosts, f, .silentDiverges #[] init.world, resolved, selected, hTgtRun, ?_⟩
      simp [filterMapEvents, keepHost, world]

/-! ## 8. Universally quantified multi-function `MeetsContract` theorem -/

/-- **Hosted Wave 4 main theorem: universally quantified `MeetsContract` for
multi-function `DirectCallProgram` modules.**

Every strictly ownership-checked regular entry in any `DirectCallProgram`
meets the full Tier 1 `hostedModel` contract (`ArtifactRefines`,
`NoExhaustionWithinHeadroom`, and `ValidCutIsReal`), covering:
- multi-function internal direct call chains across non-empty frame stacks,
- non-tail self-recursion and mutual recursion (both terminating and diverging),
- arbitrary multi-arm normalized `.cases` (`scalarUInt8` and `objectTag` via `getTag`),
- full `BalancedRCBody` operations (allocation, projections, unbox, `isShared`,
  checked/unchecked nonpersistent `inc`/`dec`, persistent `inc`/`dec`),
- scalar, tagged, and heap-object returns (`ty ≠ .erased ∧ ty ≠ .void`). -/
theorem DirectCallProgram.meetsContract
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType}
    (fragment : DirectCallProgram mod)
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
    rcases DirectCallProgram.behavior fragment art accepted admissible found regular isCode repr
      kept resolved empty rfl services tgt legal safe start with
      ⟨finalN, finalRt, v, c, am, finalStore, final, fTr, fW, fGl, fPers, related, am', ext, fHeap, fVal, runs⟩ |
      ⟨witness, _, validCut, runs⟩ |
      ⟨hSrcSilent, runs⟩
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
      obtain ⟨sBeh, hSB, _⟩ := sourceBehaves_unique mod (Spec.stickyRcPolicy .bits32) oracle entry src legal.trace
      have ⟨_, raw, hRawRuns, hRawMatch⟩ := hSB
      have hWorldLaw := spec_runs_empty_publicTrace_world legal.trace hRawRuns
      dsimp only [Spec.start] at hWorldLaw
      refine ⟨sBeh, hSB, ?_⟩
      cases raw with
      | terminates tr w obs =>
          obtain ⟨_, _, _, _, _, _, rfl⟩ := hRawMatch
          exact ⟨validCut, ⟨Nat.zero_le _, fun i hi => by simp at hi⟩,
            fun hSz => (hWorldLaw (by simpa [Array.size_map] using hSz.symm)).symm⟩
      | definedFail tr w f =>
          subst sBeh
          exact ⟨validCut, ⟨Nat.zero_le _, fun i hi => by simp at hi⟩,
            fun hSz => (hWorldLaw (by simpa [Array.size_map] using hSz.symm)).symm⟩
      | silentDiverges tr w =>
          subst sBeh
          exact ⟨validCut, ⟨Nat.zero_le _, fun i hi => by simp at hi⟩,
            fun hSz => (hWorldLaw (by simpa [Array.size_map] using hSz.symm)).symm⟩
      | reacts stream =>
          subst sBeh
          by_cases hInf : Spec.InfinitelyPublic mod stream
          · rw [Spec.publicBehavior_reacts _ hInf]
            exact ⟨validCut, fun i hi => by simp at hi⟩
          · simp only [Spec.publicBehavior, dite_eq_right hInf, mapEvents] at hWorldLaw ⊢
            exact ⟨validCut, ⟨Nat.zero_le _, fun i hi => by simp at hi⟩,
              fun hSz => (hWorldLaw (by simpa [Array.size_map] using hSz.symm)).symm⟩
      | goesWrong tr =>
          subst sBeh
          exact ⟨validCut, .inl ⟨Nat.zero_le _, fun i hi => by simp at hi⟩⟩
      | exhausted _ _ e => exact Empty.elim e
    · rw [(runs out).mp run]
      exact ⟨.silentDiverges #[] src.rt.world, hSrcSilent,
        ⟨by simp [TraceRel], rfl⟩⟩
  · intro src dst legal start headroom tr w ev exhausted
    obtain ⟨withinCharge, _, _, srcOracle, _, _, small⟩ := headroom
    have safe := noLocalFault_of_checkOwnership strict legal.args legal.owned legal.trace admissible
    rcases DirectCallProgram.behavior fragment art accepted admissible found regular isCode repr
      kept resolved empty rfl services tgt legal safe start with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, runs⟩ |
      ⟨_, noRoom, _, _⟩ |
      ⟨_, runs⟩
    · cases (runs _).mp exhausted
    · exact noRoom withinCharge srcOracle small
    · cases (runs _).mp exhausted
  · intro src dst legal start tr w ev cut
    exact hostedModel.cut_real cut

end FirTalos.HostedSteps

/-! ## 9. Concrete Executable Multi-Function & Recursive Witnesses -/

namespace FirTalos.DirectCallWitness

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.InterpreterExamples
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.HostedSteps
open private Fir.LeanIR.Spec.RC.checkLet Fir.LeanIR.Spec.RC.checkFields
  Fir.LeanIR.Spec.RC.continueFields Fir.LeanIR.Spec.RC.loanStep
  from Fir.LeanIR.Spec.OwnershipCheck

private def zeroInfo : LCNF.CtorInfo := {
  name := `ChainNat.zero
  cidx := 0
  size := 0
  usize := 0
  ssize := 0
}

private def succInfo : LCNF.CtorInfo := {
  name := `ChainNat.succ
  cidx := 1
  size := 1
  usize := 0
  ssize := 0
}

private def tag1Info : LCNF.CtorInfo := {
  name := `Step.s1
  cidx := 1
  size := 0
  usize := 0
  ssize := 0
}

private def tag2Info : LCNF.CtorInfo := {
  name := `Step.s2
  cidx := 2
  size := 0
  usize := 0
  ssize := 0
}

private def p0 : FVarId := { name := `p0 }
private def p1 : FVarId := { name := `p1 }
private def r0 : FVarId := { name := `r0 }
private def r1 : FVarId := { name := `r1 }
private def r2 : FVarId := { name := `r2 }
private def r3 : FVarId := { name := `r3 }
private def r4 : FVarId := { name := `r4 }
private def r5 : FVarId := { name := `r5 }

/-! ### Witness 1: Two-function helper call (`callerWrap` → `helperWrap`) -/

/-- Helper function: wraps `p0` in a `ChainNat.succ` heap node with RC inc/dec. -/
private def helperWrapDecl : Spec.Decl :=
  decl `helperWrap #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.object
    (.code
      (.let (letDecl r0 LCNF.ImpureType.object (.ctor succInfo #[.fvar p0]))
        (.inc r0 1 true false
          (.dec r0 1 true false none
            (.return r0)))))

/-- Caller function: calls `helperWrap p0`, wraps the returned heap object in
another `ChainNat.succ` node, and returns the outer heap object. -/
private def callerWrapDecl : Spec.Decl :=
  decl `callerWrap #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.object
    (.code
      (.let (letDecl r1 LCNF.ImpureType.object (.fap `helperWrap #[.fvar p0]))
        (.let (letDecl r2 LCNF.ImpureType.object (.ctor succInfo #[.fvar r1]))
          (.return r2))))

private def helperCallProgram : ImpureProgram :=
  { decls := #[helperWrapDecl, callerWrapDecl] }

private def helperCallModule : Spec.Module :=
  Spec.Module.ofProgram helperCallProgram

private theorem helperCallProgram_in_fragment : DirectCallProgram helperCallModule := by
  intro d mem
  simp only [helperCallModule, Spec.Module.ofProgram, helperCallProgram,
    List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · left
    refine ⟨rfl, ⟨.object, rfl, by decide, by decide⟩, _, rfl, ?_⟩
    exact .refCtor rfl rfl (.inc (.dec (.done r0)))
  · left
    refine ⟨rfl, ⟨.object, rfl, by decide, by decide⟩, _, rfl, ?_⟩
    exact .directCall rfl rfl rfl rfl
      (fun t h => by cases Option.some.inj h; exact ⟨by decide, by decide⟩)
      (fun i p a hp _ hEr => by
        cases i with
        | zero =>
            have hp' : some (param p0 LCNF.ImpureType.tobject) = some p := by simpa [helperCallModule,
              Spec.Module.ofProgram, helperCallProgram, helperWrapDecl, decl] using hp
            cases Option.some.inj hp'; cases hEr
        | succ _ =>
            simp [helperCallModule, Spec.Module.ofProgram, helperCallProgram, helperWrapDecl, decl] at hp)
      (.inl (by decide))
      (.refCtor rfl rfl (.done r2))

#guard (Spec.checkOwnership .bits32 helperCallModule `callerWrap).isOk
#guard (Spec.checkTier1Ownership .bits32 helperCallModule `callerWrap).isOk
#guard Fir.Wasm.supportedProgram helperCallProgram

/-! ### Witness 2: Strict-ownership recursive countdown & heap accumulator (`countdownWrap`) -/

/-- Recursive countdown & heap accumulator on `(n : uint8, base : object) : object`:
- `n = 1`: non-tail recursive call `countdownWrap 0 base`, then wraps result in `succInfo`.
- `n = 2`: non-tail recursive call `countdownWrap 1 base` (2 nested caller frames!),
  unwinding and wrapping in `succInfo` at every frame.
- `default`: returns `base`. -/
private def countdownDecl : Spec.Decl :=
  decl `countdownWrap #[param p0 LCNF.ImpureType.uint8, param p1 LCNF.ImpureType.object]
    LCNF.ImpureType.object
    (.code
      (.cases (.mk `Step LCNF.ImpureType.object p0 #[
        .ctorAlt tag1Info
          (.let (letDecl r0 LCNF.ImpureType.uint8 (.lit (.uint8 0)))
            (.let (letDecl r1 LCNF.ImpureType.object (.fap `countdownWrap #[.fvar r0, .fvar p1]))
              (.let (letDecl r2 LCNF.ImpureType.object (.ctor succInfo #[.fvar r1]))
                (.return r2)))),
        .ctorAlt tag2Info
          (.let (letDecl r3 LCNF.ImpureType.uint8 (.lit (.uint8 1)))
            (.let (letDecl r4 LCNF.ImpureType.object (.fap `countdownWrap #[.fvar r3, .fvar p1]))
              (.let (letDecl r5 LCNF.ImpureType.object (.ctor succInfo #[.fvar r4]))
                (.return r5)))),
        .default (.return p1)
      ])))

private def countdownProgram : ImpureProgram :=
  { decls := #[countdownDecl] }

private def countdownModule : Spec.Module :=
  Spec.Module.ofProgram countdownProgram

private theorem countdownProgram_in_fragment : DirectCallProgram countdownModule := by
  intro d mem
  rw [show countdownModule.program.decls = #[countdownDecl] from rfl, Array.mem_def] at mem
  have hd : d = countdownDecl := List.mem_singleton.mp mem
  subst hd
  left
  refine ⟨rfl, ⟨.object, rfl, by decide, by decide⟩, _, rfl, ?_⟩
  apply DirectCallBody.cases
  intro alt hAlt
  simp only [LCNF.Cases.alts, List.mem_cons, List.not_mem_nil, or_false] at hAlt
  rcases hAlt with rfl | rfl | rfl
  · exact .ctor
      (.literal rfl (fun ⟨_, h⟩ => by cases h)
        (.directCall rfl rfl rfl rfl
          (fun t h => by cases Option.some.inj h; exact ⟨by decide, by decide⟩)
          (fun i p a hp _ hEr => by
            cases i with
            | zero =>
                have hp' : some (param p0 LCNF.ImpureType.uint8) = some p := by
                  simpa [countdownModule, Spec.Module.ofProgram, countdownProgram,
                    countdownDecl, decl] using hp
                cases Option.some.inj hp'; cases hEr
            | succ i' =>
                cases i' with
                | zero =>
                    have hp' : some (param p1 LCNF.ImpureType.object) = some p := by
                      simpa [countdownModule, Spec.Module.ofProgram, countdownProgram,
                        countdownDecl, decl] using hp
                    cases Option.some.inj hp'; cases hEr
                | succ _ =>
                    simp [countdownModule, Spec.Module.ofProgram, countdownProgram,
                      countdownDecl, decl] at hp)
          (.inr .letBind)
          (.refCtor rfl rfl (.done r2))))
  · exact .ctor
      (.literal rfl (fun ⟨_, h⟩ => by cases h)
        (.directCall rfl rfl rfl rfl
          (fun t h => by cases Option.some.inj h; exact ⟨by decide, by decide⟩)
          (fun i p a hp _ hEr => by
            cases i with
            | zero =>
                have hp' : some (param p0 LCNF.ImpureType.uint8) = some p := by
                  simpa [countdownModule, Spec.Module.ofProgram, countdownProgram,
                    countdownDecl, decl] using hp
                cases Option.some.inj hp'; cases hEr
            | succ i' =>
                cases i' with
                | zero =>
                    have hp' : some (param p1 LCNF.ImpureType.object) = some p := by
                      simpa [countdownModule, Spec.Module.ofProgram, countdownProgram,
                        countdownDecl, decl] using hp
                    cases Option.some.inj hp'; cases hEr
                | succ _ =>
                    simp [countdownModule, Spec.Module.ofProgram, countdownProgram,
                      countdownDecl, decl] at hp)
          (.inr .letBind)
          (.refCtor rfl rfl (.done r5))))
  · exact .default (.done p1)

#guard (Spec.checkOwnership .bits32 countdownModule `countdownWrap).isOk
#guard (Spec.checkTier1Ownership .bits32 countdownModule `countdownWrap).isOk
#guard Fir.Wasm.supportedProgram countdownProgram

/-! ### Witness 3: Diverging mutual recursion (`ping` ↔ `pong`) -/

private def pingDecl : Spec.Decl :=
  decl `ping #[param p0 LCNF.ImpureType.uint32] LCNF.ImpureType.uint32
    (.code
      (.let (letDecl r0 LCNF.ImpureType.uint32 (.fap `pong #[.fvar p0]))
        (.return r0)))

private def pongDecl : Spec.Decl :=
  decl `pong #[param p0 LCNF.ImpureType.uint32] LCNF.ImpureType.uint32
    (.code
      (.let (letDecl r0 LCNF.ImpureType.uint32 (.fap `ping #[.fvar p0]))
        (.return r0)))

private def mutualDivProgram : ImpureProgram :=
  { decls := #[pingDecl, pongDecl] }

private def mutualDivModule : Spec.Module :=
  Spec.Module.ofProgram mutualDivProgram

private theorem mutualDivProgram_in_fragment : DirectCallProgram mutualDivModule := by
  intro d mem
  simp only [mutualDivModule, Spec.Module.ofProgram, mutualDivProgram,
    List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · left
    refine ⟨rfl, ⟨.scalar .uint32, rfl, by decide, by decide⟩, _, rfl, ?_⟩
    exact .directCall rfl rfl rfl rfl
      (fun t h => by cases Option.some.inj h; exact ⟨by decide, by decide⟩)
      (fun i p a hp _ hEr => by
        cases i with
        | zero =>
            have hp' : some (param p0 LCNF.ImpureType.uint32) = some p := by
              simpa [mutualDivModule, Spec.Module.ofProgram, mutualDivProgram, pongDecl, decl] using hp
            cases Option.some.inj hp'; cases hEr
        | succ _ =>
            simp [mutualDivModule, Spec.Module.ofProgram, mutualDivProgram, pongDecl, decl] at hp)
      (.inl (by decide))
      (.done r0)
  · left
    refine ⟨rfl, ⟨.scalar .uint32, rfl, by decide, by decide⟩, _, rfl, ?_⟩
    exact .directCall rfl rfl rfl rfl
      (fun t h => by cases Option.some.inj h; exact ⟨by decide, by decide⟩)
      (fun i p a hp _ hEr => by
        cases i with
        | zero =>
            have hp' : some (param p0 LCNF.ImpureType.uint32) = some p := by
              simpa [mutualDivModule, Spec.Module.ofProgram, mutualDivProgram, pingDecl, decl] using hp
            cases Option.some.inj hp'; cases hEr
        | succ _ =>
            simp [mutualDivModule, Spec.Module.ofProgram, mutualDivProgram, pingDecl, decl] at hp)
      (.inl (by decide))
      (.done r0)

#guard (Spec.checkOwnership .bits32 mutualDivModule `ping).isOk
#guard (Spec.checkTier1Ownership .bits32 mutualDivModule `ping).isOk
#guard Fir.Wasm.supportedProgram mutualDivProgram

/-! ### Witness 4: Arbitrary-depth recursive linked-chain copy (`copyChain`, Tier-1) -/

/-- Recursive function over linked `ChainNat` (`zero` = tagged 0, `succ` = heap
node tag 1 with 1 object field):
- tag 0: returns `p0` (consuming owned parameter `p0`)
- tag 1: projects `pred := oproj 0 p0`, retains `pred`, releases `p0`,
  recursively calls `r1 := fap copyChain #[pred]` (non-tail!), wraps
  `r2 := ctor succInfo #[r1]` (typed `object`), and returns `r2`. -/
private def copyChainDecl : Spec.Decl :=
  decl `copyChain #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject
    (.code
      (.cases (.mk `ChainNat LCNF.ImpureType.tobject p0 #[
        .ctorAlt zeroInfo (.return p0),
        .ctorAlt succInfo
          (.let (letDecl p1 LCNF.ImpureType.tobject (.oproj 0 p0))
            (.inc p1 1 true false
              (.dec p0 1 true false none
                (.let (letDecl r1 LCNF.ImpureType.tobject (.fap `copyChain #[.fvar p1]))
                  (.let (letDecl r2 LCNF.ImpureType.object (.ctor succInfo #[.fvar r1]))
                    (.return r2))))))
      ])))

private def copyChainProgram : ImpureProgram :=
  { decls := #[copyChainDecl] }

private def copyChainModule : Spec.Module :=
  Spec.Module.ofProgram copyChainProgram

private theorem copyChainProgram_in_fragment : DirectCallProgram copyChainModule := by
  intro d mem
  rw [show copyChainModule.program.decls = #[copyChainDecl] from rfl, Array.mem_def] at mem
  have hd : d = copyChainDecl := List.mem_singleton.mp mem
  subst hd
  left
  refine ⟨rfl, ⟨.tobject, rfl, by decide, by decide⟩, _, rfl, ?_⟩
  apply DirectCallBody.cases
  intro alt hAlt
  simp only [LCNF.Cases.alts, List.mem_cons, List.not_mem_nil, or_false] at hAlt
  rcases hAlt with rfl | rfl
  · exact .ctor (.done p0)
  · exact .ctor
      (.read (.object 0 p0 rfl (fun t h => by cases Option.some.inj h; exact ⟨by decide, by decide⟩))
        (.inc (.dec
          (.directCall rfl rfl rfl rfl
            (fun t h => by cases Option.some.inj h; exact ⟨by decide, by decide⟩)
            (fun i p a hp _ hEr => by
              cases i with
              | zero =>
                  have hp' : some (param p0 LCNF.ImpureType.tobject) = some p := by
                    simpa [copyChainModule, Spec.Module.ofProgram, copyChainProgram,
                      copyChainDecl, decl] using hp
                  cases Option.some.inj hp'; cases hEr
              | succ _ =>
                  simp [copyChainModule, Spec.Module.ofProgram, copyChainProgram,
                    copyChainDecl, decl] at hp)
            (.inr .letBind)
            (.refCtor rfl rfl (.done r2))))))

#guard (Spec.checkTier1Ownership .bits32 copyChainModule `copyChain).isOk
#guard Fir.Wasm.supportedProgram copyChainProgram

/-! ### Executable `#guard` checks on concrete inputs (both `Spec` and Talos `Wasm.run`) -/

private def buildSpecChain (depth : Nat) : Spec.Heap .bits32 × Spec.Value .bits32 :=
  match depth with
  | 0 => (#[], .object (.tagged 0 (by decide)))
  | d + 1 =>
      let (h, child) := buildSpecChain d
      let (h', v) := Spec.alloc h (.ctor {
        tag := 1, objectFields := #[child], usizeFields := #[], scalarBytes := #[] })
      (h', v)

private def specChainDepth (fuel : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) : Option Nat :=
  match fuel, v with
  | 0, _ => none
  | _, .object (.tagged 0 _) => some 0
  | fuel + 1, .object (.heap l) =>
      match h[l]? with
      | some cell =>
          match cell.object with
          | .ctor c =>
              if c.tag == 1 then
                match c.objectFields[0]? with
                | some child => (specChainDepth fuel h child).map (· + 1)
                | none => none
              else none
          | _ => none
      | none => none
  | _, _ => none

private def buildConcreteChain (depth : Nat) (mem : MemoryState) : Except ConcreteError (MemoryState × Word32) :=
  match depth with
  | 0 => .ok (mem, Word32.encodeImmediate 0 (by decide))
  | d + 1 => do
      let (mem', child) ← buildConcreteChain d mem
      allocateConstructor mem' succInfo #[child]

private def concreteChainDepth (fuel : Nat) (mem : MemoryState) (w : Word32) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match readTag mem w with
      | .ok 0 => some 0
      | .ok 1 =>
          match readObjectField mem w 0 with
          | .ok child => (concreteChainDepth fuel mem child).map (· + 1)
          | .error _ => none
      | _ => none

private def copyChainSpecOk (depth : Nat) : Bool :=
  let (h, v) := buildSpecChain depth
  let rt : Spec.Runtime .bits32 := { heap := h }
  let fuel := 20 * (depth + 1) + 10
  match Spec.atTime copyChainModule (Spec.stickyRcPolicy .bits32)
      (fun _ _ _ => .refuse "no externals")
      (Spec.start copyChainModule `copyChain #[v] rt) fuel with
  | .inl (.terminates tr w _) => tr.isEmpty && w == 0
  | .inr ⟨.ret res, [], rt'⟩ =>
      specChainDepth (depth + 2) rt'.heap res == some depth && rt'.trace.isEmpty
  | _ => false

private def copyChainTargetOk (a : HostedArtifact) (depth : Nat) : Bool :=
  let wm := a.adapted.wasmModule
  match wm.findExport (Fir.Wasm.Symbol.spelling `copyChain), FirTalos.Concrete.resolveHosts a.symbolic with
  | some idx, .ok hosts =>
      let store0 := initialStore a.symbolic wm rejectExternalImpl
      match buildConcreteChain depth store0.host.runtime.heap with
      | .ok (mem', wArg) =>
          let store1 := replaceHeap store0 mem'
          match Wasm.run (200 * (depth + 1)) wm idx store1 [.i32 (UInt32.ofNat wArg.value)] hosts.env with
          | .Success [.i32 res] final =>
              concreteChainDepth (depth + 2) final.host.runtime.heap (Word32.ofUInt32 res) == some depth &&
              final.host.runtime.trace.isEmpty
          | _ => false
      | .error _ => false
  | _, _ => false

private def countdownTargetOk (a : HostedArtifact) (steps : UInt8) : Bool :=
  let wm := a.adapted.wasmModule
  match wm.findExport (Fir.Wasm.Symbol.spelling `countdownWrap), FirTalos.Concrete.resolveHosts a.symbolic with
  | some idx, .ok hosts =>
      let store0 := initialStore a.symbolic wm rejectExternalImpl
      match buildConcreteChain 1 store0.host.runtime.heap with
      | .ok (mem', baseObj) =>
          let store1 := replaceHeap store0 mem'
          let expected := if steps == 1 then 2 else if steps == 2 then 3 else 1
          match Wasm.run 200 wm idx store1
              [.i32 (UInt32.ofNat baseObj.value), .i32 (UInt32.ofNat steps.toNat)] hosts.env with
          | .Success [.i32 res] final =>
              concreteChainDepth 6 final.host.runtime.heap (Word32.ofUInt32 res) == some expected &&
              final.host.runtime.trace.isEmpty
          | _ => false
      | .error _ => false
  | _, _ => false

private def helperCallTargetOk (a : HostedArtifact) : Bool :=
  let wm := a.adapted.wasmModule
  match wm.findExport (Fir.Wasm.Symbol.spelling `callerWrap), FirTalos.Concrete.resolveHosts a.symbolic with
  | some idx, .ok hosts =>
      let store0 := initialStore a.symbolic wm rejectExternalImpl
      let zeroWord := Word32.encodeImmediate 0 (by decide)
      match Wasm.run 100 wm idx store0 [.i32 (UInt32.ofNat zeroWord.value)] hosts.env with
      | .Success [.i32 res] final =>
          concreteChainDepth 5 final.host.runtime.heap (Word32.ofUInt32 res) == some 2 &&
          final.host.runtime.trace.isEmpty
      | _ => false
  | _, _ => false

#guard match hostedBackend.compile helperCallProgram #[`callerWrap, `helperWrap] with
  | .ok a => helperCallTargetOk a
  | .error _ => false

#guard match hostedBackend.compile countdownProgram #[`countdownWrap] with
  | .ok a => [0, 1, 2, 7].all fun s => countdownTargetOk a s
  | .error _ => false

#guard [0, 1, 2, 5].all fun d => copyChainSpecOk d
#guard match hostedBackend.compile copyChainProgram #[`copyChain] with
  | .ok a => [0, 1, 2, 5].all fun d => copyChainTargetOk a d
  | .error _ => false

/-! ### Formal `MeetsContract` & `DirectCallProgram.behavior` theorems -/

private theorem helperCallModule_wf : Spec.checkModule .bits32 helperCallModule = true := by
  have hyg1 : ImpureHygiene.declHygienic helperWrapDecl = true := by
    simp [ImpureHygiene.declHygienic, helperWrapDecl, decl, param, letDecl, succInfo, p0, r0,
      LCNF.ImpureType.tobject, LCNF.ImpureType.object, ImpureHygiene.codeScoped,
      ImpureHygiene.codeBinders, ImpureHygiene.paramIds, ImpureHygiene.bindersUnique,
      ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped, ImpureHygiene.argsScoped,
      ImpureHygiene.argScoped]
    decide
  have hyg2 : ImpureHygiene.declHygienic callerWrapDecl = true := by
    simp [ImpureHygiene.declHygienic, callerWrapDecl, decl, param, letDecl, succInfo, p0, r1, r2,
      LCNF.ImpureType.tobject, LCNF.ImpureType.object, ImpureHygiene.codeScoped,
      ImpureHygiene.codeBinders, ImpureHygiene.paramIds, ImpureHygiene.bindersUnique,
      ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped, ImpureHygiene.argsScoped,
      ImpureHygiene.argScoped]
    decide
  have dec1 : (Spec.Check.declaration .bits32 .leanC helperCallModule.program helperWrapDecl).isOk := by
    simp [Spec.Check.declaration, helperWrapDecl, decl, param, letDecl, succInfo, p0, r0, Spec.Check.code]
    rfl
  have dec2 : (Spec.Check.declaration .bits32 .leanC helperCallModule.program callerWrapDecl).isOk := by
    simp [Spec.Check.declaration, callerWrapDecl, helperWrapDecl, helperCallModule, Spec.Module.ofProgram,
      helperCallProgram, Program.findDecl?, decl, param, letDecl, succInfo, p0, r1, r2, Spec.Check.code]
    rfl
  have md1 : helperCallModule.validDecl helperWrapDecl = true := by
    simp [Spec.Module.validDecl, helperCallModule, Spec.Module.ofProgram, helperCallProgram,
      Program.findDecl?, Spec.boxedABI, helperWrapDecl, decl, param, letDecl, succInfo, p0, r0]
    rfl
  have md2 : helperCallModule.validDecl callerWrapDecl = true := by
    simp [Spec.Module.validDecl, helperCallModule, Spec.Module.ofProgram, helperCallProgram,
      Program.findDecl?, Spec.boxedABI, helperWrapDecl, callerWrapDecl, decl, param, letDecl,
      succInfo, p0, r1, r2]
    rfl
  simp [Spec.checkModule, Spec.checkTypedImpureProgram,
    show helperCallModule.program.decls = #[helperWrapDecl, callerWrapDecl] from rfl,
    hyg1, hyg2, dec1, dec2, md1, md2, show helperCallModule.initOrder = [] from rfl]
  decide

private theorem callerWrap_checkWith (tier1 : Bool) :
    Spec.checkWith tier1 .bits32 helperCallModule `callerWrap = .ok () := by
  rw [Spec.checkWith, helperCallModule_wf]
  have lCall : helperCallModule.program.findDecl? `callerWrap = some callerWrapDecl := rfl
  have lHelp : helperCallModule.program.findDecl? `helperWrap = some helperWrapDecl := rfl
  have tyCall : ImpureType.ofExpr? callerWrapDecl.type = some .object := rfl
  have tyHelp : ImpureType.ofExpr? helperWrapDecl.type = some .object := rfl
  have fCall : Spec.RC.bodyCallees helperCallModule `callerWrap = [`helperWrap] := by
    simp [Spec.RC.bodyCallees, lCall, callerWrapDecl, decl, param, letDecl, Spec.RC.callees]
  have fHelp : Spec.RC.bodyCallees helperCallModule `helperWrap = [] := by
    simp [Spec.RC.bodyCallees, lHelp, helperWrapDecl, decl, param, letDecl, Spec.RC.callees]
  have names : Spec.RC.reach helperCallModule (helperCallModule.program.decls.size + 1)
      [`callerWrap] [`callerWrap] = [`helperWrap, `callerWrap] := by
    rw [show helperCallModule.program.decls.size = 2 from rfl]
    rw [Spec.RC.reach]; simp [fCall]
    rw [Spec.RC.reach]; simp [fHelp]; rfl
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl
  have all : ∃ q, Spec.RC.checkAll tier1 .bits32 helperCallModule
      (Spec.RC.reach helperCallModule (helperCallModule.program.decls.size + 1)
        [`callerWrap] [`callerWrap])
      (Spec.RC.reach helperCallModule (helperCallModule.program.decls.size + 1)
        [`callerWrap] [`callerWrap]) = .ok q := by
    rw [names]
    cases tier1
    all_goals
      simp only [Spec.RC.checkAll, Spec.RC.checkDecl, got lHelp, got lCall, got tyHelp, got tyCall,
        Spec.RC.require, Bind.bind, Except.bind, pure, Except.pure,
        show (helperCallModule.metaOf `helperWrap).initClass = .regular from rfl,
        show (helperCallModule.metaOf `callerWrap).initClass = .regular from rfl,
        show helperWrapDecl.params.isEmpty = false from rfl,
        show callerWrapDecl.params.isEmpty = false from rfl,
        Bool.false_eq_true, ↓reduceDIte]
      simp only [helperWrapDecl, callerWrapDecl, decl, param, letDecl, succInfo, p0, r0, r1, r2,
        List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceDIte,
        Spec.RC.runCodeCheck, Spec.RC.checkCode, Fir.LeanIR.Spec.RC.checkLet, Spec.RC.checkPrefix,
        StateT.run', StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      exact ⟨_, rfl⟩
  have mem : `callerWrap ∈ Spec.RC.reach helperCallModule
      (helperCallModule.program.decls.size + 1) [`callerWrap] [`callerWrap] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, got lCall, got tyCall, Spec.RC.require,
    show helperCallModule.initOrder = [] from rfl,
    show callerWrapDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-- Concrete two-function helper-call witness (`callerWrap` → `helperWrap`)
proved directly as a 1-line instance of `DirectCallProgram.meetsContract`. -/
theorem callerWrap_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend helperCallModule.program
      #[`callerWrap, `helperWrap] `callerWrap)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible helperCallModule oracle)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt :=
  DirectCallProgram.meetsContract helperCallProgram_in_fragment art
    (callerWrap_checkWith true) (callerWrap_checkWith false)
    admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ services tgt

private theorem countdownModule_wf : Spec.checkModule .bits32 countdownModule = true := by
  have hyg : ImpureHygiene.declHygienic countdownDecl = true := by
    simp [ImpureHygiene.declHygienic, countdownDecl, decl, param, letDecl, tag1Info, tag2Info,
      succInfo, p0, p1, r0, r1, r2, r3, r4, r5, LCNF.ImpureType.uint8, LCNF.ImpureType.object,
      LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType, LCNF.Alt.getCode,
      ImpureHygiene.codeScoped, ImpureHygiene.codeBinders, ImpureHygiene.paramIds,
      ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, ImpureHygiene.argScoped, ImpureHygiene.altsScoped,
      ImpureHygiene.altsBinders]
    decide
  have dec1 : (Spec.Check.declaration .bits32 .leanC countdownModule.program countdownDecl).isOk := by
    simp [Spec.Check.declaration, countdownDecl, countdownModule, Spec.Module.ofProgram,
      countdownProgram, Program.findDecl?, decl, param, letDecl, tag1Info, tag2Info, succInfo,
      p0, p1, r0, r1, r2, r3, r4, r5, LCNF.ImpureType.uint8, LCNF.ImpureType.object,
      ImpureType.ofExpr?, LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType,
      Spec.Check.classify, Spec.Check.Context.addParams, Spec.Check.Context.branch,
      Spec.Check.Context.get, Spec.Check.letDecl, Spec.Check.code, Spec.Check.alternatives,
      Spec.Check.normalized, Spec.Check.normalized.go, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have md1 : countdownModule.validDecl countdownDecl = true := by
    simp [Spec.Module.validDecl, countdownModule, Spec.Module.ofProgram, countdownProgram,
      Program.findDecl?, Spec.boxedABI, countdownDecl, decl, param, letDecl, tag1Info, tag2Info,
      succInfo, p0, p1, r0, r1, r2, r3, r4, r5]
    rfl
  simp [Spec.checkModule, Spec.checkTypedImpureProgram,
    show countdownModule.program.decls = #[countdownDecl] from rfl,
    hyg, dec1, md1, show countdownModule.initOrder = [] from rfl]

private theorem exists_ok_of_isOk {ε α : Type _} {x : Except ε α} (h : x.isOk = true) :
    ∃ q, x = .ok q := by
  cases x with
  | ok q => exact ⟨q, rfl⟩
  | error e => simp [Except.isOk, Except.toBool] at h

private theorem exists_checkAll_singleton_regular
    {tier : Bool} {m : Spec.Module} {f : Name} {d : LCNF.Decl .impure}
    {t : ImpureType} {k : LCNF.Code .impure} {Γ : Spec.RC.Context}
    (hFind : m.program.findDecl? f = some d)
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hInit : (m.metaOf f).initClass = .regular)
    (hNonEmpty : d.params.isEmpty = false)
    (hVal : d.value = .code k)
    (hNotAllBorrow : d.params.toList.all (·.borrow) = false)
    (hParams : Spec.RC.parameters d.params.toList = Γ)
    (hRun : ∃ q, Spec.RC.runCodeCheck tier .bits32 m [f] t Γ k = .ok q) :
    ∃ q, Spec.RC.checkAll tier .bits32 m [f] [f] = .ok q := by
  subst hParams
  obtain ⟨q, hq⟩ := hRun
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl
  rcases d with ⟨sig, val, inl⟩
  dsimp at hTy hNonEmpty hVal hNotAllBorrow hq
  subst hVal
  apply exists_ok_of_isOk
  cases tier
  all_goals
    simp only [Spec.RC.checkAll, Spec.RC.checkDecl, got hFind, got hTy,
      Spec.RC.require, hInit, hNonEmpty, hNotAllBorrow, hq,
      Bool.false_eq_true, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure,
      Except.isOk, Except.toBool]

private theorem countdownWrap_checkWith (tier1 : Bool) :
    Spec.checkWith tier1 .bits32 countdownModule `countdownWrap = .ok () := by
  rw [Spec.checkWith, countdownModule_wf]
  have lCd : countdownModule.program.findDecl? `countdownWrap = some countdownDecl := rfl
  have tyCd : ImpureType.ofExpr? countdownDecl.type = some .object := rfl
  have fCd : Spec.RC.bodyCallees countdownModule `countdownWrap = [`countdownWrap, `countdownWrap] := by
    simp [Spec.RC.bodyCallees, lCd, countdownDecl, decl, param, letDecl,
      LCNF.Cases.alts, LCNF.Alt.getCode, Spec.RC.callees, Spec.RC.armCallees]
  have names : Spec.RC.reach countdownModule (countdownModule.program.decls.size + 1)
      [`countdownWrap] [`countdownWrap] = [`countdownWrap] := by
    rw [show countdownModule.program.decls.size = 1 from rfl]
    rw [Spec.RC.reach]; simp [fCd]
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl
  have all : ∃ q, Spec.RC.checkAll tier1 .bits32 countdownModule
      (Spec.RC.reach countdownModule (countdownModule.program.decls.size + 1)
        [`countdownWrap] [`countdownWrap])
      (Spec.RC.reach countdownModule (countdownModule.program.decls.size + 1)
        [`countdownWrap] [`countdownWrap]) = .ok q := by
    rw [names]
    apply exists_checkAll_singleton_regular (d := countdownDecl) (t := .object)
      (Γ := [⟨p1, .object, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) rfl rfl rfl rfl rfl rfl rfl
    have hAcc : Spec.RC.access .read p0 [⟨p1, .object, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
        some ((.scalar .uint8, [⟨p1, .object, .own⟩, ⟨p0, .scalar .uint8, .own⟩])) := rfl
    have hCov : Spec.RC.covers (.scalar .uint8)
        #[LCNF.Alt.ctorAlt tag1Info
            (.let (letDecl r0 LCNF.ImpureType.uint8 (.lit (.uint8 0)))
              (.let (letDecl r1 LCNF.ImpureType.object (.fap `countdownWrap #[.fvar r0, .fvar p1]))
                (.let (letDecl r2 LCNF.ImpureType.object (.ctor succInfo #[.fvar r1]))
                  (.return r2)))),
          LCNF.Alt.ctorAlt tag2Info
            (.let (letDecl r3 LCNF.ImpureType.uint8 (.lit (.uint8 1)))
              (.let (letDecl r4 LCNF.ImpureType.object (.fap `countdownWrap #[.fvar r3, .fvar p1]))
                (.let (letDecl r5 LCNF.ImpureType.object (.ctor succInfo #[.fvar r4]))
                  (.return r5)))),
          LCNF.Alt.default (.return p1)] = true := by
      simp [Spec.RC.covers, tag1Info, tag2Info, LCNF.CtorInfo.isRef]
    cases tier1
    all_goals
      simp only [Spec.RC.runCodeCheck]
      rw [Spec.RC.checkCode]
      simp only [LCNF.Cases.discr, LCNF.Cases.alts, got hAcc, hCov, Spec.RC.require,
        Bool.false_eq_true, eq_self, true_or, false_or, ↓reduceDIte,
        StateT.run', StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      simp only [Spec.RC.checkArms, LCNF.Alt.getCode, Spec.RC.checkCode, Fir.LeanIR.Spec.RC.checkLet,
        Spec.RC.checkPrefix, got lCd, got tyCd, show countdownDecl.params.isEmpty = false from rfl,
        letDecl, tag1Info, tag2Info, succInfo, p0, p1, r0, r1, r2, r3, r4, r5,
        Bool.false_eq_true, ↓reduceDIte, StateT.bind, StateT.pure, StateT.lift, liftM, monadLift,
        MonadLift.monadLift, Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  have mem : `countdownWrap ∈ Spec.RC.reach countdownModule
      (countdownModule.program.decls.size + 1) [`countdownWrap] [`countdownWrap] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, got lCd, got tyCd, Spec.RC.require,
    show countdownModule.initOrder = [] from rfl,
    show countdownDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-- Concrete strict-ownership recursive countdown & heap-accumulator witness
(`countdownWrap`: `scalarUInt8` `.cases`, non-tail recursive `fap`, heap `ctor`
wrapping on frame return) proved as a 1-line instance of `DirectCallProgram.meetsContract`. -/
theorem countdownWrap_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend countdownModule.program
      #[`countdownWrap] `countdownWrap)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible countdownModule oracle)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt :=
  DirectCallProgram.meetsContract countdownProgram_in_fragment art
    (countdownWrap_checkWith true) (countdownWrap_checkWith false)
    admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ services tgt

private theorem mutualDivModule_wf : Spec.checkModule .bits32 mutualDivModule = true := by
  have hyg1 : ImpureHygiene.declHygienic pingDecl = true := by
    simp [ImpureHygiene.declHygienic, pingDecl, decl, param, letDecl, p0, r0,
      LCNF.ImpureType.uint32, ImpureHygiene.codeScoped, ImpureHygiene.codeBinders,
      ImpureHygiene.paramIds, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
      ImpureHygiene.letValueScoped, ImpureHygiene.argsScoped, ImpureHygiene.argScoped]
    decide
  have hyg2 : ImpureHygiene.declHygienic pongDecl = true := by
    simp [ImpureHygiene.declHygienic, pongDecl, decl, param, letDecl, p0, r0,
      LCNF.ImpureType.uint32, ImpureHygiene.codeScoped, ImpureHygiene.codeBinders,
      ImpureHygiene.paramIds, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
      ImpureHygiene.letValueScoped, ImpureHygiene.argsScoped, ImpureHygiene.argScoped]
    decide
  have dec1 : (Spec.Check.declaration .bits32 .leanC mutualDivModule.program pingDecl).isOk := by
    simp [Spec.Check.declaration, pingDecl, pongDecl, mutualDivModule, Spec.Module.ofProgram,
      mutualDivProgram, Program.findDecl?, decl, param, letDecl, p0, r0, Spec.Check.code]
    rfl
  have dec2 : (Spec.Check.declaration .bits32 .leanC mutualDivModule.program pongDecl).isOk := by
    simp [Spec.Check.declaration, pingDecl, pongDecl, mutualDivModule, Spec.Module.ofProgram,
      mutualDivProgram, Program.findDecl?, decl, param, letDecl, p0, r0, Spec.Check.code]
    rfl
  have md1 : mutualDivModule.validDecl pingDecl = true := by
    simp [Spec.Module.validDecl, mutualDivModule, Spec.Module.ofProgram, mutualDivProgram,
      Program.findDecl?, Spec.boxedABI, pingDecl, decl, param, letDecl, p0, r0]
    rfl
  have md2 : mutualDivModule.validDecl pongDecl = true := by
    simp [Spec.Module.validDecl, mutualDivModule, Spec.Module.ofProgram, mutualDivProgram,
      Program.findDecl?, Spec.boxedABI, pingDecl, pongDecl, decl, param, letDecl, p0, r0]
    rfl
  simp [Spec.checkModule, Spec.checkTypedImpureProgram,
    show mutualDivModule.program.decls = #[pingDecl, pongDecl] from rfl,
    hyg1, hyg2, dec1, dec2, md1, md2, show mutualDivModule.initOrder = [] from rfl]
  decide

private theorem ping_checkWith (tier1 : Bool) :
    Spec.checkWith tier1 .bits32 mutualDivModule `ping = .ok () := by
  rw [Spec.checkWith, mutualDivModule_wf]
  have lPing : mutualDivModule.program.findDecl? `ping = some pingDecl := rfl
  have lPong : mutualDivModule.program.findDecl? `pong = some pongDecl := rfl
  have tyPing : ImpureType.ofExpr? pingDecl.type = some (.scalar .uint32) := rfl
  have tyPong : ImpureType.ofExpr? pongDecl.type = some (.scalar .uint32) := rfl
  have fPing : Spec.RC.bodyCallees mutualDivModule `ping = [`pong] := by
    simp [Spec.RC.bodyCallees, lPing, pingDecl, decl, param, letDecl, Spec.RC.callees]
  have fPong : Spec.RC.bodyCallees mutualDivModule `pong = [`ping] := by
    simp [Spec.RC.bodyCallees, lPong, pongDecl, decl, param, letDecl, Spec.RC.callees]
  have names : Spec.RC.reach mutualDivModule (mutualDivModule.program.decls.size + 1)
      [`ping] [`ping] = [`pong, `ping] := by
    rw [show mutualDivModule.program.decls.size = 2 from rfl]
    rw [Spec.RC.reach]; simp [fPing]
    rw [Spec.RC.reach]; simp [fPong]; rfl
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl
  have all : ∃ q, Spec.RC.checkAll tier1 .bits32 mutualDivModule
      (Spec.RC.reach mutualDivModule (mutualDivModule.program.decls.size + 1)
        [`ping] [`ping])
      (Spec.RC.reach mutualDivModule (mutualDivModule.program.decls.size + 1)
        [`ping] [`ping]) = .ok q := by
    rw [names]
    cases tier1
    all_goals
      simp only [Spec.RC.checkAll, Spec.RC.checkDecl, got lPing, got lPong, got tyPing, got tyPong,
        Spec.RC.require, Bind.bind, Except.bind, pure, Except.pure,
        show (mutualDivModule.metaOf `ping).initClass = .regular from rfl,
        show (mutualDivModule.metaOf `pong).initClass = .regular from rfl,
        show pingDecl.params.isEmpty = false from rfl,
        show pongDecl.params.isEmpty = false from rfl,
        Bool.false_eq_true, ↓reduceDIte]
      simp only [pingDecl, pongDecl, decl, param, letDecl, p0, r0,
        List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceDIte,
        Spec.RC.runCodeCheck, Spec.RC.checkCode, Fir.LeanIR.Spec.RC.checkLet,
        StateT.run', StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      exact ⟨_, rfl⟩
  have mem : `ping ∈ Spec.RC.reach mutualDivModule
      (mutualDivModule.program.decls.size + 1) [`ping] [`ping] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, got lPing, got tyPing, Spec.RC.require,
    show mutualDivModule.initOrder = [] from rfl,
    show pingDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-- Concrete diverging mutual-recursion witness (`ping` ↔ `pong`) proved as a
1-line instance of `DirectCallProgram.meetsContract`. -/
theorem ping_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend mutualDivModule.program
      #[`ping, `pong] `ping)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible mutualDivModule oracle)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt :=
  DirectCallProgram.meetsContract mutualDivProgram_in_fragment art
    (ping_checkWith true) (ping_checkWith false)
    admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ services tgt

private theorem copyChainModule_wf : Spec.checkModule .bits32 copyChainModule = true := by
  have hyg : ImpureHygiene.declHygienic copyChainDecl = true := by
    simp [ImpureHygiene.declHygienic, copyChainDecl, decl, param, letDecl, zeroInfo, succInfo,
      p0, p1, r1, r2, LCNF.ImpureType.tobject, LCNF.ImpureType.object,
      LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType, LCNF.Alt.getCode,
      ImpureHygiene.codeScoped, ImpureHygiene.codeBinders, ImpureHygiene.paramIds,
      ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, ImpureHygiene.argScoped, ImpureHygiene.altsScoped,
      ImpureHygiene.altsBinders]
    decide
  have dec1 : (Spec.Check.declaration .bits32 .leanC copyChainModule.program copyChainDecl).isOk := by
    simp [Spec.Check.declaration, copyChainDecl, copyChainModule, Spec.Module.ofProgram,
      copyChainProgram, Program.findDecl?, decl, param, letDecl, zeroInfo, succInfo,
      p0, p1, r1, r2, LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType,
      Spec.Check.code, Spec.Check.alternatives, Spec.Check.normalized, Spec.Check.normalized.go]
    rfl
  have md1 : copyChainModule.validDecl copyChainDecl = true := by
    simp [Spec.Module.validDecl, copyChainModule, Spec.Module.ofProgram, copyChainProgram,
      Program.findDecl?, Spec.boxedABI, copyChainDecl, decl, param, letDecl, zeroInfo, succInfo,
      p0, p1, r1, r2]
    rfl
  simp [Spec.checkModule, Spec.checkTypedImpureProgram,
    show copyChainModule.program.decls = #[copyChainDecl] from rfl,
    hyg, dec1, md1, show copyChainModule.initOrder = [] from rfl]

private theorem copyChain_accepted : Accepted copyChainModule `copyChain := by
  unfold Accepted Spec.checkTier1Ownership Spec.checkWith
  rw [copyChainModule_wf]
  have lCopy : copyChainModule.program.findDecl? `copyChain = some copyChainDecl := rfl
  have tyCopy : ImpureType.ofExpr? copyChainDecl.type = some .tobject := rfl
  have fCopy : Spec.RC.bodyCallees copyChainModule `copyChain = [`copyChain] := by
    simp [Spec.RC.bodyCallees, lCopy, copyChainDecl, decl, param, letDecl,
      LCNF.Cases.alts, LCNF.Alt.getCode, Spec.RC.callees, Spec.RC.armCallees]
  have names : Spec.RC.reach copyChainModule (copyChainModule.program.decls.size + 1)
      [`copyChain] [`copyChain] = [`copyChain] := by
    rw [show copyChainModule.program.decls.size = 1 from rfl]
    rw [Spec.RC.reach]; simp [fCopy]
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl
  have all : ∃ q, Spec.RC.checkAll true .bits32 copyChainModule
      (Spec.RC.reach copyChainModule (copyChainModule.program.decls.size + 1)
        [`copyChain] [`copyChain])
      (Spec.RC.reach copyChainModule (copyChainModule.program.decls.size + 1)
        [`copyChain] [`copyChain]) = .ok q := by
    rw [names]
    apply exists_checkAll_singleton_regular (d := copyChainDecl) (t := .tobject)
      (Γ := [⟨p0, .tobject, .own⟩]) rfl rfl rfl rfl rfl rfl rfl
    have hAcc : Spec.RC.access .read p0 [⟨p0, .tobject, .own⟩] =
        some ((.tobject, [⟨p0, .tobject, .own⟩])) := rfl
    have hTyTob : ImpureType.ofExpr? LCNF.ImpureType.tobject = some .tobject := rfl
    simp only [Spec.RC.runCodeCheck]
    rw [Spec.RC.checkCode]
    simp only [LCNF.Cases.discr, LCNF.Cases.alts, got hAcc, Spec.RC.require,
      eq_self, true_or, ↓reduceDIte,
      StateT.run', StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [Spec.RC.checkArms, Spec.RC.checkArms, Spec.RC.checkArms]
    simp only [LCNF.Alt.getCode, StateT.bind, StateT.pure,
      Bind.bind, Except.bind, pure, Except.pure]
    simp only [Spec.RC.checkCode, Fir.LeanIR.Spec.RC.checkFields, Fir.LeanIR.Spec.RC.continueFields,
      Fir.LeanIR.Spec.RC.loanStep, Fir.LeanIR.Spec.RC.checkLet, Spec.RC.checkPrefix,
      got hTyTob, got lCopy,
      Spec.RC.require, eq_self, Bool.false_eq_true, ↓reduceDIte,
      letDecl, zeroInfo, succInfo, p0, p1, r1, r2,
      StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
      Bind.bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  have mem : `copyChain ∈ Spec.RC.reach copyChainModule
      (copyChainModule.program.decls.size + 1) [`copyChain] [`copyChain] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, got lCopy, got tyCopy, Spec.RC.require,
    show copyChainModule.initOrder = [] from rfl,
    show copyChainDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-- Concrete arbitrary-depth recursive linked-chain copy witness (`copyChain`:
`objectTag` `.cases` via `getTag`, `oproj`, `inc`/`dec`, non-tail self-recursion,
and heap allocation) proved as an instance of `DirectCallProgram.behavior`. -/
theorem copyChain_behavior
    (art : CompiledArtifact FirTalos.hostedBackend copyChainModule.program
      #[`copyChain] `copyChain)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible copyChainModule oracle)
    (services : HostServices) (tgt : TargetOracle)
    {input : SourceInput} {init : TargetInit}
    (legal : LegalInput copyChainModule `copyChain (instanceSlots art.artifact) oracle
      (HeapRel (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (safe : NoLocalFault copyChainModule `copyChain oracle input)
    (start : RelatedStart (HeapRel (ClosureTables.ofModule art.artifact.symbolic)) art input init) :
    (∃ (finalN : Nat) (finalRt : Spec.Runtime .bits32) (v : Spec.Value .bits32)
        (c : ConcreteValue) (am : AddrMap) (finalStore : Wasm.Store Host),
      Spec.atTime copyChainModule (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start copyChainModule `copyChain input.args input.rt) finalN = .inr ⟨.ret v, [], finalRt⟩ ∧
      finalRt.trace = #[] ∧ finalRt.world = input.rt.world ∧ finalRt.globals = input.rt.globals ∧
      (∀ (l : Spec.Location) (cell : Spec.HeapCell .bits32),
        input.rt.heap[l]? = some cell → cell.live = true → cell.persistent = true →
        finalRt.heap[l]? = some cell) ∧
      StateRel (HeapRel (ClosureTables.ofModule art.artifact.symbolic)) am input.rt init.state input.base init.hostAddrs ∧
      ∃ am', am.Extends am' ∧
        HeapRel (ClosureTables.ofModule art.artifact.symbolic) finalRt.heap finalStore.host.runtime.heap am' ∧
        SpecValueRel am' c v ∧
        ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
          out = .terminates #[] input.rt.world
            ⟨⟨⟨finalStore.host.runtime.heap, init.state.caches⟩, c⟩, init.hostAddrs⟩) ∨
    (∃ witness,
      (WithinCharge init.state.mem input.rt.heap → ∀ o₂, ¬ SmallRun copyChainModule o₂ `copyChain input) ∧
      (hostedModel services).ValidCut tgt art.artifact art.exportSymbol init
        #[] input.rt.world witness ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .exhausted #[] input.rt.world witness) ∨
    (SourceBehaves copyChainModule (Spec.stickyRcPolicy .bits32) oracle `copyChain input
        (.silentDiverges #[] input.rt.world) ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .silentDiverges #[] input.rt.world) := by
  obtain ⟨hosts, resolved⟩ := copyChainProgram_in_fragment.resolved_hosts art copyChain_accepted
  have empty := copyChainProgram_in_fragment.empty_initializers art
  exact DirectCallProgram.behavior copyChainProgram_in_fragment art copyChain_accepted
    admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ resolved empty rfl services tgt legal safe start

end FirTalos.DirectCallWitness
