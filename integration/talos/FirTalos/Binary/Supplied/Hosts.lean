module

public import FirTalos.Binary.Supplied.Typing
public import FirTalos.Binary.Supplied.Checks
import all Fir.Wasm.Validate

/-! The resolved hosts return as many results as declared. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

/-! ## 5. Unconditional `ImportResultsExact` for all resolved concrete hosts -/

private theorem runtimeHostResultsExact :
    ∀ {op : RuntimeOp} {fn : Wasm.HostFn Host},
      FirTalos.Concrete.hostFn? op = some fn →
      ∀ {a a' : Wasm.Store Host} {args vs : List Wasm.Value},
        fn.invoke a args = .Return vs a' → fn.results.length ≤ vs.length := by
  intro op fn selected a a' args vs hRet
  cases op with
  | literal value result =>
      cases value with
      | nat value =>
          have hEq : fn = naturalLiteralFn value :=
            (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
          subst hEq
          unfold naturalLiteralFn naturalLiteralStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [naturalLiteralFn]
      | str value =>
          have hEq : fn = stringLiteralFn value :=
            (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
          subst hEq
          unfold stringLiteralFn stringLiteralStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [stringLiteralFn]
      | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
          simp [FirTalos.Concrete.hostFn?] at selected
  | allocCtor info fields result =>
      have hEq : fn = allocCtorFn info fields result := (Option.some.inj selected).symm
      subst hEq
      unfold allocCtorFn allocCtorStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [allocCtorFn]
  | objectProj index result =>
      have hEq : fn = objectProjFn index := (Option.some.inj selected).symm
      subst hEq
      unfold objectProjFn objectProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [objectProjFn]
  | usizeProj index =>
      have hEq : fn = usizeProjFn index := (Option.some.inj selected).symm
      subst hEq
      unfold usizeProjFn usizeProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [usizeProjFn]
  | scalarProj width offset kind =>
      cases kind with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          have hEq := selectedScalarProjFunction (by simp) selected
          subst hEq
          unfold scalarProjFn scalarProjStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [scalarProjFn]
      | object | tagged | tobject | erased | reuseToken | usize =>
          cases (show (none : Option _) = some fn from selected)
  | cacheSet declaration kind =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = cacheSetFn declaration kind := selected'.2.symm
      subst hEq
      unfold cacheSetFn cacheSetStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [cacheSetFn]
  | partialApply target arity fixed fields result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = partialApplyFn target arity fixed fields result := selected'.2.symm
      subst hEq
      unfold partialApplyFn partialApplyStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [partialApplyFn]
  | closureApply _ _ =>
      simp [FirTalos.Concrete.hostFn?] at selected
  | closureMatches target arity fixed =>
      have hEq : fn = closureMatchesFn target arity fixed := (Option.some.inj selected).symm
      subst hEq
      unfold closureMatchesFn closureMatchesStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      all_goals simp [closureMatchesFn]
  | closureProj target arity fixed index result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = closureProjFn target arity fixed index result := selected'.2.symm
      subst hEq
      unfold closureProjFn closureProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [closureProjFn]
  | reset count =>
      have hEq : fn = resetFn count := (Option.some.inj selected).symm
      subst hEq
      unfold resetFn resetStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [resetFn]
  | reuse info updateHeader fields result =>
      have hEq : fn = reuseFn info updateHeader fields result := (Option.some.inj selected).symm
      subst hEq
      unfold reuseFn reuseStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [reuseFn]
  | box scalar result =>
      cases scalar with
      | uint8 =>
          have hEq := selectedBoxFunction (kind := .uint8) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | uint16 =>
          have hEq := selectedBoxFunction (kind := .uint16) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | uint32 =>
          have hEq := selectedBoxFunction (kind := .uint32) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | uint64 =>
          have hEq := selectedBoxFunction (kind := .uint64) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | usize =>
          have hEq := selectedBoxFunction (kind := .usize) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | float32 =>
          have hEq := selectedBoxFunction (kind := .float32) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | float =>
          have hEq := selectedBoxFunction (kind := .float) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | object | tagged | tobject | erased | reuseToken =>
          cases (show (none : Option _) = some fn from selected)
  | unbox scalar =>
      cases scalar with
      | uint8 =>
          have hEq := selectedUnboxFunction (kind := .uint8) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | uint16 =>
          have hEq := selectedUnboxFunction (kind := .uint16) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | uint32 =>
          have hEq := selectedUnboxFunction (kind := .uint32) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | uint64 =>
          have hEq := selectedUnboxFunction (kind := .uint64) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | usize =>
          have hEq := selectedUnboxFunction (kind := .usize) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | float32 =>
          have hEq := selectedUnboxFunction (kind := .float32) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | float =>
          have hEq := selectedUnboxFunction (kind := .float) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | object | tagged | tobject | erased | reuseToken =>
          cases (show (none : Option _) = some fn from selected)
  | isShared =>
      have hEq : fn = isSharedFn := (Option.some.inj selected).symm
      subst hEq
      unfold isSharedFn isSharedStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [isSharedFn]
  | objectSet index fieldKind =>
      have hEq : fn = objectSetFn index fieldKind := (Option.some.inj selected).symm
      subst hEq; simp [objectSetFn]
  | usizeSet index =>
      have hEq : fn = usizeSetFn index := (Option.some.inj selected).symm
      subst hEq; simp [usizeSetFn]
  | scalarSet width offset kind =>
      cases kind with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          have hEq := selectedScalarSetFunction (by simp) selected
          subst hEq; simp [scalarSetFn]
      | object | tagged | tobject | erased | reuseToken | usize =>
          cases (show (none : Option _) = some fn from selected)
  | setTag tag =>
      have hEq : fn = setTagFn tag := (Option.some.inj selected).symm
      subst hEq; simp [setTagFn]
  | inc amount check =>
      have hEq : fn = incrementFn amount check := (Option.some.inj selected).symm
      subst hEq; simp [incrementFn]
  | dec amount check objectFields? =>
      have hEq : fn = decrementFn amount check objectFields? := (Option.some.inj selected).symm
      subst hEq; simp [decrementFn]
  | delete =>
      have hEq : fn = deleteFn := (Option.some.inj selected).symm
      subst hEq; simp [deleteFn]
  | getTag =>
      have hEq : fn = getTagFn := (Option.some.inj selected).symm
      subst hEq
      unfold getTagFn getTagStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [getTagFn]

private theorem runtimeHostResultsExactIn (reuse : FirTalos.Concrete.Hosting) :
    ∀ {op : RuntimeOp} {fn : Wasm.HostFn Host},
      FirTalos.Concrete.hostFnIn? reuse op = some fn →
      ∀ {a a' : Wasm.Store Host} {args vs : List Wasm.Value},
        fn.invoke a args = .Return vs a' → fn.results.length ≤ vs.length := by
  cases reuse with
  | frontier => exact runtimeHostResultsExact
  | lists guard =>
      intro op fn selected a a' args vs hRet
      obtain ⟨f, picked, rfl⟩ := Option.map_eq_some_iff.mp selected
      replace hRet := (Hosting.wrap_returns hRet).2
      simp only [FirTalos.Concrete.reusingFn?, Option.map_eq_some_iff] at picked
      obtain ⟨baseFn, baseSelected, rfl⟩ := picked
      cases hStep : reuseStep? op with
      | none =>
          simp only [hStep] at hRet ⊢
          exact runtimeHostResultsExact baseSelected hRet
      | some invoke =>
          simp only [hStep] at hRet ⊢
          change invoke a args = .Return vs a' at hRet
          change baseFn.results.length ≤ vs.length
          unfold reuseStep? at hStep
          split at hStep
          case h_5 =>
            obtain ⟨bk, hBk, rfl⟩ := Option.map_eq_some_iff.mp hStep
            simp only [boxReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp only [FirTalos.Concrete.hostFn?, hBk, Option.map_some, Option.some.injEq] at baseSelected
            subst baseSelected; simp [boxFn]
          all_goals cases hStep
          · -- naturalLiteralReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected
            simp only [naturalLiteralReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [naturalLiteralFn]
          · -- stringLiteralReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected
            simp only [stringLiteralReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [stringLiteralFn]
          · -- allocCtorReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected
            simp only [allocCtorReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [allocCtorFn]
          · -- partialApplyReuse
            simp only [FirTalos.Concrete.hostFn?, Option.ite_none_right_eq_some,
              Option.some.injEq] at baseSelected
            rcases baseSelected with ⟨_, rfl⟩
            simp only [partialApplyReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [partialApplyFn]
          · -- decrementReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected; simp [decrementFn]
          · -- deleteReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected; simp [deleteFn]
          · -- closureMatchesReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected; simp [closureMatchesFn, (closureMatchesReuse_return hRet).arity]
          · -- closureProjReuse
            simp only [FirTalos.Concrete.hostFn?, Option.ite_none_right_eq_some, Option.some.injEq] at baseSelected
            obtain ⟨_, rfl⟩ := baseSelected
            simp [closureProjFn, (closureProjReuse_return hRet).arity]

private theorem runtimeHost_results_len_eq {reuse : FirTalos.Concrete.Hosting}
    {op : RuntimeOp} {fn : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some fn) :
    fn.results.length = op.signature.results.size := by
  have hFrontier : ∀ {f : Wasm.HostFn Host},
      FirTalos.Concrete.hostFn? op = some f → f.results.length = op.signature.results.size := by
    intro f hSel
    cases op with
    | literal value result =>
        cases value with
        | nat v =>
            have hEq : f = naturalLiteralFn v :=
              (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using hSel)).symm
            subst hEq; simp [naturalLiteralFn, RuntimeOp.signature]
        | str v =>
            have hEq : f = stringLiteralFn v :=
              (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using hSel)).symm
            subst hEq; simp [stringLiteralFn, RuntimeOp.signature]
        | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
            simp [FirTalos.Concrete.hostFn?] at hSel
    | allocCtor info fields result =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [allocCtorFn, RuntimeOp.signature]
    | objectProj index result =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [objectProjFn, RuntimeOp.signature]
    | usizeProj index =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [usizeProjFn, RuntimeOp.signature]
    | scalarProj width offset kind =>
        cases kind with
        | uint8 | uint16 | uint32 | uint64 | float32 | float =>
            have hEq := selectedScalarProjFunction (by simp) hSel; subst hEq
            simp [scalarProjFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken | usize =>
            cases (show (none : Option _) = some f from hSel)
    | cacheSet decl kind =>
        have h' := by simpa [FirTalos.Concrete.hostFn?] using hSel
        have hEq : f = cacheSetFn decl kind := h'.2.symm; subst hEq
        simp [cacheSetFn, RuntimeOp.signature]
    | partialApply target arity fixed fields result =>
        have h' := by simpa [FirTalos.Concrete.hostFn?] using hSel
        have hEq : f = partialApplyFn target arity fixed fields result := h'.2.symm; subst hEq
        simp [partialApplyFn, RuntimeOp.signature]
    | closureApply _ _ => simp [FirTalos.Concrete.hostFn?] at hSel
    | closureMatches target arity fixed =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [closureMatchesFn, RuntimeOp.signature]
    | closureProj target arity fixed index result =>
        have h' := by simpa [FirTalos.Concrete.hostFn?] using hSel
        have hEq : f = closureProjFn target arity fixed index result := h'.2.symm; subst hEq
        simp [closureProjFn, RuntimeOp.signature]
    | reset count =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [resetFn, RuntimeOp.signature]
    | reuse info updateHeader fields result =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [reuseFn, RuntimeOp.signature]
    | box scalar result =>
        cases scalar with
        | uint8 => have hEq := selectedBoxFunction (kind := .uint8) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | uint16 => have hEq := selectedBoxFunction (kind := .uint16) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | uint32 => have hEq := selectedBoxFunction (kind := .uint32) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | uint64 => have hEq := selectedBoxFunction (kind := .uint64) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | usize => have hEq := selectedBoxFunction (kind := .usize) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | float32 => have hEq := selectedBoxFunction (kind := .float32) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | float => have hEq := selectedBoxFunction (kind := .float) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken =>
            cases (show (none : Option _) = some f from hSel)
    | unbox scalar =>
        cases scalar with
        | uint8 => have hEq := selectedUnboxFunction (kind := .uint8) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | uint16 => have hEq := selectedUnboxFunction (kind := .uint16) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | uint32 => have hEq := selectedUnboxFunction (kind := .uint32) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | uint64 => have hEq := selectedUnboxFunction (kind := .uint64) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | usize => have hEq := selectedUnboxFunction (kind := .usize) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | float32 => have hEq := selectedUnboxFunction (kind := .float32) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | float => have hEq := selectedUnboxFunction (kind := .float) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken =>
            cases (show (none : Option _) = some f from hSel)
    | isShared =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [isSharedFn, RuntimeOp.signature]
    | objectSet index fieldKind =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [objectSetFn, RuntimeOp.signature]
    | usizeSet index =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [usizeSetFn, RuntimeOp.signature]
    | scalarSet width offset kind =>
        cases kind with
        | uint8 | uint16 | uint32 | uint64 | float32 | float =>
            have hEq := selectedScalarSetFunction (by simp) hSel; subst hEq
            simp [scalarSetFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken | usize =>
            cases (show (none : Option _) = some f from hSel)
    | setTag tag =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [setTagFn, RuntimeOp.signature]
    | inc amount check =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [incrementFn, RuntimeOp.signature]
    | dec amount check objectFields? =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [decrementFn, RuntimeOp.signature]
    | delete =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [deleteFn, RuntimeOp.signature]
    | getTag =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [getTagFn, RuntimeOp.signature]
  cases reuse with
  | frontier => exact hFrontier selected
  | lists guard =>
      obtain ⟨f, picked, rfl⟩ := Option.map_eq_some_iff.mp selected
      simp only [FirTalos.Concrete.reusingFn?, Option.map_eq_some_iff] at picked
      obtain ⟨baseFn, baseSelected, rfl⟩ := picked
      rw [← hFrontier baseSelected]
      cases reuseStep? op <;> rfl

/-- Every host table produced by `resolveHostsIn reuse source = .ok hosts`
satisfies `ImportResultsExact target.wasmModule hosts.env` unconditionally. -/
theorem resolvedImportResultsExact {reuse : FirTalos.Concrete.Hosting}
    {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) :
    ImportResultsExact target.wasmModule hosts.env := by
  obtain ⟨_, _, hImps⟩ := adapt_extract adapted
  intro id imp fn a a' args vs hImp hFn hRet
  have hInSource : id < source.imports.size := by
    have hLt := (List.getElem?_eq_some_iff.mp hImp).1
    rw [hImps] at hLt
    simpa using hLt
  let srcImp := source.imports[id]'hInSource
  have hSrcAt : source.imports[id]? = some srcImp := Array.getElem?_eq_getElem hInSource
  have hImpEq : imp = FirTalos.importDecl srcImp := by
    rw [hImps, List.getElem?_map, Array.getElem?_toList, hSrcAt] at hImp
    exact (Option.some.inj hImp).symm
  subst hImpEq
  obtain ⟨host, hHostAt, _⟩ := FirTalos.Concrete.resolveHosts_import_key_at resolved hSrcAt
  have hFnEq : fn = host.function := by
    have hFn' : some host.function = some fn := by
      simpa [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hHostAt] using hFn
    exact (Option.some.inj hFn').symm
  cases hKey : srcImp.key with
  | runtime op =>
      obtain ⟨selHost, hSelAt, hOpFn, hSigEq⟩ :=
        FirTalos.Concrete.resolveHostsIn_runtime_at resolved hSrcAt hKey
      have hSame : selHost = host := (Option.some.inj (hHostAt.symm.trans hSelAt)).symm
      rw [hSame] at hOpFn
      rw [hFnEq] at hRet
      have hLen := runtimeHostResultsExactIn reuse hOpFn hRet
      have hResLen := runtimeHost_results_len_eq hOpFn
      simpa [FirTalos.importDecl, hSigEq, ← hResLen] using hLen
  | external name =>
      obtain ⟨types, resKind?, selHost, _, hResEq, _, hSelAt, hExtFn⟩ :=
        FirTalos.Concrete.resolveHostsIn_external_at resolved hSrcAt hKey
      have hSame : selHost = host := (Option.some.inj (hHostAt.symm.trans hSelAt)).symm
      rw [hSame] at hExtFn
      rw [hFnEq, hExtFn] at hRet
      cases resKind? with
      | none =>
          simp [FirTalos.importDecl, hResEq]
      | some rk =>
          have hResLen : (FirTalos.importDecl srcImp).results.length = 1 := by
            simp [FirTalos.importDecl, hResEq]
          rw [hResLen]
          unfold externalFn externalStep at hRet
          dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp

end FirTalos.Linking
