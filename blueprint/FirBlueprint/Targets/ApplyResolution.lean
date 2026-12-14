import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem bindParams_exists_of_size_eq
    {params : Array (LCNF.Param .impure)} {args : Array Value}
    (arity : args.size = params.size) :
    ∃ env, bindParams params args = .ok env := by
  simp [bindParams, arity]

private theorem optionListMapM_length_eq
    {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (mapped : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      have ysEq : ys = [] := by simpa using mapped.symm
      subst ys
      rfl
  | cons head tail ih =>
      cases headResult : f head with
      | none => simp [List.mapM_cons, headResult] at mapped
      | some value =>
          cases tailResult : tail.mapM f with
          | none => simp [List.mapM_cons, headResult, tailResult] at mapped
          | some values =>
              have ysEq : ys = value :: values := by
                simpa [List.mapM_cons, headResult, tailResult] using mapped.symm
              subst ys
              simp [ih tailResult]

private theorem declarationParameterKinds?_size_eq
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ks : Array AbiKind}
    (known : declarationParameterKinds? program d = some ks) :
    ks.size = d.params.size := by
  unfold declarationParameterKinds? at known
  rw [Array.mapM_eq_mapM_toList] at known
  cases listKnown : d.params.toList.mapM (declarationParamKind? program d) with
  | none => simp [listKnown] at known
  | some listKinds =>
      have ksEq : ks = listKinds.toArray := by
        simpa [listKnown] using known.symm
      rw [ksEq]
      simpa using optionListMapM_length_eq listKnown

/-- Construct a `SaturatedClosureCallResolution` directly from an actual
saturated call site, a live heap closure cell whose arity matches the target
declaration's ABI parameter row, closure-candidate selection, ABI refinement,
and internal body equation. Parameter binding for `caps ++ site.semanticArgs`
is derived internally from the length equations. -/
theorem projection_resolution
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {rt : RuntimeState}
    {loc : Location} {cell : HeapCell} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value}
    {body : LCNF.Code .impure} {res : AbiKind}
    (site : SaturatedClosureCallSite context decl env)
    (cellFound : findCell? rt.heap loc = some cell)
    (cellLive : cell.live = true)
    (cellObject : cell.object = .closure d.name ks.size caps)
    (sourceClosure : site.sourceClosure = .object (.heap loc))
    (found : context.program.findDecl? d.name = some d)
    (selected : d ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program d = some ks)
    (saturated : caps.size + site.argumentKinds.size = ks.size)
    (argsRefine : kindsRefine site.argumentKinds (ks.extract caps.size ks.size) = true)
    (bodyEq : d.value = .code body)
    (targetResult : effectiveDeclarationResultKind? d = some res)
    (targetResultRefines : res.refines site.resultKind = true) :
    ∃ r : SaturatedClosureCallResolution context rt site,
      r.location = loc ∧
      r.captures = caps ∧
      r.function = d.name ∧
      r.arity = ks.size ∧
      r.target = d ∧
      r.calleeCode = body := by
  have arity : (caps ++ site.semanticArgs).size = d.params.size := by
    calc
      (caps ++ site.semanticArgs).size = caps.size + site.semanticArgs.size := Array.size_append
      _ = caps.size + site.args.size := by rw [site.semanticArgs_size]
      _ = caps.size + site.argumentKinds.size := by rw [site.argumentKinds_size]
      _ = ks.size := saturated
      _ = d.params.size := declarationParameterKinds?_size_eq parameters
  obtain ⟨calleeEnv, bound⟩ := bindParams_exists_of_size_eq arity
  exact ⟨{
    location := loc
    cell := cell
    function := d.name
    arity := ks.size
    captures := caps
    target := d
    parameterKinds := ks
    targetResultKind := res
    calleeEnv := calleeEnv
    calleeCode := body
    sourceClosureEq := sourceClosure
    cellFound := cellFound
    cellLive := cellLive
    cellObjectEq := cellObject
    targetFound := found
    parametersKnown := parameters
    arityEq := rfl
    saturated := saturated
    argumentsRefine := argsRefine
    targetResult := targetResult
    targetResultRefines := targetResultRefines
    bodyEq := bodyEq
    parametersBound := bound
    closedIngressTarget := selected
  }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
