import FirTalos.HostedCacheGuard

/-!
# The evaluator row selected by production cache routing

A single exported scalar constant gets its initializer slot, a guard in the
original function row, and a new internal evaluator row. Resolve the latter
by the name actually chosen by the router, including suffix collisions.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open Fir.Wasm.Emit.CachedExport
open private hostedCompile_lower_and_route route_preserves_exports lower_functions_of_success
  filterMapM_source_of_mem findDecl_of_nameUnique_mem hostedLookupExport_source_fields
  adapted_export_lookup_source from FirTalos.HostedBackend
open private literal_compiled from Fir.Compiler.HeapLiterals
open private return_compiled from FirTalos.HostedReturn
open private routeOne singletonResult? freshEvaluator freshEvaluator_not_used
  from Fir.Wasm.Emit.CachedExport

variable {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
  {source pre post : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {i : Nat}
  {count : Nat} {ctx : Fir.Wasm.Context} {kind : AbiKind}

private theorem ScalarBody.no_guard (chain : ScalarBody body count)
    (compiled : compileCode ctx body = .ok fn.body) :
    ∀ inst yes no rest, fn.body ≠ inst :: .ifElse yes no :: rest := by
  intro inst yes no rest
  cases chain with
  | done => simp [return_compiled compiled]
  | @bind d lit _ _ rhs scalar _ =>
    obtain ⟨_,_,first,_,eq⟩ := compileCode_let_inv compiled
    obtain ⟨_,_,_,rfl⟩ := literal_compiled rhs first
    rw [eq]
    cases lit with
    | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
    | str s => exact False.elim (scalar ⟨_, .str s⟩)
    | _ => simp [compileLiteral]

private def routedRow (fn : Fir.Wasm.Function) (name : Name) (kind : AbiKind)
    (eval : Name) : Fir.Wasm.Function :=
  {fn with locals := #[], body := loadBody name 0 kind eval}

private theorem routed_rows (chain : ScalarBody body count)
    (compiled : compileCode ctx body = .ok fn.body)
    (single : pre.initializers = #[entry]) (result : fn.results = #[kind])
    (selected : pre.functions.findIdx? (·.name == entry) = some i)
    (row : pre.functions[i]? = some fn)
    (routed : routeOne pre entry = .ok post) :
    let eval := freshEvaluator pre entry
    post.functions = (pre.functions.set! i (routedRow fn entry kind eval)).push
        {fn with name := eval} ∧ post.imports = pre.imports := by
  have hi := (Array.getElem?_eq_some_iff.mp row).1
  have bang : pre.functions[i]! = fn :=
    Option.some.inj ((Array.getElem?_eq_some_getElem! pre.functions i hi).symm.trans row)
  have res : singletonResult? fn.results = some kind := by rw [result]; rfl
  have slot : pre.initializers.findIdx? (· == entry) = some 0 := by simp [single]
  cases op : pre.runtimeOperations.contains (.cacheSet entry kind) with
  | false =>
    have absent : RuntimeOp.cacheSet entry kind ∉ pre.runtimeOperations := by
      intro member
      rw [Array.contains_eq_true_of_mem member] at op
      contradiction
    simp [routeOne, slot, selected, bang, res, absent] at routed
    contradiction
  | true =>
    have present := Array.mem_of_contains_eq_true op
    simp [routeOne, slot, selected, bang, res, present, pure, Except.pure] at routed
    split at routed
    · rename_i _ _ _ _ eq
      exact False.elim (chain.no_guard compiled _ _ _ _ eq)
    · cases routed
      exact ⟨rfl,rfl⟩

private theorem routed_lookup
    (selected : pre.functions.findIdx? (·.name == entry) = some i)
    (row : pre.functions[i]? = some fn)
    (updated : post.functions = (pre.functions.set! i
        (routedRow fn entry kind (freshEvaluator pre entry))).push
          {fn with name := freshEvaluator pre entry})
    (imports : post.imports = pre.imports) :
    let eval := freshEvaluator pre entry
    post.functions.findIdx? (·.name == entry) = some i ∧
    post.functions[i]? = some (routedRow fn entry kind eval) ∧
    findImportTarget? post (.declaration eval) = none ∧
    post.functions.findIdx? (·.name == eval) = some pre.functions.size ∧
    post.functions[pre.functions.size]? = some {fn with name := eval} := by
  obtain ⟨bound,matchName,earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp selected
  have fresh := freshEvaluator_not_used pre entry
  rw [Array.mem_append, not_or] at fresh
  have same : ∀ (j : Nat) (hj : j < pre.functions.size),
      ∃ h : j < post.functions.size, post.functions[j].name = pre.functions[j].name := by
    intro j hj
    have h : j < post.functions.size := by rw [updated]; simpa using Nat.lt_succ_of_lt hj
    refine ⟨h, ?_⟩
    have eq : post.functions[j]? = if i = j then
        some (routedRow fn entry kind (freshEvaluator pre entry)) else pre.functions[j]? := by
      rw [updated, Array.getElem?_push, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds,
        ite_eq_right hj.ne, Array.setIfInBounds, dite_eq_left bound, Array.getElem?_set]
    rw [Array.getElem?_eq_getElem h] at eq
    split at eq
    · subst j
      rw [Option.some.inj eq, (Array.getElem?_eq_some_iff.mp row).2]
      rfl
    · rw [Array.getElem?_eq_getElem hj] at eq
      exact congrArg Fir.Wasm.Function.name (Option.some.inj eq)
  have lookup : post.functions[pre.functions.size]? =
      some {fn with name := freshEvaluator pre entry} := by
    rw [updated, Array.getElem?_push, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, ite_eq_left rfl]
  refine ⟨?_, ?_, ?_, ?_, lookup⟩
  · obtain ⟨hi,eq⟩ := same i bound
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨hi, by rwa [eq], ?_⟩
    intro j hj
    rw [(same j (lt_trans hj bound)).choose_spec]
    exact earlier j hj
  · simp [updated, Array.getElem?_push, Nat.ne_of_lt bound, bound]
  · unfold findImportTarget?
    rw [imports]
    apply Array.findIdx?_eq_none_iff.mpr
    intro imp member
    apply Bool.eq_false_iff.mpr
    intro eq
    exact fresh.2 (Array.mem_filterMap.mpr ⟨imp,member,beq_iff_eq.mp eq⟩)
  · obtain ⟨h,eq⟩ := Array.getElem?_eq_some_iff.mp lookup
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨h,by simp [eq],?_⟩
    intro j hj
    rw [(same j hj).choose_spec]
    intro match'
    exact fresh.1 (Array.mem_map.mpr ⟨_,Array.getElem_mem hj,beq_iff_eq.mp match'⟩)

private theorem scalar_row (chain : ScalarBody body count)
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (code : decl.value = .code body) (nullary : decl.params.isEmpty = true)
    (result : effectiveDeclarationResultKind? decl = some kind)
    (lowered : lowerWithTailCalls mod.program = .ok pre)
    (exported : entry ∈ pre.exports) :
    ∃ i fn ctx, pre.functions.findIdx? (·.name == entry) = some i ∧
      pre.functions[i]? = some fn ∧ fn.params = #[] ∧ fn.results = #[kind] ∧
      compileCode ctx body = .ok fn.body := by
  obtain ⟨src,raw,_,exports,_,_,rows⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowered
  have named : entry ∈ pre.functions.map (·.name) := by
    rw [exports,(Fir.Compiler.Coverage.lower_success_field_equations raw).1] at exported
    obtain ⟨f,member,eq⟩ := Array.mem_map.mp exported
    rw [rows]
    exact Array.mem_map.mpr ⟨_, Array.mem_map_of_mem member,
      (Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape f).1.trans eq⟩
  obtain ⟨f,member,eq⟩ := Array.mem_map.mp named
  have any : (pre.functions.findIdx? (·.name == entry)).isSome = true := by
    rw [Array.findIdx?_isSome]
    exact Array.any_eq_true'.mpr ⟨f,member,beq_iff_eq.mpr eq⟩
  obtain ⟨idx,lookup⟩ := Option.isSome_iff_exists.mp any
  obtain ⟨bound,matchesName,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp lookup
  have atIndex := Array.getElem?_eq_getElem bound
  have origin := atIndex
  generalize fnEq : pre.functions[idx] = out at origin matchesName
  rw [rows,Array.getElem?_map] at origin
  obtain ⟨original,atOrigin,rfl⟩ := Option.map_eq_some_iff.mp origin
  have originalName : original.name = entry :=
    (Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape original).1.symm.trans
      (beq_iff_eq.mp matchesName)
  have compiledRows : List.filterMapM
      (lowerDecl mod.program (cachedDeclarationNames mod.program)) mod.program.decls.toList =
        .ok src.functions.toList := by
    rw [← Array.toList_filterMapM,lower_functions_of_success raw]
    rfl
  obtain ⟨sourceDecl,memberDecl,compiled⟩ := filterMapM_source_of_mem compiledRows
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? atOrigin))
  have checked := (accepted_start accepted).1
  have sourceName : sourceDecl.name = entry := by
    cases value : sourceDecl.value with
    | extern =>
      simp [lowerDecl,lowerDeclWithClosureCandidates,value,pure,Except.pure] at compiled
    | code =>
      obtain ⟨_,_,_,_,name,_,_⟩ :=
        Fir.Compiler.Coverage.lowerDecl_code_success_signature value compiled
      exact name.symm.trans originalName
  have sourceFind := findDecl_of_nameUnique_mem (Spec.checkModule_sound checked).typed.names
    (Array.mem_toList_iff.mp memberDecl) sourceName
  rw [found] at sourceFind
  cases sourceFind
  obtain ⟨params,bodyEq⟩ := regular_lower (mod := mod)
    (checkedModule_declarationParams_nodup checked found) code compiled
  have noParams : decl.params = #[] := by simpa using nullary
  have noArgs : original.params = #[] := by simpa [noParams] using params
  obtain ⟨_,_,_,types,_,_,returns⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_signature code compiled
  rw [result] at types
  have same := chain.unchanged bodyEq
  rw [same] at fnEq
  exact ⟨idx,original,_,lookup,atIndex.trans (congrArg some fnEq),noArgs,returns.trans types,bodyEq⟩

/-- A singleton export list and a singleton initializer table suffice to
recover both symbolic bodies. Name collisions use the router's fresh name.
The source program can contain arbitrary other declarations. -/
theorem ScalarBody.routedEvaluator
    (chain : ScalarBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program #[entry] entry)
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (code : decl.value = .code body) (nullary : decl.params.isEmpty = true)
    (result : effectiveDeclarationResultKind? decl = some kind)
    (single : art.artifact.symbolic.initializers = #[entry]) :
    ∃ evaluator, art.exportSymbol.symbolicFunction.body = loadBody entry 0 kind evaluator ∧
      CacheEvaluator art.artifact.symbolic evaluator body := by
  obtain ⟨pre,lowered,routed⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨_,targetFind,atSource,_,sourceIndex,_⟩ :=
    hostedLookupExport_source_fields art.exported
  have adapted := art.artifact.adaptedFromSource
  obtain ⟨finalIndex,exported,find,offset⟩ := adapted_export_lookup_source adapted targetFind
  have publicNames := route_preserves_exports pre #[entry] art.artifact.symbolic routed
  rw [publicNames] at exported
  obtain ⟨i,f,context,selected,atFn,params,results,compiled⟩ :=
    scalar_row chain accepted found code nullary result lowered exported
  have once : routeOne pre entry = .ok art.artifact.symbolic := by
    unfold route at routed
    rw [← Array.foldlM_toList] at routed
    simpa using routed
  have slot := (routeOne_preserves_initializers _ _ _ once).symm.trans single
  obtain ⟨rows,imports⟩ := routed_rows chain compiled slot results selected atFn once
  obtain ⟨lookup,atLoader,internal,lookupEval,atEval⟩ := routed_lookup selected atFn rows imports
  rw [lookup] at find
  have sameIndex : i = finalIndex := Option.some.inj find
  subst finalIndex
  have indexEq : art.exportSymbol.sourceIndex = i := by
    rw [sourceIndex, offset, adapt_preserves_import_count adapted, Nat.add_sub_cancel_left]
  rw [indexEq] at atSource
  have rowEq := Option.some.inj (atSource.symm.trans atLoader)
  refine ⟨freshEvaluator pre entry, by rw [rowEq]; rfl,
    internal,_,_,context,lookupEval,atEval,params,?_,compiled⟩
  simp [results]

end FirTalos.HostedSteps
