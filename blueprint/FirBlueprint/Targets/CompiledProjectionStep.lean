import FirBlueprint.Targets.ClosureSelection
import FirBlueprint.Targets.ClosureCompiledSite
import FirBlueprint.Targets.ReturnProjectionCallee
import FirBlueprint.Targets.ApplyResolution
import FirBlueprint.Targets.ApplySource
import FirBlueprint.Targets.ApplyPosition

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A saturated projection through a closure held in an arbitrary
local. Resolve the site from the adapted call. The caller supplies
the source take, the dispatch bound and the result-kind check.
The four source steps and the Wasm continuation share the value,
the unchanged refinement witness and the state after the take. -/
theorem compiledProjection_step
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure}
    {sourceEnv : Env} {closureId : FVarId} {loc : Location} {cell : HeapCell}
    {captures : Array Value} {provider : ConcreteExternalImpl} {before consumed : RuntimeState}
    {store : Wasm.Store Host} {locals : Wasm.Locals} {w : RefinementWitness} {reserve : Nat}
    {k : LCNF.Code .impure} {code : Wasm.Program}
    (targetFound : context.program.findDecl? target.name = some target)
    {decl : LCNF.LetDecl .impure} {args : Array (LCNF.Arg .impure)}
    {newCode : List Fir.Wasm.Instruction}
    {params newKinds : Array AbiKind} {callKind : AbiKind} {values : Array Value}
    {names : Option (Array Name)}
    (parameters : declarationParameterKinds? context.program target = some params)
    (candidates : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (allowed : names.elim True (fun ns => ns.contains target.name = true))
    (call : decl.value = .fvar closureId args)
    (nonempty : args.isEmpty = false)
    (adapted : CodeAdapted context sm sf labels (.let decl k) code)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    {id : FVarId} {res : AbiKind}
    (caches : context.cachedDeclarations = cachedDeclarationNames context.program)
    (projection : target.value = .code (.return id))
    (effective : effectiveDeclarationResultKind? target = some res)
    (result : res.refines callKind = true)
    (safe : ∀ kind, findLocalKind? (semanticParameterLocalKinds target.params.toList
      params.toList) id = some kind → kind.refines res = true ∨
        (callKind.isObjectLike = true → callKind = .tobject))
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs sourceEnv args = .ok values)
    (saturated : captures.size + newKinds.size = params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size params.size) = true)
    (closureLookup : lookup sourceEnv closureId = some (.object (.heap loc)))
    (atCall : findCell? before.heap loc = some cell)
    (live : cell.live = true)
    (shape : cell.object = .closure target.name target.params.size captures)
    (taken : takeClosureApplication before loc =
      .ok (consumed, target.name, target.params.size, captures))
    (capacity : CaptureRoom before loc captures)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated w (functionBindings sf) sourceEnv locals)
    (aligned : ClosureAllocationsAbiAligned context.program w)
    (state : ExecutionState provider before store w reserve) :
    ∃ (value : Value) (calleeEnv : Env) (rest : Wasm.Program)
        (next : Wasm.Store Host) (updated : Wasm.Locals),
      let finalEnv := bind sourceEnv decl.fvarId value
      bindParams target.params (captures ++ values) = .ok calleeEnv ∧
      lookup calleeEnv id = some value ∧
      (∃ (i : Nat) (param : LCNF.Param .impure), target.params[i]? = some param ∧ param.fvarId = id ∧
        (captures ++ values)[i]? = some value) ∧
      ExecutionState provider consumed next w reserve ∧
      HeaderCapacityTransport store.host.runtime.heap next.host.runtime.heap w ∧
      FirTalos.Concrete.StateRelated sf consumed finalEnv next updated w ∧
      CodeAdapted context sm sf labels k rest ∧
      ∀ (externals : ExternalImpl),
        (∀ joins frames, ExecSteps externals 4
          { program := context.program, control := .code (.let decl k), env := sourceEnv,
            runtime := before, joins, frames }
          { program := context.program, control := .code k, env := finalEnv,
            runtime := consumed, joins, frames }) ∧
        ∀ tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            consumed finalEnv k rest next updated w tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            before sourceEnv (.let decl k) code store locals w tail Q := by
  have arity := declarationParameterKinds?_size_of_some parameters
  obtain ⟨callSource, tailSource, callCode, rest, j', callCompiled, tailCompiled,
      callAdapted, tailAdapted, secondFound, bodyEq⟩ :=
    FirTalos.Concrete.CodeAdapted.let_eq adapted
  obtain ⟨selected, members⟩ := closureSelection_of_lookup candidates targetFound allowed
  obtain ⟨site, _, argsEq, closure, semantic, resultKind, _⟩ :=
    closureSite_of_compile call nonempty callCompiled closureLookup arguments
      callKindEq callSlot (fun {_} h => members _ h)
  have siteArgs := site.argumentsCompiled
  rw [argsEq, newCompiled] at siteArgs
  have kinds : site.argumentKinds = newKinds :=
    (congrArg Prod.snd (Except.ok.inj siteArgs)).symm
  obtain ⟨r, location, captured, fn, sizeEq, targetEq, body⟩ :=
    projection_resolution site atCall live (by rw [arity]; exact shape) closure targetFound selected
      parameters (by rw [kinds]; exact saturated) (by rw [kinds]; exact newRefine)
      projection effective (by rw [resultKind]; exact result)
  have rowEq : r.parameterKinds = params := by
    have h := r.parametersKnown
    rw [targetEq, parameters] at h
    exact (Option.some.inj h).symm
  have safety : ProjectionSafe r id := by
    intro kind found
    have h := r.targetResult
    rw [targetEq, effective] at h
    rw [targetEq, rowEq] at found
    rw [← Option.some.inj h, resultKind]
    exact (safe kind found).imp_right Or.inl
  have take : takeClosureApplication before r.location =
      .ok (consumed, r.function, r.arity, r.captures) := by
    rw [location, fn, sizeEq, arity, captured]
    exact taken
  have related : ReuseCapacityStateRelated [] sf before sourceEnv store locals w :=
    ⟨⟨state.related, state.clear, envRelated⟩, by
      intro _ _ h
      simp [findReuseCapacityEvidence?] at h⟩
  have callee := projection_saturated_callee spec r caches body safety
    rejectExternals provider consumed w reserve
  obtain ⟨final, value, next, updated, ri, nextWitness, ⟨sameRuntime, read, kept, post⟩,
      resultFound, _, step⟩ :=
    compiled_saturated_dispatch spec site r callCompiled callAdapted related state
      aligned lengths (by rw [captured, location]; exact capacity) take callee k
  subst final nextWitness
  cases Option.some.inj (resultFound.symm.trans secondFound)
  have supported : WasmSupported context.program := spec.contextProgram.symm ▸ spec.programSupported
  have position := (projection_position_concat_iff r supported body).mp read
  rw [targetEq, captured, semantic] at position
  have binding := r.parametersBound
  rw [targetEq, captured, semantic] at binding
  refine ⟨value, r.calleeEnv, rest, next, updated, binding, read, position, post,
    step.capacityTransport, step.nextRelated.1, ⟨tailSource, tailCompiled, tailAdapted⟩, ?_⟩
  intro externals
  refine ⟨projection_source_four site r take body read externals k, ?_⟩
  intro tail Q continued
  rw [bodyEq]
  exact FirTalos.Concrete.codeWP_callLet callCompiled callAdapted resultFound step.ordinary continued

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
