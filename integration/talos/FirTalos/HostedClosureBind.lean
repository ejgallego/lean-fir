import FirTalos.HostedClosureSaturatedAdvance

/-!
# The saved return site of a saturated closure

Keep the source bind frame, the actual caller locals, the selected label
depth and the address map at the call. Callee images are seeded at this
map, so an arbitrary returning computation may extend it.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed : AddrMap} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}
  {kinds : Array AbiKind}

variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time : Nat}

open private sourceRegularCall_code_step callCallerLocals from FirTalos.HostedClosureSaturated
open private split_program from FirTalos.HostedContinuation

set_option maxHeartbeats 1000000 in
theorem ClosureTransfer.enterBound
    {result : ImpureType} {output : AbiKind} {body : Spec.Code}
    {calleeCtx : Fir.Wasm.Context} {calleeSource : Fir.Wasm.Function}
    {callee : Wasm.Function} {callId : Nat} {calleeOuter : Wasm.Program}
    {site : ClosureSite table seed ctx source fn labels [] outer frames
      sc d tail x raw rt saved pending before}
    (t : ClosureTransfer site mod next)
    (current : CodeImage mod table seed ctx source fn labels [] outer frames view event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (full : t.fixed.size + site.args.size = t.arity)
    (regular : (mod.metaOf t.f).initClass = .regular)
    (typed : ImpureType.ofExpr? t.decl.type = some result)
    (sourceBody : t.decl.value = .code body)
    (checked : Spec.checkModule .bits32 mod = true)
    (parameters : ∀ p ∈ t.decl.params.toList,
      ∃ ty, ImpureType.ofExpr? p.type = some ty ∧ ty.isObjectField ∧ ty ≠ .erased)
    (kind : effectiveDeclarationResultKind? t.decl = some output)
    (abi : t.Eligible kinds) (fit : ProjectionKinds t.ks kinds)
    (compatible : output.leanCompatible site.resultKind = true)
    (adapted : adapt source Fir.Wasm.Symbol.spelling = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (dispatchEq : before.store.host.closureDispatch = table.dispatch)
    (descriptors : before.store.host.closureDescriptors = table.descriptors)
    (clean : before.store.host.failure? = none)
    (call : callIndex? source (.declaration t.f) = some callId)
    (internal : target.wasmModule.imports[callId]? = none)
    (located : target.wasmModule.funcs[callId - target.wasmModule.imports.length]? = some callee)
    (count : callee.numParams = t.decl.params.size)
    (arityOne : callee.results.length = 1)
    (order : calleeSource.params.toList.map Prod.fst = t.decl.params.toList.map (·.fvarId))
    (translated : FirTalos.function source calleeSource = .ok callee)
    (compiled : compileCode calleeCtx body = .ok code)
    (emitted : instructions source calleeSource [] code = .ok program)
    (calleeBody : callee.body = program ++ calleeOuter)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before) :
    ∃ (env : Spec.Env .bits32) (depth : Nat) (operands : List Wasm.Value) (n : Nat)
      (after : StructuredWasmState Host),
      let entered : Spec.State .bits32 :=
        ⟨.code {env, result := some result} body,.bind sc d.fvarId site.ty tail :: saved,
          {rt with heap := t.heap}⟩
      Spec.step mod policy oracle next = .inr entered ∧ time < n ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start n = .inr after ∧
      CodeImage mod table site.am calleeCtx source calleeSource [] [] calleeOuter
        (.call 1 [] {site.ls with values := operands} [.localSet site.dest] ::
          site.branchFrames depth) view event entered after := by
  have transfer := t.saturated full
  have ctrl : next.control = .call t.f (t.fixed ++ site.args) :=
    congrArg Spec.State.control transfer
  obtain ⟨depth,branch,lowered,seen⟩ := t.dispatch adapted resolved dispatchEq descriptors clean
    (t.saturatedBranch abi full kind compatible) reached
  rw [List.append_assoc,← t.nameEq] at lowered
  obtain ⟨_,_,_,part,_⟩ := split_program lowered
  obtain ⟨_,_,argCode,_,_⟩ := split_program part
  obtain ⟨words,_,_,_,loads,related⟩ :=
    closureApplyArgumentWords site.compiled (site.image.arguments (fun _ _ => trivial))
      site.mapped (t.objects (Nat.le_of_eq full))
  obtain ⟨env,bound⟩ := t.binding
  have arity : (t.fixed ++ site.args).size = t.arity := by simpa using full
  rw [arity,← t.size,Array.extract_size,show t.decl.params.size =
    (t.fixed ++ site.args).size from t.size.trans arity.symm,Array.extract_size] at bound
  have positive : (t.fixed ++ site.args).isEmpty = false := by
    have lt := t.shorter
    simp only [Array.isEmpty,arity]
    have ne : t.arity ≠ 0 := by omega
    simp [ne]
  have snap : t.afterMatch.host.closureApplication? =
      some ⟨site.ptr,t.decl.name,t.arity,t.ks,t.lanes⟩ := by rw [t.nameEq]; rfl
  have h := congrArg (fun s => s.rt.heap) transfer
  have trace : TraceRel event (view t.afterMatch.host.runtime.trace)
      (publicObservedTrace mod next.rt.trace) := by
    rw [congrArg (fun s => s.rt.trace) transfer]
    exact current.trace
  have world : t.afterMatch.host.runtime.world = next.rt.world := by
    rw [congrArg (fun s => s.rt.world) transfer]
    exact current.world
  obtain ⟨fields,src,_,_,sourceStep,run,image⟩ :=
    CodeImage.saturatedClosureEntry (store := t.afterMatch) (policy := policy)
      (oracle := oracle) (rest := []) (bodyProgram := branch) (sourceCall := next)
      (cache := cache) (trap := trap) (frames := site.branchFrames depth)
      (time := time + 3 * (depth + 1)) (start := start) (specMod := mod)
      t.captures fit snap rfl site.located site.physical adapted resolved loads related
      argCode site.wordMap lowered site.resultSlot (by rw [t.nameEq]; exact call)
      internal located full (count.trans t.size) (by simpa using seen)
      (by rw [t.nameEq]; exact ctrl) (by rw [t.nameEq]; exact t.lookup)
      (by rw [t.nameEq]; exact regular) positive bound typed sourceBody checked parameters order
      translated compiled emitted calleeBody trace world (AddrMap.Extends.refl site.am)
      (by rw [h]; exact t.related) (by rw [h]; exact t.charge)
  have actual := sourceRegularCall_code_step (policy := policy) (oracle := oracle)
    ctrl t.lookup regular positive bound typed sourceBody
  have eq := Sum.inr.inj (sourceStep.symm.trans actual)
  subst src
  have sourceEq : {next with control := .code {env, result := some result} body} =
      (⟨.code {env, result := some result} body,.bind sc d.fvarId site.ty tail :: saved,
        {rt with heap := t.heap}⟩ : Spec.State .bits32) := by
    exact congrArg (fun s : Spec.State .bits32 =>
      {s with control := .code {env,result := some result} body}) transfer
  rw [sourceEq] at actual image
  rw [arityOne,site.stackEq] at image run
  refine ⟨env,depth,(callCallerLocals site.ls fields words).values,_,_,actual,?_,run,image⟩
  omega

end FirTalos.HostedSteps
