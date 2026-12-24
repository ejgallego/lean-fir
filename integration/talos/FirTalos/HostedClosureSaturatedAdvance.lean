import FirTalos.HostedClosureDispatchSite
import FirTalos.HostedClosureArguments
import FirTalos.HostedClosureSaturated

/-!
# From a saturated application in the caller to a callee code image

The two source steps put the source machine at a direct call. Unchanged
frame depth excludes over-application. The transfer snapshot supplies the
captured arguments even after the old closure is gone. The target runs the
matcher chain, loads all arguments, and enters the callee with a saved
caller. The callee may have its own compiler context and function suffix.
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
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}

open private split_program from FirTalos.HostedContinuation

variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time : Nat}

set_option maxHeartbeats 1000000 in
theorem CodeImage.advanceSaturated
    {roots : Spec.Roots} {f : Name} {args : Array (Spec.Value .bits32)}
    {decl : Spec.Decl} {result : ImpureType} {output : AbiKind} {body : Spec.Code}
    {calleeCtx : Fir.Wasm.Context} {calleeSource : Fir.Wasm.Function}
    {callee : Wasm.Function} {callId : Nat} {calleeOuter : Wasm.Program}
    (current : CodeImage mod table seed ctx source fn labels stack outer frames view event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (rhs : d.value = .fvar x raw) (nonempty : raw.isEmpty = false)
    (wf : Spec.HeapWF mod rt roots)
    (suspend : Spec.step mod policy oracle ⟨.code sc (.let d tail),saved,rt⟩ = .inr pending)
    (step : Spec.step mod policy oracle pending = .inr next)
    (called : next.control = .call f args)
    (same : next.frames.length = pending.frames.length)
    (found : mod.program.findDecl? f = some decl)
    (regular : (mod.metaOf f).initClass = .regular)
    (typed : ImpureType.ofExpr? decl.type = some result)
    (sourceBody : decl.value = .code body)
    (checked : Spec.checkModule .bits32 mod = true)
    (parameters : ∀ p ∈ decl.params.toList,
      ∃ ty, ImpureType.ofExpr? p.type = some ty ∧ ty.isObjectField ∧ ty ≠ .erased)
    (kind : effectiveDeclarationResultKind? decl = some output)
    (supported : ∀ (site : ClosureSite table seed ctx source fn labels stack outer frames
        sc d tail x raw rt saved pending before) (t : ClosureTransfer site mod next),
      ∃ kinds, t.Eligible kinds ∧ ProjectionKinds t.ks kinds ∧
        output.leanCompatible site.resultKind = true)
    (adapted : adapt source Fir.Wasm.Symbol.spelling = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (dispatchEq : before.store.host.closureDispatch = table.dispatch)
    (descriptors : before.store.host.closureDescriptors = table.descriptors)
    (clean : before.store.host.failure? = none)
    (call : callIndex? source (.declaration f) = some callId)
    (internal : target.wasmModule.imports[callId]? = none)
    (located : target.wasmModule.funcs[callId - target.wasmModule.imports.length]? = some callee)
    (count : callee.numParams = decl.params.size)
    (order : calleeSource.params.toList.map Prod.fst = decl.params.toList.map (·.fvarId))
    (translated : FirTalos.function source calleeSource = .ok callee)
    (compiled : compileCode calleeCtx body = .ok code)
    (emitted : instructions source calleeSource [] code = .ok program)
    (calleeBody : callee.body = program ++ calleeOuter)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before) :
    ∃ src n after savedTarget, Spec.step mod policy oracle next = .inr src ∧ time < n ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start n = .inr after ∧
      CodeImage mod table seed calleeCtx source calleeSource [] [] calleeOuter savedTarget
        view event src after := by
  obtain ⟨site⟩ := current.closureSite rhs nonempty suspend step
  obtain ⟨t⟩ := site.consume wf step
  have full := t.full_of_call called same
  have transfer := t.saturated full
  have ctrl := congrArg Spec.State.control transfer
  change next.control = .call t.f (t.fixed ++ site.args) at ctrl
  have eq := (Spec.Control.call.inj (ctrl.symm.trans called)).1
  subst f
  have eqDecl := Option.some.inj (found.symm.trans t.lookup)
  subst decl
  obtain ⟨kinds,abi,fit,compatible⟩ := supported site t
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
  obtain ⟨_,_,_,_,sourceStep,run,image⟩ :=
    CodeImage.saturatedClosureEntry (store := t.afterMatch) (policy := policy)
      (oracle := oracle) (rest := []) (bodyProgram := branch) (sourceCall := next)
      (cache := cache) (trap := trap) (frames := site.branchFrames depth)
      (time := time + 3 * (depth + 1)) (start := start) (specMod := mod)
      t.captures fit snap rfl site.located site.physical adapted resolved loads related
      argCode site.wordMap lowered site.resultSlot (by rw [t.nameEq]; exact call)
      internal located full (count.trans t.size) (by simpa using seen)
      (by rw [t.nameEq]; exact ctrl) (by rw [t.nameEq]; exact found)
      (by rw [t.nameEq]; exact regular) positive bound typed sourceBody checked parameters order
      translated compiled emitted calleeBody trace world site.extendsSeed
      (by rw [h]; exact t.related) (by rw [h]; exact t.charge)
  exact ⟨_,_,_,_,sourceStep,by omega,run,image⟩

end FirTalos.HostedSteps
