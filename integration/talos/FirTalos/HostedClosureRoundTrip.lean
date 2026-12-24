import FirTalos.HostedClosureReturn

/-!
# A saturated closure call through an arbitrary returning body

The body induction yields a reached return instruction. Its frames may
include structured labels. The caller assignment, dispatch exit, and
source binding remain obligations of this theorem.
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

set_option maxHeartbeats 1000000 in
theorem ClosureTransfer.callAndReturn
    {result : ImpureType} {output : AbiKind} {body : Spec.Code}
    {calleeCtx : Fir.Wasm.Context} {calleeSource : Fir.Wasm.Function}
    {callee : Wasm.Function} {callId : Nat} {calleeOuter : Wasm.Program}
    {site : ClosureSite table seed ctx source fn labels [] outer frames
      sc d tail x raw rt saved pending before}
    {entry : Name} {input : SourceInput} {n : Nat}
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
      .inr before)
    (sourceAt : Spec.atTime mod policy oracle (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.code sc (.let d tail),saved,rt⟩)
    (suspend : Spec.step mod policy oracle ⟨.code sc (.let d tail),saved,rt⟩ = .inr pending)
    (applyStep : Spec.step mod policy oracle pending = .inr next)
    (bodyIH : ∀ env depth operands j after,
      let entered : Spec.State .bits32 :=
        ⟨.code {env, result := some result} body,.bind sc d.fvarId site.ty tail :: saved,
          {rt with heap := t.heap}⟩
      Spec.atTime mod policy oracle (Spec.start mod entry input.args input.rt) (n + 3) =
        .inr entered →
      atTime (returnMachine cache trap target.wasmModule hosts.env) start j = .inr after →
      CodeImage mod table site.am calleeCtx source calleeSource [] [] calleeOuter
        (.call 1 [] {site.ls with values := operands} [.localSet site.dest] ::
          site.branchFrames depth) view event entered after →
      ∃ i k st a lc residual inner scope y ret,
        n + 3 ≤ i ∧ j ≤ k ∧
        Spec.atTime mod policy oracle (Spec.start mod entry input.args input.rt) i = .inr st ∧
        atTime (returnMachine cache trap target.wasmModule hosts.env) start k = .inr a ∧
        CodeImage mod table site.am calleeCtx source calleeSource lc [] residual
          (inner ++ (.call 1 [] {site.ls with values := operands} [.localSet site.dest] ::
            site.branchFrames depth)) view event st a ∧
        st.control = .code scope (.return y) ∧
        st.frames = .bind sc d.fvarId site.ty tail :: saved ∧ KeepsResult scope ∧
        Spec.step mod policy oracle st = .inr ret ∧
        (∀ v, scope.get y = .ok v → Spec.checkedValue v site.ty = .ok v) ∧
        AllLabels inner) :
    ∃ n' time' value sourceAfter finalAfter,
      n < n' ∧ time < time' ∧
      Spec.atTime mod policy oracle (Spec.start mod entry input.args input.rt) n' =
        .inr sourceAfter ∧
      sourceAfter.control = .code (Spec.boundScope sc d.fvarId value) tail ∧
      sourceAfter.frames = saved ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start time' =
        .inr finalAfter ∧
      CodeImage mod table seed ctx source fn labels [] outer frames view event
        sourceAfter finalAfter := by
  obtain ⟨env,depth,operands,j,after,callStep,later,atEntry,entered⟩ :=
    t.enterBound (policy := policy) (oracle := oracle) current full regular typed sourceBody
      checked parameters kind abi fit compatible adapted resolved dispatchEq descriptors clean
      call internal located count arityOne order translated compiled emitted calleeBody reached
  have startBody : Spec.atTime mod policy oracle (Spec.start mod entry input.args input.rt)
      (n + 3) = .inr ⟨.code {env, result := some result} body,
        .bind sc d.fvarId site.ty tail :: saved,{rt with heap := t.heap}⟩ := by
    rw [Spec.atTime, Spec.atTime, Spec.atTime, sourceAt]
    simp only [suspend, applyStep, callStep]
  obtain ⟨i,k,st,a,lc,residual,inner,scope,y,ret,hi,hk,src,tgt,img,ctrl,fs,kept,
      returning,bind,labelsOK⟩ := bodyIH env depth operands j after startBody atEntry entered
  obtain ⟨v,out,last,_,step₁,step₂,outCtrl,outFrames,lastAt,image⟩ :=
    CodeImage.advanceClosureReturn (site := site) img ctrl fs kept returning bind labelsOK tgt rfl rfl
  refine ⟨i + 2,_,v,out,last,by omega,?_,?_,outCtrl,outFrames,lastAt,image⟩
  · omega
  · rw [Spec.atTime, Spec.atTime, src]
    simp only [step₁,step₂]

end FirTalos.HostedSteps
