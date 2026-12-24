import FirTalos.HostedCacheGuard
import FirTalos.HostedCacheCall

/-!
# Resuming the code image after a cache load

The value slot may change on a miss, so the new store need not be a
heap-only update. Preserve the heap, world and trace separately and prove
the destination local is written by the adapted instruction.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {event : ConcreteExternalEvent → Observed → Prop}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module}
  {env : Wasm.HostEnv Host} {time slot cost : Nat} {name evaluator : Name} {kind : AbiKind}
  {rt next : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ScalarType}
  {saved : List (Spec.Frame .bits32)} {s : Spec.ScalarValue .bits32}
  {c : ConcreteValue} {store out : Wasm.Store Host} {m : AddrMap}

/-- Contract of the guard alone, up to the local assignment or export
return. Its instantiations resolve the imported call on the miss branch. -/
def CacheLoad (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (wm : Wasm.Module) (env : Wasm.HostEnv Host) (source : Fir.Wasm.Module)
    (name evaluator : Name) (slot : Nat) (kind : AbiKind) (store out : Wasm.Store Host)
    (c : ConcreteValue) (cost : Nat) : Prop :=
  ∀ {evalId setId : Nat}, callIndex? source (.declaration evaluator) = some evalId →
    callIndex? source (.runtime (.cacheSet name kind)) = some setId →
    ∀ {start time ls rest frames},
      atTime (returnMachine cache trap wm env) start time =
        .inr ⟨store, .running ls (cacheGuardProgram slot evalId setId ++ rest), frames⟩ →
      atTime (returnMachine cache trap wm env) start (time + cost) =
        .inr ⟨out, .running {ls with values := physicalOfLane c.toLaneValue :: ls.values}
          rest, frames⟩

theorem scalarCacheLane (val : SpecValueRel m c (.scalar s)) :
    (scalarKind s.type).abiKind.valueType = c.toLaneValue.valueType ∧
    (scalarKind s.type).abiKind.isScalar = true := by
  cases val <;> exact ⟨rfl,rfl⟩

/-- Bind the loaded scalar and re-enter the previously suspended code.
No target local, address map or continuation PC needs to be supplied. -/
theorem CodeImage.resumeCachedCall
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames id event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (reached : atTime (returnMachine cache trap wm env) start time = .inr before)
    (call : LazyCall mod name d decl ty)
    (sameProgram : ctx.program = mod.program)
    (result : effectiveDeclarationResultKind? decl = some kind)
    (index : ctx.cachedDeclarations.findIdx? (· == name) = some slot)
    (loaded : CacheLoad cache trap wm env source name name slot kind before.store out c cost)
    (val : SpecValueRel seed c (.scalar s))
    (sameHeap : out.host.runtime.heap = before.store.host.runtime.heap)
    (sameTrace : out.host.runtime.trace = before.store.host.runtime.trace)
    (sameWorld : out.host.runtime.world = before.store.host.runtime.world)
    (heapEq : next.heap = rt.heap) (traceEq : next.trace = rt.trace) (worldEq : next.world = rt.world) :
    ∃ after, atTime (returnMachine cache trap wm env) start (time + cost + 1) = .inr after ∧
      after.store = out ∧
      CodeImage mod tables seed ctx source fn labels stack outer frames id event
        ⟨.code (Spec.boundScope sc d.fvarId (.scalar s)) tail,saved,next⟩ after := by
  rcases before with ⟨initial,pc,callerFrames⟩
  obtain ⟨trace,world,savedEq,_,_,code,program,ls,am,control,compiled,emitted,
    running,values,ext,heap,charge,⟨image⟩⟩ := current
  cases control
  change pc = _ at running
  change callerFrames = frames at savedEq
  subst pc callerFrames
  obtain ⟨evalId,setId,dest,rest,last,evaluatorAt,setAt,found,cont,final,rfl⟩ :=
    cachedLet_adapted call.value (sameProgram.symm ▸ call.found)
      (by rw [call.nullary]; rfl) result index compiled emitted
  rw [List.append_assoc] at reached
  have atSet := loaded evaluatorAt setAt reached
  obtain ⟨locals,write,pars,size,pops,_,step⟩ :=
    assign_step hostedAtomic (fun b => b.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) found ls (by simpa using image.shape)
      rfl (physicalOfLane c.toLaneValue) wm env out (last ++ outer) frames
  have atTail : atTime (returnMachine cache trap wm env) start (time + cost + 1) =
      .inr ⟨out, .running locals (last ++ outer), frames⟩ := by
    rw [atTime_succ, atSet]
    exact step _
  have newImage := image.assign found (.refl _) (val.mono ext) write pars size
  refine ⟨_,atTail,rfl,?_,?_,rfl,_,tail,rest,last,locals,am,rfl,cont,final,rfl,
    pops.trans values,ext,?_,?_,?_⟩
  · simpa only [sameTrace,traceEq] using trace
  · exact sameWorld.trans (world.trans worldEq.symm)
  · simpa only [heapEq,sameHeap] using heap
  · simpa only [heapEq,sameHeap] using charge
  · exact ⟨{newImage with reads := fun _ read => newImage.reads (.inr trivial) read}⟩

/-- On the routed export path the guard is followed by a return. -/
theorem CacheLoad.exportReturn
    {f : Wasm.Function} {init : TargetInit}
    (load : CacheLoad cache trap wm env source name evaluator slot kind store out c cost)
    (body : fn.body = Fir.Wasm.Emit.CachedExport.loadBody name slot kind evaluator)
    (adapted : FirTalos.function source fn = .ok f) :
    atTime (returnMachine cache trap wm env) (entryFrame store f init) (cost + 3) =
      .inl (.terminates out.host.runtime.trace out.host.runtime.world
        ⟨⟨out.host.runtime.heap,cache out⟩,c⟩) := by
  obtain ⟨i,j,evalId,setId,program⟩ := cachedExport_adapted body adapted
  have atGuard : atTime (returnMachine cache trap wm env) (entryFrame store f init) 0 =
      .inr ⟨store, .running (entryLocals f init)
        (cacheGuardProgram slot i j ++ .ret :: functionTerminal source fn), []⟩ := by
    unfold entryFrame
    rw [program]
    rfl
  have atRet := load evalId setId atGuard
  rw [Nat.zero_add] at atRet
  rw [atTime_succ, atTime_succ, atTime_succ, atRet]
  simp only [returnMachine,targetStepWithTerminal,entryLocals,Wasm.Function.toLocals,
    readReturn,returnedLane_physical]

end FirTalos.HostedSteps
