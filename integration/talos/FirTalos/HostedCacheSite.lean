import FirTalos.HostedCacheAdvance
import FirTalos.HostedCacheSourceGeneral

/-!
# Re-entering a caller after an effectful result

An evaluator or host call can extend the address map and change the
runtime. Keep the caller's bindings at the old map until the returned
value has been placed in its destination by the actual local set.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


variable {mod : Spec.Module} {tables : ClosureTables} {seed am am' : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {event : ConcreteExternalEvent → Observed → Prop}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module}
  {env : Wasm.HostEnv Host} {time slot n : Nat} {name entry : Name}
  {rt : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ImpureType} {kind : AbiKind}
  {saved : List (Spec.Frame .bits32)} {v : Spec.Value .bits32}
  {c : ConcreteValue} {store : Wasm.Store Host} {ls : Wasm.Locals}
  {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {rel : E → Observed → Prop}

/-- Execute just the caller assignment. This part is independent of the
resource bound carried by the enclosing simulation. -/
theorem CodeImage.resumeEffectLocal {dest : Nat} {x : FVarId} {last : Wasm.Program}
    (image : LocalImage am sc (fun _ => True) fn ls)
    (values : ls.values = stack)
    (found : findFVar? (fn.params.toList ++ fn.locals.toList) x = some dest)
    (grow : am.Extends am') (val : SpecValueRel am' c v)
    (atSet : atTime (returnMachine cache trap wm env) start time =
      .inr ⟨store,.running {ls with values := physicalOfLane c.toLaneValue :: ls.values}
        (.localSet dest :: last),frames⟩) :
    ∃ locals, atTime (returnMachine cache trap wm env) start (time + 1) =
        .inr ⟨store,.running locals last,frames⟩ ∧
      locals.values = stack ∧
      Nonempty (LocalImage am' (Spec.boundScope sc x v) (fun _ => True) fn locals) := by
  obtain ⟨locals,write,pars,size,pops,_,step⟩ :=
    assign_step hostedAtomic (fun b => b.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) found ls (by simpa using image.shape)
      rfl (physicalOfLane c.toLaneValue) wm env store last frames
  have newImage := image.assign found grow val write pars size
  refine ⟨locals,?_,pops.trans values,
    ⟨{newImage with reads := fun _ read => newImage.reads (.inr trivial) read}⟩⟩
  rw [atTime_succ,atSet]
  exact step _

/-- The local assignment at the tail of a call. Heap, charge and trace
are needed at the return, not throughout the called computation. -/
theorem CodeImage.resumeEffect {dest : Nat} {x : FVarId}
    {last : Wasm.Program} {rest : List Fir.Wasm.Instruction}
    (image : LocalImage am sc (fun _ => True) fn ls)
    (values : ls.values = stack) (savedMap : seed.Extends am)
    (found : findFVar? (fn.params.toList ++ fn.locals.toList) x = some dest)
    (cont : compileCode ctx tail = .ok rest)
    (final : instructions source fn labels rest = .ok last)
    (grow : am.Extends am') (val : SpecValueRel am' c v)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am')
    (charge : WithinCharge store.host.runtime.heap rt.heap)
    (trace : TraceRel rel (view store.host.runtime.trace) (publicObservedTrace mod rt.trace))
    (world : store.host.runtime.world = rt.world)
    (atSet : atTime (returnMachine cache trap wm env) start time =
      .inr ⟨store,.running {ls with values := physicalOfLane c.toLaneValue :: ls.values}
        (.localSet dest :: (last ++ outer)),frames⟩) :
    ∃ after, atTime (returnMachine cache trap wm env) start (time + 1) = .inr after ∧
      after.store = store ∧
      CodeImage mod tables seed ctx source fn labels stack outer frames view rel
        ⟨.code (Spec.boundScope sc x v) tail,saved,rt⟩ after := by
  obtain ⟨locals,step,stackEq,assigned⟩ :=
    CodeImage.resumeEffectLocal image values found grow val atSet
  exact ⟨_,step,rfl,trace,world,rfl,_,tail,rest,last,locals,am',rfl,cont,final,rfl,
    stackEq,savedMap.trans grow,heap,charge,assigned⟩

/-- Static and dynamic facts at the beginning of a generated guard.
The label context and any existing caller frames are arbitrary. -/
structure CacheSite (mod : Spec.Module) (tables : ClosureTables) (seed : AddrMap)
    (ctx : Fir.Wasm.Context) (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels : LabelContext) (stack : List Wasm.Value) (outer : Wasm.Program)
    (frames : List StructuredWasmFrame) (sc : Spec.Scope .bits32)
    (d : LCNF.LetDecl .impure) (tail : Spec.Code) (rt : Spec.Runtime .bits32)
    (before : StructuredWasmState Host) (name : Name) (slot : Nat) (kind : AbiKind) where
  evalId : Nat
  setId : Nat
  dest : Nat
  rest : List Fir.Wasm.Instruction
  last : Wasm.Program
  ls : Wasm.Locals
  am : AddrMap
  evaluatorAt : callIndex? source (.declaration name) = some evalId
  setAt : callIndex? source (.runtime (.cacheSet name kind)) = some setId
  found : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest
  cont : compileCode ctx tail = .ok rest
  final : instructions source fn labels rest = .ok last
  control : before.control = .running ls
    (cacheGuardProgram slot evalId setId ++ .localSet dest :: (last ++ outer))
  savedEq : before.frames = frames
  values : ls.values = stack
  ext : seed.Extends am
  heap : HeapRel tables rt.heap before.store.host.runtime.heap am
  charge : WithinCharge before.store.host.runtime.heap rt.heap
  image : LocalImage am sc (fun _ => True) fn ls

theorem CodeImage.cacheSite
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view rel
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (call : GeneralLazyCall mod name d decl ty) (same : ctx.program = mod.program)
    (result : effectiveDeclarationResultKind? decl = some kind)
    (index : ctx.cachedDeclarations.findIdx? (· == name) = some slot) :
    Nonempty (CacheSite mod tables seed ctx source fn labels stack outer frames sc d tail rt
      before name slot kind) := by
  obtain ⟨_,_,fs,_,_,_,_,ls,m,control,compiled,emitted,running,values,ext,
    heap,charge,⟨image⟩⟩ := current
  cases control
  obtain ⟨evalId,setId,dest,rest,last,evaluatorAt,setAt,found,cont,final,rfl⟩ :=
    cachedLet_adapted call.value (same.symm ▸ call.found)
      (by rw [call.nullary]; rfl) result index compiled emitted
  exact ⟨⟨evalId,setId,dest,rest,last,ls,m,evaluatorAt,setAt,found,cont,final,
    by simpa only [List.append_assoc,List.cons_append] using running,
    fs,values,ext,heap,charge,image⟩⟩

theorem CacheSite.atGuard (s : CacheSite mod tables seed ctx source fn labels stack outer frames
    sc d tail rt before name slot kind)
    (reached : atTime (returnMachine cache trap wm env) start time = .inr before) :
    atTime (returnMachine cache trap wm env) start time =
      .inr ⟨before.store,.running s.ls
        (cacheGuardProgram slot s.evalId s.setId ++ .localSet s.dest :: (s.last ++ outer)),frames⟩ := by
  rw [reached,← s.control,← s.savedEq]

/-- A hit returns any already published related value, including a heap
address. It cannot enter the evaluator or write to the instance. -/
theorem CodeImage.advanceCacheGeneralHit
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view rel
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (startAt : atTime (returnMachine cache trap wm env) start time = .inr before)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),saved,rt⟩)
    (call : GeneralLazyCall mod name d decl ty) (same : ctx.program = mod.program)
    (result : effectiveDeclarationResultKind? decl = some kind)
    (index : ctx.cachedDeclarations.findIdx? (· == name) = some slot)
    (hit : rt.globals.lookup name = some v) (typed : Spec.checkedValue v ty = .ok v)
    (val : SpecValueRel seed c v)
    (warm : PublishedSlot before.store name slot kind c) :
    let next : Spec.State .bits32 := ⟨.code (Spec.boundScope sc d.fvarId v) tail,saved,rt⟩
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 3) = .inr next ∧
    ∃ after, atTime (returnMachine cache trap wm env) start (time + 5) = .inr after ∧
      after.store = before.store ∧
      CodeImage mod tables seed ctx source fn labels stack outer frames view rel next after := by
  obtain ⟨s⟩ := current.cacheSite call same result index
  have load := warm.load (cache := cache) (trap := trap) (wm := wm) (env := env)
    s.evaluatorAt s.setAt (s.atGuard startAt)
  refine ⟨call.hit sourceAt hit typed,?_⟩
  exact CodeImage.resumeEffect (saved := saved) (outer := outer)
    s.image s.values s.ext s.found s.cont s.final (.refl _) (val.mono s.ext)
    s.heap s.charge current.trace current.world load

end FirTalos.HostedSteps
