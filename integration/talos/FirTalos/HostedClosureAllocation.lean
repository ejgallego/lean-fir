import FirTalos.HostedClosureExhaustion
import Fir.Compiler.HeapClosureCall

/-!
# Partial applications from arbitrary related heaps

The heap relation does not bound the caller's initial cursor by the source
allocation charge. Split on actual available space. Use the charge only to
exclude an observed failure when the caller supplies headroom.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open private representedKind from FirTalos.ConcreteResolver
open private count_cases from Fir.Compiler.HeapClosureCall

variable {m : AddrMap} {h : Spec.Heap .bits32} {f : Name} {arity fixed : Nat}
  {ks : Array AbiKind} {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue}
  {source : Fir.Wasm.Module} {target : AdaptedModule} {spell : Name → String}
  {hosts : FirTalos.Concrete.ResolvedHosts} {store : Wasm.Store Host}
  {args : List Wasm.Value} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome}
  {ls : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
  {start : StructuredWasmState Host} {callId n : Nat} {kind : AbiKind}

/-- The cut and the finite exhaustion run refer to the same invocation. -/
def ClosureAllocationCut (cache : CacheProjection)
    (trap : Nat → Wasm.Store Host → HostedOutcome) (wm : Wasm.Module)
    (env : Wasm.HostEnv Host) (start : StructuredWasmState Host)
    (world : Nat) (cursor : Nat) (bytes : Nat) : Prop :=
  ∃ (e : ExhaustionWitness)
    (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) wm env start e.stepIndex),
    classifyHeapTrap (viewEvents id) trap e.stepIndex cut.trapStore =
      .exhausted #[] world e ∧
    atTime (returnMachine cache trap wm env) start e.stepIndex = .inr cut.state ∧
    atTime (returnMachine cache trap wm env) start (e.stepIndex+1) =
      .inl (.exhausted #[] world e) ∧
    wordModulus < cursor + bytes

theorem partialApply_at
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (called : callIndex? source (.runtime (.partialApply f arity fixed ks kind)) = some callId)
    (dispatch : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (trace : store.host.runtime.trace = #[])
    (rel : HeapRel (.ofModule source) h store.host.runtime.heap m)
    (shape : (f,ks) ∈ moduleClosures source)
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size)
    (fixedEq : fixed = ks.size) (count : args.length = ks.size)
    (decoded : decodePhysicalLanes 0 ks.toList args = .ok lanes.toList)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start n =
      .inr ⟨store,.running {ls with values := args.reverse ++ ls.values}
        (.call callId :: rest),frames⟩) :
    let obj := Spec.HeapObject.closure (a := .bits32) f arity xs
    let result := Spec.alloc h obj
    (∃ mem a, m.Extends (m.extend h.size a) ∧
      HeapRel (.ofModule source) result.1 mem (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) result.2 ∧
      mem.heapCursor = store.host.runtime.heap.heapCursor + objectBytes obj ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (n+1) =
        .inr ⟨replaceHeap store mem,
          .running {ls with values := .i32 (UInt32.ofNat a.value) :: ls.values} rest,frames⟩) ∨
    ClosureAllocationCut cache trap target.wasmModule hosts.env start store.host.runtime.world
      store.host.runtime.heap.heapCursor (objectBytes obj) := by
  dsimp only
  by_cases room : store.host.runtime.heap.heapCursor +
      (ClosureLayout.ofCaptures ks).allocationBytes ≤ wordModulus
  · have keys := (mem_moduleClosures.mp shape).2
    obtain ⟨mem,a,alloc⟩ := rel.closure_room caps lt fits keys room
    obtain ⟨ext,image,val,cursor⟩ := rel.alloc_closure caps lt fits keys alloc
    refine .inl ⟨mem,a,ext,image,val,cursor,?_⟩
    have selected : hostFn? (.partialApply f arity fixed ks kind) =
        some (partialApplyFn f arity fixed ks kind) := by
      simp [hostFn?, representedKind]
    have invoke : (partialApplyFn f arity fixed ks kind).invoke store args =
        .Return [.i32 (UInt32.ofNat a.value)] (replaceHeap store mem) := by
      simp only [ClosureTables.ofModule] at alloc
      simp [partialApplyFn, partialApplyStep, clearFailure, replaceHeap, dispatch,
        descriptors, fixedEq, count, decoded, alloc]
    rw [atTime_succ,reached]
    exact (return_step hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) adapted resolved called selected
      (by simp [RuntimeOp.signature,count]) rfl invoke ls ls.values rest frames).2 n
  · have lack : wordModulus - store.host.runtime.heap.heapCursor <
        (ClosureLayout.ofCaptures ks).allocationBytes := by
      have pos : 0 < (ClosureLayout.ofCaptures ks).allocationBytes :=
        Nat.lt_of_lt_of_le (by simp [headerBytes]) (align8_ge (headerBytes + captureSlotBytes * ks.size))
      omega
    obtain ⟨w,cut,idx,classified,live,stopped,_⟩ :=
      partialApply_exhaustion adapted resolved called dispatch descriptors rel shape caps lt
        fits fixedEq count decoded lack reached
    rw [trace] at classified stopped
    cases idx
    refine .inr ⟨w,cut,classified,live,stopped,?_⟩
    rw [objectBytes_closure _ _ _ ks caps.count]
    exact Nat.lt_of_not_ge room

/-- An allocation put in the last slot, then consumed exclusively.
The source retains the retired cell when measuring total allocation. -/
def retireFresh (h : Spec.Heap .bits32) (f : Name) (arity : Nat)
    (xs : Array (Spec.Value .bits32)) : Spec.Heap .bits32 :=
  h.push {object := .closure f arity xs, live := false, rc := 0}

theorem retireFresh_bytes :
    heapBytes (retireFresh h f arity xs) = heapBytes h + objectBytes (.closure f arity xs) := by
  simp [retireFresh, heapBytes]

/-- A freshly packed closure can be decoded and consumed using the live
header alone. In particular this case does not need a premise about the
contents of the rest of the heap, or a bound on the total heap charge. -/
theorem takeFreshClosure {tables : ClosureTables} {mem : MemoryState} {a : Word32}
    (rel : HeapRel tables (Spec.alloc h (.closure f arity xs)).1 mem m)
    (val : SpecValueRel m (.word32 a) (Spec.alloc h (.closure f arity xs)).2)
    (lt : xs.size < arity) :
    ∃ next kinds fields,
      closureMatches mem tables.dispatch tables.descriptors a f arity xs.size = .ok 1 ∧
      takeClosureApplication mem tables.dispatch tables.descriptors a =
        .ok (next,⟨a,f,arity,kinds,fields⟩) ∧
      next.heapCursor = mem.heapCursor ∧
      HeapRel tables (retireFresh h f arity xs) next m ∧ Captures m kinds xs fields := by
  let c : Spec.HeapCell .bits32 := {object := .closure f arity xs}
  have live : Spec.live (h.push c) h.size = .ok c :=
    spec_live_iff.mpr ⟨by simp, rfl⟩
  obtain ⟨md,view⟩ := rel.read_closure val live (f := f) rfl lt
  obtain ⟨lanes,read,caps⟩ := view.snapshot
  obtain ⟨t,deleted,cursor,image⟩ := rel.delete val live
  have one : md.header.persistent = false ∧ md.header.refCount = 1 := by
    rcases count_cases view.rc rfl with ⟨p,_⟩ | ⟨hp,_,⟨_,one⟩ | ⟨ex,_⟩⟩
    · contradiction
    · exact ⟨hp,one⟩
    · contradiction
  refine ⟨t,_,_,by simpa using view.matches f arity xs.size,?_,cursor,?_,caps⟩
  · simp [takeClosureApplication, view.read, read, view.function, view.total, one.1, one.2,
      deleted, bind, Except.bind, pure, Except.pure]
  · change HeapRel tables ((h.push c).setIfInBounds h.size {c with live := false,rc := 0}) t m
      at image
    have retired : (h.push c).setIfInBounds h.size {c with live := false,rc := 0} =
        retireFresh h f arity xs := by
      apply Array.ext_getElem?
      intro i
      by_cases eq : i = h.size
      · subst i
        simp [retireFresh, c]
      · simp [retireFresh, eq, Ne.symm eq, Array.getElem?_push]
    rw [retired] at image
    exact image

/-- The test of a fresh closure is justified: it is live in the source heap after the allocation, and it is exclusive.
The captures are older, so none of them is the closure itself. -/
theorem matchFreshClosure_fine {a : Word32}
    (idle : store.host.closureRemaining = 0)
    (dispatch : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (val : SpecValueRel m (.word32 a) (Spec.alloc h (.closure f arity xs)).2)
    (lt : xs.size < arity) (older : ∀ v ∈ xs.toList, v.loc? ≠ some h.size)
    (g : Name) (n k : Nat) :
    Fine (.ofModule source) (Spec.alloc h (.closure f arity xs)).1 m store [objectArg a]
      (.closureMatches g n k) := by
  let c : Spec.HeapCell .bits32 := {object := .closure f arity xs}
  have live : Spec.live (h.push c) h.size = .ok c := spec_live_iff.mpr ⟨by simp, rfl⟩
  exact ⟨idle,dispatch,descriptors,a,h.size,c,f,arity,xs,rfl,val,live,rfl,lt,older,_,rfl⟩

/-- The matcher invokes the concrete host and selects its true branch.
This establishes the snapshot, the post-transfer heap and the saved label
from the location and value relation returned by the allocation. -/
theorem matchFreshClosure_at {a : Word32} {yes no : Wasm.Program}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (called : callIndex? source (.runtime (.closureMatches f arity xs.size)) = some callId)
    (dispatch : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (rel : HeapRel (.ofModule source) (Spec.alloc h (.closure f arity xs)).1
      store.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) (Spec.alloc h (.closure f arity xs)).2)
    (lt : xs.size < arity)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start n =
      .inr ⟨store,.running {ls with values := .i32 (UInt32.ofNat a.value) :: ls.values}
        (.call callId :: .iff 0 0 yes no [] [] :: rest),frames⟩) :
    ∃ (out : Wasm.Store Host) (ks : Array AbiKind) (fields : Array LaneValue),
      Captures m ks xs fields ∧
      out.host.closureApplication? = some ⟨a,f,arity,ks,fields⟩ ∧
      out.host.closureDispatch = source.closureDispatch ∧
      out.host.closureDescriptors = source.closureDescriptors ∧
      out.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor ∧
      out.host.runtime.trace = store.host.runtime.trace ∧
      out.host.runtime.world = store.host.runtime.world ∧
      HeapRel (.ofModule source) (retireFresh h f arity xs) out.host.runtime.heap m ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (n+2) =
        .inr ⟨out,.running ls yes,.label 0 ls.values rest :: frames⟩ := by
  obtain ⟨mem,ks,fields,matched,taken,cursor,image,caps⟩ := takeFreshClosure rel val lt
  let next := replaceHeap store mem
  let out := {next with host := {next.host with
    closureApplication? := some ⟨a,f,arity,ks,fields⟩}}
  refine ⟨out,ks,fields,caps,rfl,dispatch,descriptors,cursor,rfl,rfl,image,?_⟩
  have invoke : (closureMatchesFn f arity xs.size).invoke store [.i32 (UInt32.ofNat a.value)] =
      .Return [.i32 1] out := by
    simp only [ClosureTables.ofModule] at matched taken
    rw [← dispatch, ← descriptors] at matched taken
    simp only [closureMatchesFn,closureMatchesStep,clearFailure,Word32.ofUInt32_ofNat_value,
      matched,taken]
    rfl
  have step := (return_step hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) adapted resolved called rfl rfl rfl invoke ls
      ls.values (.iff 0 0 yes no [] [] :: rest) frames).2 n
  have atIf : atTime (returnMachine cache trap target.wasmModule hosts.env) start (n+1) =
      .inr ⟨out,.running {ls with values := .i32 1 :: ls.values}
        (.iff 0 0 yes no [] [] :: rest),frames⟩ := by
    rw [atTime_succ,reached]
    exact step
  rw [atTime_succ,atIf]
  rfl

end FirTalos.HostedSteps
