import FirTalos.HostedClosureAllocation

/-!
# Unary application of a fresh boxed closure

The caller creates an empty closure and supplies its argument in the first
dispatch candidate. All later candidates and the module's remaining rows
are arbitrary. The same prefix covers a direct call and an extension.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private execute_return from FirTalos.HostedReturn


namespace UnaryClosure

variable {source : Fir.Wasm.Module} {target : AdaptedModule} {spell : Name → String}
  {hosts : FirTalos.Concrete.ResolvedHosts} {store : Wasm.Store Host}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {m : AddrMap} {h : Spec.Heap .bits32}
  {f : Name} {arity makeId matchId invoke : Nat} {otherwise : Wasm.Program}
  {arg ptr : Word32} {x : Spec.Value .bits32}

def suffix : Wasm.Program := [.localGet 2, .localSet 2, .localGet 2, .ret]

def candidate (invoke : Nat) : Wasm.Program :=
  [.localGet 0,.call invoke,.localSet 2]

def dispatch (makeId matchId invoke : Nat) (otherwise : Wasm.Program) : Wasm.Program :=
  .call makeId :: .localSet 1 :: .localGet 1 :: .call matchId ::
    .iff 0 0 (candidate invoke) otherwise [] [] :: suffix

def word (v : Word32) : Wasm.Value := .i32 (UInt32.ofNat v.value)

def initialLocals (arg : Word32) : Wasm.Locals :=
  ⟨[word arg],[.i32 0,.i32 0],[]⟩

def caller (arg ptr : Word32) : Wasm.Locals := ⟨[word arg],[word ptr,.i32 0],[]⟩

def label : StructuredWasmFrame := .label 0 [] suffix

def invocation (arg ptr : Word32) (invoke : Nat) : StructuredWasmControl :=
  .running {(caller arg ptr) with values := [word arg]} [.call invoke,.localSet 2]

def packedCost (f : Name) (arity : Nat) : Nat := objectBytes (.closure f arity #[])

/-- Execution from the actual initial caller through the first matcher.
The saved argument and the new pointer occupy distinct locals. -/
theorem enter
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (makeAt : callIndex? source (.runtime (.partialApply f arity 0 #[] .object)) = some makeId)
    (matchAt : callIndex? source (.runtime (.closureMatches f arity 0)) = some matchId)
    (dispatchEq : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (trace : store.host.runtime.trace = #[])
    (rel : HeapRel (.ofModule source) h store.host.runtime.heap m)
    (shape : (f,#[]) ∈ moduleClosures source) (pos : 0 < arity) (fits : arity < UInt32.size)
    (entry : start = ⟨store,.running (initialLocals arg)
      (dispatch makeId matchId invoke otherwise),[]⟩) :
    (∃ (out : Wasm.Store Host) (ptr : Word32),
      m.Extends (m.extend h.size ptr) ∧
      out.host.closureDispatch = source.closureDispatch ∧
      out.host.closureDescriptors = source.closureDescriptors ∧
      out.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor + packedCost f arity ∧
      out.host.runtime.trace = #[] ∧ out.host.runtime.world = store.host.runtime.world ∧
      HeapRel (.ofModule source) (retireFresh h f arity #[]) out.host.runtime.heap
        (m.extend h.size ptr) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start 6 =
        .inr ⟨out,invocation arg ptr invoke,[label]⟩) ∨
    ClosureAllocationCut cache trap target.wasmModule hosts.env start store.host.runtime.world
      store.host.runtime.heap.heapCursor (packedCost f arity) := by
  have caps : Captures m #[] #[] #[] := ⟨rfl,rfl,by simp⟩
  let test := Wasm.Instruction.iff 0 0 (candidate invoke) otherwise [] []
  let machine := returnMachine cache trap target.wasmModule hosts.env
  have reached : atTime machine start 0 = .inr ⟨store,.running (initialLocals arg)
      (.call makeId :: .localSet 1 :: .localGet 1 :: .call matchId :: test :: suffix),[]⟩ :=
    congrArg Sum.inr entry
  rcases partialApply_at (cache := cache) (trap := trap) (args := [])
      (ls := initialLocals arg) adapted resolved makeAt dispatchEq descriptors trace rel shape
      caps pos fits rfl rfl rfl reached with ⟨mem,a,ext,image,val,cursor,allocated⟩ | cut
  · have matched : atTime machine start 3 = .inr ⟨replaceHeap store mem,
        .running {(caller arg a) with values := [word a]} (.call matchId :: test :: suffix),[]⟩ := by
      rw [atTime_succ,atTime_succ,allocated]
      simp [machine,returnMachine,targetStepWithTerminal,hostedAtomic,Wasm.execOne.eq_def,
        initialLocals,caller,word,Wasm.Locals.get,Wasm.Locals.set?]
    obtain ⟨out,_,_,_,_,hd,hk,cur,tr,w,remain,seen⟩ :=
      matchFreshClosure_at (cache := cache) (trap := trap) (ls := caller arg a)
        (store := replaceHeap store mem) (yes := candidate invoke) (no := otherwise) (h := h) (xs := #[]) (a := a)
        adapted resolved matchAt dispatchEq descriptors image val pos matched
    refine .inl ⟨out,a,ext,hd,hk,cur.trans cursor,tr.trans trace,w,remain,?_⟩
    rw [atTime_succ,seen]
    simp [invocation,candidate,label,returnMachine,targetStepWithTerminal,hostedAtomic,Wasm.execOne.eq_def,
      caller,word,Wasm.Locals.get]
  · exact .inr cut

/-- Both forms of application return a single object word to the
candidate's local set. Pop the label, consume the outer binding, and read
the physical result of the entry function. -/
theorem finish {v : Word32} {n : Nat} {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    (returned : atTime (returnMachine cache trap wm env) start n =
      .inr ⟨store,.running {(caller arg ptr) with values := [word v]} [.localSet 2],[label]⟩) :
    atTime (returnMachine cache trap wm env) start (n + 8) =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap,cache store⟩,.word32 v⟩) := by
  let ls : Wasm.Locals := ⟨[word arg],[word ptr,word v],[]⟩
  have bound : atTime (returnMachine cache trap wm env) start (n+4) =
      .inr ⟨store,.running ls [.localGet 2,.ret],[]⟩ := by
    rw [atTime_succ,atTime_succ,atTime_succ,atTime_succ,returned]
    simp [ls,caller,label,suffix,returnMachine,targetStepWithTerminal,hostedAtomic,
      Wasm.execOne.eq_def,Wasm.Locals.get,Wasm.Locals.set?]
  exact execute_return (c := .word32 v) bound rfl rfl

/-- The selected declaration implements a unary identity. Its index,
local declarations, and the caller's saved suffix are taken from the
actual adapted module. -/
def ReturnsArgument (wm : Wasm.Module) (invoke : Nat) : Prop :=
  wm.imports[invoke]? = none ∧
  ∃ fn, wm.funcs[invoke - wm.imports.length]? = some fn ∧
    fn.params = [.i32] ∧ fn.results = [.i32] ∧ fn.body = [.localGet 0,.ret]

theorem call_identity {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    (callee : ReturnsArgument wm invoke)
    (atCall : atTime (returnMachine cache trap wm env) start 6 =
      .inr ⟨store,invocation arg ptr invoke,[label]⟩) :
    atTime (returnMachine cache trap wm env) start 18 =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap,cache store⟩,.word32 arg⟩) := by
  obtain ⟨localCall,fn,selected,params,results,body⟩ := callee
  apply finish (n := 10) (arg := arg) (ptr := ptr)
  rw [atTime_succ,atTime_succ,atTime_succ,atTime_succ,atCall]
  simp [invocation,caller,returnMachine,targetStepWithTerminal,hostedAtomic,localCall,
    selected,body,Wasm.Function.numParams,params,results,Wasm.Function.toLocals,
    Wasm.execOne.eq_def,Wasm.Locals.get]

/-- A partial application saves the argument in a freshly allocated
closure, or exhausts memory while allocating that exact block. -/
theorem extend
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (called : callIndex? source
      (.runtime (.partialApply f arity 1 #[.tobject] .tobject)) = some invoke)
    (dispatchEq : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (trace : store.host.runtime.trace = #[])
    (rel : HeapRel (.ofModule source) h store.host.runtime.heap m)
    (shape : (f,#[.tobject]) ∈ moduleClosures source)
    (more : 1 < arity) (fits : arity < UInt32.size)
    (val : SpecObjectRel m arg x)
    (atCall : atTime (returnMachine cache trap target.wasmModule hosts.env) start 6 =
      .inr ⟨store,invocation arg ptr invoke,[label]⟩) :
    let obj := Spec.HeapObject.closure (a := .bits32) f arity #[x]
    let result := Spec.alloc h obj
    (∃ (mem : MemoryState) (a : Word32),
      m.Extends (m.extend h.size a) ∧ HeapRel (.ofModule source) result.1 mem (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) result.2 ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start 15 =
        .inl (.terminates #[] store.host.runtime.world
          ⟨⟨mem,cache (replaceHeap store mem)⟩,.word32 a⟩)) ∨
    ClosureAllocationCut cache trap target.wasmModule hosts.env start store.host.runtime.world
      store.host.runtime.heap.heapCursor (objectBytes obj) := by
  have caps : Captures m #[.tobject] #[x] #[.word32 arg] := by
    refine ⟨rfl,rfl,?_⟩
    intro i k y hk hy
    cases i with
    | zero =>
      simp at hk hy
      subst k y
      exact ⟨rfl,arg,rfl,.inl val⟩
    | succ => simp at hk
  have decode : decodePhysicalLanes 0 [.tobject] [word arg] = .ok [.word32 arg] := by
    simp [word,decodePhysicalLanes,decodePhysicalLane,AbiKind.valueType,Word32.ofUInt32_ofNat_value,
      bind,Except.bind,pure,Except.pure]
  rcases partialApply_at (ls := caller arg ptr) (frames := [label]) (rest := [.localSet 2])
      (cache := cache) (trap := trap) (args := [word arg]) adapted resolved called
      dispatchEq descriptors trace rel shape caps more fits rfl rfl decode atCall with
      ⟨mem,a,ext,image,out,_,returned⟩ | cut
  · have done := finish (arg := arg) (ptr := ptr) (v := a) returned
    refine .inl ⟨mem,a,ext,image,out,?_⟩
    simpa only [replaceHeap,clearFailure,trace] using done
  · exact .inr cut

/-- The static call at the head of the generated dispatch chain. -/
def SelectedCall (source : Fir.Wasm.Module) (wm : Wasm.Module)
    (f : Name) (arity invoke : Nat) : Prop :=
  if 1 < arity then
    callIndex? source (.runtime (.partialApply f arity 1 #[.tobject] .tobject)) = some invoke ∧
    (f,#[.tobject]) ∈ moduleClosures source
  else callIndex? source (.declaration f) = some invoke ∧ ReturnsArgument wm invoke

def result (h : Spec.Heap .bits32) (f : Name) (arity : Nat) (x : Spec.Value .bits32) :
    Spec.Heap .bits32 × Spec.Value .bits32 :=
  let retired := retireFresh h f arity #[]
  if 1 < arity then Spec.alloc retired (.closure f arity #[x]) else (retired,x)

theorem run
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (makeAt : callIndex? source (.runtime (.partialApply f arity 0 #[] .object)) = some makeId)
    (matchAt : callIndex? source (.runtime (.closureMatches f arity 0)) = some matchId)
    (called : SelectedCall source target.wasmModule f arity invoke)
    (dispatchEq : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (trace : store.host.runtime.trace = #[])
    (rel : HeapRel (.ofModule source) h store.host.runtime.heap m)
    (shape : (f,#[]) ∈ moduleClosures source) (pos : 0 < arity) (fits : arity < UInt32.size)
    (val : SpecObjectRel m arg x)
    (entry : start = ⟨store,.running (initialLocals arg)
      (dispatch makeId matchId invoke otherwise),[]⟩)
    (trap : Nat → Wasm.Store Host → HostedOutcome) (caches : List (Name × ConcreteValue)) :
    let ret := result h f arity x
    (∃ m' mem c n,
      m.Extends m' ∧ HeapRel (.ofModule source) ret.1 mem m' ∧ SpecValueRel m' c ret.2 ∧
      atTime (returnMachine (fun _ => caches) trap target.wasmModule hosts.env) start n =
        .inl (.terminates #[] store.host.runtime.world ⟨⟨mem,caches⟩,c⟩)) ∨
    (∃ bytes, ClosureAllocationCut (fun _ => caches) trap target.wasmModule hosts.env start
      store.host.runtime.world store.host.runtime.heap.heapCursor bytes ∧
      heapBytes h + bytes ≤ heapBytes ret.1) := by
  dsimp only
  rcases enter (cache := fun _ => caches) (trap := trap) adapted resolved makeAt matchAt
      dispatchEq descriptors trace rel shape pos fits entry with
      ⟨out,a,ext,hd,hk,cursor,tr,w,remain,atCall⟩ | cut
  · unfold SelectedCall at called
    by_cases more : 1 < arity
    · rw [ite_eq_left more] at called
      rcases extend adapted resolved called.1 hd hk tr remain called.2 more fits (val.mono ext)
          atCall with ⟨mem,v,ext',image,next,done⟩ | failure
      · rw [w] at done
        simp only [result,more,↓reduceIte]
        exact .inl ⟨_,mem,_,15,ext.trans ext',image,next,done⟩
      · rw [w,cursor] at failure
        obtain ⟨e,cut,classify,live,stop,short⟩ := failure
        refine .inr ⟨packedCost f arity + objectBytes (.closure f arity #[x]),
          ⟨e,cut,classify,live,stop,by rwa [← Nat.add_assoc]⟩,?_⟩
        simp only [result,more,↓reduceIte,heapBytes_alloc,retireFresh_bytes,packedCost,
          Nat.add_assoc,Nat.le_refl]
    · rw [ite_eq_right more] at called
      have done := call_identity called.2 atCall
      rw [tr,w] at done
      simp only [result,more,↓reduceIte]
      exact .inl ⟨_,_,_,18,ext,remain,(val.mono ext).toValueRel,done⟩
  · refine .inr ⟨packedCost f arity,cut,?_⟩
    unfold result
    dsimp only
    split <;> simp [heapBytes_alloc,retireFresh_bytes,packedCost]

end UnaryClosure
end FirTalos.HostedSteps
