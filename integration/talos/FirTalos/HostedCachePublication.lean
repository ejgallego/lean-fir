module

public import FirTalos.HostedCachePersist
public import FirTalos.HostedCacheResume

/-!
# Publishing and binding an arbitrary lazy initializer result

An initializer may allocate a new object graph, extend the address map,
invoke hosts and evaluate other constants. Its induction result ends at
the cache frame. Persistence, publication and resuming the caller below
that frame are established here.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module}
  {env : Wasm.HostEnv Host} {time slot n : Nat} {name entry : Name}
  {rt : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ImpureType} {kind : AbiKind}
  {saved : List (Spec.Frame .bits32)} {v : Spec.Value .bits32}
  {c : ConcreteValue} {store : Wasm.Store Host} {ls : Wasm.Locals}
  {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {rel : E → Observed → Prop}


open Fir.Compiler.Primitives

variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {spell : Name → String} {body : Spec.Code} {persisted : Spec.Heap .bits32}
  {s : CacheSite mod tables seed ctx source fn labels stack outer frames sc d tail rt
    before name slot kind}
  {am : AddrMap} {h : Spec.Heap .bits32}

/-- Supported result lanes, independent of how the initializer produced
them. The object case covers addresses, tagged immediates and erased zero. -/
inductive CachePayload (am : AddrMap) : AbiKind → ConcreteValue → Spec.Value .bits32 → Prop
  | scalar {v : Spec.ScalarValue .bits32} {c : ConcreteValue}
      (value : SpecValueRel am c (.scalar v)) :
      CachePayload am (scalarKind v.type).abiKind c (.scalar v)
  | object {v : Spec.Value .bits32} {a : Word32} {k : AbiKind}
      (obj : k.isObjectLike = true) (value : SpecObjectRel am a v) :
      CachePayload am k (.word32 a) v

theorem CachePayload.related (p : CachePayload am kind c v) : SpecValueRel am c v := by
  cases p with
  | scalar rel => exact rel
  | object _ rel => exact rel.toValueRel

theorem CachePayload.write (p : CachePayload am kind c v)
    (heap : HeapRel tables h store.host.runtime.heap am)
    (charge : WithinCharge store.host.runtime.heap h)
    (descriptors : store.host.closureDescriptors = tables.descriptors)
    (persist : Spec.persistAt h.size h v = .ok persisted)
    (found : store.host.runtime.globals.find? name = some {name,kind,value? := none})
    (ready : store.host.failure? = none) :
    ∃ out,
      cacheSetStep name kind store [physicalOfLane c.toLaneValue] =
        .Return [physicalOfLane c.toLaneValue] out ∧
      HeapRel tables persisted out.host.runtime.heap am ∧
      WithinCharge out.host.runtime.heap persisted ∧
      out.host.runtime.globals.read name kind = .ok c.toLaneValue ∧
      out.globals = store.globals ∧ out.host.runtime.world = store.host.runtime.world ∧
      out.host.runtime.trace = store.host.runtime.trace ∧ out.host.failure? = none := by
  cases p with
  | scalar value =>
    have eq : h = persisted := by simpa [Spec.persistAt] using persist
    subst persisted
    obtain ⟨lane,scalar⟩ := scalarCacheLane value
    obtain ⟨after,op,read,mem,world,trace,healthy,globals,_⟩ :=
      cacheSetStep_scalar found scalar lane ready
    exact ⟨after,op,mem.symm ▸ heap,mem.symm ▸ charge,read,globals,world,trace,healthy⟩
  | @object _ a _ obj related =>
    have compatible : kind.valueType = (ConcreteValue.word32 a).toLaneValue.valueType := by
      cases kind <;> first | rfl | contradiction
    obtain ⟨after,op,image,budget,read,globals,world,trace,healthy,_⟩ :=
      cacheSetStep_persistedObject_of_slot obj heap charge descriptors related
        (decodePhysicalLane_physicalOfConcreteValue compatible) persist found rfl
    exact ⟨after,op,image,budget,read,globals,world,trace,healthy⟩

/-- Postcondition of running the initializer up to the caller's cache
import. The current map and store may differ from those on entry. -/
structure CacheReturn (s : CacheSite mod tables seed ctx source fn labels stack outer frames
    sc d tail rt before name slot kind)
    (view : Array ConcreteExternalEvent → Array E) (rel : E → Observed → Prop)
    (ty : ImpureType) (saved : List (Spec.Frame .bits32)) (entry : Name)
    (input : SourceInput) (oracle : Spec.ExternalOracle .bits32)
    (machine : Nat → StructuredWasmState Host →
      Sum HostedOutcome (StructuredWasmState Host)) (start : StructuredWasmState Host)
    (srcStart tgtStart : Nat) where
  sourceTime : Nat
  time : Nat
  runtime : Spec.Runtime .bits32
  store : Wasm.Store Host
  am : AddrMap
  value : Spec.Value .bits32
  concrete : ConcreteValue
  persisted : Spec.Heap .bits32
  sourceLater : srcStart ≤ sourceTime
  later : tgtStart ≤ time
  sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
    (Spec.start mod entry input.args input.rt) sourceTime =
      .inr ⟨.ret value,.cache name :: .bind sc d.fvarId ty tail :: saved,runtime⟩
  targetAt : atTime machine start time =
    .inr ⟨store,.running {s.ls with values := physicalOfLane concrete.toLaneValue :: s.ls.values}
      s.continuation,s.guardLabel :: frames⟩
  ext : s.am.Extends am
  heap : HeapRel tables runtime.heap store.host.runtime.heap am
  charge : WithinCharge store.host.runtime.heap runtime.heap
  trace : TraceRel rel (view store.host.runtime.trace) (publicObservedTrace mod runtime.trace)
  world : store.host.runtime.world = runtime.world
  payload : CachePayload am kind concrete value
  typed : Spec.checkedValue value ty = .ok value
  whole : Spec.deepLive runtime.heap.size runtime.heap value = true
  persist : Spec.persistAt runtime.heap.size runtime.heap value = .ok persisted
  cold : EmptySlot store name slot kind
  descriptors : store.host.closureDescriptors = tables.descriptors

/-- Resume a general initializer through the two source administration
steps, the cache import, the two physical writes and the local assignment. -/
theorem CacheReturn.resume {k j : Nat}
    (r : CacheReturn s view rel ty saved entry input oracle
      (returnMachine cache trap target.wasmModule hosts.env) start k j)
    (call : GeneralLazyCall mod name d decl ty)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts) :
    ∃ (next : Spec.Runtime .bits32) (after : StructuredWasmState Host),
      let src : Spec.State .bits32 :=
        ⟨.code (Spec.boundScope sc d.fvarId r.value) tail,saved,next⟩
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (r.sourceTime + 2) = .inr src ∧
      next.globals.lookup name = some r.value ∧ next.heap = r.persisted ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env)
        start (r.time + 7) = .inr after ∧
      PublishedSlot after.store name slot kind r.concrete ∧
      CodeImage mod tables seed ctx source fn labels stack outer frames view rel src after := by
  obtain ⟨next,cached,shape,lookup,tr,w⟩ :=
    cache_of_persist (rt := r.runtime) (name := name) r.whole r.persist
  have sourceDone := (call.missResume r.sourceAt cached r.typed).2
  obtain ⟨post,op,heap,charge,read,globals,world,trace,ready⟩ :=
    r.payload.write r.heap r.charge r.descriptors r.persist r.cold.empty r.cold.healthy
  obtain ⟨_,cell⟩ := r.cold.value
  obtain ⟨published,done⟩ := s.publishResult adapted resolved op read ready globals
    cell r.cold.flag r.targetAt
  let out := writeWasmGlobal (writeWasmGlobal post (2 * slot + 1)
    (physicalOfLane r.concrete.toLaneValue)) (2 * slot) (.i32 1)
  have tr' : TraceRel rel (view out.host.runtime.trace) (publicObservedTrace mod next.trace) := by
    change TraceRel rel (view post.host.runtime.trace) _
    rw [trace,tr]
    exact r.trace
  have w' : out.host.runtime.world = next.world := world.trans (r.world.trans w.symm)
  obtain ⟨after,atEnd,eq,image⟩ :=
    CodeImage.resumeEffect (saved := saved) (outer := outer) (store := out)
      s.image s.values s.ext s.found s.cont s.final r.ext
      r.payload.related (shape.symm ▸ heap) (shape.symm ▸ charge) tr' w' done
  exact ⟨next,after,sourceDone,lookup,shape,atEnd,eq.symm ▸ published, image⟩

end FirTalos.HostedSteps
