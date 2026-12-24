import FirTalos.HostedCacheBinding
import FirTalos.HostedCacheImage
import FirTalos.HostedCacheStep
import Fir.Compiler.EmptyStart

/-!
# Advancing local lazy calls through successful cache reads and publications

Physical globals and the host table are separate. A miss first evaluates
the declaration under the cache label, writes the host table with the
resolved import, then writes the value and flag globals. A hit only reads.
The caller can therefore reuse the resulting slot at the next code image.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private concreteOfScalar scalar_related from Fir.Compiler.EmptyStart

variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {event : ConcreteExternalEvent → Observed → Prop}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module}
  {env : Wasm.HostEnv Host} {time slot count n : Nat} {name evaluator entry : Name}
  {kind : AbiKind} {rt : Spec.Runtime .bits32} {sc : Spec.Scope .bits32}
  {tail body : Spec.Code} {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ScalarType}
  {saved : List (Spec.Frame .bits32)} {s : Spec.ScalarValue .bits32}
  {c : ConcreteValue} {store : Wasm.Store Host} {spell : Name → String}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- Both tables after the publication of a scalar result. -/
structure PublishedSlot (store : Wasm.Store Host) (name : Name) (slot : Nat)
    (kind : AbiKind) (c : ConcreteValue) : Prop where
  flag : store.globals.globals[2 * slot]? = some (.i32 1)
  value : store.globals.globals[2 * slot + 1]? = some (physicalOfLane c.toLaneValue)
  read : store.host.runtime.globals.read name kind = .ok c.toLaneValue
  healthy : store.host.failure? = none

structure EmptySlot (store : Wasm.Store Host) (name : Name) (slot : Nat)
    (kind : AbiKind) : Prop where
  flag : store.globals.globals[2 * slot]? = some (.i32 0)
  value : ∃ v, store.globals.globals[2 * slot + 1]? = some v
  empty : store.host.runtime.globals.find? name = some {name,kind,value? := none}
  healthy : store.host.failure? = none

theorem PublishedSlot.load (slotImage : PublishedSlot store name slot kind c) :
    CacheLoad cache trap wm env source name evaluator slot kind store store c 4 := by
  intro evalId setId _ _ initial t ls rest stack reached
  exact cachedLoad_hit_result (isAtomic := hostedAtomic)
    (fun s => s.host.runtime.trace) (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
    wm env (fun _ => rfl) (slot := slot) (evaluatorId := evalId) (cacheSetId := setId)
    (rest := rest) slotImage.flag slotImage.value reached

abbrev missCost (count : Nat) := 1 + 2 * count + 3 + 8

theorem CacheEvaluator.publish
    (row : CacheEvaluator source evaluator body)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code {result := some (.scalar ty)} body,saved,rt⟩)
    (returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + count + 1) =
        .inr ⟨.ret (.scalar s),saved,rt⟩)
    (type : s.type = ty)
    (related : SpecValueRel seed c (.scalar s))
    (cold : EmptySlot store name slot (scalarKind ty).abiKind)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome) :
    ∃ out, CacheLoad cache trap target.wasmModule hosts.env source name evaluator slot
        (scalarKind ty).abiKind store out c (missCost count) ∧
      PublishedSlot out name slot (scalarKind ty).abiKind c ∧
      out.host.runtime.heap = store.host.runtime.heap ∧
      out.host.runtime.trace = store.host.runtime.trace ∧
      out.host.runtime.world = store.host.runtime.world := by
  subst ty
  obtain ⟨lane,scalar⟩ := scalarCacheLane related
  obtain ⟨after,op,read,heap,world,trace,healthy,globals,_⟩ :=
    cacheSetStep_scalar (value := c) cold.empty scalar lane cold.healthy
  obtain ⟨old,atValue⟩ := cold.value
  let valueStore := writeWasmGlobal after (2 * slot + 1) (physicalOfLane c.toLaneValue)
  let out := writeWasmGlobal valueStore (2 * slot) (.i32 1)
  refine ⟨out,?_,⟨?_,?_,read,healthy⟩,heap,trace,world⟩
  · intro evalId setId evalAt setAt initial t ls rest stack reached
    rw [missCost, ← Nat.add_assoc]
    refine cachedLoad_miss_result (isAtomic := hostedAtomic)
      (fun s => s.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) adapted resolved
      (fun _ => rfl) (fun _ => rfl) rfl (slot := slot) (evaluatorId := evalId)
      (count := count) (rest := rest) cold.flag atValue setAt rfl op reached ?_
    intro t' whole caller tail frames' initialStore atCall
    exact row.invoke adapted evalAt chain evidence sourceAt returned related
      (cache := cache) (trap := trap) atCall
  · apply writeWasmGlobal_get_self (old := .i32 0)
    unfold valueStore
    rw [writeWasmGlobal_get_ne (by omega), globals]
    exact cold.flag
  · unfold out
    rw [writeWasmGlobal_get_ne (by omega)]
    exact writeWasmGlobal_get_self (old := old) (by rw [globals]; exact atValue)

/-- A warm slot takes three source steps and five target steps through
the caller's local assignment, with unchanged source and target stores. -/
theorem CodeImage.advanceCacheHit
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames id event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (startAt : atTime (returnMachine cache trap wm env) start time = .inr before)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),saved,rt⟩)
    (call : LazyCall mod name d decl ty) (same : ctx.program = mod.program)
    (result : effectiveDeclarationResultKind? decl = some (scalarKind ty).abiKind)
    (index : ctx.cachedDeclarations.findIdx? (· == name) = some slot)
    (hit : rt.globals.lookup name = some (.scalar s)) (type : s.type = ty)
    (val : SpecValueRel seed c (.scalar s))
    (warm : PublishedSlot before.store name slot (scalarKind ty).abiKind c) :
    let next : Spec.State .bits32 := ⟨.code (Spec.boundScope sc d.fvarId (.scalar s)) tail,saved,rt⟩
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 3) = .inr next ∧
    ∃ after, atTime (returnMachine cache trap wm env) start (time + 5) = .inr after ∧
      after.store = before.store ∧
      CodeImage mod tables seed ctx source fn labels stack outer frames id event next after := by
  exact ⟨call.hit sourceAt hit type, current.resumeCachedCall (next := rt) startAt
    call same result index warm.load val rfl rfl rfl rfl rfl rfl⟩

/-- A cold slot evaluates and publishes before control reaches the
continuation. Both the new source lookup and the physical slot are
available for subsequent reads. -/
theorem CodeImage.advanceCacheMiss
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames id event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (startAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),saved,rt⟩)
    (call : LazyCall mod name d decl ty) (same : ctx.program = mod.program)
    (result : effectiveDeclarationResultKind? decl = some (scalarKind ty).abiKind)
    (index : ctx.cachedDeclarations.findIdx? (· == name) = some slot)
    (code : decl.value = .code body) (chain : ScalarBody body count)
    (row : CacheEvaluator source name body)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (miss : rt.globals.lookup name = none)
    (cold : EmptySlot before.store name slot (scalarKind ty).abiKind) :
    ∃ (s : Spec.ScalarValue .bits32) (c : ConcreteValue) (after : StructuredWasmState Host), s.type = ty ∧ SpecValueRel seed c (.scalar s) ∧
      let next : Spec.State .bits32 :=
        ⟨.code (Spec.boundScope sc d.fvarId (.scalar s)) tail,saved,cacheScalar rt name s⟩
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+2+count+3) = .inr next ∧
      next.rt.globals.lookup name = some (.scalar s) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
          (time + missCost count + 1) = .inr after ∧
      PublishedSlot after.store name slot (scalarKind ty).abiKind c ∧
      CodeImage mod tables seed ctx source fn labels stack outer frames id event next after := by
  obtain ⟨entered,v,type,returned,bound⟩ := call.miss code chain evidence sourceAt miss
  have val : SpecValueRel seed (concreteOfScalar v) (.scalar v) := by
    have ext : AddrMap.empty.Extends seed := by intro i a h; cases h
    exact (scalar_related v).mono ext
  obtain ⟨out,load,published,heap,trace,world⟩ :=
    row.publish adapted resolved chain evidence entered returned type val cold cache trap
  obtain ⟨after,done,storeEq,related⟩ := current.resumeCachedCall
    (next := cacheScalar rt name v) startAt call same result index load val
    heap trace world rfl rfl rfl
  exact ⟨v,_,after,type,val,bound,by simp [cacheScalar],done,storeEq.symm ▸ published,related⟩

end FirTalos.HostedSteps
