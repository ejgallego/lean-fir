import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.HostedAgrees
import FirTalos.Binary.HostedWrite
import FirTalos.Binary.HostedDelete
import FirTalos.Binary.HostedDecrement
import FirTalos.Binary.LinkerAllocBlock
import FirTalos.Binary.LinkerAllocCtor
import FirTalos.Binary.LinkerPartialApply
import FirTalos.Binary.LinkerBox
import FirTalos.Binary.LinkerLiteral

/-!
# Unified concrete store relation `HostedStoreRel` for the linked binary

Defines ONE concrete store relation `HostedStoreRel` between a hosted store
`a : Wasm.Store Host` and a linked resident store `b : Wasm.Store Unit`, and
proves that this single relation simultaneously satisfies EVERY store interface
consumed by the Layer 3 linking proof:

- `hostedStoreRel_reading` (`Reading`, for all linked reads: `getTag`, `isShared`,
  `objectProj`, `usizeProj`, `scalarProj`, `unbox`, etc.);
- `hostedStoreRel_writing` (`Writing`, for all live-object mutations, `inc`,
  `delete`, and recursive `dec`);
- `hostedStoreRel_allocating` and `hostedStoreRel_allocating_observer`
  (`Allocating`, for all 4 allocating helper families: `allocCtor`, `partialApply`,
  `box`, and `literal`);
- `hostedStoreRel_globalGet` and `hostedStoreRel_globalSet` (`Linked.globalGet`
  and `Linked.globalSet`);
- `hostedStoreRel_observerView` (`ObserverView`, plugging directly into
  `HostedAgrees.hostedAgrees` and `Linked.hosted_runs`);
- `hostedStoreRel_initial`, `hostedStoreRel_nonempty`, and
  `hostedStoreRel_reportImage_nonempty` (initial-store construction and closed
  0-hypothesis non-vacuity witnesses).
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.Resident.Reuse
open FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction oomFrontierMark recycleName recycleFunction)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open private deleteWrapper decrementWrapper from Fir.Wasm.Emit.ResidentRelease

/-! ## 1. Private-range congruence and `HostedStoreRel` -/

/-- A private-range / report-area invariant `lowInv` depends only on bytes in
`[heapBase, start)` (plus the hosted event trace). -/
def LowCongr (start : Nat)
    (lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop) : Prop :=
  ∀ m₁ m₂ tr,
    (∀ x, heapBase ≤ x → x < start → m₂ x = m₁ x) →
    lowInv m₁ tr → lowInv m₂ tr

/-- `ReportImage n observe` satisfies `LowCongr start` whenever the report area
lies inside `[heapBase, start)` and `start ≤ UInt32.size`. -/
theorem reportImage_lowCongr {n : Wasm.Module} {observe : ConcreteExternalEvent → Option Observed}
    {start : Nat}
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size) :
    LowCongr start (ReportImage n observe) :=
  fun _ _ _ hSame hRep => hRep.frame hLow hHigh hFits hSame

/-- Unified concrete store relation between a hosted store `a : Store Host` and
a linked resident store `b : Store Unit`. -/
structure HostedStoreRel (n : Wasm.Module) (T : Table) (start g world0 : Nat)
    (dispatch : ClosureDispatchTable) (descriptors : ClosureDescriptorTable)
    (lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop)
    (a : Store Host) (b : Store Unit) : Prop where
  store : StoreView start g a b
  startBase : heapBase ≤ start
  startLe : start ≤ a.host.runtime.heap.heapCursor
  releasedAbove : ∀ blk ∈ a.host.runtime.heap.released, start ≤ blk.address.value
  frontier : a.host.runtime.heap.FrontierInvariant
  pageAlign : a.host.runtime.heap.memory.size % wasmPageBytes = 0
  zeroTail : ZeroTail b
  cap : b.mem.pages ≤ b.memoryCap n 0
  globals : ∀ i v, a.globals.globals[i]? = some v → b.globals.globals[T.global i]? = some v
  world : a.host.runtime.world = world0
  low : lowInv b.mem.bytes a.host.runtime.trace
  dispatchEq : a.host.closureDispatch = dispatch
  descriptorsEq : a.host.closureDescriptors = descriptors
  noFailure : a.host.failure? = none

/-! ## 2. `Reading`, `Writing`, `Allocating`, `Linked` globals, and `ObserverView` -/

theorem hostedStoreRel_clear {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv (clearFailure a) b where
  store := ⟨rel.store.memory, rel.store.lists, rel.store.frontier⟩
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  globals := rel.globals
  world := rel.world
  low := rel.low
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rfl

theorem hostedExhausted_not_refused (a : Store Host) : ¬ HostedExhausted (refused a) := by
  intro h
  rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;>
    simp [refused, ConcreteError.toTrap] at hEq

/-- `HostedStoreRel` satisfies `Reading` with `ends := HostedExhausted`. -/
theorem hostedStoreRel_reading {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} :
    Reading (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      HostedExhausted start g where
  store rel := rel.store
  clear rel := hostedStoreRel_clear rel
  refusal := hostedExhausted_not_refused

/-- `HostedStoreRel` satisfies `Writing` with `ends := HostedExhausted`. -/
theorem hostedStoreRel_writing {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    (hStartBase : heapBase ≤ start)
    (hLowCongr : LowCongr start lowInv) :
    Writing (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      HostedExhausted start g where
  store rel := rel.store
  clear rel := hostedStoreRel_clear rel
  refusal := hostedExhausted_not_refused
  base := hStartBase
  replace {a b s' mem} rel quiet view' := by
    obtain ⟨t, _, mirrors'⟩ := view'.memory
    refine {
      store := view'
      startBase := rel.startBase
      startLe := by show start ≤ s'.heapCursor; rw [quiet.cursor]; exact rel.startLe
      releasedAbove := fun r hr => (quiet.released r hr).elim (rel.releasedAbove r) id
      frontier := quiet.frontier rel.frontier mirrors' rel.startLe
        (fun r hr => (view'.lists.dead r hr).limit)
      pageAlign := by show s'.memory.size % wasmPageBytes = 0; rw [quiet.size]; exact rel.pageAlign
      zeroTail := fun x hOut => by
        have hOutB : b.mem.pages * wasmPageBytes ≤ x := by
          simpa only [quiet.keeps.pages] using hOut
        have hGeBase : heapBase ≤ x := by
          obtain ⟨u, sameU, mirrorsU⟩ := rel.store.memory
          have hCurIn := mirrorsU.frontier.cursorInBounds
          rw [mirrorsU.cursor, sameU.size_eq] at hCurIn
          exact Nat.le_trans (Nat.le_trans rel.startBase rel.startLe) (Nat.le_trans hCurIn hOutB)
        exact (quiet.keeps.other x hGeBase (.inr hOutB)).trans (rel.zeroTail x hOutB)
      cap := by
        show mem.pages ≤ b.memoryCap n 0
        rw [quiet.keeps.pages]
        exact rel.cap
      globals := rel.globals
      world := rel.world
      low := hLowCongr b.mem.bytes mem.bytes a.host.runtime.trace
        (fun x hLo hHi => quiet.keeps.other x hLo (.inl hHi)) rel.low
      dispatchEq := rel.dispatchEq
      descriptorsEq := rel.descriptorsEq
      noFailure := rfl
    }

/-- `HostedStoreRel` satisfies `Allocating` with `ends := HostedExhausted` for
any observer view/full predicate whose OOM clause holds on `HostedStoreRel`. -/
theorem hostedStoreRel_allocating {V : Type} {n : Wasm.Module} {T : Table}
    {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    (hStartBase : heapBase ≤ start)
    (hLowCongr : LowCongr start lowInv)
    (hGlobalNotFrontier : ∀ i, T.global i ≠ g)
    (hOom : ∀ {a b},
      HostedStoreRel n T start g world0 dispatch descriptors lowInv a b →
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b) :
    Allocating n (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted start g where
  store rel := rel.store
  startBase := hStartBase
  startLe rel := rel.startLe
  releasedAbove rel := rel.releasedAbove
  frontier rel := rel.frontier
  pageAlign rel := rel.pageAlign
  zeroTail rel := rel.zeroTail
  cap rel := rel.cap
  clear rel := hostedStoreRel_clear rel
  keep {a b b' heap blocks} rel sv' hStartLe' hRelAbove' hFront' hPageAlign' hZero' hCap'
      _ _ hGOther hReport := {
    store := sv'
    startBase := hStartBase
    startLe := hStartLe'
    releasedAbove := hRelAbove'
    frontier := hFront'
    pageAlign := hPageAlign'
    zeroTail := hZero'
    cap := hCap'
    globals := fun i v hAt => by
      have hOld : b.globals.globals[T.global i]? = some v := rel.globals i v hAt
      rw [hGOther (T.global i) (hGlobalNotFrontier i)]
      exact hOld
    world := rel.world
    low := hLowCongr b.mem.bytes b'.mem.bytes a.host.runtime.trace hReport rel.low
    dispatchEq := rel.dispatchEq
    descriptorsEq := rel.descriptorsEq
    noFailure := rfl
  }
  oom rel := hOom rel
  endsIsOom h := h

/-- Concrete specialization of `hostedStoreRel_allocating` for the resident
observer (`view := shows (observer n init)`, `full := ReadableMarked n g`,
`lowInv := ReportImage n observe`, `world0 := init.world`). Discharges both
`LowCongr` (via `ReportImage.frame`) and `oom` (via `StoreView.mark_readable`). -/
theorem hostedStoreRel_allocating_observer {n : Wasm.Module} {T : Table}
    {init : TargetInit} {observe : ConcreteExternalEvent → Option Observed}
    {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hRepLow : heapBase ≤ (reportDescriptor n).start)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size)
    (hGlobalNotFrontier : ∀ i, T.global i ≠ g) :
    Allocating n
      (HostedStoreRel n T start g init.world dispatch descriptors (ReportImage n observe))
      (shows (observer n init)) (ReadableMarked n g) HostedExhausted start g :=
  hostedStoreRel_allocating hStartBase
    (reportImage_lowCongr hRepLow hRepHigh hStartFits)
    hGlobalNotFrontier
    (fun rel => rel.store.mark_readable rel.startLe rel.low hRepHigh init)

/-- `HostedStoreRel` discharges `Linked.globalGet`. -/
theorem hostedStoreRel_globalGet {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit} (i : Nat) (v : Value)
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (hAt : a.globals.globals[i]? = some v) :
    b.globals.globals[T.global i]? = some v :=
  rel.globals i v hAt

/-- `HostedStoreRel` discharges `Linked.globalSet` whenever `T.global` is
injective and never collides with the frontier global `g`. -/
theorem hostedStoreRel_globalSet {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    (hGlobalInj : Function.Injective T.global)
    (hGlobalNotFrontier : ∀ i, T.global i ≠ g)
    {a : Store Host} {b : Store Unit} (i : Nat) (v : Value)
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv
      { a with globals := { globals := a.globals.globals.set i v } }
      { b with globals := { globals := b.globals.globals.set (T.global i) v } } where
  store := {
    memory := rel.store.memory
    lists := rel.store.lists
    frontier := by
      show (b.globals.globals.set (T.global i) v)[g]? = _
      rw [List.getElem?_set_ne (hGlobalNotFrontier i)]
      exact rel.store.frontier
  }
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  globals := fun j w hAt => by
    show (b.globals.globals.set (T.global i) v)[T.global j]? = some w
    by_cases hEq : j = i
    · subst hEq
      have hILtA : j < a.globals.globals.length := by
        have hLt := (List.getElem?_eq_some_iff.mp hAt).1
        simpa [List.length_set] using hLt
      rw [List.getElem?_set_self hILtA, Option.some.injEq] at hAt
      subst w
      have hOldB := rel.globals j a.globals.globals[j] (List.getElem?_eq_getElem hILtA)
      have hILtB : T.global j < b.globals.globals.length := (List.getElem?_eq_some_iff.mp hOldB).1
      rw [List.getElem?_set_self hILtB]
    · have hNeT : T.global i ≠ T.global j := fun h => hEq (hGlobalInj h.symm)
      rw [List.getElem?_set_ne (Ne.symm hEq)] at hAt
      rw [List.getElem?_set_ne hNeT]
      exact rel.globals j w hAt
  world := rel.world
  low := rel.low
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rel.noFailure

/-- `HostedStoreRel` directly supplies `HostedAgrees.ObserverView` (the premise
of `HostedAgrees.hostedAgrees` and `Linked.hosted_runs`). -/
theorem hostedStoreRel_observerView {n : Wasm.Module} {T : Table}
    {init : TargetInit} {observe : ConcreteExternalEvent → Option Observed}
    {cache : CacheProjection} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g init.world dispatch descriptors (ReportImage n observe) a b)
    (hCaches : ¬ (observer n init).full b → init.state.caches = cache a) :
    ObserverView n init observe cache start g a b where
  store := ⟨rel.store.memory, rel.store.lists, rel.store.frontier⟩
  base := rel.startBase
  low := rel.startLe
  above := rel.releasedAbove
  reports := rel.low
  world := rel.world
  clean := rel.noFailure
  caches := hCaches

/-! ## 3. Simultaneous consumer composition checks

Every check below instantiates a real Layer 3 `Linking.Operation` theorem
directly over the SAME `HostedStoreRel`, proving by typechecking that one
relation satisfies reads, writes, delete, recursive decrement, and all four
allocating helper families (`allocCtor`, `partialApply`, `box`, `literal`). -/

section ConsumerComposition

variable {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {T : Table}
  {view : Store Unit → V} {full : Store Unit → Prop}
  {z : Shape} {start g world0 k i : Nat}
  {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
  {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
  {imp : ImportDecl} {sm : Fir.Wasm.Module}

theorem hostedStoreRel_operation_isShared {g' : Wasm.Function}
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm Fir.Wasm.Emit.ResidentRuntime.isSharedFunction = .ok g')
    (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap .isShared isSharedFn)) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k [.call i] :=
  operation_isShared_linked hostedStoreRel_reading closed emitted adapted found imported one host

theorem hostedStoreRel_operation_objectSet {ordinal index : Nat} {field : AbiKind}
    {f' : Fir.Wasm.Function} {g' : Wasm.Function}
    (hStartBase : heapBase ≤ start) (hLowCongr : LowCongr start lowInv)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.objectSet index field) = .ok f')
    (adapted : FirTalos.function sm f' = .ok g') (found : n.funcs[i]? = some g')
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.objectSet index field) (objectSetFn index field))) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k [.call i] :=
  operation_objectSet_linked (hostedStoreRel_writing hStartBase hLowCongr)
    closed emitted function adapted found imported host

theorem hostedStoreRel_operation_delete {ordinal release recycle : Nat}
    {gf rf cf : Wasm.Function}
    (hStartBase : heapBase ≤ start) (hLowCongr : LowCongr start lowInv)
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm (deleteWrapper ordinal true) = .ok gf)
    (found : n.funcs[i]? = some gf)
    (one : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentRelease.releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (releaseAdapted : FirTalos.function sm Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction = .ok rf)
    (releaseFound : n.funcs[release]? = some rf)
    (recycleAdapted : FirTalos.function sm (recycleFunction g) = .ok cf)
    (recycleFound : n.funcs[recycle]? = some cf)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap .delete { deleteFn with invoke := deleteReuse })) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k [.call i] :=
  operation_delete_linked (hostedStoreRel_writing hStartBase hLowCongr)
    closed emitted adapted found one two releaseAdapted releaseFound recycleAdapted recycleFound
    imported host

theorem hostedStoreRel_operation_decrement {ordinal self release recycle : Nat}
    {check : Bool} {known : Option Nat}
    {f df : Fir.Wasm.Function} {gf gd rf cf : Wasm.Function}
    (hStartBase : heapBase ≤ start) (hLowCongr : LowCongr start lowInv)
    (closed : n.imports = []) (emitted : Emitted n)
    (wrapper : decrementWrapper ordinal 1 check = .ok f)
    (wrapperAdapted : FirTalos.function sm f = .ok gf) (found : n.funcs[i]? = some gf)
    (made : Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors true = .ok df)
    (own : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentRelease.releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (adapted : FirTalos.function sm df = .ok gd) (decrementFound : n.funcs[self]? = some gd)
    (releaseAdapted : FirTalos.function sm Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction = .ok rf)
    (releaseFound : n.funcs[release]? = some rf)
    (recycleAdapted : FirTalos.function sm (recycleFunction g) = .ok cf)
    (recycleFound : n.funcs[recycle]? = some cf)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.dec 1 check known)
      { decrementFn 1 check known with invoke := decrementReuse 1 check })) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k [.call i] :=
  operation_decrement_linked (hostedStoreRel_writing hStartBase hLowCongr)
    (fun rel => rel.descriptorsEq) closed emitted wrapper wrapperAdapted found made
    own one two adapted decrementFound releaseAdapted releaseFound recycleAdapted recycleFound
    imported host

theorem hostedStoreRel_operation_allocCtor {ordinal allocFnIdx : Nat}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    (hStartBase : heapBase ≤ start) (hLowCongr : LowCongr start lowInv)
    (hGlobalNotFrontier : ∀ j, T.global j ≠ g)
    (hOom : ∀ {a b}, HostedStoreRel n T start g world0 dispatch descriptors lowInv a b →
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b)
    (closed : n.imports = []) (emitted : Emitted n) (memory32 : n.memIs64 = false)
    (function : Fir.Wasm.Emit.ResidentConstructor.constructorFunction ordinal (.allocCtor info fields result) = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (found : n.funcs[i]? = some gFn) (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.allocCtor info fields result)
      { allocCtorFn info fields result with invoke := allocCtorReuse info fields })) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k [.call i] :=
  operation_allocCtor_reuse
    (hostedStoreRel_allocating hStartBase hLowCongr hGlobalNotFrontier hOom)
    closed emitted memory32 function adapted callAlloc allocAdapted found allocFound
    imported one host

theorem hostedStoreRel_operation_partialApply
    {ordinal allocFnIdx arity fixed targetId descriptorId : Nat}
    {function : Lean.Name} {fields : Array AbiKind} {result : AbiKind}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat}
    {f : Fir.Wasm.Function} {gFn gAlloc : Wasm.Function}
    (hStartBase : heapBase ≤ start) (hLowCongr : LowCongr start lowInv)
    (hGlobalNotFrontier : ∀ j, T.global j ≠ g)
    (hOom : ∀ {a b}, HostedStoreRel n T start g world0 dispatch descriptors lowInv a b →
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b)
    (hTarget : dispatch.resolve? function = some targetId)
    (hDescHost : descriptors.resolve? fields = some descriptorId)
    (hDescEmit : descriptorIndices.get? fields = some descriptorId)
    (closed : n.imports = []) (emitted : Emitted n) (memory32 : n.memIs64 = false)
    (emittedFn : Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunction
      descriptorIndices ordinal fields result = .ok f)
    (adapted : FirTalos.function sm f = .ok gFn)
    (callAlloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocFnIdx)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (found : n.funcs[i]? = some gFn) (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap
      (.partialApply function arity fixed fields result)
      { partialApplyFn function arity fixed fields result with
        invoke := partialApplyReuse function arity fixed fields })) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k
      [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i] :=
  operation_partialApply_reuse
    (hostedStoreRel_allocating hStartBase hLowCongr hGlobalNotFrontier hOom)
    (fun rel => by rw [rel.dispatchEq]; exact hTarget)
    (fun rel => by rw [rel.descriptorsEq]; exact hDescHost)
    hDescEmit closed emitted memory32 emittedFn adapted callAlloc allocAdapted
    found allocFound imported one host

theorem hostedStoreRel_operation_box {allocIdx : Nat}
    {kind : BoxedScalarKind} {resultKind : AbiKind}
    {f : Fir.Wasm.Function} {allocFn tf : Wasm.Function}
    (hStartBase : heapBase ≤ start) (hLowCongr : LowCongr start lowInv)
    (hGlobalNotFrontier : ∀ j, T.global j ≠ g)
    (hOom : ∀ {a b}, HostedStoreRel n T start g world0 dispatch descriptors lowInv a b →
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b)
    (spec : BoxFunctionSpec kind resultKind f)
    (narrowRange : ∀ {a b} {bits : UInt32},
      HostedStoreRel n T start g world0 dispatch descriptors lowInv a b →
      Justified (.box kind.abiKind resultKind) a [.i32 bits] →
      (kind = .uint8 → bits.toNat < 256) ∧ (kind = .uint16 → bits.toNat < 65536))
    (closed : n.imports = []) (emitted : Emitted n) (mem32 : n.memIs64 = false)
    (hAllocIdx : kind.allowsTaggedRepresentation = false →
      FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAllocAdapted : kind.allowsTaggedRepresentation = false →
      FirTalos.function sm (allocateFunction g) = .ok allocFn)
    (hAllocFound : kind.allowsTaggedRepresentation = false →
      n.funcs[allocIdx]? = some allocFn)
    (adapted : FirTalos.function sm f = .ok tf)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.box kind.abiKind resultKind)
      { boxFn kind resultKind with invoke := boxReuse kind })) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k [.call i] :=
  operation_box
    (hostedStoreRel_allocating hStartBase hLowCongr hGlobalNotFrontier hOom)
    spec narrowRange closed emitted mem32 hAllocIdx hAllocAdapted hAllocFound
    adapted found imported resultsLen host

theorem hostedStoreRel_operation_literal {allocIdx ordinal : Nat}
    {value : Lean.Compiler.LCNF.LitValue} {result : AbiKind}
    {hf : HostFn Host} {f : Fir.Wasm.Function} {allocFn tf : Wasm.Function}
    (hStartBase : heapBase ≤ start) (hLowCongr : LowCongr start lowInv)
    (hGlobalNotFrontier : ∀ j, T.global j ≠ g)
    (hOom : ∀ {a b}, HostedStoreRel n T start g world0 dispatch descriptors lowInv a b →
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b)
    (hFn : Fir.Wasm.Emit.ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f)
    (hReusing : reusingFn? (.literal value result) = some hf)
    (closed : n.imports = []) (emitted : Emitted n) (mem32 : n.memIs64 = false)
    (hAllocIdx : ¬ Fir.Wasm.Emit.ResidentLiteral.isImmediateNatural (.literal value result) →
      FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAllocAdapted : ¬ Fir.Wasm.Emit.ResidentLiteral.isImmediateNatural (.literal value result) →
      FirTalos.function sm (allocateFunction g) = .ok allocFn)
    (hAllocFound : ¬ Fir.Wasm.Emit.ResidentLiteral.isImmediateNatural (.literal value result) →
      n.funcs[allocIdx]? = some allocFn)
    (adapted : FirTalos.function sm f = .ok tf)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 0) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.literal value result) hf)) :
    Operation m n env (HostedStoreRel n T start g world0 dispatch descriptors lowInv)
      view full HostedExhausted z k [.call i] :=
  operation_literal
    (hostedStoreRel_allocating hStartBase hLowCongr hGlobalNotFrontier hOom)
    hFn hReusing closed emitted mem32 hAllocIdx hAllocAdapted hAllocFound
    adapted found imported paramsLen resultsLen host

end ConsumerComposition

/-! ## 4. Initial-store construction and closed non-vacuity witnesses -/

/-- General initial-store constructor for `HostedStoreRel`: any clean zero-memory
initial store pair with `heapCursor = start`, `released = []`, `aPages ≤ bPages`
zeroed linear memory pages, matching globals, and frontier global `g` set to
`start` inhabits `HostedStoreRel`. -/
theorem hostedStoreRel_initial {n : Wasm.Module} {T : Table}
    {start g world0 aPages bPages : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit}
    (hStartBase : heapBase ≤ start)
    (hStartAligned : start % 8 = 0)
    (hStartLt : start < UInt32.size)
    (hStartInA : start ≤ aPages * wasmPageBytes)
    (hPagesLe : aPages ≤ bPages)
    (hBSizeLe : bPages * wasmPageBytes ≤ UInt32.size)
    (hCap : bPages ≤ b.memoryCap n 0)
    (hAHeap : a.host.runtime.heap =
      { memory := Array.replicate (aPages * wasmPageBytes) 0
        heapCursor := start
        released := [] })
    (hBMem : b.mem = { pages := bPages, bytes := fun _ => 0 })
    (hBFront : b.globals.globals[g]? = some (.i32 (UInt32.ofNat start)))
    (hGlobals : ∀ i v, a.globals.globals[i]? = some v → b.globals.globals[T.global i]? = some v)
    (hWorld : a.host.runtime.world = world0)
    (hLow : lowInv b.mem.bytes a.host.runtime.trace)
    (hDispatch : a.host.closureDispatch = dispatch)
    (hDescriptors : a.host.closureDescriptors = descriptors)
    (hNoFail : a.host.failure? = none) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv a b := by
  let t : MemoryState :=
    { memory := Array.replicate (bPages * wasmPageBytes) 0
      heapCursor := start
      released := [] }
  have hRelT : ResidentMemoryRel t b.mem := {
    size_eq := by simp [t, hBMem]
    size_le := by simpa [t] using hBSizeLe
    byte_eq := fun x hx => by
      have _ : x < bPages * wasmPageBytes := by simpa [t] using hx
      simp [t, hBMem]
  }
  have hTFront : t.FrontierInvariant := {
    cursorAligned := hStartAligned
    cursorInBounds := by
      simp only [t, Array.size_replicate]
      exact Nat.le_trans hStartInA (Nat.mul_le_mul_right _ hPagesLe)
    unusedZero := fun x _ hLt => by
      have hLt' : x < bPages * wasmPageBytes := by simpa [t] using hLt
      simp [t, hLt']
  }
  have hMir : Mirrors start a.host.runtime.heap t := {
    bytes := fun x _ hLt => by
      rw [hAHeap] at hLt ⊢
      have hLtA : x < aPages * wasmPageBytes := by simpa using hLt
      have hLtB : x < bPages * wasmPageBytes :=
        Nat.lt_of_lt_of_le hLtA (Nat.mul_le_mul_right _ hPagesLe)
      simp [t, hLtA, hLtB]
    size := by
      rw [hAHeap]
      simp only [t, Array.size_replicate]
      exact Nat.mul_le_mul_right _ hPagesLe
    cursor := by rw [hAHeap]
    frontier := hTFront
    low := fun x _ v hGot => by
      rw [hAHeap] at hGot
      simp only [Array.getElem?_replicate] at hGot
      split at hGot
      · exact (Option.some.inj hGot).symm
      · cases hGot
    aligned := hStartAligned
    least := fun _ hMem => by rw [hAHeap] at hMem; cases hMem
  }
  have hLists : FreeLists b.mem a.host.runtime.heap.heapCursor a.host.runtime.heap.released := by
    rw [hAHeap]
    refine {
      fits := hStartLt
      dead := fun _ hMem => by cases hMem
      least := fun _ hMem => by cases hMem
      apart := List.Pairwise.nil
      chain := fun i _ => by
        simp [inSlot, Chain, hBMem, Wasm.Mem.read32]
    }
  have hAFront : a.host.runtime.heap.FrontierInvariant := by
    rw [hAHeap]
    exact {
      cursorAligned := hStartAligned
      cursorInBounds := by simpa using hStartInA
      unusedZero := fun x _ hLt => by
        have hLtA : x < aPages * wasmPageBytes := by simpa using hLt
        simp [hLtA]
    }
  refine {
    store := ⟨⟨t, hRelT, hMir⟩, hLists, by rw [hAHeap]; exact hBFront⟩
    startBase := hStartBase
    startLe := by rw [hAHeap]
    releasedAbove := fun _ hMem => by rw [hAHeap] at hMem; cases hMem
    frontier := hAFront
    pageAlign := by rw [hAHeap]; simp [Nat.mul_mod_left]
    zeroTail := fun x _ => by simp [hBMem]
    cap := by rw [hBMem]; exact hCap
    globals := hGlobals
    world := hWorld
    low := hLow
    dispatchEq := hDispatch
    descriptorsEq := hDescriptors
    noFailure := hNoFail
  }

/-- Closed 0-hypothesis non-vacuity witness showing `HostedStoreRel` is inhabited
at the standard resident layout (`start = 66568`, `g = 0`, 2 zeroed pages). -/
theorem hostedStoreRel_nonempty :
    ∃ a b,
      HostedStoreRel ({ funcs := [] } : Wasm.Module)
        { code := fun _ _ _ => False
          shape := fun _ => ⟨0, 0⟩
          kept := fun _ => False
          func := id
          global := fun i => i + 1 }
        66568 0 0 #[] #[] (fun _ _ => True) a b := by
  let a : Store Host :=
    { globals := { globals := [] }
      mem := { pages := 0, bytes := fun _ => 0 }
      host :=
        { runtime :=
            { heap :=
                { memory := Array.replicate (2 * wasmPageBytes) 0
                  heapCursor := 66568
                  released := [] }
              world := 0 }
          closureDispatch := #[]
          closureDescriptors := #[]
          failure? := none } }
  let b : Store Unit :=
    { globals := { globals := [.i32 (UInt32.ofNat 66568)] }
      mem := { pages := 2, bytes := fun _ => 0 }
      memoryCaps := [2]
      host := () }
  refine ⟨a, b, hostedStoreRel_initial (aPages := 2) (bPages := 2)
    (by decide) (by decide) (by decide) (by decide) (Nat.le_refl 2) (by decide)
    (by simp [b, Wasm.Store.memoryCap])
    rfl rfl rfl (fun _ _ h => by simp [a] at h) rfl trivial rfl rfl rfl⟩

/-- Closed 0-hypothesis non-vacuity witness showing `HostedStoreRel` is inhabited
with the real `ReportImage` private-range invariant. -/
theorem hostedStoreRel_reportImage_nonempty (observe : ConcreteExternalEvent → Option Observed) :
    ∃ a b,
      HostedStoreRel ({ funcs := [] } : Wasm.Module)
        { code := fun _ _ _ => False
          shape := fun _ => ⟨0, 0⟩
          kept := fun _ => False
          func := id
          global := fun i => i + 1 }
        66568 0 0 #[] #[] (ReportImage ({ funcs := [] } : Wasm.Module) observe) a b := by
  let a : Store Host :=
    { globals := { globals := [] }
      mem := { pages := 0, bytes := fun _ => 0 }
      host :=
        { runtime :=
            { heap :=
                { memory := Array.replicate (2 * wasmPageBytes) 0
                  heapCursor := 66568
                  released := [] }
              world := 0
              trace := #[] }
          closureDispatch := #[]
          closureDescriptors := #[]
          failure? := none } }
  let b : Store Unit :=
    { globals := { globals := [.i32 (UInt32.ofNat 66568)] }
      mem := { pages := 2, bytes := fun _ => 0 }
      memoryCaps := [2]
      host := () }
  have hRep : ReportImage ({ funcs := [] } : Wasm.Module) observe b.mem.bytes a.host.runtime.trace :=
    ReportImage.empty
      (by simp [b, Wasm.Mem.read32])
      (by simp [b, Wasm.Mem.read32])
  refine ⟨a, b, hostedStoreRel_initial (aPages := 2) (bPages := 2)
    (by decide) (by decide) (by decide) (by decide) (Nat.le_refl 2) (by decide)
    (by simp [b, Wasm.Store.memoryCap])
    rfl rfl rfl (fun _ _ h => by simp [a] at h) rfl hRep rfl rfl rfl⟩

end FirTalos.Linking
