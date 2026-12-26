import FirTalos.Binary.HostedAgrees
import FirTalos.Binary.HostedWrite
import FirTalos.Binary.LinkerAllocBlock

/-!
# Store relation for hosted and linked runs

The stores share live object bytes and mapped globals. The resident machine
also stores the free lists, the report area and the heap frontier. The proofs
below establish the read, write, allocation and observer rules on the same
relation. Index separation and injectivity concern only source slots that
exist in the current store.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.Resident.Reuse
open FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentAllocator (oomFrontierMark)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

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
  separate : ∀ i, T.live i → i < a.globals.globals.length → T.global i ≠ g
  distinct : ∀ i j, T.live i → T.live j → i < a.globals.globals.length → j < a.globals.globals.length →
    T.global i = T.global j → i = j
  globals : ∀ i v, T.live i → a.globals.globals[i]? = some v → b.globals.globals[T.global i]? = some v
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
  separate := rel.separate
  distinct := rel.distinct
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
      separate := rel.separate
      distinct := rel.distinct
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
    separate := rel.separate
    distinct := rel.distinct
    globals := fun i v alive hAt => by
      have hOld : b.globals.globals[T.global i]? = some v := rel.globals i v alive hAt
      rw [hGOther (T.global i) (rel.separate i alive (List.getElem?_eq_some_iff.mp hAt).1)]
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
observer (`view := shows (observer n slots init)`, `full := ReadableMarked n g`,
`lowInv := ReportImage n observe`, `world0 := init.world`). Discharges both
`LowCongr` (via `ReportImage.frame`) and `oom` (via `StoreView.mark_readable`). -/
theorem hostedStoreRel_allocating_observer {n : Wasm.Module} {T : Table} {slots : List Lean.Name}
    {init : TargetInit} {observe : ConcreteExternalEvent → Option Observed}
    {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hRepLow : heapBase ≤ (reportDescriptor n).start)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size) :
    Allocating n
      (HostedStoreRel n T start g init.world dispatch descriptors (ReportImage n observe))
      (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g :=
  hostedStoreRel_allocating hStartBase
    (reportImage_lowCongr hRepLow hRepHigh hStartFits)
    (fun rel => rel.store.mark_readable rel.startLe rel.low hRepHigh init)

/-- `HostedStoreRel` discharges `Linked.globalGet`. -/
theorem hostedStoreRel_globalGet {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit} (i : Nat) (v : Value) (alive : T.live i)
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (hAt : a.globals.globals[i]? = some v) :
    b.globals.globals[T.global i]? = some v :=
  rel.globals i v alive hAt

/-- Only a successful write reaches this case. Its old value proves that
the source global is present, so its image avoids the frontier. -/
theorem hostedStoreRel_globalSet {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit} (i : Nat) (v : Value)
    {old} (alive : T.live i) (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (found : a.globals.globals[i]? = some old) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv
      { a with globals := { globals := a.globals.globals.set i v } }
      { b with globals := { globals := b.globals.globals.set (T.global i) v } } where
  store := {
    memory := rel.store.memory
    lists := rel.store.lists
    frontier := by
      show (b.globals.globals.set (T.global i) v)[g]? = _
      rw [List.getElem?_set_ne (rel.separate i alive (List.getElem?_eq_some_iff.mp found).1)]
      exact rel.store.frontier
  }
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  separate := by simpa only [List.length_set] using rel.separate
  distinct := by simpa only [List.length_set] using rel.distinct
  globals := fun j w alive' hAt => by
    show (b.globals.globals.set (T.global i) v)[T.global j]? = some w
    by_cases hEq : j = i
    · subst hEq
      have hILtA : j < a.globals.globals.length := by
        have hLt := (List.getElem?_eq_some_iff.mp hAt).1
        simpa [List.length_set] using hLt
      rw [List.getElem?_set_self hILtA, Option.some.injEq] at hAt
      subst w
      have hOldB := rel.globals j a.globals.globals[j] alive' (List.getElem?_eq_getElem hILtA)
      have hILtB : T.global j < b.globals.globals.length := (List.getElem?_eq_some_iff.mp hOldB).1
      rw [List.getElem?_set_self hILtB]
    · rw [List.getElem?_set_ne (Ne.symm hEq)] at hAt
      have hNeT : T.global i ≠ T.global j := fun h => hEq (rel.distinct j i alive' alive
        (List.getElem?_eq_some_iff.mp hAt).1 (List.getElem?_eq_some_iff.mp found).1 h.symm)
      rw [List.getElem?_set_ne hNeT]
      exact rel.globals j w alive' hAt
  world := rel.world
  low := rel.low
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rel.noFailure

/-- `HostedStoreRel` directly supplies `HostedAgrees.ObserverView` (the premise
of `HostedAgrees.hostedAgrees` and `Linked.hosted_runs`). -/
theorem hostedStoreRel_observerView {n : Wasm.Module} {T : Table} {slots : List Lean.Name}
    {init : TargetInit} {observe : ConcreteExternalEvent → Option Observed}
    {cache : CacheProjection} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g init.world dispatch descriptors (ReportImage n observe) a b)
    (hCaches : ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots b, c ∈ cache a) :
    ObserverView n slots init observe cache start g a b where
  store := ⟨rel.store.memory, rel.store.lists, rel.store.frontier⟩
  base := rel.startBase
  low := rel.startLe
  above := rel.releasedAbove
  reports := rel.low
  world := rel.world
  clean := rel.noFailure
  caches := hCaches

/-! ## 3. Initial-store construction and closed non-vacuity witnesses -/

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
    (separate : ∀ i, T.live i → i < a.globals.globals.length → T.global i ≠ g)
    (distinct : ∀ i j, T.live i → T.live j → i < a.globals.globals.length → j < a.globals.globals.length →
      T.global i = T.global j → i = j)
    (hGlobals : ∀ i v, T.live i → a.globals.globals[i]? = some v → b.globals.globals[T.global i]? = some v)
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
    separate := separate
    distinct := distinct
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
    rfl rfl rfl (by simp [a]) (by simp [a]) (fun _ _ _ h => by simp [a] at h) rfl trivial rfl rfl rfl⟩

/-- The identity map works when the source has one global and the target
has that global followed by the frontier. The pair remains related after
a source write, even though the total image of `id` includes the frontier. -/
theorem hostedStoreRel_reportImage_nonempty (observe : ConcreteExternalEvent → Option Observed) :
    let n : Wasm.Module := { funcs := [] }
    let T : Table := { code := fun _ _ _ => False, shape := fun _ => ⟨0, 0⟩,
                       kept := fun _ => False, func := id, global := id }
    let R := HostedStoreRel n T 66568 1 0 #[] #[] (ReportImage n observe)
    ∃ a b, R a b ∧ a.globals.globals[0]? = some (.i32 0) ∧
      ∀ v, R { a with globals := ⟨a.globals.globals.set 0 v⟩ }
        { b with globals := ⟨b.globals.globals.set 0 v⟩ } := by
  intro n T R
  let a : Store Host :=
    { globals := { globals := [.i32 0] }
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
    { globals := { globals := [.i32 0, .i32 (UInt32.ofNat 66568)] }
      mem := { pages := 2, bytes := fun _ => 0 }
      memoryCaps := [2]
      host := () }
  have hRep : ReportImage ({ funcs := [] } : Wasm.Module) observe b.mem.bytes a.host.runtime.trace :=
    ReportImage.empty
      (by simp [b, Wasm.Mem.read32])
      (by simp [b, Wasm.Mem.read32])
  have rel : R a b := by
    refine hostedStoreRel_initial (aPages := 2) (bPages := 2)
      (by decide) (by decide) (by decide) (by decide) (Nat.le_refl 2) (by decide)
      (by simp [b, Wasm.Store.memoryCap]) rfl rfl rfl ?_ ?_ ?_ rfl hRep rfl rfl rfl
    · intro i _ hi; change i < 1 at hi; change i ≠ 1; omega
    · exact fun _ _ _ _ _ _ h => h
    · intro i v _ h
      have lt := (List.getElem?_eq_some_iff.mp h).1
      change i < 1 at lt
      have : i = 0 := by omega
      subst i; exact h
  exact ⟨a, b, rel, rfl, fun v => hostedStoreRel_globalSet 0 v trivial rel (old := .i32 0) rfl⟩

open Lean

/-! ## Slots of constants on both sides -/

/-- Where the slots of the declared constants are. Constant `i` has the globals `2 * i` and `2 * i + 1`. If one of them is
live, the constant is a slot of the linked module, both are live, and they are the globals of that slot. Every slot of the
linked module is the slot of a declared constant in this way. -/
structure SlotPlaces (T : Table) (declared slots : List Name) : Prop where
  place : ∀ {i : Nat} {name : Name}, declared[i]? = some name → T.live (2 * i) ∨ T.live (2 * i + 1) →
    ∃ j, slots[j]? = some name ∧ T.live (2 * i) ∧ T.live (2 * i + 1) ∧
      T.global (2 * i) = 2 * j ∧ T.global (2 * i + 1) = 2 * j + 1
  slot : ∀ {j : Nat} {name : Name}, slots[j]? = some name →
    ∃ i, declared[i]? = some name ∧ T.live (2 * i) ∧ T.live (2 * i + 1) ∧
      T.global (2 * i) = 2 * j ∧ T.global (2 * i + 1) = 2 * j + 1

/-- The places from the membership form: a declared constant is a slot exactly when its globals are live, and then they
are the globals of one slot with its name. The slots are declared, each once. -/
theorem SlotPlaces.of_live {T : Table} {declared slots : List Name}
    (live : ∀ {i : Nat} {name : Name}, declared[i]? = some name →
      (name ∈ slots ↔ T.live (2 * i)) ∧ (name ∈ slots ↔ T.live (2 * i + 1)) ∧
      (name ∈ slots → ∃ j, slots[j]? = some name ∧ T.global (2 * i) = 2 * j ∧ T.global (2 * i + 1) = 2 * j + 1))
    (sub : ∀ name ∈ slots, name ∈ declared) (distinct : slots.Nodup) : SlotPlaces T declared slots where
  place at_ alive := by
    obtain ⟨one, two, place⟩ := live at_
    have slot := alive.elim one.mpr two.mpr
    obtain ⟨j, atJ, flag, value⟩ := place slot
    exact ⟨j, atJ, one.mp slot, two.mp slot, flag, value⟩
  slot {j name} atJ := by
    have slot : name ∈ slots := List.mem_of_getElem? atJ
    obtain ⟨i, hi, at_⟩ := List.getElem_of_mem (sub name slot)
    obtain ⟨one, two, place⟩ := live (List.getElem?_eq_some_iff.mpr ⟨hi, at_⟩)
    obtain ⟨j', atJ', flag, value⟩ := place slot
    obtain ⟨hj, eqJ⟩ := List.getElem?_eq_some_iff.mp atJ
    obtain ⟨hj', eqJ'⟩ := List.getElem?_eq_some_iff.mp atJ'
    obtain rfl : j' = j := (List.Nodup.getElem_inj_iff distinct).mp (eqJ'.trans eqJ.symm)
    exact ⟨i, List.getElem?_eq_some_iff.mpr ⟨hi, at_⟩, one.mp slot, two.mp slot, flag, value⟩

/-- A slot without a value keeps its two globals. -/
theorem installSlots_cold_at (caches : List (Name × ConcreteValue)) : ∀ (slots : List Name) (index : Nat)
    (globals : List Wasm.Value) (i : Nat) (name : Name), slots[i]? = some name → caches.lookup name = none →
    (installSlots caches slots index globals)[2 * (index + i)]? = globals[2 * (index + i)]? ∧
    (installSlots caches slots index globals)[2 * (index + i) + 1]? = globals[2 * (index + i) + 1]?
  | [], _, _, _, _, at_, _ => by cases at_
  | head :: rest, index, globals, 0, name, at_, cold => by
    cases at_
    simp only [Nat.add_zero]
    rw [installSlots, installSlots_other _ _ _ _ (.inl (by omega)), installSlots_other _ _ _ _ (.inl (by omega)), cold]
    exact ⟨rfl, rfl⟩
  | head :: rest, index, globals, i + 1, name, at_, cold => by
    rw [installSlots]
    have ih := installSlots_cold_at caches rest (index + 1)
      (match caches.lookup head with
        | none => globals
        | some value => (globals.set (2 * index + 1) (physicalOfLane value.toLaneValue)).set (2 * index) (.i32 1))
      i name (by simpa using at_) cold
    rw [show 2 * (index + (i + 1)) = 2 * (index + 1 + i) by omega]
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩ <;> cases caches.lookup head with
    | none => rfl
    | some value =>
      dsimp only
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-- A slot with a value has its flag set and holds the value, if its globals are there. -/
theorem installSlots_warm_at (caches : List (Name × ConcreteValue)) : ∀ (slots : List Name) (index : Nat)
    (globals : List Wasm.Value) (i : Nat) (name : Name) (value : ConcreteValue), slots[i]? = some name →
    caches.lookup name = some value → 2 * (index + i) + 1 < globals.length →
    (installSlots caches slots index globals)[2 * (index + i)]? = some (.i32 1) ∧
    (installSlots caches slots index globals)[2 * (index + i) + 1]? = some (physicalOfLane value.toLaneValue)
  | [], _, _, _, _, _, at_, _, _ => by cases at_
  | head :: rest, index, globals, 0, name, value, at_, warm, range => by
    cases at_
    simp only [Nat.add_zero] at range ⊢
    rw [installSlots, installSlots_other _ _ _ _ (.inl (by omega)), installSlots_other _ _ _ _ (.inl (by omega)), warm]
    dsimp only
    rw [List.getElem?_set_self (by simp only [List.length_set]; omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
    exact ⟨rfl, rfl⟩
  | head :: rest, index, globals, i + 1, name, value, at_, warm, range => by
    rw [installSlots, show 2 * (index + (i + 1)) = 2 * (index + 1 + i) by omega]
    refine installSlots_warm_at caches rest (index + 1) _ i name value (by simpa using at_) warm ?_
    cases caches.lookup head with
    | none => dsimp only; omega
    | some v => simp only [List.length_set]; omega

/-- Every global of a slot of the linked module is the place of a live global of a declared constant. -/
theorem SlotPlaces.image {T : Table} {declared slots : List Name} (places : SlotPlaces T declared slots)
    {x : Nat} (lt : x < 2 * slots.length) : ∃ k, k < 2 * declared.length ∧ T.live k ∧ T.global k = x := by
  have inside : x / 2 < slots.length := by omega
  obtain ⟨i, at_, one, two, flag, value⟩ := places.slot (List.getElem?_eq_getElem inside)
  have hi := (List.getElem?_eq_some_iff.mp at_).1
  rcases Nat.mod_two_eq_zero_or_one x with even | odd
  · exact ⟨2 * i, by omega, one, by omega⟩
  · exact ⟨2 * i + 1, by omega, two, by omega⟩

/-- The caches go to their slots on both sides. The relation stays, because a slot of the linked module is the place of
a declared constant, and the other places and the frontier are no slots. -/
theorem hostedStoreRel_installed {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} {a a' : Store Host} {b : Store Unit}
    {declared slots : List Name} {caches : List (Name × ConcreteValue)}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (places : SlotPlaces T declared slots)
    (range : 2 * declared.length ≤ a.globals.globals.length)
    (globals : a'.globals.globals = installSlots caches declared 0 a.globals.globals)
    (heap : a'.host.runtime.heap = a.host.runtime.heap) (world : a'.host.runtime.world = a.host.runtime.world)
    (trace : a'.host.runtime.trace = a.host.runtime.trace) (dispatchEq : a'.host.closureDispatch = a.host.closureDispatch)
    (descriptorsEq : a'.host.closureDescriptors = a.host.closureDescriptors) (clean : a'.host.failure? = none) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv a' (installCaches slots caches b) := by
  have length : a'.globals.globals.length = a.globals.globals.length := by rw [globals, installSlots_length]
  have other : ∀ k, T.live k → k < a.globals.globals.length → 2 * declared.length ≤ k →
      2 * (0 + slots.length) ≤ T.global k := by
    intro k alive lt out
    apply Nat.le_of_not_lt
    intro inside
    obtain ⟨k', lt', alive', eq⟩ := places.image (x := T.global k) (by omega)
    have := rel.distinct k' k alive' alive (by omega) lt eq
    omega
  have front : 2 * (0 + slots.length) ≤ g := by
    apply Nat.le_of_not_lt
    intro inside
    obtain ⟨k', lt', alive', eq⟩ := places.image (x := g) (by omega)
    exact rel.separate k' alive' (by omega) eq
  refine {
    store := ⟨by rw [heap]; exact rel.store.memory, by rw [heap]; exact rel.store.lists, ?_⟩
    startBase := rel.startBase
    startLe := by rw [heap]; exact rel.startLe
    releasedAbove := by rw [heap]; exact rel.releasedAbove
    frontier := by rw [heap]; exact rel.frontier
    pageAlign := by rw [heap]; exact rel.pageAlign
    zeroTail := rel.zeroTail
    cap := rel.cap
    separate := by rw [length]; exact rel.separate
    distinct := by rw [length]; exact rel.distinct
    globals := ?_
    world := world.trans rel.world
    low := by rw [trace]; exact rel.low
    dispatchEq := dispatchEq.trans rel.dispatchEq
    descriptorsEq := descriptorsEq.trans rel.descriptorsEq
    noFailure := clean }
  · show (installSlots caches slots 0 b.globals.globals)[g]? = _
    rw [installSlots_other _ _ _ _ (.inr front), heap]
    exact rel.store.frontier
  · intro i v alive at_
    show (installSlots caches slots 0 b.globals.globals)[T.global i]? = some v
    rw [globals] at at_
    have lt : i < a.globals.globals.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      rwa [installSlots_length] at this
    by_cases out : 2 * declared.length ≤ i
    · rw [installSlots_other _ _ _ _ (.inr (other i alive lt out))]
      rw [installSlots_other _ _ _ _ (.inr (by omega))] at at_
      exact rel.globals i v alive at_
    · have inside : i / 2 < declared.length := by omega
      have either : T.live (2 * (i / 2)) ∨ T.live (2 * (i / 2) + 1) := by
        rcases Nat.mod_two_eq_zero_or_one i with even | odd
        · exact .inl (by rwa [show 2 * (i / 2) = i by omega])
        · exact .inr (by rwa [show 2 * (i / 2) + 1 = i by omega])
      obtain ⟨j, atJ, one, two, flag, value⟩ := places.place (List.getElem?_eq_getElem inside) either
      cases found : caches.lookup declared[i / 2] with
      | none =>
        have ha := installSlots_cold_at caches declared 0 a.globals.globals (i / 2) _ (List.getElem?_eq_getElem inside) found
        have hb := installSlots_cold_at caches slots 0 b.globals.globals j _ atJ found
        simp only [Nat.zero_add] at ha hb
        rcases Nat.mod_two_eq_zero_or_one i with even | odd
        · have eq : i = 2 * (i / 2) := by omega
          rw [eq, flag, hb.1]
          rw [eq, ha.1] at at_
          exact flag ▸ rel.globals _ v one at_
        · have eq : i = 2 * (i / 2) + 1 := by omega
          rw [eq, value, hb.2]
          rw [eq, ha.2] at at_
          exact value ▸ rel.globals _ v two at_
      | some cached =>
        have ha := installSlots_warm_at caches declared 0 a.globals.globals (i / 2) _ cached
          (List.getElem?_eq_getElem inside) found (by omega)
        obtain ⟨old, atOld⟩ : ∃ old, a.globals.globals[2 * (i / 2) + 1]? = some old :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have there := (List.getElem?_eq_some_iff.mp (rel.globals _ old two atOld)).1
        rw [value] at there
        have hb := installSlots_warm_at caches slots 0 b.globals.globals j _ cached atJ found (by omega)
        simp only [Nat.zero_add] at ha hb
        rcases Nat.mod_two_eq_zero_or_one i with even | odd
        · have eq : i = 2 * (i / 2) := by omega
          rw [eq, ha.1] at at_
          rw [eq, flag, hb.1, ← at_]
        · have eq : i = 2 * (i / 2) + 1 := by omega
          rw [eq, ha.2] at at_
          rw [eq, value, hb.2, ← at_]

/-! ## The caches that come back -/

/-- A cache that `readSlots` returns is in a slot with a set flag. -/
theorem readSlots_filled {slots : List Name} {index : Nat} {globals : List Wasm.Value} {c : Name × ConcreteValue}
    (member : c ∈ readSlots slots index globals) : ∃ j physical, slots[j]? = some c.1 ∧
      globals[2 * (index + j)]? = some (.i32 1) ∧ globals[2 * (index + j) + 1]? = some physical ∧
      returnedLane physical = some c.2 := by
  induction slots generalizing index with
  | nil => simp [readSlots] at member
  | cons name rest ih =>
    have later : c ∈ readSlots rest (index + 1) globals → ∃ j physical, (name :: rest)[j]? = some c.1 ∧
        globals[2 * (index + j)]? = some (.i32 1) ∧ globals[2 * (index + j) + 1]? = some physical ∧
        returnedLane physical = some c.2 := fun tail => by
      obtain ⟨j, p, at_, flag, value, lane⟩ := ih tail
      refine ⟨j + 1, p, by simpa using at_, ?_, ?_, lane⟩
      · rw [show index + (j + 1) = index + 1 + j by omega]; exact flag
      · rw [show index + (j + 1) = index + 1 + j by omega]; exact value
    unfold readSlots at member
    dsimp only at member
    split at member
    · rename_i physical flag value
      split at member
      · rename_i result lane
        rcases List.mem_cons.mp member with rfl | tail
        · exact ⟨0, physical, rfl, flag, value, lane⟩
        · exact later tail
      · exact later member
    · exact later member

/-- A slot with a set flag and a value that is a lane is returned. -/
theorem readSlots_of_filled {slots : List Name} {index j : Nat} {globals : List Wasm.Value} {name : Name}
    {physical : Wasm.Value} {value : ConcreteValue} (at_ : slots[j]? = some name)
    (flag : globals[2 * (index + j)]? = some (.i32 1)) (held : globals[2 * (index + j) + 1]? = some physical)
    (lane : returnedLane physical = some value) : (name, value) ∈ readSlots slots index globals := by
  induction slots generalizing index j with
  | nil => simp at at_
  | cons first rest ih =>
    cases j with
    | zero =>
      cases (by simpa using at_ : first = name)
      simp only [Nat.add_zero] at flag held
      rw [readSlots]
      simp only [flag, held, lane]
      exact List.mem_cons_self ..
    | succ j =>
      have tail := ih (index := index + 1) (j := j) (by simpa using at_)
        (by rw [show index + 1 + j = index + (j + 1) by omega]; exact flag)
        (by rw [show index + 1 + j = index + (j + 1) by omega]; exact held)
      unfold readSlots
      dsimp only
      split
      · split
        · exact List.mem_cons_of_mem _ tail
        · exact tail
      · exact tail

/-- Each filled slot of the linked module is a filled slot of a declared constant with the same value. The order can
differ from nothing but the dropped constants, and the hosted store can have more filled slots. -/
theorem readSlots_placed {T : Table} {declared slots : List Name} {ga gb : List Wasm.Value}
    (places : SlotPlaces T declared slots) (range : 2 * declared.length ≤ ga.length)
    (globals : ∀ i v, T.live i → ga[i]? = some v → gb[T.global i]? = some v) :
    ∀ c ∈ readSlots slots 0 gb, c ∈ readSlots declared 0 ga := by
  intro c member
  obtain ⟨j, physical, at_, flag, held, lane⟩ := readSlots_filled member
  obtain ⟨i, atI, one, two, gf, gv⟩ := places.slot at_
  have hi := (List.getElem?_eq_some_iff.mp atI).1
  have hf := globals _ _ one (List.getElem?_eq_getElem (show 2 * i < ga.length by omega))
  have hv := globals _ _ two (List.getElem?_eq_getElem (show 2 * i + 1 < ga.length by omega))
  simp only [Nat.zero_add] at flag held
  rw [gf, flag] at hf
  rw [gv, held] at hv
  refine readSlots_of_filled (index := 0) atI ?_ ?_ lane
  · rw [Nat.zero_add, List.getElem?_eq_getElem (show 2 * i < ga.length by omega), ← Option.some.inj hf]
  · rw [Nat.zero_add, List.getElem?_eq_getElem (show 2 * i + 1 < ga.length by omega), ← Option.some.inj hv]

/-- **The caches that the linked module returns are caches of the hosted instance.** The stores are related, and the
hosted store has the globals of its constants. Nothing is asked of the caches of the caller: one that names a dropped
constant, or a constant twice, is on the hosted side only. -/
theorem returnedCaches_readInstance {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} {hosted : HostedArtifact} {slots : List Name}
    {input : TargetInit} {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (places : SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) slots)
    (range : 2 * (cacheDeclarations hosted.symbolic).length ≤ a.globals.globals.length) :
    ∀ c ∈ returnedCaches slots b, c ∈ readInstance hosted input a := by
  intro c member
  rw [readInstance_eq]
  exact List.mem_append_left _ (readSlots_placed places (by simpa using range) rel.globals c member)

/-! ## The places of the slots are apart -/

/-- A live global of a declared constant is at its lane of a slot with the name of the constant. -/
theorem SlotPlaces.lane {T : Table} {declared slots : List Name} (places : SlotPlaces T declared slots) {i : Nat}
    (alive : T.live i) (inside : i / 2 < declared.length) :
    ∃ p, slots[p]? = some declared[i / 2] ∧ T.global i = 2 * p + i % 2 := by
  have either : T.live (2 * (i / 2)) ∨ T.live (2 * (i / 2) + 1) := by
    rcases Nat.mod_two_eq_zero_or_one i with even | odd
    · exact .inl (by rwa [show 2 * (i / 2) = i by omega])
    · exact .inr (by rwa [show 2 * (i / 2) + 1 = i by omega])
  obtain ⟨p, atP, _, _, flag, value⟩ := places.place (List.getElem?_eq_getElem inside) either
  refine ⟨p, atP, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · rw [show 2 * (i / 2) = i by omega] at flag
    omega
  · rw [show 2 * (i / 2) + 1 = i by omega] at value
    omega

/-- Two live globals of declared constants have different places, when each constant is declared once. -/
theorem SlotPlaces.distinct {T : Table} {declared slots : List Name} (places : SlotPlaces T declared slots)
    (single : declared.Nodup) {i j : Nat} (li : T.live i) (lj : T.live j) (hi : i < 2 * declared.length)
    (hj : j < 2 * declared.length) (eq : T.global i = T.global j) : i = j := by
  have ii : i / 2 < declared.length := by omega
  have jj : j / 2 < declared.length := by omega
  obtain ⟨p, atP, gp⟩ := places.lane li ii
  obtain ⟨q, atQ, gq⟩ := places.lane lj jj
  obtain rfl : p = q := by omega
  have names : declared[i / 2] = declared[j / 2] := Option.some.inj (atP.symm.trans atQ)
  have := (List.Nodup.getElem_inj_iff single).mp names
  omega

/-- The place of a live global of a declared constant is a global of a slot. -/
theorem SlotPlaces.inside {T : Table} {declared slots : List Name} (places : SlotPlaces T declared slots) {i : Nat}
    (alive : T.live i) (hi : i < 2 * declared.length) : T.global i < 2 * slots.length := by
  obtain ⟨p, atP, gp⟩ := places.lane alive (by omega)
  have := (List.getElem?_eq_some_iff.mp atP).1
  omega

end FirTalos.Linking
