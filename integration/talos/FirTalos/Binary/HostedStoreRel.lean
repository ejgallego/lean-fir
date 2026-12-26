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
    (hCaches : ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots init b, c ∈ cache a) :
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

end FirTalos.Linking
