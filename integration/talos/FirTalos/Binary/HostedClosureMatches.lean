import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerClosureRead

/-!
# `closureMatches` on `HostedStoreRel` under `CallGuard.strict`

Analyzes `.closureMatches fn arity fixed` on `HostedStoreRel` under
`CallGuard.strict.wrap`, covering:

1. **Positive pointwise `HostedStoreRel` transport theorems** (Sections 1–3):
   - `ClosureFine` / `ClosureJustified`: the `Hosting.Fine` clause (now part of
     `Hosting.Fine`, see `closureJustified_iff`)
     requiring a live source closure in a `MemRel`-related heap with matching
     dispatch/descriptor tables, plus `liveClosure_mirrors` transporting
     `readClosureMetadata` across `StoreView` / `Mirrors`.
   - `ClosureGlobalsIdle`: the missing closure-application globals invariant
     (`b.globals[objGlobal]? = some (.i32 0)`, `remGlobal` in bounds, both
     distinct from each other, from the frontier `g`, and from all mapped
     source globals `T.global i`).
   - `takeClosureApplication_persistent_runs` &
     `closureMatches_linked_persistent_match_runs`: full linked execution of
     `closureMatchFunction dispatch true` calling
     `takeClosureApplicationFunction descriptors globals recycle` on ANY
     matched persistent closure (arbitrary `descriptors`, both `recycle = false`
     and `recycle = true`, both `projectedCaptureCount = 0` and `> 0`).
   - `closureMatches_hostedStoreRel_mismatch_return`: pointwise `TerminatesWith`
     and `HostedStoreRel` preservation for an actual related `(a, b, args)`
     returning `[.i32 0]` under `CallGuard.strict.wrap` (requiring `ClosureJustified`
     only at that call, with no `SameMemory` assumption).
   - `closureMatches_hostedStoreRel_mismatch_or_persistent_return`: pointwise
     `TerminatesWith` and `HostedStoreRel` preservation for an actual related
     `(a, b, args)` returning either a mismatch (`[.i32 0]`) or a matched
     persistent closure (`[.i32 1]`), requiring `ClosureJustified`,
     `ClosureGlobalsIdle`, and persistence only at that call.
   - `closureMatches_hostedStoreRel_mismatch_or_persistent_walk`: pointwise
     `Linking.Walk` + `More` + `HostedStoreRel` transport matching the exact
     `.returns` conclusion of `Linking.Operation` for an actual related step.
   - `closureMatches_hostedStoreRel_trap_not_exhausted`: pointwise `.Trap`
     transport proving `¬ HostedExhausted a'` for any trapped `.closureMatches`
     call under `CallGuard.strict.wrap`.

2. **Exact formal obstructions on `bc9f93538`** (Section 4), proving why
   unconditional `Operation` for `.closureMatches` on `HostedStoreRel` under
   `CallGuard.strict.wrap` failed without four specific fixes, of which the first is made:
   - **Obstruction 1, closed (`hostedStoreRel_closureMatches_unjustified_mismatch_rejected`):**
     `Hosting.Fine` was `True` on `.closureMatches`, so `CallGuard.strict`
     accepted a call pointing at the free-list link word of a released block
     (`66600 = 66568 + 32`), where the host sees a fake closure header and
     returns `0` (mismatch) while `b.mem` holds the free-list link `0` and
     the emitted helper traps (`.unreachable`). `Hosting.Fine` now asks for a
     live source closure, and the control shows that the strict guard refuses
     this call.
   - **Obstruction 2 (`hostedStoreRel_closureMatches_dirtyGlobal_traps`):**
     `HostedStoreRel` does not track `b.globals[objGlobal]? = some (.i32 0)`;
     on a live persistent matching closure with `b.globals[objGlobal]? = some (.i32 1)`,
     the host returns `1` while emitted `takeClosureApplicationFunction` traps.
   - **Obstruction 3 (`hostedStoreRel_closureMatches_exclusive_post_memory_diverges`):**
     On a matched exclusive closure with `projectedCaptureCount > 0`, the host
     immediately deletes the closure (`ObjectKind.freed`) whereas emitted
     `beginClosureApplication` leaves `ObjectKind.closure` with `refCount := 0`
     (deferring deletion to the final `closureProj`), breaking `HostedStoreRel`
     (`Mirrors`) mid-prefix.
   - **Obstruction 4 (`hostedStoreRel_closureMatches_erasedExclusive_recycle_diverges`):**
     On a matched exclusive closure with `projectedCaptureCount = 0` and
     `fixed ≥ 1` (`allocationBytes ≥ 40 ≥ leastReusable`), `reuseStep? (.closureMatches ..) = none`
     leaves `a'.host.runtime.heap.released` unchanged while emitted
     `beginClosureApplication` (`recycle = true`) pushes the block onto the
     Wasm free list, breaking `HostedStoreRel.store.lists` (`FreeLists`,
     confirming `FIR-BUG-wasm-none-closure-application-recycle-mismatch`).

3. **Concrete non-vacuity witness** (Section 5):
   - `closureMatches_hostedStoreRel_persistent_match_nonvacuous`: constructs
     concrete related stores `(a, b)`, a concrete adapted linked module `n`
     containing the real emitted `closureMatchFunction` and
     `takeClosureApplicationFunction`, and applies both
     `closureMatches_hostedStoreRel_mismatch_or_persistent_return` and
     `closureMatches_hostedStoreRel_mismatch_or_persistent_walk` on a live
     persistent match (and `closureMatches_hostedStoreRel_mismatch_return` on a
     live mismatch).
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
  Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
  FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
  FirTalos.Binary.Endless FirTalos.ResidentUnbox FirTalos.Resident.Reuse
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Wasm.Emit.ResidentRuntime

open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining
  offset equalsConst loadFlags requireFlag
  liveClosureBody closureHeapBody clearClosureApplication
  projectedCaptureCount checkedClosureWord beginClosureApplication
  retainClosureCaptures
  closureDescriptorApplicationBody
  takeClosureApplicationName takeClosureApplicationFunction
  closureMatchFunction
  from Fir.Wasm.Emit.ResidentRuntime

open private closureHeader_facts closureMetadata_facts wp_weaken wp_closureHeapBody
  closureMatchCompareProgram closureHeapProgram closureMatchLinkedProgram
  closureMatchFunction_fields closureMatchLinked_adapted
  closureMatch_eq_bool wp_closureMatchCompare
  from FirTalos.Binary.LinkerClosureRead

/-! ## 1. Missing `Hosting.Fine` / `HostedStoreRel` invariants and live-closure transport -/

/-- The clause of `Hosting.Fine` for `.closureMatches fn arity fixed`, as this file first stated it:
the argument is a live heap closure in the related source heap, and the host
tables agree with `tables`. `closureJustified_iff` relates it to `Hosting.Fine`. -/
def ClosureFine (tables : ClosureTables) (h : Spec.Heap .bits32) (am : AddrMap)
    (store : Store Host) (args : List Value) : Prop :=
  store.host.closureDispatch = tables.dispatch ∧
  store.host.closureDescriptors = tables.descriptors ∧
  ∃ w l c,
    args = [objectArg w] ∧
    SpecValueRel am (.word32 w) (.object (.heap l)) ∧
    Spec.live h l = .ok c ∧
    ∃ fn arity captures, c.object = .closure fn arity captures

/-- A `.closureMatches` call justified by a live source closure in a related
reusing heap (`MemRel true`). -/
def ClosureJustified (store : Store Host) (args : List Value) : Prop :=
  ∃ tables h am,
    MemRel true tables h store.host.runtime.heap am ∧
    ClosureFine tables h am store args

/-- `Hosting.Fine` now has this clause, so the two notions of a justified test agree. -/
theorem closureJustified_iff {store : Store Host} {args : List Value} {fn : Lean.Name} {arity fixed : Nat} :
    Justified (.closureMatches fn arity fixed) store args ↔ ClosureJustified store args := by
  constructor
  · rintro ⟨tables, h, am, rel, dispatch, descriptors, w, l, c, f, n, captures, eq, val, live, shape⟩
    exact ⟨tables, h, am, rel, dispatch, descriptors, w, l, c, eq, val, live, f, n, captures, shape⟩
  · rintro ⟨tables, h, am, rel, dispatch, descriptors, w, l, c, eq, val, live, f, n, captures, shape⟩
    exact ⟨tables, h, am, rel, dispatch, descriptors, w, l, c, f, n, captures, eq, val, live, shape⟩

/-- A test that returns under the strict guard had a live source closure behind its argument. This gives the premise
`live` of the transport theorems below from the call itself. -/
theorem closureJustified_of_strict_return {fn : Lean.Name} {arity fixed : Nat} {f : HostFn Host}
    {a a' : Store Host} {args vs : List Value}
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed) f).invoke a args = .Return vs a') :
    ClosureJustified a args :=
  closureJustified_iff.mp (strict_return ran).1

/-- Exact missing closure-application globals invariant needed on `HostedStoreRel`
for `takeClosureApplicationFunction` to succeed without trapping or clobbering
the heap frontier `g` or any mapped source global `T.global i`. -/
structure ClosureGlobalsIdle (T : Table) (g objGlobal remGlobal : Nat)
    (a : Store Host) (b : Store Unit) : Prop where
  objZero : b.globals.globals[objGlobal]? = some (.i32 0)
  remInBounds : ∃ v, b.globals.globals[remGlobal]? = some v
  objNeFront : objGlobal ≠ g
  remNeFront : remGlobal ≠ g
  objNeRem : objGlobal ≠ remGlobal
  objSeparate : ∀ i, T.live i → i < a.globals.globals.length → T.global i ≠ objGlobal
  remSeparate : ∀ i, T.live i → i < a.globals.globals.length → T.global i ≠ remGlobal

/-- Updating ONLY `(objGlobal, remGlobal)` on `b` (while keeping `b.mem` and
`a.host.runtime` unchanged, allowing `a.host.closureApplication?` to change)
preserves `HostedStoreRel` whenever `(objGlobal, remGlobal)` avoid `g` and
every `T.global i`. -/
theorem hostedStoreRel_setClosureAppGlobals {n : Wasm.Module} {T : Table}
    {start g world0 objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit} {app? : Option ClosureApplication}
    {vObj vRem : Value}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv
      { clearFailure a with host := { (clearFailure a).host with closureApplication? := app? } }
      { b with globals := {
          globals := (b.globals.globals.set objGlobal vObj).set remGlobal vRem } } where
  store := {
    memory := rel.store.memory
    lists := rel.store.lists
    frontier := by
      show ((b.globals.globals.set objGlobal vObj).set remGlobal vRem)[g]? = _
      rw [List.getElem?_set_ne idle.remNeFront, List.getElem?_set_ne idle.objNeFront]
      exact rel.store.frontier
  }
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  separate := rel.separate
  distinct := rel.distinct
  globals := fun i v alive hAt => by
    show ((b.globals.globals.set objGlobal vObj).set remGlobal vRem)[T.global i]? = some v
    have hLt : i < a.globals.globals.length := (List.getElem?_eq_some_iff.mp hAt).1
    rw [List.getElem?_set_ne (Ne.symm (idle.remSeparate i alive hLt)),
      List.getElem?_set_ne (Ne.symm (idle.objSeparate i alive hLt))]
    exact rel.globals i v alive hAt
  world := rel.world
  low := rel.low
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rfl

private theorem readClosureHeader_of_bytes_eq {s₁ s₂ : MemoryState} {a : Word32} {hdr : Header}
    (hSize : s₁.memory.size ≤ s₂.memory.size)
    (hRead : readClosureHeader s₁ a = .ok hdr)
    (hBytes : ∀ x, a.value ≤ x → x < a.value + headerBytes →
      s₂.memory.readByte x = s₁.memory.readByte x) :
    readClosureHeader s₂ a = .ok hdr := by
  obtain ⟨hCls, _, _, hLive, hKind, hFixLt, hReqLe, _⟩ := closureHeader_facts hRead
  have hLive₂ := readLiveHeader_of_bytes_eq hSize hLive hBytes
  unfold readClosureHeader
  simp only [hCls, ↓reduceIte, hLive₂, liftMemory, Bind.bind, Except.bind,
    hKind, show (ObjectKind.closure == ObjectKind.closure) = true from rfl,
    decide_eq_true hFixLt, decide_eq_true hReqLe,
    Bool.and_self, pure, Except.pure]

private theorem readClosureMetadata_of_bytes_eq {s₁ s₂ : MemoryState}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Word32} {md : ClosureMetadata}
    (hSize : s₁.memory.size ≤ s₂.memory.size)
    (hRead : readClosureMetadata s₁ dispatch descriptors a = .ok md)
    (hBytes : ∀ x, a.value ≤ x → x < a.value + headerBytes →
      s₂.memory.readByte x = s₁.memory.readByte x) :
    readClosureMetadata s₂ dispatch descriptors a = .ok md := by
  obtain ⟨hHdr, hLook, hDesc, hT, hD, hAr, hFx, hSz⟩ := closureMetadata_facts hRead
  have hHdr₂ := readClosureHeader_of_bytes_eq hSize hHdr hBytes
  unfold readClosureMetadata
  simp only [hHdr₂, hLook, hDesc, hSz, beq_self_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  cases md
  simp only [ClosureMetadata.mk.injEq, true_and, and_true] at hT hD hAr hFx ⊢
  exact ⟨hT.symm, hD.symm, hAr.symm, hFx.symm⟩

/-- Under `StoreView` and `ClosureJustified`, the closure metadata in `a` and
in the mirrored resident memory `t` (`ResidentMemoryRel t b.mem`) agree
identically. -/
theorem liveClosure_mirrors {start g : Nat} {a : Store Host} {b : Store Unit}
    {bits : UInt32} {md : ClosureMetadata}
    (sv : StoreView start g a b)
    (hJust : ClosureJustified a [.i32 bits])
    (hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md) :
    ∃ t, ResidentMemoryRel t b.mem ∧
      Mirrors start a.host.runtime.heap t ∧
      readClosureMetadata t a.host.closureDispatch a.host.closureDescriptors
        (Word32.ofUInt32 bits) = .ok md := by
  obtain ⟨tables, h, am, memRel, _, _, w, l, c, hArgEq, hVal, hLiveSpec, _⟩ := hJust
  have hW : Word32.ofUInt32 bits = w := by
    simp only [objectArg, List.cons.injEq, Value.i32.injEq, and_true] at hArgEq
    rw [hArgEq, Word32.ofUInt32_ofNat_value]
  rw [hW] at hMd ⊢
  obtain ⟨hCell, hCellLive⟩ : h[l]? = some c ∧ c.live = true := by
    unfold Spec.live Spec.need Spec.ensure at hLiveSpec
    cases hAt : h[l]? with
    | none => simp [hAt, Bind.bind, Except.bind] at hLiveSpec
    | some cell =>
        rw [hAt] at hLiveSpec
        cases hLv : cell.live with
        | false => simp [hLv, Bind.bind, Except.bind] at hLiveSpec
        | true =>
            simp only [hLv, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at hLiveSpec
            subst hLiveSpec; exact ⟨rfl, hLv⟩
  have hMap : am l = some w := by
    cases hVal with
    | heap _ _ hM _ => exact hM
  obtain ⟨t, hResMem, hMir⟩ := sv.memory
  obtain ⟨hHdr, _, _, _, _, _, _, _⟩ := closureMetadata_facts hMd
  obtain ⟨_, _, _, hLiveHdr, _, _, _, _⟩ := closureHeader_facts hHdr
  obtain ⟨_, _, _, hAllocGe, _, hInside⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts a.host.runtime.heap w md.header hLiveHdr
  have hBytes : ∀ x, w.value ≤ x → x < w.value + headerBytes →
      t.memory.readByte x = a.host.runtime.heap.memory.readByte x := by
    intro x hLo hHi
    have hOwn := hMir.own memRel.2.blocks hCell hCellLive hMap hLiveHdr hLo (by omega)
    exact readByte_of_get (hMir.bytes x hOwn (by omega)) (by omega)
  exact ⟨t, hResMem, hMir, readClosureMetadata_of_bytes_eq hMir.size hMd hBytes⟩

private def NotExhaustedMem (me : MemoryError) : Prop :=
  ∀ r, me ≠ .addressSpaceExhausted r

private def NotExhaustedErr (e : ConcreteError) : Prop :=
  (∀ r, e.toTrap ≠ .target (.memory (.addressSpaceExhausted r))) ∧
  (∀ w, e.toTrap ≠ .target (.hostExhausted w))

private theorem notExhaustedErr_ofMemory {me : MemoryError} (h : NotExhaustedMem me) :
    NotExhaustedErr (.ofMemory me) := by
  cases me with
  | addressSpaceExhausted r => exact absurd rfl (h r)
  | deadObject _ => exact (by constructor <;> (intro _ h'; cases h'))
  | _ => exact (by constructor <;> (intro _ h'; cases h'))

private theorem readByte_not_exhausted {m : LinearMemory} {addr : Nat} {me : MemoryError}
    (h : m.readByte addr = .error me) : NotExhaustedMem me := by
  unfold LinearMemory.readByte at h
  split at h
  · cases h
  · cases h; intro _ h'; cases h'

private theorem writeByte_not_exhausted {m : LinearMemory} {addr : Nat} {v : UInt8}
    {me : MemoryError} (h : m.writeByte addr v = .error me) : NotExhaustedMem me := by
  unfold LinearMemory.writeByte at h
  split at h
  · cases h
  · cases h; intro _ h'; cases h'

private theorem readUInt32_not_exhausted {m : LinearMemory} {addr : Nat} {me : MemoryError}
    (h : m.readUInt32 addr = .error me) : NotExhaustedMem me := by
  unfold LinearMemory.readUInt32 at h
  simp only [Bind.bind, Except.bind] at h
  cases h0 : m.readByte addr with
  | error e => rw [h0] at h; cases h; exact readByte_not_exhausted h0
  | ok _ =>
      rw [h0] at h
      cases h1 : m.readByte (addr + 1) with
      | error e => rw [h1] at h; cases h; exact readByte_not_exhausted h1
      | ok _ =>
          rw [h1] at h
          cases h2 : m.readByte (addr + 2) with
          | error e => rw [h2] at h; cases h; exact readByte_not_exhausted h2
          | ok _ =>
              rw [h2] at h
              cases h3 : m.readByte (addr + 3) with
              | error e => rw [h3] at h; cases h; exact readByte_not_exhausted h3
              | ok _ => rw [h3] at h; cases h

private theorem writeUInt32_not_exhausted {m : LinearMemory} {addr : Nat} {v : UInt32}
    {me : MemoryError} (h : m.writeUInt32 addr v = .error me) : NotExhaustedMem me := by
  unfold LinearMemory.writeUInt32 at h
  simp only [Bind.bind, Except.bind] at h
  cases h0 : m.writeByte addr (LinearMemory.byte32 v 0) with
  | error e => simp only [h0] at h; cases h; exact writeByte_not_exhausted h0
  | ok m1 =>
      simp only [h0] at h
      cases h1 : m1.writeByte (addr + 1) (LinearMemory.byte32 v 8) with
      | error e => simp only [h1] at h; cases h; exact writeByte_not_exhausted h1
      | ok m2 =>
          simp only [h1] at h
          cases h2 : m2.writeByte (addr + 2) (LinearMemory.byte32 v 16) with
          | error e => simp only [h2] at h; cases h; exact writeByte_not_exhausted h2
          | ok m3 =>
              simp only [h2] at h
              exact writeByte_not_exhausted h

private theorem writeUInt32s_not_exhausted {m : LinearMemory} {addr : Nat} {ws : List UInt32}
    {me : MemoryError} (h : m.writeUInt32s addr ws = .error me) : NotExhaustedMem me := by
  induction ws generalizing m addr with
  | nil => cases h
  | cons w rest ih =>
      unfold LinearMemory.writeUInt32s at h
      simp only [Bind.bind, Except.bind] at h
      cases h0 : m.writeUInt32 addr w with
      | error e => rw [h0] at h; cases h; exact writeUInt32_not_exhausted h0
      | ok m1 => rw [h0] at h; exact ih h

private theorem readWord32_not_exhausted {m : LinearMemory} {addr : Nat} {me : MemoryError}
    (h : m.readWord32 addr = .error me) : NotExhaustedMem me := by
  unfold LinearMemory.readWord32 at h
  simp only [Bind.bind, Except.bind] at h
  cases h0 : m.readUInt32 addr with
  | error e => simp only [h0] at h; cases h; exact readUInt32_not_exhausted h0
  | ok v =>
      have hv : v.toNat < wordModulus := v.toNat_lt
      simp [h0, Word32.ofNat?, hv, pure, Except.pure] at h

private theorem readUInt64_not_exhausted {m : LinearMemory} {addr : Nat} {me : MemoryError}
    (h : m.readUInt64 addr = .error me) : NotExhaustedMem me := by
  unfold LinearMemory.readUInt64 at h
  simp only [Bind.bind, Except.bind] at h
  cases h0 : m.readUInt32 addr with
  | error e => rw [h0] at h; cases h; exact readUInt32_not_exhausted h0
  | ok _ =>
      rw [h0] at h
      cases h1 : m.readUInt32 (addr + 4) with
      | error e => rw [h1] at h; cases h; exact readUInt32_not_exhausted h1
      | ok _ => rw [h1] at h; cases h

private theorem readClosureCapture_not_exhausted {m : LinearMemory} {addr : Nat} {k : AbiKind}
    {me : MemoryError} (h : m.readClosureCapture addr k = .error me) : NotExhaustedMem me := by
  unfold LinearMemory.readClosureCapture at h
  cases hVt : k.valueType with
  | i32 =>
      simp only [hVt, Bind.bind, Except.bind] at h
      cases h0 : m.readWord32 addr with
      | error e => rw [h0] at h; cases h; exact readWord32_not_exhausted h0
      | ok _ =>
          rw [h0] at h
          cases h1 : m.readUInt32 (addr + 4) with
          | error e => rw [h1] at h; cases h; exact readUInt32_not_exhausted h1
          | ok p =>
              rw [h1] at h
              by_cases hp : (p == 0) = true
              · simp [hp, pure, Except.pure] at h
              · simp only [hp] at h; cases h; intro _ h'; cases h'
  | i64 =>
      simp only [hVt, Bind.bind, Except.bind] at h
      cases h0 : m.readUInt64 addr with
      | error e => simp only [h0] at h; cases h; exact readUInt64_not_exhausted h0
      | ok _ => simp [h0, pure, Except.pure] at h
  | f32 =>
      simp only [hVt, Bind.bind, Except.bind] at h
      cases h0 : m.readUInt32 addr with
      | error e => rw [h0] at h; cases h; exact readUInt32_not_exhausted h0
      | ok _ =>
          rw [h0] at h
          cases h1 : m.readUInt32 (addr + 4) with
          | error e => rw [h1] at h; cases h; exact readUInt32_not_exhausted h1
          | ok p =>
              rw [h1] at h
              by_cases hp : (p == 0) = true
              · simp [hp, pure, Except.pure] at h
              · simp only [hp] at h; cases h; intro _ h'; cases h'
  | f64 =>
      simp only [hVt, Bind.bind, Except.bind] at h
      cases h0 : m.readUInt64 addr with
      | error e => simp only [h0] at h; cases h; exact readUInt64_not_exhausted h0
      | ok _ => simp [h0, pure, Except.pure] at h

private theorem headerRead_not_exhausted {m : LinearMemory} {w : Word32} {me : MemoryError}
    (h : Header.read m w = .error me) : NotExhaustedMem me := by
  unfold Header.read at h
  simp only [Bind.bind, Except.bind] at h
  cases h0 : m.readUInt32 (w.value + headerKindOffset) with
  | error e => rw [h0] at h; cases h; exact readUInt32_not_exhausted h0
  | ok kc =>
      rw [h0] at h
      cases hOf : ObjectKind.ofCode? kc with
      | none => simp only [hOf] at h; cases h; intro _ h'; cases h'
      | some _ =>
          simp only [hOf] at h
          cases h1 : m.readUInt32 (w.value + headerFlagsOffset) with
          | error e => rw [h1] at h; cases h; exact readUInt32_not_exhausted h1
          | ok _ =>
              rw [h1] at h
              cases h2 : m.readUInt32 (w.value + headerRefCountOffset) with
              | error e => rw [h2] at h; cases h; exact readUInt32_not_exhausted h2
              | ok _ =>
                  rw [h2] at h
                  cases h3 : m.readUInt32 (w.value + headerAllocationBytesOffset) with
                  | error e => rw [h3] at h; cases h; exact readUInt32_not_exhausted h3
                  | ok _ =>
                      rw [h3] at h
                      cases h4 : m.readUInt32 (w.value + headerAux0Offset) with
                      | error e => rw [h4] at h; cases h; exact readUInt32_not_exhausted h4
                      | ok _ =>
                          rw [h4] at h
                          cases h5 : m.readUInt32 (w.value + headerAux1Offset) with
                          | error e => rw [h5] at h; cases h; exact readUInt32_not_exhausted h5
                          | ok _ =>
                              rw [h5] at h
                              cases h6 : m.readUInt32 (w.value + headerAux2Offset) with
                              | error e => rw [h6] at h; cases h; exact readUInt32_not_exhausted h6
                              | ok _ =>
                                  rw [h6] at h
                                  cases h7 : m.readUInt32 (w.value + headerAux3Offset) with
                                  | error e => rw [h7] at h; cases h; exact readUInt32_not_exhausted h7
                                  | ok _ => rw [h7] at h; cases h

private theorem readLiveHeader_not_exhausted {s : MemoryState} {w : Word32} {me : MemoryError}
    (h : s.readLiveHeader w = .error me) : NotExhaustedMem me := by
  unfold MemoryState.readLiveHeader at h
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases hR : Header.read s.memory w with
    | error e => simp only [hR] at h; cases h; exact headerRead_not_exhausted hR
    | ok hdr =>
        simp only [hR] at h
        repeat' split at h
        all_goals first
          | (cases h; intro _ h'; cases h')
          | cases h
  · cases h; intro _ h'; cases h'

private theorem writeLiveHeader_not_exhausted {s : MemoryState} {w : Word32} {hdr : Header}
    {e : ConcreteError} (h : writeLiveHeader s w hdr = .error e) : NotExhaustedErr e := by
  unfold writeLiveHeader at h
  simp only [Bind.bind, Except.bind] at h
  cases hW : Header.write s.memory w hdr with
  | error me =>
      simp only [hW, liftMemory, Except.error.injEq] at h
      subst h; exact notExhaustedErr_ofMemory (writeUInt32s_not_exhausted hW)
  | ok _ => simp [hW, liftMemory, pure, Except.pure] at h

private theorem ofFnM_not_exhausted {α : Type} {n : Nat} (f : Fin n → Except ConcreteError α)
    (hf : ∀ i e, f i = .error e → NotExhaustedErr e)
    {e : ConcreteError} (h : List.ofFnM f = .error e) : NotExhaustedErr e := by
  induction n with
  | zero => simp [List.ofFnM, pure, Except.pure] at h
  | succ n ih =>
      rw [List.ofFnM_succ] at h
      simp only [Bind.bind, Except.bind] at h
      cases h0 : f 0 with
      | error e0 =>
          simp only [h0, Except.error.injEq] at h
          subst h; exact hf 0 e0 h0
      | ok _ =>
          simp only [h0] at h
          cases hTail : List.ofFnM (fun i : Fin n => f i.succ) with
          | error e' =>
              simp only [hTail, Except.error.injEq] at h
              subst h; exact ih (fun i => f i.succ) (fun i => hf i.succ) hTail
          | ok _ => simp [hTail, pure, Except.pure] at h

private theorem readConstructorHeader_not_exhausted {s : MemoryState} {w : Word32}
    {e : ConcreteError} (h : readConstructorHeader s w = .error e) : NotExhaustedErr e := by
  unfold readConstructorHeader at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases hL : s.readLiveHeader w with
    | error me =>
        simp only [hL, liftMemory] at h; cases h
        exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted hL)
    | ok hdr =>
        simp only [hL, liftMemory] at h
        split at h
        · cases h
        · cases h; constructor <;> (intro _ h'; cases h')
  · cases h; constructor <;> (intro _ h'; cases h')

private theorem readObjectField_not_exhausted {s : MemoryState} {w : Word32} {idx : Nat}
    {e : ConcreteError} (h : readObjectField s w idx = .error e) : NotExhaustedErr e := by
  unfold readObjectField at h
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases hC : readConstructorHeader s w with
  | error e' =>
      simp only [hC] at h; cases h
      exact readConstructorHeader_not_exhausted hC
  | ok hdr =>
      simp only [hC] at h
      split at h
      · unfold liftMemory at h
        cases hR : s.memory.readWord32 (w.value + headerBytes + target.semanticSlotBytes * idx) with
        | error me => simp only [hR] at h; cases h; exact notExhaustedErr_ofMemory (readWord32_not_exhausted hR)
        | ok _ => simp [hR] at h
      · cases h; constructor <;> (intro _ h'; cases h')

private theorem readClosureCaptures_not_exhausted {s : MemoryState} {w : Word32}
    {idx : Nat} {ks : List AbiKind} {e : ConcreteError}
    (h : readClosureCaptures s w idx ks = .error e) : NotExhaustedErr e := by
  induction ks generalizing idx with
  | nil => cases h
  | cons k rest ih =>
      unfold readClosureCaptures at h
      cases hR : s.memory.readClosureCapture (closureCaptureAddress w.value idx) k with
      | error me =>
          simp only [hR, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at h
          subst h; exact notExhaustedErr_ofMemory (readClosureCapture_not_exhausted hR)
      | ok lane =>
          simp only [hR, liftMemory, Bind.bind, Except.bind] at h
          cases hRest : readClosureCaptures s w (idx + 1) rest with
          | error e' =>
              simp only [hRest, Except.error.injEq] at h
              subst h; exact ih hRest
          | ok _ => simp [hRest, pure, Except.pure] at h

private theorem readClosureOwnedReferences_not_exhausted {s : MemoryState} {w : Word32}
    {idx : Nat} {ks : List AbiKind} {e : ConcreteError}
    (h : readClosureOwnedReferences s w idx ks = .error e) : NotExhaustedErr e := by
  induction ks generalizing idx with
  | nil => cases h
  | cons k rest ih =>
      unfold readClosureOwnedReferences at h
      split at h
      · cases hR : s.memory.readClosureCapture (closureCaptureAddress w.value idx) k with
        | error me =>
            simp only [hR, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at h
            subst h; exact notExhaustedErr_ofMemory (readClosureCapture_not_exhausted hR)
        | ok lane =>
            simp only [hR, liftMemory, Bind.bind, Except.bind] at h
            cases lane with
            | word32 _ =>
                cases hRest : readClosureOwnedReferences s w (idx + 1) rest with
                | error e' =>
                    simp only [hRest, Except.error.injEq] at h
                    subst h; exact ih hRest
                | ok _ => simp [hRest, pure, Except.pure] at h
            | word64 _ | float32Bits _ | float64Bits _ =>
                cases h; exact (by constructor <;> (intro _ h'; cases h'))
      · exact ih h

private theorem retainClosureCapture_not_exhausted {s : MemoryState} {w : Word32}
    {e : ConcreteError} (h : retainClosureCapture s w = .error e) : NotExhaustedErr e := by
  unfold retainClosureCapture at h
  split at h
  · cases h
  · unfold incrementReference at h
    split at h
    · split at h
      · cases h
      · cases h; exact (by constructor <;> (intro _ h'; cases h'))
    · cases hL : s.readLiveHeader w with
      | error me =>
          simp only [hL, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at h
          subst h; exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted hL)
      | ok hdr =>
          simp only [hL, liftMemory, Bind.bind, Except.bind] at h
          repeat' split at h
          all_goals first
            | (cases h; constructor <;> (intro _ h'; cases h'))
            | exact writeLiveHeader_not_exhausted h
            | cases h
    · split at h
      · cases h
      · cases h; exact (by constructor <;> (intro _ h'; cases h'))
    · cases h; exact (by constructor <;> (intro _ h'; cases h'))

private theorem decrementReferenceOnceFuel_not_exhausted {fuel : Nat} {s : MemoryState}
    {w : Word32} {chk : Bool} {ds : ClosureDescriptorTable} {e : ConcreteError}
    (h : decrementReferenceOnceFuel fuel s w chk ds = .error e) : NotExhaustedErr e := by
  induction fuel generalizing s w chk with
  | zero =>
      unfold decrementReferenceOnceFuel at h
      split at h
      · split at h
        · cases h
        · cases h; constructor <;> (intro _ h'; cases h')
      · cases hL : s.readLiveHeader w with
        | error me =>
            simp only [hL, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at h
            subst h; exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted hL)
        | ok hdr =>
            simp only [hL, liftMemory, Bind.bind, Except.bind] at h
            repeat' split at h
            all_goals first
              | (cases h; constructor <;> (intro _ h'; cases h'))
              | cases h
      · split at h
        · cases h
        · cases h; constructor <;> (intro _ h'; cases h')
      · cases h; constructor <;> (intro _ h'; cases h')
  | succ f ih =>
      unfold decrementReferenceOnceFuel at h
      split at h
      · split at h
        · cases h
        · cases h; constructor <;> (intro _ h'; cases h')
      · cases hL : s.readLiveHeader w with
        | error me =>
            simp only [hL, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at h
            subst h; exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted hL)
        | ok hdr =>
            simp only [hL, liftMemory, Bind.bind, Except.bind] at h
            by_cases hProm : hdr.isPromotedTag = true
            · simp only [hProm, ↓reduceIte] at h
              split at h
              · cases h
              · cases h; constructor <;> (intro _ h'; cases h')
            · simp only [hProm, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hPF : (hdr.persistent || hdr.isFrozen) = true
              · simp only [hPF, ↓reduceIte] at h; cases h
              · simp only [hPF, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hZ : (hdr.refCount == 0) = true
                · simp only [hZ, ↓reduceIte] at h
                  cases h; constructor <;> (intro _ h'; cases h')
                · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hGt : 1 < hdr.refCount.toNat
                  · simp only [hGt, ↓reduceIte] at h
                    exact writeLiveHeader_not_exhausted h
                  · simp only [hGt, ↓reduceIte] at h
                    cases hOwn : readOwnedReferences s w hdr ds with
                    | error e' =>
                        simp only [hOwn, Except.error.injEq] at h; subst h
                        unfold readOwnedReferences at hOwn
                        cases hk : hdr.kind <;> simp only [hk] at hOwn
                        · exact ofFnM_not_exhausted _ (fun _ _ hF => readObjectField_not_exhausted hF) hOwn
                        · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOwn
                          cases hD : ds.lookup? hdr.aux3 with
                          | none => simp only [hD] at hOwn; cases hOwn; constructor <;> (intro _ h'; cases h')
                          | some ks =>
                              simp only [hD] at hOwn
                              split at hOwn
                              · exact readClosureOwnedReferences_not_exhausted hOwn
                              · cases hOwn; constructor <;> (intro _ h'; cases h')
                        · cases hOwn
                        · cases hOwn
                        · cases hOwn
                        · cases hOwn
                        · cases hOwn
                        · split at hOwn
                          · unfold readResidentArrayOwnedReferences at hOwn
                            simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOwn
                            split at hOwn
                            · exact ofFnM_not_exhausted _ (fun i _ hF => by
                                unfold liftMemory at hF
                                cases hR : s.memory.readWord32 (w.value + headerBytes + target.semanticSlotBytes * i) with
                                | error me => simp only [hR] at hF; cases hF; exact notExhaustedErr_ofMemory (readWord32_not_exhausted hR)
                                | ok _ => simp [hR] at hF) hOwn
                            · cases hOwn; constructor <;> (intro _ h'; cases h')
                          · cases hOwn
                        · cases hOwn; constructor <;> (intro _ h'; cases h')
                    | ok owned =>
                        simp only [hOwn] at h
                        cases hW : writeLiveHeader s w hdr.forRelease with
                        | error e' =>
                            simp only [hW, Except.error.injEq] at h; subst h
                            exact writeLiveHeader_not_exhausted hW
                        | ok s' =>
                            simp only [hW] at h
                            have hFold : ∀ (ws : List Word32) (st : MemoryState),
                                ws.foldlM (init := st) (fun st' ch => decrementReferenceOnceFuel f st' ch true ds) = .error e →
                                NotExhaustedErr e := by
                              intro ws
                              induction ws with
                              | nil => intro _ h0; cases h0
                              | cons ch r ihr =>
                                  intro st h0
                                  simp only [List.foldlM_cons, Bind.bind, Except.bind] at h0
                                  cases h1 : decrementReferenceOnceFuel f st ch true ds with
                                  | error e2 => rw [h1] at h0; cases h0; exact ih h1
                                  | ok st' => rw [h1] at h0; exact ihr st' h0
                            exact hFold owned s' h
      · split at h
        · cases h
        · cases h; constructor <;> (intro _ h'; cases h')
      · cases h; constructor <;> (intro _ h'; cases h')

private theorem readClosureHeader_not_exhausted {s : MemoryState} {w : Word32}
    {e : ConcreteError} (h : readClosureHeader s w = .error e) : NotExhaustedErr e := by
  unfold readClosureHeader at h
  simp only [Bind.bind, Except.bind] at h
  by_cases hCls : w.classify = .heap
  · simp only [hCls, ↓reduceIte] at h
    cases hL : s.readLiveHeader w with
    | error me =>
        simp only [hL, liftMemory, Except.error.injEq] at h
        subst h; exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted hL)
    | ok hdr =>
        simp only [hL, liftMemory] at h
        by_cases hK : (hdr.kind == .closure) = true
        · simp only [hK, ↓reduceIte] at h
          split at h
          · cases h
          · cases h; exact (by constructor <;> (intro _ h'; cases h'))
        · simp only [hK] at h; cases h
          exact (by constructor <;> (intro _ h'; cases h'))
  · simp only [hCls] at h; cases h
    exact (by constructor <;> (intro _ h'; cases h'))

private theorem readClosureMetadata_not_exhausted {s : MemoryState}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {w : Word32} {e : ConcreteError}
    (h : readClosureMetadata s dispatch descriptors w = .error e) : NotExhaustedErr e := by
  unfold readClosureMetadata at h
  simp only [Bind.bind, Except.bind] at h
  cases hHdr : readClosureHeader s w with
  | error e' =>
      simp only [hHdr, Except.error.injEq] at h; subst h
      exact readClosureHeader_not_exhausted hHdr
  | ok hdr =>
      simp only [hHdr] at h
      cases hFn : dispatch.lookup? hdr.aux0 with
      | none => simp only [hFn] at h; cases h; exact (by constructor <;> (intro _ h'; cases h'))
      | some fn =>
          simp only [hFn] at h
          cases hDesc : descriptors.lookup? hdr.aux3 with
          | none => simp only [hDesc] at h; cases h; exact (by constructor <;> (intro _ h'; cases h'))
          | some ks =>
              simp only [hDesc] at h
              split at h
              · cases h
              · cases h; exact (by constructor <;> (intro _ h'; cases h'))

/-- `closureMatchesFn` never traps with `HostedExhausted`. -/
theorem closureMatchesFn_not_hostedExhausted (fn : Lean.Name) (arity fixed : Nat)
    {a a' : Store Host} {args : List Value} {msg : String}
    (hTrap : (closureMatchesFn fn arity fixed).invoke a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  change closureMatchesStep fn arity fixed a args = .Trap a' msg at hTrap
  unfold closureMatchesStep at hTrap
  dsimp only [clearFailure] at hTrap
  have hOfNotEx : ∀ (err : ConcreteError), NotExhaustedErr err →
      ∀ s, s.host.failure? = some (.runtime err.toTrap) → ¬ HostedExhausted s := by
    intro err ⟨h1, h2⟩ s hF hEx
    rcases hEx with ⟨r, hEq⟩ | ⟨w, hEq⟩
    · rw [hF] at hEq; simp only [Option.some.injEq, HostFailure.runtime.injEq] at hEq; exact h1 r hEq
    · rw [hF] at hEq; simp only [Option.some.injEq, HostFailure.runtime.injEq] at hEq; exact h2 w hEq
  cases args with
  | nil =>
      simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
      obtain ⟨rfl, _⟩ := hTrap
      intro hEx; rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
  | cons v rest =>
      cases rest with
      | cons _ _ =>
          simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
          obtain ⟨rfl, _⟩ := hTrap
          intro hEx; rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
      | nil =>
          cases v with
          | i32 bits =>
              dsimp only at hTrap
              cases hM : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
                  a.host.closureDescriptors (Word32.ofUInt32 bits) fn arity fixed with
              | error err =>
                  rw [hM] at hTrap
                  simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
                  obtain ⟨rfl, _⟩ := hTrap
                  unfold Fir.Wasm.Concrete.closureMatches at hM
                  cases hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
                      a.host.closureDescriptors (Word32.ofUInt32 bits) with
                  | ok _ => simp [hMd, Bind.bind, Except.bind, pure, Except.pure] at hM
                  | error e =>
                      simp only [hMd, Bind.bind, Except.bind, Except.error.injEq] at hM
                      subst e
                      exact hOfNotEx err (readClosureMetadata_not_exhausted hMd) _ rfl
              | ok matched =>
                  rw [hM] at hTrap; dsimp only at hTrap
                  by_cases hZero : (matched == 0) = true
                  · simp only [hZero, ↓reduceIte] at hTrap; cases hTrap
                  · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hTrap
                    cases hTake : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
                        a.host.closureDescriptors (Word32.ofUInt32 bits) with
                    | ok _ => rw [hTake] at hTrap; cases hTrap
                    | error err =>
                        rw [hTake] at hTrap
                        simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
                        obtain ⟨rfl, _⟩ := hTrap
                        refine hOfNotEx err ?_ _ rfl
                        unfold takeClosureApplication at hTake
                        simp only [Bind.bind, Except.bind] at hTake
                        cases hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
                            a.host.closureDescriptors (Word32.ofUInt32 bits) with
                        | error e =>
                            simp only [hMd, Except.error.injEq] at hTake; subst hTake
                            exact readClosureMetadata_not_exhausted hMd
                        | ok md =>
                            simp only [hMd] at hTake
                            cases hCaps : readClosureCaptures a.host.runtime.heap (Word32.ofUInt32 bits) 0 md.captureKinds.toList with
                            | error e =>
                                simp only [hCaps, Except.error.injEq] at hTake; subst hTake
                                exact readClosureCaptures_not_exhausted hCaps
                            | ok caps =>
                                simp only [hCaps] at hTake
                                by_cases hP : md.header.persistent = true
                                · simp only [hP, ↓reduceIte] at hTake; cases hTake
                                · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hTake
                                  by_cases hR0 : (md.header.refCount == 0) = true
                                  · simp only [hR0, ↓reduceIte] at hTake; cases hTake
                                    exact (by constructor <;> (intro _ h'; cases h'))
                                  · simp only [hR0, Bool.false_eq_true, ↓reduceIte] at hTake
                                    by_cases hR1 : (md.header.refCount == 1) = true
                                    · simp only [hR1, ↓reduceIte] at hTake
                                      cases hDel : deleteObject a.host.runtime.heap (Word32.ofUInt32 bits) with
                                      | ok _ => simp [hDel, pure, Except.pure] at hTake
                                      | error e =>
                                          simp only [hDel, Except.error.injEq] at hTake; subst hTake
                                          unfold deleteObject at hDel
                                          split at hDel
                                          · cases hDel
                                          · split at hDel
                                            · cases hL : a.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) with
                                              | error me =>
                                                  simp only [hL, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at hDel
                                                  subst hDel; exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted hL)
                                              | ok hdr =>
                                                  simp only [hL, liftMemory, Bind.bind, Except.bind] at hDel
                                                  split at hDel
                                                  · cases hDel; exact (by constructor <;> (intro _ h'; cases h'))
                                                  · exact writeLiveHeader_not_exhausted hDel
                                            · cases hDel; exact (by constructor <;> (intro _ h'; cases h'))
                                    · simp only [hR1, Bool.false_eq_true, ↓reduceIte] at hTake
                                      cases hOwn : readClosureOwnedReferences a.host.runtime.heap (Word32.ofUInt32 bits) 0 md.captureKinds.toList with
                                      | error e =>
                                          simp only [hOwn, Except.error.injEq] at hTake; subst hTake
                                          exact readClosureOwnedReferences_not_exhausted hOwn
                                      | ok owned =>
                                          simp only [hOwn] at hTake
                                          cases hDec : decrementReferenceOnce a.host.runtime.heap (Word32.ofUInt32 bits) true a.host.closureDescriptors with
                                          | error e =>
                                              simp only [hDec, Except.error.injEq] at hTake; subst hTake
                                              exact decrementReferenceOnceFuel_not_exhausted hDec
                                          | ok s' =>
                                              simp only [hDec] at hTake
                                              have hFold : ∀ (ws : List Word32) (st : MemoryState),
                                                  ws.foldlM (init := st) (fun st' ch => retainClosureCapture st' ch) = .error err →
                                                  NotExhaustedErr err := by
                                                intro ws
                                                induction ws with
                                                | nil => intro _ h0; cases h0
                                                | cons ch r ihr =>
                                                    intro st h0
                                                    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h0
                                                    cases h1 : retainClosureCapture st ch with
                                                    | error e2 => rw [h1] at h0; cases h0; exact retainClosureCapture_not_exhausted h1
                                                    | ok st' => rw [h1] at h0; exact ihr st' h0
                                              cases hRet : owned.foldlM (init := s') (fun st' ch => retainClosureCapture st' ch) with
                                              | error e =>
                                                  simp only [hRet, Except.error.injEq] at hTake; subst hTake
                                                  exact hFold owned s' hRet
                                              | ok _ => simp [hRet, pure, Except.pure] at hTake
          | _ =>
              simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
              obtain ⟨rfl, _⟩ := hTrap
              intro hEx; rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq

/-- Under `CallGuard.strict.wrap`, `.closureMatches` never traps with `HostedExhausted`. -/
theorem closureMatches_strict_not_hostedExhausted (fn : Lean.Name) (arity fixed : Nat)
    {a a' : Store Host} {args : List Value} {msg : String}
    (hTrap : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)).invoke a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  rcases strict_trap hTrap with rfl | ⟨_, raw⟩
  · exact hostedExhausted_not_refused a
  · exact closureMatchesFn_not_hostedExhausted fn arity fixed raw

/-! ## 2. Linked persistent closure match (`takeClosureApplicationFunction` + `closureMatchFunction`) -/

private theorem instructions_append_eq {sm : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {lbls : List (Option FVarId)} {xs ys : List Fir.Wasm.Instruction} {prog : Wasm.Program}
    (h : FirTalos.instructions sm fn lbls (xs ++ ys) = .ok prog) :
    ∃ px py, FirTalos.instructions sm fn lbls xs = .ok px ∧
      FirTalos.instructions sm fn lbls ys = .ok py ∧ prog = px ++ py := by
  induction xs generalizing prog with
  | nil =>
      exact ⟨[], prog, by simp [FirTalos.instructions, pure, Except.pure], h, rfl⟩
  | cons x rest ih =>
      simp only [List.cons_append, FirTalos.instructions, Bind.bind, Except.bind] at h ⊢
      cases hx : FirTalos.instruction sm fn lbls x with
      | error e => rw [hx] at h; cases h
      | ok ix =>
          rw [hx] at h; dsimp only at h
          cases hRest : FirTalos.instructions sm fn lbls (rest ++ ys) with
          | error e => rw [hRest] at h; cases h
          | ok pr =>
              rw [hRest] at h; simp only [pure, Except.pure, Except.ok.injEq] at h
              obtain ⟨px, py, hpx, hpy, rfl⟩ := ih hRest
              exact ⟨ix :: px, py, by rw [hpx]; rfl, hpy, by rw [← h]; rfl⟩

private theorem instructions_ifElse_eq {sm : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {lbls : List (Option FVarId)} {t e : List Fir.Wasm.Instruction} {prog : Wasm.Program}
    (h : FirTalos.instructions sm fn lbls [.ifElse t e] = .ok prog) :
    ∃ pt pe, FirTalos.instructions sm fn (none :: lbls) t = .ok pt ∧
      FirTalos.instructions sm fn (none :: lbls) e = .ok pe ∧
      prog = [.iff 0 0 pt pe] := by
  simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind] at h
  cases ht : FirTalos.instructions sm fn (none :: lbls) t with
  | error _ => simp [ht] at h
  | ok pt =>
      simp only [ht] at h
      cases he : FirTalos.instructions sm fn (none :: lbls) e with
      | error _ => simp [he] at h
      | ok pe =>
          simp only [he, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨pt, pe, rfl, rfl, h.symm⟩

/-- Walks `closureDescriptorApplicationBody` from `index` to `hdr.aux3.toNat`
for ANY persistent live closure (`hdr.persistent = true`), executing the
persistent branch of `beginClosureApplication` without ever touching linear
memory or entering `ordinaryBody`. -/
private theorem wp_closureDescriptorBody_persistent
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {descriptors : Array (Array AbiKind)} {objGlobal remGlobal : Nat}
    {index : Nat} {recycle : Bool}
    {lbls : List (Option FVarId)}
    {symBody : List Fir.Wasm.Instruction} {prog : Wasm.Program}
    (hParams : f.params = #[(objectParam, .tobject)])
    (hLocals : f.locals = #[(closureRefCountLocal, .uint32)])
    (hDescBody : closureDescriptorApplicationBody descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) index recycle = .ok symBody)
    (hAdapt : FirTalos.instructions sm f lbls symBody = .ok prog)
    {n : Wasm.Module} {Q : Wasm.Assertion Unit} {b : Store Unit}
    {a : UInt32} {hdr : Header} {captureKinds : Array AbiKind} {rest : Wasm.Program}
    (hLe : index ≤ hdr.aux3.toNat)
    (hAt : descriptors[hdr.aux3.toNat]? = some captureKinds)
    (hw : LiveHeaderWords b.mem a hdr)
    (hm : LiveHeaderMem b.mem a hdr)
    (hPers : hdr.persistent = true)
    (hAux2 : hdr.aux2.toNat = captureKinds.size)
    (hObjZ : b.globals.globals[objGlobal]? = some (.i32 0))
    (hRemB : ∃ v, b.globals.globals[remGlobal]? = some v)
    (hNe : objGlobal ≠ remGlobal)
    (hCont : ∀ (projCount : UInt32),
      projCount = UInt32.ofNat (projectedCaptureCount captureKinds) →
      let b' : Store Unit :=
        if projCount == 0 then
          { b with globals := {
              globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) } }
        else
          { b with globals := {
              globals := (b.globals.globals.set objGlobal (.i32 a)).set remGlobal (.i32 projCount) } }
      Wasm.wp n rest Q b' ⟨[.i32 a], [.i32 0], []⟩ {}) :
    Wasm.wp n (prog ++ rest) Q b ⟨[.i32 a], [.i32 0], []⟩ {} := by
  have hObj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0 := by
    rw [hParams, hLocals]; decide
  have hLtSz : hdr.aux3.toNat < descriptors.size := (Array.getElem?_eq_some_iff.mp hAt).1
  have hIndexLt : index < descriptors.size := Nat.lt_of_le_of_lt hLe hLtSz
  unfold closureDescriptorApplicationBody at hDescBody
  simp only [hIndexLt, ↓reduceDIte, Bind.bind, Except.bind] at hDescBody
  cases hDid : checkedClosureWord index with
  | error _ => rw [hDid] at hDescBody; cases hDescBody
  | ok didW =>
      rw [hDid] at hDescBody; dsimp only at hDescBody
      cases hFix : checkedClosureWord descriptors[index].size with
      | error _ => rw [hFix] at hDescBody; cases hDescBody
      | ok fixW =>
          rw [hFix] at hDescBody; dsimp only at hDescBody
          cases hBeg : beginClosureApplication (ClosureApplicationGlobals.mk objGlobal remGlobal)
              descriptors[index] recycle with
          | error _ => rw [hBeg] at hDescBody; cases hDescBody
          | ok begSym =>
              rw [hBeg] at hDescBody; dsimp only at hDescBody
              cases hRestSym : closureDescriptorApplicationBody descriptors
                  (ClosureApplicationGlobals.mk objGlobal remGlobal) (index + 1) recycle with
              | error _ => rw [hRestSym] at hDescBody; cases hDescBody
              | ok restSym =>
                  rw [hRestSym] at hDescBody
                  simp only [pure, Except.pure, Except.ok.injEq] at hDescBody
                  subst symBody
                  have hDidEq : index < UInt32.size ∧ didW = UInt32.ofNat index := by
                    unfold checkedClosureWord at hDid
                    split at hDid
                    · rename_i hLt; simp only [pure, Except.pure, Except.ok.injEq] at hDid
                      exact ⟨hLt, hDid.symm⟩
                    · cases hDid
                  have hFixEq : descriptors[index].size < UInt32.size ∧
                      fixW = UInt32.ofNat descriptors[index].size := by
                    unfold checkedClosureWord at hFix
                    split at hFix
                    · rename_i hLt; simp only [pure, Except.pure, Except.ok.injEq] at hFix
                      exact ⟨hLt, hFix.symm⟩
                    · cases hFix
                  simp only [equalsConst, offset, headerAux3Offset,
                    headerAux2Offset, List.cons_append, List.nil_append, FirTalos.instructions,
                    FirTalos.instruction, hObj, Bind.bind, Except.bind, pure, Except.pure] at hAdapt
                  cases hBegProg : FirTalos.instructions sm f (none :: none :: lbls) begSym with
                  | error _ => rw [hBegProg] at hAdapt; cases hAdapt
                  | ok begProg =>
                      rw [hBegProg] at hAdapt; dsimp only at hAdapt
                      cases hElseProg : FirTalos.instructions sm f (none :: lbls) restSym with
                      | error _ => rw [hElseProg] at hAdapt; cases hAdapt
                      | ok elseProg =>
                          rw [hElseProg] at hAdapt
                          simp only [Except.ok.injEq] at hAdapt
                          subst prog
                          have hLoc0 (l : List Value) :
                              (⟨[.i32 a], [.i32 0], l⟩ : Locals).get 0 = some (.i32 a) := rfl
                          have hBnd := hw.bound
                          have hBoundWord (i : Nat) (hi : i < 8) :
                              ¬ (a.toNat + (UInt32.ofNat (4 * i)).toNat + 4 > b.mem.pages * 65536) := by
                            have hSmall : (UInt32.ofNat (4 * i)).toNat = 4 * i :=
                              UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
                            rw [hSmall]; unfold headerBytes wasmPageBytes at hBnd; omega
                          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hLoc0,
                            Wasm.wp_load32_cons, hBoundWord 7 (by decide), ite_false, hw.aux3,
                            Wasm.wp_const_cons, Wasm.wp_eq_cons]
                          apply Wasm.wp_iff_cons rfl
                          by_cases hEqIdx : index = hdr.aux3.toNat
                          · -- Matching descriptor index
                            have hCapEq : descriptors[index] = captureKinds := by
                              have hAt' : descriptors[index]? = some captureKinds := by
                                rw [hEqIdx]; exact hAt
                              rw [Array.getElem?_eq_getElem hIndexLt, Option.some.injEq] at hAt'
                              exact hAt'
                            have hAux3Eq : hdr.aux3 = didW := by
                              rw [hDidEq.2, hEqIdx, UInt32.ofNat_toNat]
                            have hAux2Eq : hdr.aux2 = fixW := by
                              rw [hFixEq.2, hCapEq, ← hAux2, UInt32.ofNat_toNat]
                            rw [hAux3Eq]
                            simp only [ite_true]
                            rw [ite_eq_left (by decide)]
                            simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons,
                              hBoundWord 6 (by decide), ite_false, hw.aux2, hAux2Eq,
                              Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
                            apply Wasm.wp_iff_cons rfl
                            rw [ite_eq_left (by decide)]
                            unfold beginClosureApplication at hBeg
                            simp only [Bind.bind, Except.bind] at hBeg
                            cases hPC : checkedClosureWord (projectedCaptureCount descriptors[index]) with
                            | error _ => rw [hPC] at hBeg; cases hBeg
                            | ok pcW =>
                                rw [hPC] at hBeg
                                simp only [pure, Except.pure, Except.ok.injEq] at hBeg
                                have hPCEq : pcW = UInt32.ofNat (projectedCaptureCount captureKinds) := by
                                  unfold checkedClosureWord at hPC
                                  split at hPC
                                  · simp only [pure, Except.pure, Except.ok.injEq] at hPC
                                    rw [← hPC, hCapEq]
                                  · cases hPC
                                rw [← hBeg] at hBegProg
                                obtain ⟨preProg, branchProg, hPreProg, hBranchProg, rfl⟩ :=
                                  instructions_append_eq hBegProg
                                obtain ⟨clearProg, ordProg, hClearProg, _, rfl⟩ :=
                                  instructions_ifElse_eq hBranchProg
                                simp only [equalsConst, loadFlags, offset,
                                  headerFlagsOffset, List.cons_append, List.nil_append,
                                  FirTalos.instructions, FirTalos.instruction, hObj, Bind.bind,
                                  Except.bind, pure, Except.pure, Except.ok.injEq] at hPreProg
                                subst preProg
                                obtain ⟨remV, hRemAt⟩ := hRemB
                                have hObjLt : objGlobal < b.globals.globals.length :=
                                  (List.getElem?_eq_some_iff.mp hObjZ).1
                                have hRemLt : remGlobal < b.globals.globals.length :=
                                  (List.getElem?_eq_some_iff.mp hRemAt).1
                                obtain ⟨fl, hFlRead, _, hPersIff⟩ := hm.flags
                                have hFlPers : fl &&& persistentFlag = persistentFlag :=
                                  hPersIff.mpr hPers
                                simp only [List.cons_append, List.nil_append,
                                  Wasm.wp_globalGet_cons, hObjZ, Wasm.wp_const_cons,
                                  Wasm.wp_eq_cons, ite_true]
                                apply Wasm.wp_iff_cons rfl
                                rw [ite_eq_left (by decide)]
                                have hRemAfterObj :
                                    (b.globals.globals.set objGlobal (.i32 a))[remGlobal]? = some remV := by
                                  rw [List.getElem?_set_ne hNe]; exact hRemAt
                                have hBnd1 : ¬ (a.toNat + (UInt32.ofNat 4).toNat + 4 >
                                    b.mem.pages * 65536) := hBoundWord 1 (by decide)
                                have hFlRead' : b.mem.read32 (a + UInt32.ofNat 4) = fl := hFlRead
                                simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, hLoc0,
                                  Wasm.wp_globalSet_cons, hObjZ, hRemAfterObj,
                                  Wasm.wp_const_cons, Wasm.wp_load32_cons, hBnd1, ite_false,
                                  hFlRead', Wasm.wp_and_cons, UInt32.and_comm persistentFlag fl,
                                  hFlPers, Wasm.wp_eq_cons, ite_true]
                                apply Wasm.wp_iff_cons rfl
                                rw [ite_eq_left (by decide)]
                                by_cases hZero : (pcW == 0) = true
                                · simp only [hZero, ↓reduceIte, clearClosureApplication,
                                    FirTalos.instructions, FirTalos.instruction,
                                    Bind.bind, Except.bind, pure, Except.pure,
                                    Except.ok.injEq] at hClearProg
                                  subst clearProg
                                  have hObjAfter :
                                      ((b.globals.globals.set objGlobal (.i32 a)).set remGlobal (.i32 pcW))[objGlobal]? =
                                      some (.i32 a) := by
                                    rw [List.getElem?_set_ne hNe.symm, List.getElem?_set_self hObjLt]
                                  have hRemAfter :
                                      (((b.globals.globals.set objGlobal (.i32 a)).set remGlobal (.i32 pcW)).set
                                        objGlobal (.i32 0))[remGlobal]? =
                                      some (.i32 pcW) := by
                                    rw [List.getElem?_set_ne hNe,
                                      List.getElem?_set_self (by simpa using hRemLt)]
                                  have hSetObj :
                                      (((b.globals.globals.set objGlobal (.i32 a)).set
                                          remGlobal (.i32 pcW)).set
                                          objGlobal (.i32 0)).set
                                          remGlobal (.i32 0) =
                                      (b.globals.globals.set objGlobal (.i32 0)).set
                                        remGlobal (.i32 0) := by
                                    have hMid :
                                        ((b.globals.globals.set objGlobal (.i32 a)).set
                                            remGlobal (.i32 pcW)).set objGlobal (.i32 0) =
                                        (b.globals.globals.set objGlobal (.i32 0)).set
                                          remGlobal (.i32 pcW) := by
                                      rw [List.set_comm _ _ hNe.symm, List.set_set]
                                    rw [hMid, List.set_set]
                                  simp only [Wasm.wp_const_cons, Wasm.wp_globalSet_cons,
                                    hObjAfter, hRemAfter, Wasm.wp_nil]
                                  rw [hSetObj]
                                  simpa only [hZero, ↓reduceIte, List.take_zero, List.drop_zero,
                                    List.nil_append] using hCont pcW hPCEq
                                · simp only [hZero, Bool.false_eq_true, ↓reduceIte,
                                    FirTalos.instructions, pure, Except.pure,
                                    Except.ok.injEq] at hClearProg
                                  subst clearProg
                                  simp only [Wasm.wp_nil]
                                  simpa only [hZero, Bool.false_eq_true, ↓reduceIte,
                                    List.take_zero, List.drop_zero, List.nil_append] using
                                    hCont pcW hPCEq
                          · -- Non-matching descriptor index: take `elseProg` and recurse
                            have hAux3Ne : hdr.aux3 ≠ didW := by
                              intro hEq
                              apply hEqIdx
                              have := congrArg UInt32.toNat hEq
                              rw [hDidEq.2, UInt32.toNat_ofNat_of_lt' hDidEq.1] at this
                              exact this.symm
                            rw [ite_eq_right (fun h => absurd h hAux3Ne), ite_eq_right (by decide)]
                            have hNext := wp_closureDescriptorBody_persistent
                              (n := n) (index := index + 1) (lbls := none :: lbls)
                              hParams hLocals hRestSym hElseProg (by omega) hAt
                              hw hm hPers hAux2 hObjZ hRemB hNe
                              (rest := []) (Q := fun c => ∃ st' ps ls,
                                c = .Fallthrough st' ⟨ps, ls, []⟩ ∧
                                Wasm.wp n rest Q st' ⟨ps, ls, []⟩ {})
                              (fun projCount hPC => by
                                simp only [Wasm.wp_nil]
                                exact ⟨_, _, _, rfl, hCont projCount hPC⟩)
                            rw [List.append_nil] at hNext
                            exact wp_weaken hNext fun c hc => by
                              rcases hc with ⟨st', ps, ls, rfl, hAfter⟩
                              simpa [Wasm.wp_nil] using hAfter
termination_by descriptors.size - index

/-- Emitted `takeClosureApplicationFunction` executes cleanly on ANY persistent
live closure (`hdr.persistent = true`), leaving linear memory unchanged and
updating only `(objGlobal, remGlobal)`. -/
theorem takeClosureApplication_persistent_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {objGlobal remGlobal takeIdx : Nat} {recycle : Bool}
    {tfSym : Fir.Wasm.Function} {tfWasm : Wasm.Function}
    {s : MemoryState} {b : Store Unit} {bits : UInt32} {md : ClosureMetadata}
    {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    (adaptedTake : FirTalos.function sm tfSym = .ok tfWasm)
    (notImport : n.imports[takeIdx]? = none)
    (found : n.funcs[takeIdx - n.imports.length]? = some tfWasm)
    (hMd : readClosureMetadata s dispatch descriptors (Word32.ofUInt32 bits) = .ok md)
    (hPers : md.header.persistent = true)
    (hObjZ : b.globals.globals[objGlobal]? = some (.i32 0))
    (hRemB : ∃ v, b.globals.globals[remGlobal]? = some v)
    (hNe : objGlobal ≠ remGlobal) :
    let projCount := UInt32.ofNat (projectedCaptureCount md.captureKinds)
    let b' : Store Unit :=
      if projCount == 0 then
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) } }
      else
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 bits)).set remGlobal (.i32 projCount) } }
    TerminatesWith {} n takeIdx b (.i32 bits :: tail)
      (fun final values => final = b' ∧ values = tail) := by
  unfold takeClosureApplicationFunction at emittedTake
  simp only [Bind.bind, Except.bind] at emittedTake
  cases hDesc : closureDescriptorApplicationBody descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) 0 recycle with
  | error _ => rw [hDesc] at emittedTake; cases emittedTake
  | ok descSym =>
      rw [hDesc] at emittedTake
      simp only [pure, Except.pure, Except.ok.injEq] at emittedTake
      subst tfSym
      obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adaptedTake
      have params : tfWasm.params.length = 1 := by rw [paramsEq]; rfl
      have locals_ : tfWasm.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
      have results : tfWasm.results.length = 0 := by rw [resultsEq]; rfl
      let tfDef : Fir.Wasm.Function :=
        { name := takeClosureApplicationName
          params := #[(objectParam, AbiKind.tobject)]
          results := #[]
          locals := #[(closureRefCountLocal, AbiKind.uint32)]
          body := closureHeapBody descSym ++ [.ret] }
      have hBodyAdapted : ∃ body, FirTalos.instructions sm tfDef []
          (closureHeapBody descSym ++ [.ret]) = .ok body ∧
          tfWasm.body = body ++ FirTalos.functionTerminal sm tfDef := by
        cases hI : FirTalos.instructions sm tfDef [] (closureHeapBody descSym ++ [.ret]) with
        | error _ =>
            unfold FirTalos.function at adaptedTake
            rw [hI] at adaptedTake; simp [Bind.bind, Except.bind] at adaptedTake
        | ok body =>
            exact ⟨body, rfl, ResidentPrimitives.adaptedFunction_body_of_exact adaptedTake hI⟩
      obtain ⟨body, hInst, hTfBody⟩ := hBodyAdapted
      obtain ⟨heapProg, retProg, hHeapInst, hRetInst, rfl⟩ := instructions_append_eq hInst
      have hRetEq : retProg = [.ret] := by
        simp only [FirTalos.instructions, FirTalos.instruction, pure, Except.pure,
          Bind.bind, Except.bind, Except.ok.injEq] at hRetInst
        exact hRetInst.symm
      subst hRetEq
      have hObjFVar : FirTalos.findFVar? (tfDef.params.toList ++ tfDef.locals.toList)
          objectParam = some 0 := by
        simp only [tfDef]; decide
      simp only [closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst,
        offset, headerKindOffset, headerFlagsOffset,
        List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction,
        hObjFVar, Bind.bind, Except.bind, pure, Except.pure] at hHeapInst
      cases hDescProg : FirTalos.instructions sm tfDef [none, none, none, none] descSym with
      | error _ => rw [hDescProg] at hHeapInst; cases hHeapInst
      | ok descProg =>
          rw [hDescProg] at hHeapInst
          simp only [Except.ok.injEq] at hHeapInst
          subst heapProg
          obtain ⟨hHdr, _, hDescAt, _, _, _, _, hCapSz⟩ := closureMetadata_facts hMd
          obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
          have hChecks := heapWord_checks hCls
          have hw := liveHeaderWords_of_readLiveHeader memRel hLive
          have hm := liveHeaderMem_of_readLiveHeader memRel hLive
          have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          rw [hWordEq] at hw hm
          apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
          rw [hTfBody]
          simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
            List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc]
          refine wp_closureHeapBody hw hChecks.2.1 hChecks.2.2 hKind ?_
          let projCount := UInt32.ofNat (projectedCaptureCount md.captureKinds)
          let b' : Store Unit :=
            if projCount == 0 then
              { b with globals := {
                  globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) } }
            else
              { b with globals := {
                  globals := (b.globals.globals.set objGlobal (.i32 bits)).set remGlobal (.i32 projCount) } }
          have hBodyWp := wp_closureDescriptorBody_persistent
            (n := n) (index := 0) (lbls := [none, none, none, none])
            rfl rfl hDesc hDescProg (Nat.zero_le _) hDescAt hw hm hPers hCapSz.symm
            hObjZ hRemB hNe (rest := [])
            (Q := fun c => ∃ st' ps ls, c = .Fallthrough st' ⟨ps, ls, []⟩ ∧
              Wasm.wp n ([.ret] ++ FirTalos.functionTerminal sm tfDef)
                (FunctionBodyPost tfWasm (.i32 bits :: tail)
                  (fun final values => final = b' ∧ values = tail))
                st' ⟨ps, ls, []⟩ {})
            (fun pc hPC => by
              simp only [Wasm.wp_nil]
              refine ⟨_, _, _, rfl, ?_⟩
              subst hPC
              simp [b', projCount, List.cons_append, Wasm.wp_ret_cons, FunctionBodyPost,
                Wasm.Function.numParams, params, results])
          rw [List.append_nil] at hBodyWp
          exact hBodyWp

/-- Full linked (`applicationOwnership = true`) `closureMatchFunction` calling
`takeClosureApplicationFunction` on ANY matched persistent closure (`matched = 1`,
`hdr.persistent = true`): returns `.i32 1`, leaves linear memory unchanged, and
updates ONLY `(objGlobal, remGlobal)`. -/
theorem closureMatches_linked_persistent_match_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {fn : Lean.Name} {arity fixed idx takeIdx objGlobal remGlobal : Nat}
    {recycle : Bool}
    {f tfSym : Fir.Wasm.Function} {g tfWasm : Wasm.Function}
    {s : MemoryState} {b : Store Unit} {bits : UInt32} {md : ClosureMetadata}
    {tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    (adaptedTake : FirTalos.function sm tfSym = .ok tfWasm)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (notImportTake : n.imports[takeIdx]? = none)
    (foundTake : n.funcs[takeIdx - n.imports.length]? = some tfWasm)
    (hMd : readClosureMetadata s dispatch descriptors (Word32.ofUInt32 bits) = .ok md)
    (hMatch : (md.function == fn && md.arity == arity && md.fixed == fixed) = true)
    (hPers : md.header.persistent = true)
    (hObjZ : b.globals.globals[objGlobal]? = some (.i32 0))
    (hRemB : ∃ v, b.globals.globals[remGlobal]? = some v)
    (hNe : objGlobal ≠ remGlobal) :
    let projCount := UInt32.ofNat (projectedCaptureCount md.captureKinds)
    let b' : Store Unit :=
      if projCount == 0 then
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) } }
      else
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 bits)).set remGlobal (.i32 projCount) } }
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b' ∧ values = .i32 1 :: tail) := by
  obtain ⟨tid, takeIdx', hFind, hT, hA, hF, hTakeIdx', hBody⟩ :=
    closureMatchLinked_adapted emitted adapted
  rw [hTakeIdx] at hTakeIdx'; cases hTakeIdx'
  obtain ⟨_, _, _, _, _, hP, hR, hL, _⟩ := closureMatchFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have locals_ : g.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
  have results : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  obtain ⟨hHdr, hLook, _, _, _, hAr, hFx, _⟩ := closureMetadata_facts hMd
  obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
  have hChecks := heapWord_checks hCls
  have hw := liveHeaderWords_of_readLiveHeader memRel hLive
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  rw [hWordEq] at hw
  have hResEq : ((if md.header.aux2 = UInt32.ofNat fixed then (1 : UInt32) else 0) &&&
      ((if md.header.aux1 = UInt32.ofNat arity then (1 : UInt32) else 0) &&&
        (if md.header.aux0 = UInt32.ofNat tid then (1 : UInt32) else 0))) = 1 := by
    rw [closureMatch_eq_bool nodup hFind hLook hT hA hF hAr hFx, hMatch]
    rfl
  have hTakeRuns := takeClosureApplication_persistent_runs
    (tail := []) memRel emittedTake adaptedTake notImportTake foundTake
    hMd hPers hObjZ hRemB hNe
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, closureMatchLinkedProgram, closureHeapProgram, List.append_assoc]
  refine wp_closureHeapBody hw hChecks.2.1 hChecks.2.2 hKind ?_
  refine wp_closureMatchCompare hw ?_
  refine ⟨_, _, _, rfl, ?_⟩
  rw [hResEq]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.lt_irrefl, ite_false,
    show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    ite_true, Nat.sub_self, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
    show (0 < 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    ite_true, List.getElem?_cons_zero]
  refine Wasm.wp_call_at hTakeRuns (fun st' vs' ⟨hSt', hVs'⟩ => ?_)
  subst hSt'; subst hVs'
  simp [Wasm.wp_nil, FunctionBodyPost, Wasm.Function.numParams, params, results]

/-! ## 3. Pointwise return, walk, and trap transport on `HostedStoreRel` under `CallGuard.strict.wrap` -/

/-- Pointwise `.Return` transport for `.closureMatches` on `HostedStoreRel`
under `CallGuard.strict.wrap` at a single related `(a, b, args)` whose hosted
call returns a mismatch (`[.i32 0]`). Requires `ClosureJustified` only at this
actual call (no universal quantifier over unrelated arguments or stores, and no
`SameMemory` assumption). -/
theorem closureMatches_hostedStoreRel_mismatch_return
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {i arity fixed : Nat} {fn : Lean.Name}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {wf : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = [])
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (found : n.funcs[i]? = some wf)
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (live : ClosureJustified a args)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)).invoke a args = .Return vs a')
    (mismatch : vs = [.i32 0]) :
    TerminatesWith {} n i b (args.reverse ++ tail)
      (fun b' out => b' = b ∧ out = vs ++ tail ∧
        HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b') := by
  obtain ⟨_, raw⟩ := strict_return ran
  change closureMatchesStep fn arity fixed a args = .Return vs a' at raw
  unfold closureMatchesStep at raw
  dsimp only [clearFailure] at raw
  cases args with
  | nil => simp [trap] at raw
  | cons v rest =>
      cases rest with
      | cons _ _ => simp [trap] at raw
      | nil =>
          cases v with
          | i32 bits =>
              dsimp only at raw
              cases hM : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
                  a.host.closureDescriptors (Word32.ofUInt32 bits) fn arity fixed with
              | error _ => simp [hM, trap] at raw
              | ok matched =>
                  rw [hM] at raw
                  dsimp only at raw
                  split at raw
                  · rename_i hZero
                    simp only [Wasm.HostResult.Return.injEq] at raw
                    obtain ⟨rfl, rfl⟩ := raw
                    have hZero' : matched = 0 := by simpa using hZero
                    subst hZero'
                    unfold Fir.Wasm.Concrete.closureMatches at hM
                    cases hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
                        a.host.closureDescriptors (Word32.ofUInt32 bits) with
                    | error _ => simp [hMd, Bind.bind, Except.bind] at hM
                    | ok md =>
                        simp only [hMd, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hM
                        obtain ⟨t, hResMem, _, hMdT⟩ := liveClosure_mirrors rel.store live hMd
                        rw [rel.dispatchEq, rel.descriptorsEq] at hMdT
                        have hMT : Fir.Wasm.Concrete.closureMatches t dispatch descriptors
                            (Word32.ofUInt32 bits) fn arity fixed = .ok 0 := by
                          unfold Fir.Wasm.Concrete.closureMatches
                          simp only [hMdT, Bind.bind, Except.bind, pure, Except.pure, hM]
                        have hRuns := closureMatches_linked_mismatch_runs (n := n) (f := f) (g := wf)
                          (idx := i) (tail := tail) nodup hResMem function adapted
                          (by rw [closed]; rfl) (by rw [closed]; exact found) hMT
                        obtain ⟨N, hRuns⟩ := hRuns
                        refine ⟨N, fun fuel hle => ?_⟩
                        obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
                        subst st
                        exact ⟨out, b, hRun, rfl, by simpa using hOut, hostedStoreRel_clear rel⟩
                  · rename_i hNonZero
                    cases hTake : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
                        a.host.closureDescriptors (Word32.ofUInt32 bits) with
                    | error _ => simp [hTake, trap] at raw
                    | ok pair =>
                        rw [hTake] at raw
                        simp only [Wasm.HostResult.Return.injEq] at raw
                        obtain ⟨hVs1, _⟩ := raw
                        rw [mismatch] at hVs1
                        simp only [List.cons.injEq, Value.i32.injEq, and_true] at hVs1
                        exact absurd (by simp [hVs1]) hNonZero
          | _ => simp [trap] at raw

/-- Pointwise `.Return` transport for `.closureMatches` on `HostedStoreRel`
under `CallGuard.strict.wrap` at a single related `(a, b, args)` covering BOTH
mismatches (`vs = [.i32 0]`) AND matched persistent closures (`vs = [.i32 1]`,
`md.header.persistent = true`, arbitrary `descriptors` and `recycle`). All three
extra hypotheses (`live`, `idle`, `persistentOnMatch`) apply strictly at this
single call `(a, b, args, vs)`. -/
theorem closureMatches_hostedStoreRel_mismatch_or_persistent_return
    {n : Wasm.Module} {T : Table} {start g world0 objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {i takeIdx arity fixed : Nat} {fn : Lean.Name} {recycle : Bool}
    {sm : Fir.Wasm.Module} {f tfSym : Fir.Wasm.Function} {wf tfWasm : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = [])
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    (adaptedTake : FirTalos.function sm tfSym = .ok tfWasm)
    (found : n.funcs[i]? = some wf)
    (foundTake : n.funcs[takeIdx]? = some tfWasm)
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (live : ClosureJustified a args)
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)).invoke a args = .Return vs a')
    (persistentOnMatch : ∀ bits md,
      args = [.i32 bits] → vs = [.i32 1] →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    TerminatesWith {} n i b (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧
        HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b') := by
  obtain ⟨_, raw⟩ := strict_return ran
  change closureMatchesStep fn arity fixed a args = .Return vs a' at raw
  unfold closureMatchesStep at raw
  dsimp only [clearFailure] at raw
  cases args with
  | nil => simp [trap] at raw
  | cons v rest =>
      cases rest with
      | cons _ _ => simp [trap] at raw
      | nil =>
          cases v with
          | i32 bits =>
              dsimp only at raw
              unfold Fir.Wasm.Concrete.closureMatches at raw
              cases hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
                  a.host.closureDescriptors (Word32.ofUInt32 bits) with
              | error _ => simp [hMd, Bind.bind, Except.bind, trap] at raw
              | ok md =>
                  simp only [hMd, Bind.bind, Except.bind, pure, Except.pure] at raw
                  obtain ⟨t, hResMem, _, hMdT⟩ := liveClosure_mirrors rel.store live hMd
                  rw [rel.dispatchEq, rel.descriptorsEq] at hMdT
                  by_cases hMatch : (md.function == fn && md.arity == arity && md.fixed == fixed) = true
                  · -- Matched persistent closure!
                    simp only [hMatch, ↓reduceIte, show ((1 : UInt32) == 0) = false from rfl,
                      Bool.false_eq_true] at raw
                    cases hTake : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
                        a.host.closureDescriptors (Word32.ofUInt32 bits) with
                    | error _ => simp [hTake, trap] at raw
                    | ok pair =>
                        obtain ⟨heap', app⟩ := pair
                        rw [hTake] at raw
                        simp only [Wasm.HostResult.Return.injEq] at raw
                        obtain ⟨rfl, rfl⟩ := raw
                        have hPers := persistentOnMatch bits md rfl rfl hMd
                        have hHeapUnchanged : heap' = a.host.runtime.heap := by
                          unfold takeClosureApplication at hTake
                          simp only [hMd, Bind.bind, Except.bind] at hTake
                          cases hCaps : readClosureCaptures a.host.runtime.heap (Word32.ofUInt32 bits) 0 md.captureKinds.toList with
                          | error _ => simp [hCaps] at hTake
                          | ok caps =>
                              simp only [hCaps, hPers, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                                Prod.mk.injEq] at hTake
                              exact hTake.1.symm
                        have hRuns := closureMatches_linked_persistent_match_runs
                          (n := n) (f := f) (tfSym := tfSym) (g := wf) (tfWasm := tfWasm)
                          (idx := i) (takeIdx := takeIdx) (tail := tail)
                          nodup hResMem function adapted hTakeIdx emittedTake adaptedTake
                          (by rw [closed]; rfl) (by rw [closed]; exact found)
                          (by rw [closed]; rfl) (by rw [closed]; exact foundTake)
                          hMdT hMatch hPers idle.objZero idle.remInBounds idle.objNeRem
                        obtain ⟨N, hRuns⟩ := hRuns
                        refine ⟨N, fun fuel hle => ?_⟩
                        obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
                        refine ⟨out, st, hRun, ?_, ?_⟩
                        · simpa using hOut
                        · subst hSt
                          rw [hHeapUnchanged]
                          split
                          · simpa [clearFailure, replaceHeap] using
                              hostedStoreRel_setClosureAppGlobals (app? := some app)
                                (vObj := .i32 0) (vRem := .i32 0) rel idle
                          · simpa [clearFailure, replaceHeap] using
                              hostedStoreRel_setClosureAppGlobals (app? := some app)
                                (vObj := .i32 bits)
                                (vRem := .i32 (UInt32.ofNat (projectedCaptureCount md.captureKinds)))
                                rel idle
                  · -- Mismatched closure (`matched = 0`)
                    have hMatchF : (md.function == fn && md.arity == arity && md.fixed == fixed) = false :=
                      Bool.eq_false_iff.mpr hMatch
                    simp only [hMatchF, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                      Wasm.HostResult.Return.injEq] at raw
                    obtain ⟨rfl, rfl⟩ := raw
                    have hMT : Fir.Wasm.Concrete.closureMatches t dispatch descriptors
                        (Word32.ofUInt32 bits) fn arity fixed = .ok 0 := by
                      unfold Fir.Wasm.Concrete.closureMatches
                      simp only [hMdT, Bind.bind, Except.bind, pure, Except.pure, hMatchF]
                      rfl
                    have hRuns := closureMatches_linked_mismatch_runs (n := n) (f := f) (g := wf)
                      (idx := i) (tail := tail) nodup hResMem function adapted
                      (by rw [closed]; rfl) (by rw [closed]; exact found) hMT
                    obtain ⟨N, hRuns⟩ := hRuns
                    refine ⟨N, fun fuel hle => ?_⟩
                    obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
                    subst st
                    exact ⟨out, b, hRun, by simpa using hOut, hostedStoreRel_clear rel⟩
          | _ => simp [trap] at raw

/-- A successful strict closure test returns one bit. -/
theorem closureMatches_return_flag
    {fn : Lean.Name} {arity fixed : Nat} {a a' : Store Host} {args vs : List Value}
    (invoked : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)).invoke a args = .Return vs a') :
    vs = [.i32 0] ∨ vs = [.i32 1] := by
  obtain ⟨_, raw⟩ := strict_return invoked
  change closureMatchesStep fn arity fixed a args = .Return vs a' at raw
  unfold closureMatchesStep at raw
  dsimp only [clearFailure] at raw
  cases args with
  | nil => simp [trap] at raw
  | cons v r =>
    cases r with
    | cons _ _ => simp [trap] at raw
    | nil =>
      cases v with
      | i32 bits =>
        dsimp only at raw
        unfold Fir.Wasm.Concrete.closureMatches at raw
        cases read : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
            a.host.closureDescriptors (Word32.ofUInt32 bits) with
        | error _ => simp [read, Bind.bind, Except.bind, trap] at raw
        | ok md =>
          simp only [read, Bind.bind, Except.bind, pure, Except.pure] at raw
          split at raw
          · simp only [↓reduceIte, show ((1 : UInt32) == 0) = false from rfl, Bool.false_eq_true] at raw
            cases take : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
                a.host.closureDescriptors (Word32.ofUInt32 bits) with
            | error _ => simp [take, trap] at raw
            | ok pair => simp only [take, Wasm.HostResult.Return.injEq] at raw; exact .inr raw.1.symm
          · simp only [beq_self_eq_true, ↓reduceIte, Wasm.HostResult.Return.injEq] at raw
            exact .inl raw.1.symm
      | _ => simp [trap] at raw

/-- Lift a pointwise resident return at the actual observed flag to
the caller stack and an arbitrary remaining continuation. -/
theorem closureMatches_walk_of_return
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {view : Store Unit → V} {z : Shape}
    {k i arity fixed fuel : Nat} {fn : Lean.Name} {imp : ImportDecl}
    {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    (closed : n.imports = []) (emitted : Emitted n)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)))
    (more : More z s t)
    (done : execOne fuel m a s (.call k) env = .Fallthrough a' s')
    (returned : ∀ vs, s'.values = vs ++ s.values.drop imp.params.length →
      (CallGuard.strict.wrap (.closureMatches fn arity fixed)
        (closureMatchesFn fn arity fixed)).invoke a (s.values.take imp.params.length).reverse =
          .Return vs a' →
      TerminatesWith {} n i b
        ((s.values.take imp.params.length).reverse.reverse ++ s.values.drop imp.params.length)
        (fun b' out => out = vs ++ s.values.drop imp.params.length ∧
          HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b')) :
    ∃ b' t',
      HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk n (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
          ⟨b, .running t ([.call i] ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  cases fuel with
  | zero => rw [execOne.eq_def] at done; cases done
  | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_1 vs' st ran =>
        cases done
        simp only [Wasm.run, imported, host] at ran
        split at ran
        · next vs st' invoked =>
            cases ran
            have hVsLen : vs.length = 1 := by
              rcases closureMatches_return_flag invoked with rfl | rfl <;> rfl
            have hTakeVs : vs.take imp.results.length = vs := by
              rw [resultsLen]; exact List.take_of_length_le (Nat.le_of_eq hVsLen)
            obtain ⟨N, hTerm⟩ := returned vs (by rw [hTakeVs]) invoked
            obtain ⟨out, b', hRun, hOut, rel'⟩ := hTerm N (Nat.le_refl _)
            have hSplit : (s.values.take imp.params.length).reverse.reverse ++
                s.values.drop imp.params.length = s.values := by
              rw [List.reverse_reverse, List.take_append_drop]
            rw [hSplit, ← more.values] at hRun
            rw [hOut, ← hTakeVs] at hRun
            refine ⟨b', { t with values := vs.take imp.results.length ++ s.values.drop imp.params.length },
              rel', more.withValues _, fun rest frames => ?_⟩
            obtain ⟨count, path⟩ := run_steps (rest := []) (frames := []) emitted hRun
            generalize e :
              (⟨b', .running { t with values := vs.take imp.results.length ++ s.values.drop imp.params.length } [], []⟩
                : StructuredWasmState Unit) = y at path
            have storeEq : y.store = b' := by rw [← e]
            cases path with
            | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
            | cons first tail =>
                cases first with
                | atomic atom => exact atom.elim
                | importedCall imp' => rw [closed] at imp'; simp at imp'
                | enterCall none' found' =>
                    have hWalk := lift_path tail (by rw [← e]) rest frames
                      (old := Quiet view (callDepth frames) b)
                      (new := Quiet view (callDepth frames) b')
                      (fun z h => .inl h) (fs := []) rfl
                    rw [storeEq] at hWalk
                    exact .before (.enterCall none' found') (.inl (by simp [callDepth])) hWalk
        all_goals cases ran
      all_goals cases done

/-- Pointwise `Linking.Walk` + `More` + `HostedStoreRel` transport matching the
exact `.returns` goal of `Linking.Operation` for a single actual `.call k` step
to `.closureMatches fn arity fixed` under `CallGuard.strict.wrap`. -/
theorem closureMatches_hostedStoreRel_mismatch_or_persistent_walk
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {view : Store Unit → V} {z : Shape}
    {k i takeIdx arity fixed fuel : Nat} {fn : Lean.Name} {imp : ImportDecl}
    {recycle : Bool}
    {sm : Fir.Wasm.Module} {f tfSym : Fir.Wasm.Function} {wf tfWasm : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    (adaptedTake : FirTalos.function sm tfSym = .ok tfWasm)
    (found : n.funcs[i]? = some wf)
    (foundTake : n.funcs[takeIdx]? = some tfWasm)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)))
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (more : More z s t)
    (done : execOne fuel m a s (.call k) env = .Fallthrough a' s')
    (live : ClosureJustified a (s.values.take imp.params.length).reverse)
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b)
    (persistentOnMatch : ∀ bits md,
      (s.values.take imp.params.length).reverse = [.i32 bits] →
      s'.values = .i32 1 :: s.values.drop imp.params.length →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    ∃ b' t',
      HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk n (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
          ⟨b, .running t ([.call i] ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  apply closureMatches_walk_of_return closed emitted imported resultsLen host more done
  intro vs values invoked
  refine closureMatches_hostedStoreRel_mismatch_or_persistent_return
    nodup closed function adapted hTakeIdx emittedTake adaptedTake found foundTake
    rel live idle invoked ?_
  intro bits md hArgs hVs1 hMd
  exact persistentOnMatch bits md hArgs (by rw [values, hVs1]; rfl) hMd

/-- Pointwise `.Trap` transport for `.closureMatches` under `CallGuard.strict.wrap`:
any trapped `.call k` step to `.closureMatches fn arity fixed` never satisfies
`HostedExhausted a'`, immediately discharging the `.traps` obligation of
`Linking.Operation` at every trapped call. -/
theorem closureMatches_hostedStoreRel_trap_not_exhausted
    {m : Wasm.Module} {env : HostEnv Host}
    {k arity fixed fuel : Nat} {fn : Lean.Name} {imp : ImportDecl}
    {a a' : Store Host} {s : Locals} {msg : String}
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)))
    (trapped : execOne fuel m a s (.call k) env = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  cases fuel with
  | zero => rw [execOne.eq_def] at trapped; cases trapped
  | succ fuel =>
      rw [execOne_call_eq] at trapped
      split at trapped
      case h_2 st msg' ran =>
        cases trapped
        simp only [Wasm.run, imported, host] at ran
        split at ran
        case h_2 st' msg'' invoked =>
          cases ran
          exact closureMatches_strict_not_hostedExhausted fn arity fixed invoked
        all_goals cases ran
      all_goals cases trapped

/-! ## 4. Exact formal obstructions on `HostedStoreRel` (on `bc9f93538`) -/

private def mkMem (n : Nat) (f : Nat → UInt8) : LinearMemory :=
  Array.ofFn (n := n) fun i => f i.val

attribute [irreducible] mkMem

private theorem mkMem_size (n : Nat) (f : Nat → UInt8) : (mkMem n f).size = n := by
  unfold mkMem; simp

private theorem mkMem_getElem? (n : Nat) (f : Nat → UInt8) (x : Nat) :
    (mkMem n f)[x]? = if x < n then some (f x) else none := by
  unfold mkMem; simp [Array.getElem?_ofFn]

private theorem mkMem_getElem (n : Nat) (f : Nat → UInt8) (x : Nat) (h : x < (mkMem n f).size) :
    (mkMem n f)[x] = f x := by
  have h' : x < n := by rw [← mkMem_size n f]; exact h
  have hGet := mkMem_getElem? n f x
  rw [Array.getElem?_eq_getElem h] at hGet
  simp only [h', ↓reduceIte, Option.some.injEq] at hGet
  exact hGet

private theorem exists_mkMem (n : Nat) (f : Nat → UInt8) :
    ∃ m : LinearMemory, m.size = n ∧
      (∀ x, m[x]? = if x < n then some (f x) else none) ∧
      (∀ x (h : x < m.size), m[x] = f x) :=
  ⟨mkMem n f, mkMem_size n f, mkMem_getElem? n f, mkMem_getElem n f⟩

private def leByte (w : UInt32) (i : Nat) : UInt8 :=
  UInt8.ofNat ((w.toNat / 2 ^ (8 * i)) % 256)

private theorem read32_of_leBytes {mem : Wasm.Mem} {addr : Nat} {w : UInt32}
    (hLt : addr < UInt32.size)
    (h0 : mem.bytes addr = leByte w 0)
    (h1 : mem.bytes (addr + 1) = leByte w 1)
    (h2 : mem.bytes (addr + 2) = leByte w 2)
    (h3 : mem.bytes (addr + 3) = leByte w 3) :
    mem.read32 (UInt32.ofNat addr) = w := by
  simp only [Wasm.Mem.read32, UInt32.toNat_ofNat_of_lt' hLt, h0, h1, h2, h3, leByte]
  apply UInt32.toNat_inj.mp
  have hOrAdd : ∀ u v k, u < 2 ^ k → (u ||| (v <<< k)) = u + v * 2 ^ k := by
    intro u v k hu
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j < k
    · have hFalse : (decide (k ≤ j) && v.testBit (j - k)) = false := by
        simp [show ¬ k ≤ j by omega]
      rw [hFalse, Bool.or_false]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hPow : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hPow
      have hqEq : q = 2 ^ (k - j) := by
        have hM : 2 ^ j * 2 ^ (k - j) = 2 ^ k := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) (hq.symm.trans hM.symm)
      have hEven : (v * q) % 2 = 0 := by
        have hDvd : 2 ∣ v * q := dvd_mul_of_dvd_right (by rw [hqEq]; exact dvd_pow_self 2 (by omega)) v
        exact Nat.mod_eq_zero_of_dvd hDvd
      rw [hq, show v * (2 ^ j * q) = (v * q) * 2 ^ j by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
      simp only [Nat.one_and_eq_mod_two, Nat.add_mod, hEven, Nat.add_zero, Nat.mod_mod]
    · have hU0 : u.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hU0, Bool.false_or, decide_eq_true (by omega), Bool.true_and]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hEq : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hEq, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt hu, Nat.zero_add]
  have hW := w.toNat_lt
  have hB0 : (UInt8.ofNat (w.toNat / 2 ^ (8 * 0) % 256)).toUInt32.toNat = w.toNat % 256 := by
    simp [UInt8.toUInt32]
  have hB1 : (UInt8.ofNat (w.toNat / 2 ^ (8 * 1) % 256)).toUInt32.toNat = w.toNat / 256 % 256 := by
    simp [UInt8.toUInt32]
  have hB2 : (UInt8.ofNat (w.toNat / 2 ^ (8 * 2) % 256)).toUInt32.toNat = w.toNat / 65536 % 256 := by
    simp [UInt8.toUInt32]
  have hB3 : (UInt8.ofNat (w.toNat / 2 ^ (8 * 3) % 256)).toUInt32.toNat = w.toNat / 16777216 % 256 := by
    simp [UInt8.toUInt32]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat, hB0, hB1, hB2, hB3,
    show 8 % 32 = 8 from rfl, show 16 % 32 = 16 from rfl, show 24 % 32 = 24 from rfl]
  have hS1 : ((w.toNat / 256 % 256) <<< 8) % 2 ^ 32 = (w.toNat / 256 % 256) <<< 8 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hS2 : ((w.toNat / 65536 % 256) <<< 16) % 2 ^ 32 = (w.toNat / 65536 % 256) <<< 16 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hS3 : ((w.toNat / 16777216 % 256) <<< 24) % 2 ^ 32 = (w.toNat / 16777216 % 256) <<< 24 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [hS1, hS2, hS3]
  have h1' : (w.toNat % 256 ||| (w.toNat / 256 % 256) <<< 8) =
      w.toNat % 256 + w.toNat / 256 % 256 * 256 :=
    hOrAdd _ _ 8 (Nat.mod_lt _ (by decide))
  rw [h1']
  have h2' : (w.toNat % 256 + w.toNat / 256 % 256 * 256 ||| (w.toNat / 65536 % 256) <<< 16) =
      w.toNat % 256 + w.toNat / 256 % 256 * 256 + w.toNat / 65536 % 256 * 65536 :=
    hOrAdd _ _ 16 (by omega)
  rw [h2']
  have h3' : (w.toNat % 256 + w.toNat / 256 % 256 * 256 + w.toNat / 65536 % 256 * 65536 |||
      (w.toNat / 16777216 % 256) <<< 24) =
      w.toNat % 256 + w.toNat / 256 % 256 * 256 + w.toNat / 65536 % 256 * 65536 +
      w.toNat / 16777216 % 256 * 16777216 :=
    hOrAdd _ _ 24 (by omega)
  rw [h3']
  omega

private theorem linearMemory_readUInt32_of_leBytes {m : LinearMemory} {addr : Nat} {w : UInt32}
    (hBound : addr + 3 < m.size)
    (h0 : m[addr]? = some (leByte w 0))
    (h1 : m[addr + 1]? = some (leByte w 1))
    (h2 : m[addr + 2]? = some (leByte w 2))
    (h3 : m[addr + 3]? = some (leByte w 3)) :
    m.readUInt32 addr = .ok w := by
  have hRb : ∀ i b, addr + i < m.size → m[addr + i]? = some b → m.readByte (addr + i) = .ok b := by
    intro i b hLt hAt
    simp only [LinearMemory.readByte, hAt]
  have hR0 : m.readByte addr = .ok (leByte w 0) := by simpa using hRb 0 _ (by omega) h0
  have hR1 := hRb 1 _ (by omega) h1
  have hR2 := hRb 2 _ (by omega) h2
  have hR3 := hRb 3 _ (by omega) h3
  unfold LinearMemory.readUInt32
  simp only [hR0, hR1, hR2, hR3, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  apply UInt32.toNat_inj.mp
  have hW := w.toNat_lt
  have hB0 : (leByte w 0).toUInt32.toNat = w.toNat % 256 := by simp [leByte, UInt8.toUInt32]
  have hB1 : (leByte w 1).toUInt32.toNat = w.toNat / 256 % 256 := by simp [leByte, UInt8.toUInt32]
  have hB2 : (leByte w 2).toUInt32.toNat = w.toNat / 65536 % 256 := by simp [leByte, UInt8.toUInt32]
  have hB3 : (leByte w 3).toUInt32.toNat = w.toNat / 16777216 % 256 := by simp [leByte, UInt8.toUInt32]
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat, hB0, hB1, hB2, hB3]
  omega

/-- **Control for the clause of `Hosting.Fine` on `.closureMatches`.** Before that clause the strict guard accepted
this call. The stores `(a, b)` satisfy `HostedStoreRel`, with one released block `⟨66568, 72⟩` and the header of a live
closure planted in `a` at the free-list link address `66600 = 66568 + 32`:
1. No related source heap justifies `.closureMatches `f 2 1` on `[.i32 66600]`: a live source closure at `66600`
   would overlap the released block.
2. So the strict guard refuses the call.
3. The host function alone would return a mismatch, `[.i32 0]`, while `b.mem.read32 66600 = 0` is not the code of
   a closure and the emitted helper would trap. The guard is what keeps the two sides together here. -/
theorem hostedStoreRel_closureMatches_unjustified_mismatch_rejected :
    let dispatch : ClosureDispatchTable := #[`g, `f]
    let descriptors : ClosureDescriptorTable := #[#[.uint32]]
    let T : Table :=
      { code := fun _ _ _ => False
        shape := fun _ => ⟨0, 0⟩
        kept := fun _ => False
        func := id
        global := fun i => i + 1 }
    ∃ (a : Store Host) (b : Store Unit),
      HostedStoreRel ({ funcs := [] } : Wasm.Module) T 66568 0 0 dispatch descriptors
        (fun _ _ => True) a b ∧
      ¬ Justified (.closureMatches `f 2 1) a [.i32 66600] ∧
      (∃ msg, (CallGuard.strict.wrap (.closureMatches `f 2 1) (closureMatchesFn `f 2 1)).invoke
        a [.i32 66600] = .Trap (refused a) msg) ∧
      (closureMatchesFn `f 2 1).invoke a [.i32 66600] = .Return [.i32 0] (clearFailure a) ∧
      b.mem.read32 (UInt32.ofNat 66600) ≠ ObjectKind.closure.code := by
  let dispatch : ClosureDispatchTable := #[`g, `f]
  let descriptors : ClosureDescriptorTable := #[#[.uint32]]
  let T : Table :=
    { code := fun _ _ _ => False
      shape := fun _ => ⟨0, 0⟩
      kept := fun _ => False
      func := id
      global := fun i => i + 1 }
  let blk : ReleasedBlock := ⟨Word32.ofUInt32 66568, 72⟩
  let sharedByte (x : Nat) : UInt8 :=
    if 66568 ≤ x ∧ x < 66572 then leByte ObjectKind.freed.code (x - 66568)
    else if 66580 ≤ x ∧ x < 66584 then leByte (UInt32.ofNat 72) (x - 66580)
    else if 66604 ≤ x ∧ x < 66608 then leByte liveFlag (x - 66604)
    else if 66608 ≤ x ∧ x < 66612 then leByte 1 (x - 66608)
    else if 66612 ≤ x ∧ x < 66616 then leByte 40 (x - 66612)
    else if 66620 ≤ x ∧ x < 66624 then leByte 2 (x - 66620)
    else if 66624 ≤ x ∧ x < 66628 then leByte 1 (x - 66624)
    else 0
  let hostByte (x : Nat) : UInt8 :=
    if 66600 ≤ x ∧ x < 66604 then leByte ObjectKind.closure.code (x - 66600)
    else sharedByte x
  let wasmByte (x : Nat) : UInt8 :=
    if 32 ≤ x ∧ x < 36 then leByte (UInt32.ofNat 66568) (x - 32)
    else sharedByte x
  obtain ⟨aMem, hAMemSz, hAGet?, _⟩ := exists_mkMem (2 * wasmPageBytes) hostByte
  obtain ⟨tMem, hTMemSz, hTGet?, hTGet⟩ := exists_mkMem (2 * wasmPageBytes) wasmByte
  let aHeap : MemoryState := { memory := aMem, heapCursor := 66640, released := [blk] }
  let tHeap : MemoryState := { memory := tMem, heapCursor := 66640, released := [] }
  let a : Store Host :=
    { globals := { globals := [] }
      mem := { pages := 0, bytes := fun _ => 0 }
      host :=
        { runtime := { heap := aHeap, world := 0 }
          closureDispatch := dispatch
          closureDescriptors := descriptors
          failure? := none } }
  let b : Store Unit :=
    { globals := { globals := [.i32 (UInt32.ofNat 66640)] }
      mem := { pages := 2, bytes := fun x => if x < 2 * wasmPageBytes then wasmByte x else 0 }
      memoryCaps := [2]
      host := () }
  have hResT : ResidentMemoryRel tHeap b.mem := {
    size_eq := by simp [tHeap, hTMemSz, b]
    size_le := by simp only [tHeap, hTMemSz, wasmPageBytes, UInt32.size]; omega
    byte_eq := fun x hx => by
      have hLt : x < 2 * wasmPageBytes := by simpa [tHeap, hTMemSz] using hx
      simp [tHeap, hTGet, b, hLt]
  }
  have hTFront : tHeap.FrontierInvariant := {
    cursorAligned := by show 66640 % 8 = 0; omega
    cursorInBounds := by simp only [tHeap, hTMemSz, wasmPageBytes]; omega
    unusedZero := fun x hLo hHi => by
      have hLo' : 66640 ≤ x := hLo
      have hHi' : x < 2 * wasmPageBytes := by simpa [tHeap, hTMemSz] using hHi
      simp only [tHeap, hTGet?, hHi', ↓reduceIte, Option.some.injEq]
      simp only [wasmByte, sharedByte]
      repeat' rw [ite_eq_right (by omega)]
  }
  have hAFront : aHeap.FrontierInvariant := {
    cursorAligned := by show 66640 % 8 = 0; omega
    cursorInBounds := by simp only [aHeap, hAMemSz, wasmPageBytes]; omega
    unusedZero := fun x hLo hHi => by
      have hLo' : 66640 ≤ x := hLo
      have hHi' : x < 2 * wasmPageBytes := by simpa [aHeap, hAMemSz] using hHi
      simp only [aHeap, hAGet?, hHi', ↓reduceIte, Option.some.injEq]
      simp only [hostByte, sharedByte]
      repeat' rw [ite_eq_right (by omega)]
  }
  have hMir : Mirrors 66568 aHeap tHeap := {
    bytes := fun x hOwn hLt => by
      have hLt' : x < 2 * wasmPageBytes := by simpa [aHeap, hAMemSz] using hLt
      obtain ⟨hGe, hNotLink⟩ := hOwn
      have hOutLink : x < 66600 ∨ 66604 ≤ x := by
        have := hNotLink blk (List.mem_cons_self ..)
        simpa [blk, headerBytes, leastReusable, Word32.ofUInt32] using this
      simp only [aHeap, tHeap, hAGet?, hTGet?, hLt', ↓reduceIte, Option.some.injEq]
      simp only [hostByte, wasmByte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    size := by simp [aHeap, tHeap, hAMemSz, hTMemSz]
    cursor := rfl
    frontier := hTFront
    low := fun x hLt v hGot => by
      simp only [aHeap, hAGet?] at hGot
      split at hGot
      · simp only [Option.some.injEq] at hGot
        rw [← hGot]; simp only [hostByte, sharedByte]
        repeat' rw [ite_eq_right (by omega)]
      · cases hGot
    aligned := by omega
    least := fun r hr => by
      simp only [aHeap, List.mem_singleton] at hr
      subst hr; simp only [blk, leastReusable, headerBytes]; omega
  }
  have hBRead32_zero : ∀ addr : Nat, addr < UInt32.size →
      (∀ k, addr ≤ k → k < addr + 4 → b.mem.bytes k = 0) →
      b.mem.read32 (UInt32.ofNat addr) = 0 := by
    intro addr hLt hZ
    exact read32_of_leBytes hLt (hZ addr (by omega) (by omega))
      (hZ (addr + 1) (by omega) (by omega))
      (hZ (addr + 2) (by omega) (by omega))
      (hZ (addr + 3) (by omega) (by omega))
  have hBlkAddr : blk.address.value = 66568 := by simp [blk, Word32.ofUInt32]
  have hLists : FreeLists b.mem 66640 [blk] := {
    fits := by unfold UInt32.size; omega
    dead := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      refine {
        base := by rw [hBlkAddr]; simp only [heapBase]; omega
        aligned := by have := hBlkAddr; omega
        complete := by simp only [blk, headerBytes]; omega
        bytesAligned := by have : blk.bytes = 72 := rfl; omega
        limit := by rw [hBlkAddr]; simp only [blk]; omega
        header := fun idx w hAt => ?_
      }
      rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | idx
      · simp only [deadWords, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact read32_of_leBytes (by unfold UInt32.size; omega)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
      · simp only [deadWords, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact hBRead32_zero _ (by unfold UInt32.size; omega) fun k hk1 hk2 => by
          simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · simp only [deadWords, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact hBRead32_zero _ (by unfold UInt32.size; omega) fun k hk1 hk2 => by
          simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · simp only [deadWords, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact read32_of_leBytes (by unfold UInt32.size; omega)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes, blk]; repeat' rw [ite_eq_left (by omega)]; rfl)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes, blk]; repeat' rw [ite_eq_left (by omega)]; rfl)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes, blk]; repeat' rw [ite_eq_left (by omega)]; rfl)
          (by simp only [b, wasmByte, sharedByte, wasmPageBytes, blk]; repeat' rw [ite_eq_left (by omega)]; rfl)
      · simp only [deadWords, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact hBRead32_zero _ (by unfold UInt32.size; omega) fun k hk1 hk2 => by
          simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · simp only [deadWords, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact hBRead32_zero _ (by unfold UInt32.size; omega) fun k hk1 hk2 => by
          simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · simp only [deadWords, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact hBRead32_zero _ (by unfold UInt32.size; omega) fun k hk1 hk2 => by
          simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · simp only [deadWords, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        rw [hBlkAddr]
        exact hBRead32_zero _ (by unfold UInt32.size; omega) fun k hk1 hk2 => by
          simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · simp [deadWords] at hAt
    least := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp only [blk, leastReusable, headerBytes]; omega
    apart := List.Pairwise.cons (by simp) .nil
    chain := fun idx hIdx => by
      by_cases h8 : idx = 8
      · subst h8
        have hIn : inSlot [blk] 8 = [blk] := by
          simp only [inSlot, List.filter_cons, List.filter_nil, slot, blk]; rfl
        rw [hIn]
        refine ⟨?_, ?_⟩
        · change b.mem.read32 (UInt32.ofNat 32) = UInt32.ofNat 66568
          exact read32_of_leBytes (by unfold UInt32.size; omega)
            (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
            (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
            (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
            (by simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
        · change b.mem.read32 (UInt32.ofNat (blk.address.value + headerBytes)) = 0
          rw [hBlkAddr]
          exact hBRead32_zero _ (by unfold UInt32.size headerBytes; omega) fun k hk1 hk2 => by
            have hHB : headerBytes = 32 := rfl
            simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · have hSlot : slot blk.bytes = 8 := by decide
        have hIn : inSlot [blk] idx = [] := by
          simp only [inSlot, List.filter_cons, List.filter_nil, hSlot]
          rw [ite_eq_right (fun h => absurd (decide_eq_true_eq.mp h) (by omega))]
        rw [hIn]
        change b.mem.read32 (UInt32.ofNat (4 * idx)) = 0
        exact hBRead32_zero _ (by unfold UInt32.size; omega) fun k hk1 hk2 => by
          simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  }
  have hRel : HostedStoreRel ({ funcs := [] } : Wasm.Module) T 66568 0 0 dispatch descriptors
      (fun _ _ => True) a b := {
    store := ⟨⟨tHeap, hResT, hMir⟩, hLists, rfl⟩
    startBase := by simp only [heapBase]; omega
    startLe := by simp only [a, aHeap]; omega
    releasedAbove := fun r hr => by simp only [a, aHeap, List.mem_singleton] at hr; subst hr; rw [hBlkAddr]
    frontier := hAFront
    pageAlign := by simp [a, aHeap, hAMemSz, Nat.mul_mod_left]
    zeroTail := fun x hOut => by
      have hOut' : 2 * wasmPageBytes ≤ x := by simpa [b, wasmPageBytes] using hOut
      simp only [b]; rw [ite_eq_right (fun h => absurd h (by omega))]
    cap := by simp [b, Wasm.Store.memoryCap]
    separate := fun _ _ h => by simp [a] at h
    distinct := fun _ _ _ _ h => by simp [a] at h
    globals := fun _ _ _ h => by simp [a] at h
    world := rfl
    low := trivial
    dispatchEq := rfl
    descriptorsEq := rfl
    noFailure := rfl
  }
  have hReadA : ∀ off w,
      (off = 0 ∧ w = ObjectKind.closure.code) ∨
      (off = 4 ∧ w = liveFlag) ∨
      (off = 8 ∧ w = 1) ∨
      (off = 12 ∧ w = 40) ∨
      (off = 16 ∧ w = 0) ∨
      (off = 20 ∧ w = 2) ∨
      (off = 24 ∧ w = 1) ∨
      (off = 28 ∧ w = 0) →
      aMem.readUInt32 (66600 + off) = .ok w := by
    intro off w hCase
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      exact linearMemory_readUInt32_of_leBytes (by simp only [hAMemSz, wasmPageBytes]; omega)
        (by simp only [hAGet?, hostByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
        (by simp only [hAGet?, hostByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
        (by simp only [hAGet?, hostByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
        (by simp only [hAGet?, hostByte, sharedByte, wasmPageBytes]; repeat' rw [ite_eq_left (by omega)]; rfl)
  have hVal66600 : (Word32.ofUInt32 66600).value = 66600 := by simp [Word32.ofUInt32]
  have hCls66600 : (Word32.ofUInt32 66600).classify = .heap := by
    unfold Word32.classify; rw [hVal66600]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by show 66600 % 8 = 0; omega)]
  have hLive66600 : aHeap.readLiveHeader (Word32.ofUInt32 66600) = .ok {
      kind := .closure
      persistent := false
      live := true
      refCount := 1
      allocationBytes := 40
      aux0 := 0
      aux1 := 2
      aux2 := 1
      aux3 := 0 } := by
    unfold MemoryState.readLiveHeader Header.read
    rw [hCls66600, hVal66600]
    have h0 := hReadA 0 _ (.inl ⟨rfl, rfl⟩)
    have h4 := hReadA 4 _ (.inr (.inl ⟨rfl, rfl⟩))
    have h8 := hReadA 8 _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    have h12 := hReadA 12 _ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    have h16 := hReadA 16 _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    have h20 := hReadA 20 _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    have h24 := hReadA 24 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    have h28 := hReadA 28 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
    have hOf2 : ObjectKind.ofCode? ObjectKind.closure.code = some .closure := rfl
    have hFlP : decide (liveFlag.toNat % 2 = 1) = false := rfl
    have hFlL : decide (liveFlag.toNat / 2 % 2 = 1) = true := rfl
    simp only [↓reduceIte, aHeap, headerKindOffset, headerFlagsOffset, headerRefCountOffset,
      headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
      headerAux3Offset, h0, h4, h8, h12, h16, h20, h24, h28, Bind.bind, Except.bind,
      pure, Except.pure, hOf2, hFlP, hFlL, headerBytes, hAMemSz, wasmPageBytes, target]
    rw [show decide (66600 + (40 : UInt32).toNat ≤ 2 * 65536) = true from
      decide_eq_true (by simp only [UInt32.toNat_ofNat]; omega)]
    rfl
  have hNot : ¬ Justified (.closureMatches `f 2 1) a [.i32 66600] := by
    rintro ⟨tables, h, am, ⟨_, free⟩, _, _, w, l, c, _, _, _, eq, val, live, _⟩
    obtain ⟨cell, alive⟩ := Spec.live_ok live
    have mapped : am l = some w := by
      cases val with
      | heap _ _ mapped _ => exact mapped
    obtain ⟨v, lt⟩ := w
    have vEq : v = 66600 := by
      have word : (66600 : UInt32) = UInt32.ofNat v := by
        simpa [objectArg] using eq
      have nat := congrArg UInt32.toNat word
      rw [UInt32.toNat_ofNat_of_lt' lt] at nat
      exact nat.symm
    subst vEq
    have apart := free.blocks.live blk (List.mem_cons_self ..) l c _ _ cell alive mapped hLive66600
    rcases apart with left | right
    · simp [blk] at left
    · simp [hBlkAddr] at right
  have hRefused : ∃ msg, (CallGuard.strict.wrap (.closureMatches `f 2 1) (closureMatchesFn `f 2 1)).invoke
      a [.i32 66600] = .Trap (refused a) msg := by
    classical
    simp only [CallGuard.wrap, CallGuard.strict, hNot, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  have hInvoke : (closureMatchesFn `f 2 1).invoke a [.i32 66600] = .Return [.i32 0] (clearFailure a) := by
    change closureMatchesStep `f 2 1 a [.i32 66600] = .Return [.i32 0] (clearFailure a)
    have hHdr66600 : readClosureHeader aHeap (Word32.ofUInt32 66600) = .ok {
        kind := .closure, persistent := false, live := true, refCount := 1,
        allocationBytes := 40, aux0 := 0, aux1 := 2, aux2 := 1, aux3 := 0 } := by
      unfold readClosureHeader
      simp only [hCls66600, ↓reduceIte, hLive66600, liftMemory, Bind.bind, Except.bind,
        pure, Except.pure, align8, headerBytes, captureSlotBytes]
      rfl
    have hMatch66600 : Fir.Wasm.Concrete.closureMatches aHeap dispatch descriptors
        (Word32.ofUInt32 66600) `f 2 1 = .ok 0 := by
      unfold Fir.Wasm.Concrete.closureMatches readClosureMetadata
      simp only [hHdr66600, Bind.bind, Except.bind, pure, Except.pure, dispatch, descriptors,
        ClosureDispatchTable.lookup?, ClosureDescriptorTable.lookup?]
      rfl
    unfold closureMatchesStep
    dsimp only [clearFailure]
    have hStepEq : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 66600) `f 2 1 = .ok 0 := hMatch66600
    rw [hStepEq]; rfl
  have hWasmZero : b.mem.read32 (UInt32.ofNat 66600) ≠ ObjectKind.closure.code := by
    have hZ : b.mem.read32 (UInt32.ofNat 66600) = 0 :=
      hBRead32_zero 66600 (by unfold UInt32.size; omega) fun k hk1 hk2 => by
        simp only [b, wasmByte, sharedByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    rw [hZ]; decide
  exact ⟨a, b, hRel, hNot, hRefused, hInvoke, hWasmZero⟩

/-- **Obstruction 2 (missing `objGlobal = 0` invariant in `HostedStoreRel`):**
Even for a live, persistent, matching closure (zero released blocks!),
`HostedStoreRel` permits `b.globals.globals[objGlobal]? = some (.i32 1)`,
causing the emitted `takeClosureApplicationFunction` to trap on `.unreachable`
while `closureMatchesStep` succeeds with `.Return [.i32 1]`. -/
theorem hostedStoreRel_closureMatches_dirtyGlobal_traps :
    let dispatch : ClosureDispatchTable := #[`f]
    let descriptors : ClosureDescriptorTable := #[#[]]
    let T : Table :=
      { code := fun _ _ _ => False
        shape := fun _ => ⟨0, 0⟩
        kept := fun _ => False
        func := id
        global := fun i => i + 3 }
    ∃ (a : Store Host) (b : Store Unit) (a' : Store Host),
      HostedStoreRel ({ funcs := [] } : Wasm.Module) T 66568 0 0 dispatch descriptors
        (fun _ _ => True) a b ∧
      (closureMatchesFn `f 1 0).invoke a [.i32 66568] = .Return [.i32 1] a' ∧
      b.globals.globals[1]? = some (.i32 1) := by
  let dispatch : ClosureDispatchTable := #[`f]
  let descriptors : ClosureDescriptorTable := #[#[]]
  let T : Table :=
    { code := fun _ _ _ => False
      shape := fun _ => ⟨0, 0⟩
      kept := fun _ => False
      func := id
      global := fun i => i + 3 }
  let persLiveFlag : UInt32 := liveFlag ||| persistentFlag
  let clByte (x : Nat) : UInt8 :=
    if 66568 ≤ x ∧ x < 66572 then leByte ObjectKind.closure.code (x - 66568)
    else if 66572 ≤ x ∧ x < 66576 then leByte persLiveFlag (x - 66572)
    else if 66576 ≤ x ∧ x < 66580 then leByte 1 (x - 66576)
    else if 66580 ≤ x ∧ x < 66584 then leByte 32 (x - 66580)
    else if 66588 ≤ x ∧ x < 66592 then leByte 1 (x - 66588)
    else 0
  obtain ⟨memArr, hSz, hGet?, hGet⟩ := exists_mkMem (2 * wasmPageBytes) clByte
  let heap : MemoryState := { memory := memArr, heapCursor := 66600, released := [] }
  let a : Store Host :=
    { globals := { globals := [] }
      mem := { pages := 0, bytes := fun _ => 0 }
      host :=
        { runtime := { heap := heap, world := 0 }
          closureDispatch := dispatch
          closureDescriptors := descriptors
          failure? := none } }
  let b : Store Unit :=
    { globals := { globals := [.i32 (UInt32.ofNat 66600), .i32 1, .i32 0] }
      mem := { pages := 2, bytes := fun x => if x < 2 * wasmPageBytes then clByte x else 0 }
      memoryCaps := [2]
      host := () }
  have hFront : heap.FrontierInvariant := {
    cursorAligned := by show 66600 % 8 = 0; omega
    cursorInBounds := by simp only [heap, hSz, wasmPageBytes]; omega
    unusedZero := fun x hLo hHi => by
      have hLo' : 66600 ≤ x := hLo
      have hHi' : x < 2 * wasmPageBytes := by simpa [heap, hSz] using hHi
      simp only [heap, hGet?, hHi', ↓reduceIte, Option.some.injEq]
      simp only [clByte]; repeat' rw [ite_eq_right (by omega)]
  }
  have hRes : ResidentMemoryRel heap b.mem := {
    size_eq := by simp [heap, hSz, b]
    size_le := by simp only [heap, hSz, wasmPageBytes, UInt32.size]; omega
    byte_eq := fun x hx => by
      have hLt : x < 2 * wasmPageBytes := by simpa [heap, hSz] using hx
      simp [heap, hGet, b, hLt]
  }
  have hMir : Mirrors 66568 heap heap := {
    bytes := fun _ _ _ => rfl
    size := Nat.le_refl _
    cursor := rfl
    frontier := hFront
    low := fun x hLt v hGot => by
      simp only [heap, hGet?] at hGot
      split at hGot
      · simp only [Option.some.injEq] at hGot
        rw [← hGot]; simp only [clByte]; repeat' rw [ite_eq_right (by omega)]
      · cases hGot
    aligned := by omega
    least := fun _ h => by cases h
  }
  have hLists : FreeLists b.mem 66600 [] := free_lists_empty (by unfold UInt32.size; omega) fun x hLt => by
    have hLt' : x < 1024 := hLt
    have hPg : wasmPageBytes = 65536 := rfl
    simp only [b, clByte, hPg]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hRel : HostedStoreRel ({ funcs := [] } : Wasm.Module) T 66568 0 0 dispatch descriptors
      (fun _ _ => True) a b := {
    store := ⟨⟨heap, hRes, hMir⟩, hLists, rfl⟩
    startBase := by simp only [heapBase]; omega
    startLe := by simp only [a, heap]; omega
    releasedAbove := fun _ h => by cases h
    frontier := hFront
    pageAlign := by simp [a, heap, hSz, Nat.mul_mod_left]
    zeroTail := fun x hOut => by
      have hOut' : 2 * wasmPageBytes ≤ x := by simpa [b, wasmPageBytes] using hOut
      simp only [b]; rw [ite_eq_right (fun h => absurd h (by omega))]
    cap := by simp [b, Wasm.Store.memoryCap]
    separate := fun _ _ h => by simp [a] at h
    distinct := fun _ _ _ _ h => by simp [a] at h
    globals := fun _ _ _ h => by simp [a] at h
    world := rfl
    low := trivial
    dispatchEq := rfl
    descriptorsEq := rfl
    noFailure := rfl
  }
  have hRead : ∀ off w,
      (off = 0 ∧ w = ObjectKind.closure.code) ∨
      (off = 4 ∧ w = persLiveFlag) ∨
      (off = 8 ∧ w = 1) ∨
      (off = 12 ∧ w = 32) ∨
      (off = 16 ∧ w = 0) ∨
      (off = 20 ∧ w = 1) ∨
      (off = 24 ∧ w = 0) ∨
      (off = 28 ∧ w = 0) →
      memArr.readUInt32 (66568 + off) = .ok w := by
    intro off w hCase
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      exact linearMemory_readUInt32_of_leBytes (by simp only [hSz, wasmPageBytes]; omega)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
  have hVal66568 : (Word32.ofUInt32 66568).value = 66568 := by simp [Word32.ofUInt32]
  have hCls66568 : (Word32.ofUInt32 66568).classify = .heap := by
    unfold Word32.classify; rw [hVal66568]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by show 66568 % 8 = 0; omega)]
  have hLive66568 : heap.readLiveHeader (Word32.ofUInt32 66568) = .ok {
      kind := .closure
      persistent := true
      live := true
      refCount := 1
      allocationBytes := 32
      aux0 := 0
      aux1 := 1
      aux2 := 0
      aux3 := 0 } := by
    unfold MemoryState.readLiveHeader Header.read
    rw [hCls66568, hVal66568]
    have h0 := hRead 0 _ (.inl ⟨rfl, rfl⟩)
    have h4 := hRead 4 _ (.inr (.inl ⟨rfl, rfl⟩))
    have h8 := hRead 8 _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    have h12 := hRead 12 _ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    have h16 := hRead 16 _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    have h20 := hRead 20 _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    have h24 := hRead 24 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    have h28 := hRead 28 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
    have hOf2 : ObjectKind.ofCode? ObjectKind.closure.code = some .closure := rfl
    have hFlP : decide (persLiveFlag.toNat % 2 = 1) = true := by decide
    have hFlL : decide (persLiveFlag.toNat / 2 % 2 = 1) = true := by decide
    simp only [↓reduceIte, heap, headerKindOffset, headerFlagsOffset, headerRefCountOffset,
      headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
      headerAux3Offset, h0, h4, h8, h12, h16, h20, h24, h28, Bind.bind, Except.bind,
      pure, Except.pure, hOf2, hFlP, hFlL, headerBytes, hSz, wasmPageBytes, target]
    rw [show decide (66568 + (32 : UInt32).toNat ≤ 2 * 65536) = true from
      decide_eq_true (by simp only [UInt32.toNat_ofNat]; omega)]
    rfl
  let app : ClosureApplication :=
    { object := Word32.ofUInt32 66568
      function := `f
      arity := 1
      captureKinds := #[]
      captures := #[] }
  let a' : Store Host :=
    { a with host := { a.host with closureApplication? := some app } }
  have hInvoke : (closureMatchesFn `f 1 0).invoke a [.i32 66568] = .Return [.i32 1] a' := by
    change closureMatchesStep `f 1 0 a [.i32 66568] = .Return [.i32 1] a'
    let expHdr : Header :=
      { kind := .closure, persistent := true, live := true, refCount := 1,
        allocationBytes := 32, aux0 := 0, aux1 := 1, aux2 := 0, aux3 := 0 }
    have hHdr66568 : readClosureHeader heap (Word32.ofUInt32 66568) = .ok expHdr := by
      unfold readClosureHeader
      simp only [hCls66568, ↓reduceIte, hLive66568, liftMemory, Bind.bind, Except.bind,
        pure, Except.pure, align8, headerBytes, captureSlotBytes]
      rfl
    have hMeta66568 : readClosureMetadata heap dispatch descriptors (Word32.ofUInt32 66568) = .ok {
        header := expHdr
        function := `f, targetId := 0, descriptorId := 0,
        arity := 1, fixed := 0, captureKinds := #[] } := by
      unfold readClosureMetadata
      simp only [hHdr66568, Bind.bind, Except.bind, pure, Except.pure, dispatch, descriptors,
        ClosureDispatchTable.lookup?, ClosureDescriptorTable.lookup?]
      rfl
    have hMatch66568 : Fir.Wasm.Concrete.closureMatches heap dispatch descriptors
        (Word32.ofUInt32 66568) `f 1 0 = .ok 1 := by
      unfold Fir.Wasm.Concrete.closureMatches
      simp only [hMeta66568, Bind.bind, Except.bind, pure, Except.pure]; rfl
    have hTake66568 : takeClosureApplication heap dispatch descriptors
        (Word32.ofUInt32 66568) = .ok (heap, app) := by
      unfold takeClosureApplication readClosureCaptures
      simp only [hMeta66568, Bind.bind, Except.bind, pure, Except.pure]; rfl
    unfold closureMatchesStep
    dsimp only [clearFailure]
    have hM' : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 66568) `f 1 0 = .ok 1 := hMatch66568
    have hT' : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 66568) = .ok (heap, app) := hTake66568
    rw [hM']; dsimp only; rw [hT']; rfl
  exact ⟨a, b, a', hRel, hInvoke, rfl⟩

/-- **Obstruction 3 (mid-prefix memory divergence for exclusive closures with
`projectedCaptureCount > 0`):**
When the host runs `takeClosureApplication` on an exclusive closure (`!persistent`,
`refCount = 1`) at `p` (`Own start a.host.runtime.heap.released p.value`), the
host immediately calls `deleteObject` (writing `ObjectKind.freed` at `p`) while
leaving `released` unchanged, whereas emitted `beginClosureApplication` leaves
`b'.mem.read32 p = ObjectKind.closure.code` (setting only `refCount := 0` and
deferring release to the final `closureProj`). Therefore `HostedStoreRel`
CANNOT hold between the post-match stores `(a', b')`. -/
theorem hostedStoreRel_closureMatches_exclusive_post_memory_diverges
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a a' : Store Host} {b' : Store Unit} {bits : UInt32}
    {md : ClosureMetadata} {heap' : MemoryState} {app : ClosureApplication}
    (hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md)
    (hNotPers : md.header.persistent = false)
    (hExcl : md.header.refCount = 1)
    (hTake : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok (heap', app))
    (hA' : a' = { replaceHeap (clearFailure a) heap' with
      host := { (replaceHeap (clearFailure a) heap').host with closureApplication? := some app } })
    (hOwn : ∀ i < 4, Own start a.host.runtime.heap.released (bits.toNat + i))
    (hB'Closure : b'.mem.read32 bits = ObjectKind.closure.code) :
    ¬ HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b' := by
  intro rel'
  -- Unpack `takeClosureApplication` on `!persistent ∧ refCount = 1` → `deleteObject`
  unfold takeClosureApplication at hTake
  simp only [hMd, Bind.bind, Except.bind] at hTake
  cases hCaps : readClosureCaptures a.host.runtime.heap (Word32.ofUInt32 bits) 0 md.captureKinds.toList with
  | error _ => simp [hCaps] at hTake
  | ok caps =>
      simp only [hCaps, hNotPers, Bool.false_eq_true, ↓reduceIte, hExcl,
        show ((1 : UInt32) == 0) = false from rfl, beq_self_eq_true] at hTake
      cases hDel : deleteObject a.host.runtime.heap (Word32.ofUInt32 bits) with
      | error _ => simp [hDel] at hTake
      | ok delHeap =>
          simp only [hDel, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTake
          obtain ⟨rfl, _⟩ := hTake
          obtain ⟨hHdr, _, _, _, _, _, _, _⟩ := closureMetadata_facts hMd
          obtain ⟨hCls, hNonzero, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
          have hWVal : (Word32.ofUInt32 bits).value = bits.toNat := by simp [Word32.ofUInt32]
          -- Unpack `deleteObject` → `writeLiveHeader _ _ md.header.forRelease`
          unfold deleteObject at hDel
          have hNeZ : (Word32.ofUInt32 bits == Word32.zero) = false := by
            change ((Word32.ofUInt32 bits).value == 0) = false
            exact beq_false_of_ne hNonzero
          have hNotProm : md.header.isPromotedTag = false := by
            unfold Header.isPromotedTag; rw [hKind]; rfl
          simp only [hNeZ, Bool.false_eq_true, ↓reduceIte, hCls, hLive, liftMemory,
            Bind.bind, Except.bind, hNotProm] at hDel
          unfold writeLiveHeader at hDel
          cases hWrite : Header.write a.host.runtime.heap.memory (Word32.ofUInt32 bits)
              md.header.forRelease with
          | error _ => simp [hWrite, liftMemory, Bind.bind, Except.bind] at hDel
          | ok mem' =>
              simp only [hWrite, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
                Except.ok.injEq] at hDel
              subst delHeap
              -- `mem'` has `ObjectKind.freed.code` at `bits.toNat`!
              have hFreedRead : mem'.readUInt32 bits.toNat = .ok ObjectKind.freed.code := by
                have hTailFrame : ∀ (ws : List UInt32) (m0 m1 : LinearMemory) (off : Nat),
                    bits.toNat + 3 < off →
                    m0.writeUInt32s off ws = .ok m1 →
                    m1.readUInt32 bits.toNat = m0.readUInt32 bits.toNat := by
                  intro ws
                  induction ws with
                  | nil => intro m0 m1 _ _ hW; cases hW; rfl
                  | cons hd tl ih =>
                      intro m0 m1 off hDisj hW
                      unfold LinearMemory.writeUInt32s at hW
                      simp only [Bind.bind, Except.bind] at hW
                      cases h1 : m0.writeUInt32 off hd with
                      | error _ => simp [h1] at hW
                      | ok mMid =>
                          simp only [h1] at hW
                          have hInOff : off + 3 < m0.size := by
                            unfold LinearMemory.writeUInt32 at h1
                            simp only [Bind.bind, Except.bind] at h1
                            cases hw0 : m0.writeByte off (LinearMemory.byte32 hd 0) with
                            | error _ => simp [hw0] at h1
                            | ok ma =>
                                simp only [hw0] at h1
                                cases hw1 : ma.writeByte (off + 1) (LinearMemory.byte32 hd 8) with
                                | error _ => simp [hw1] at h1
                                | ok mb =>
                                    simp only [hw1] at h1
                                    cases hw2 : mb.writeByte (off + 2) (LinearMemory.byte32 hd 16) with
                                    | error _ => simp [hw2] at h1
                                    | ok mc =>
                                        simp only [hw2] at h1
                                        unfold LinearMemory.writeByte at hw0 hw1 hw2 h1
                                        split at h1
                                        · rename_i hLtC
                                          split at hw2
                                          · split at hw1
                                            · split at hw0
                                              · simp only [Except.ok.injEq] at hw0 hw1 hw2
                                                subst ma mb mc
                                                simpa [Array.size_set] using hLtC
                                              · cases hw0
                                            · cases hw1
                                          · cases hw2
                                        · cases h1
                          rw [ih mMid m1 (off + 4) (by omega) hW]
                          exact LinearMemory.readUInt32_of_writeUInt32_eq_ok_other
                            m0 mMid off bits.toNat hd hInOff h1 (.inr hDisj)
                unfold Header.write Header.words Header.forRelease LinearMemory.writeUInt32s at hWrite
                rw [hWVal] at hWrite
                simp only [Bind.bind, Except.bind] at hWrite
                cases hW0 : a.host.runtime.heap.memory.writeUInt32 bits.toNat ObjectKind.freed.code with
                | error _ => simp [hW0] at hWrite
                | ok m1 =>
                    simp only [hW0] at hWrite
                    have hIn0 : bits.toNat + 3 < a.host.runtime.heap.memory.size := by
                      have hMem := (MemoryState.PrefixExtension.readLiveHeader_facts
                        a.host.runtime.heap (Word32.ofUInt32 bits) md.header hLive).2.2.2
                      rw [hWVal] at hMem
                      have hHB : headerBytes = 32 := rfl
                      have := (MemoryState.PrefixExtension.readLiveHeader_facts
                        a.host.runtime.heap (Word32.ofUInt32 bits) md.header hLive).2.2.1
                      omega
                    rw [hTailFrame _ m1 mem' (bits.toNat + 4) (by omega) hWrite]
                    exact LinearMemory.readUInt32_of_writeUInt32_eq_ok
                      a.host.runtime.heap.memory m1 bits.toNat ObjectKind.freed.code hIn0 hW0
              -- Transport `mem'.readUInt32 bits.toNat` across `Mirrors` + `ResidentMemoryRel`!
              obtain ⟨t, hResT, hMirT⟩ := rel'.store.memory
              have hA'Heap : a'.host.runtime.heap = { a.host.runtime.heap with memory := mem' } := by
                rw [hA']; rfl
              rw [hA'Heap] at hMirT
              have hInBounds : bits.toNat + 3 < mem'.size := by
                unfold LinearMemory.readUInt32 at hFreedRead
                simp only [Bind.bind, Except.bind] at hFreedRead
                cases h0 : mem'.readByte bits.toNat with
                | error _ => rw [h0] at hFreedRead; cases hFreedRead
                | ok _ =>
                    rw [h0] at hFreedRead
                    cases h1 : mem'.readByte (bits.toNat + 1) with
                    | error _ => rw [h1] at hFreedRead; cases hFreedRead
                    | ok _ =>
                        rw [h1] at hFreedRead
                        cases h2 : mem'.readByte (bits.toNat + 2) with
                        | error _ => rw [h2] at hFreedRead; cases hFreedRead
                        | ok _ =>
                            rw [h2] at hFreedRead
                            cases h3 : mem'.readByte (bits.toNat + 3) with
                            | error _ => rw [h3] at hFreedRead; cases hFreedRead
                            | ok _ =>
                                unfold LinearMemory.readByte at h3
                                split at h3
                                · rename_i hGet; exact (Array.getElem?_eq_some_iff.mp hGet).1
                                · cases h3
              have hTRead : t.memory.readUInt32 bits.toNat = .ok ObjectKind.freed.code := by
                have hByteEq : ∀ i < 4, t.memory.readByte (bits.toNat + i) = mem'.readByte (bits.toNat + i) := by
                  intro i hi
                  have hLt : bits.toNat + i < ({ a.host.runtime.heap with memory := mem' } : MemoryState).memory.size := by
                    dsimp only; omega
                  exact readByte_of_get (hMirT.bytes (bits.toNat + i) (hOwn i hi) hLt) (by omega)
                unfold LinearMemory.readUInt32 at hFreedRead ⊢
                have hB0 : t.memory.readByte bits.toNat = mem'.readByte bits.toNat := by
                  simpa using hByteEq 0 (by decide)
                rw [hB0, hByteEq 1 (by decide), hByteEq 2 (by decide), hByteEq 3 (by decide)]
                exact hFreedRead
              have hInT : bits.toNat + 3 < t.memory.size :=
                Nat.lt_of_lt_of_le hInBounds hMirT.size
              have hWasmFreed := hResT.readUInt32_eq_read32 hInT
              rw [hTRead, UInt32.ofNat_toNat, hB'Closure, Except.ok.injEq] at hWasmFreed
              exact absurd hWasmFreed (by decide)

/-- **Obstruction 4 (free-list divergence for exclusive closures with
`projectedCaptureCount = 0` and `fixed ≥ 1`):**
Because `reuseStep? (.closureMatches fn arity fixed) = none`, the reusing host
leaves `a'.host.runtime.heap.released = a.host.runtime.heap.released` (so if
`released = []`, it stays `[]`), whereas emitted `beginClosureApplication` with
`recycle = true` pushes the freed block (`allocationBytes ≥ 40 ≥ leastReusable`)
onto the Wasm free list (`b'.mem.read32 (entryAt (slot allocationBytes)) = bits ≠ 0`),
directly falsifying `HostedStoreRel.store.lists` (`FreeLists`). -/
theorem hostedStoreRel_closureMatches_erasedExclusive_recycle_diverges
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a a' : Store Host} {b' : Store Unit}
    {fn : Lean.Name} {arity fixed : Nat} {bits : UInt32} {allocBytes : Nat}
    (hEmptyRel : a.host.runtime.heap.released = [])
    (hRet : (reusingFn? (.closureMatches fn arity fixed)).bind
      (fun hf => some (hf.invoke a [.i32 bits])) = some (.Return [.i32 1] a'))
    (hRecycled : b'.mem.read32 (entryAt (slot allocBytes)) = bits)
    (hNonzero : bits ≠ 0) :
    ¬ HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b' := by
  intro rel'
  have hNoReuse : reuseStep? (.closureMatches fn arity fixed) = none := rfl
  simp only [reusingFn?, FirTalos.Concrete.hostFn?, Option.map_some, hNoReuse,
    Option.bind_some, Option.some.injEq] at hRet
  change closureMatchesStep fn arity fixed a [.i32 bits] = .Return [.i32 1] a' at hRet
  -- Show `a'.host.runtime.heap.released = []`
  have hA'Rel : a'.host.runtime.heap.released = [] := by
    unfold closureMatchesStep at hRet
    dsimp only [clearFailure] at hRet
    cases hM : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) fn arity fixed with
    | error _ => simp [hM, trap] at hRet
    | ok matched =>
        simp only [hM] at hRet
        split at hRet
        · rename_i hZero
          simp only [Wasm.HostResult.Return.injEq, List.cons.injEq, Wasm.Value.i32.injEq] at hRet
          obtain ⟨⟨h01, _⟩, _⟩ := hRet
          subst h01; cases hZero
        · cases hTake : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
              a.host.closureDescriptors (Word32.ofUInt32 bits) with
          | error _ => simp [hTake, trap] at hRet
          | ok pair =>
              obtain ⟨heap', app⟩ := pair
              simp only [hTake, Wasm.HostResult.Return.injEq] at hRet
              obtain ⟨_, rfl⟩ := hRet
              -- Every branch of `takeClosureApplication` preserves `.released`!
              have hPres : heap'.released = a.host.runtime.heap.released := by
                unfold takeClosureApplication at hTake
                simp only [Bind.bind, Except.bind] at hTake
                cases hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
                    a.host.closureDescriptors (Word32.ofUInt32 bits) with
                | error _ => simp [hMd] at hTake
                | ok md =>
                    simp only [hMd] at hTake
                    cases hCaps : readClosureCaptures a.host.runtime.heap (Word32.ofUInt32 bits) 0 md.captureKinds.toList with
                    | error _ => simp [hCaps] at hTake
                    | ok caps =>
                        simp only [hCaps] at hTake
                        split at hTake
                        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTake
                          rw [← hTake.1]
                        · split at hTake
                          · cases hTake
                          · split at hTake
                            · cases hDel : deleteObject a.host.runtime.heap (Word32.ofUInt32 bits) with
                              | error _ => simp [hDel] at hTake
                              | ok s' =>
                                  simp only [hDel, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTake
                                  rw [← hTake.1]
                                  unfold deleteObject at hDel
                                  split at hDel
                                  · simp only [pure, Except.pure, Except.ok.injEq] at hDel; rw [← hDel]
                                  · split at hDel
                                    · cases hL : a.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) with
                                      | error _ => simp [hL, liftMemory, Bind.bind, Except.bind] at hDel
                                      | ok hdr =>
                                          simp only [hL, liftMemory, Bind.bind, Except.bind] at hDel
                                          split at hDel
                                          · cases hDel
                                          · unfold writeLiveHeader at hDel
                                            cases hW : Header.write a.host.runtime.heap.memory (Word32.ofUInt32 bits) hdr.forRelease with
                                            | error _ => simp [hW, liftMemory, Bind.bind, Except.bind] at hDel
                                            | ok m' =>
                                                simp only [hW, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
                                                  Except.ok.injEq] at hDel
                                                rw [← hDel]
                                    · cases hDel
                            · -- Shared closure branch: `decrementReferenceOnce` + `retainClosureCapture` also preserve `.released`!
                              have hWlh : ∀ s w hdr s', writeLiveHeader s w hdr = .ok s' → s'.released = s.released := by
                                intro s w hdr s' hw
                                unfold writeLiveHeader at hw
                                cases hW : Header.write s.memory w hdr with
                                | error _ => simp [hW, liftMemory, Bind.bind, Except.bind] at hw
                                | ok m' =>
                                    simp only [hW, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
                                      Except.ok.injEq] at hw
                                    rw [← hw]
                              have hDecPres : ∀ fuel s w chk ds s',
                                  decrementReferenceOnceFuel fuel s w chk ds = .ok s' → s'.released = s.released := by
                                intro fuel
                                induction fuel with
                                | zero =>
                                    intro s w chk ds s' hd
                                    unfold decrementReferenceOnceFuel at hd
                                    split at hd
                                    · split at hd
                                      · simp only [pure, Except.pure, Except.ok.injEq] at hd; rw [← hd]
                                      · cases hd
                                    · cases hL : s.readLiveHeader w with
                                      | error _ => simp [hL, liftMemory, Bind.bind, Except.bind] at hd
                                      | ok hdr =>
                                          simp only [hL, liftMemory, Bind.bind, Except.bind] at hd
                                          repeat' split at hd
                                          all_goals first
                                            | (simp only [pure, Except.pure, Except.ok.injEq] at hd; rw [← hd])
                                            | cases hd
                                    · split at hd
                                      · simp only [pure, Except.pure, Except.ok.injEq] at hd; rw [← hd]
                                      · cases hd
                                    · cases hd
                                | succ f ih =>
                                    intro s w chk ds s' hd
                                    unfold decrementReferenceOnceFuel at hd
                                    split at hd
                                    · split at hd
                                      · simp only [pure, Except.pure, Except.ok.injEq] at hd; rw [← hd]
                                      · cases hd
                                    · cases hL : s.readLiveHeader w with
                                      | error _ => simp [hL, liftMemory, Bind.bind, Except.bind] at hd
                                      | ok hdr =>
                                          simp only [hL, liftMemory, Bind.bind, Except.bind] at hd
                                          by_cases hProm : hdr.isPromotedTag = true
                                          · simp only [hProm, ↓reduceIte] at hd
                                            split at hd
                                            · simp only [pure, Except.pure, Except.ok.injEq] at hd; rw [← hd]
                                            · cases hd
                                          · simp only [hProm, Bool.false_eq_true, ↓reduceIte] at hd
                                            by_cases hPF : (hdr.persistent || hdr.isFrozen) = true
                                            · simp only [hPF, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hd
                                              rw [← hd]
                                            · simp only [hPF, Bool.false_eq_true, ↓reduceIte] at hd
                                              by_cases hZ : (hdr.refCount == 0) = true
                                              · simp only [hZ, ↓reduceIte] at hd; cases hd
                                              · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hd
                                                by_cases hGt : 1 < hdr.refCount.toNat
                                                · simp only [hGt, ↓reduceIte] at hd
                                                  exact hWlh _ _ _ _ hd
                                                · simp only [hGt, ↓reduceIte] at hd
                                                  cases hOwn : readOwnedReferences s w hdr ds with
                                                  | error _ => simp [hOwn] at hd
                                                  | ok owned =>
                                                      simp only [hOwn] at hd
                                                      cases hW : writeLiveHeader s w hdr.forRelease with
                                                      | error _ => simp [hW] at hd
                                                      | ok s1 =>
                                                          simp only [hW] at hd
                                                          have hFold : ∀ (ws : List Word32) (st st' : MemoryState),
                                                              ws.foldlM (init := st) (fun st'' ch => decrementReferenceOnceFuel f st'' ch true ds) = .ok st' →
                                                              st'.released = st.released := by
                                                            intro ws; induction ws with
                                                            | nil => intro _ _ h0; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h0; rw [← h0]
                                                            | cons ch r ihr =>
                                                                intro st st' h0
                                                                simp only [List.foldlM_cons, Bind.bind, Except.bind] at h0
                                                                cases h1 : decrementReferenceOnceFuel f st ch true ds with
                                                                | error _ => rw [h1] at h0; cases h0
                                                                | ok st1 => rw [h1] at h0; exact (ihr st1 st' h0).trans (ih _ _ _ _ _ h1)
                                                          exact (hFold owned s1 s' hd).trans (hWlh _ _ _ _ hW)
                                    · split at hd
                                      · simp only [pure, Except.pure, Except.ok.injEq] at hd; rw [← hd]
                                      · cases hd
                                    · cases hd
                              have hRetPres : ∀ s w s', retainClosureCapture s w = .ok s' → s'.released = s.released := by
                                intro s w s' hr
                                unfold retainClosureCapture at hr
                                split at hr
                                · simp only [Except.ok.injEq] at hr; rw [← hr]
                                · unfold incrementReference at hr
                                  split at hr
                                  · split at hr
                                    · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]
                                    · cases hr
                                  · cases hL : s.readLiveHeader w with
                                    | error _ => simp [hL, liftMemory, Bind.bind, Except.bind] at hr
                                    | ok hdr =>
                                        simp only [hL, liftMemory, Bind.bind, Except.bind] at hr
                                        repeat' split at hr
                                        all_goals first
                                          | (simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr])
                                          | exact hWlh _ _ _ _ hr
                                          | cases hr
                                  · split at hr
                                    · simp only [pure, Except.pure, Except.ok.injEq] at hr; rw [← hr]
                                    · cases hr
                                  · cases hr
                              cases hOwn : readClosureOwnedReferences a.host.runtime.heap (Word32.ofUInt32 bits) 0 md.captureKinds.toList with
                              | error _ => simp [hOwn] at hTake
                              | ok owned =>
                                  simp only [hOwn] at hTake
                                  cases hDec : decrementReferenceOnce a.host.runtime.heap (Word32.ofUInt32 bits) true a.host.closureDescriptors with
                                  | error _ => simp [hDec] at hTake
                                  | ok s1 =>
                                      simp only [hDec] at hTake
                                      have hFold : ∀ (ws : List Word32) (st st' : MemoryState),
                                          ws.foldlM (init := st) (fun st'' ch => retainClosureCapture st'' ch) = .ok st' →
                                          st'.released = st.released := by
                                        intro ws; induction ws with
                                        | nil => intro _ _ h0; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h0; rw [← h0]
                                        | cons ch r ihr =>
                                            intro st st' h0
                                            simp only [List.foldlM_cons, Bind.bind, Except.bind] at h0
                                            cases h1 : retainClosureCapture st ch with
                                            | error _ => rw [h1] at h0; cases h0
                                            | ok st1 => rw [h1] at h0; exact (ihr st1 st' h0).trans (hRetPres _ _ _ h1)
                                      cases hRetM : owned.foldlM (init := s1) (fun st' ch => retainClosureCapture st' ch) with
                                      | error _ => simp [hRetM] at hTake
                                      | ok s2 =>
                                          simp only [hRetM, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTake
                                          rw [← hTake.1]
                                          exact (hFold owned s1 s2 hRetM).trans (hDecPres _ _ _ _ _ _ hDec)
              simpa [replaceHeap, hEmptyRel] using hPres
  have hChain := rel'.store.lists.chain (slot allocBytes) (slot_lt allocBytes)
  rw [hA'Rel, inSlot, List.filter_nil, Chain, hRecycled] at hChain
  exact hNonzero hChain

/-! ## 5. Concrete non-vacuity witness for pointwise transport on `HostedStoreRel` -/

/-- **Non-vacuity witness:** constructs concrete related stores `(a, b)` with a
live persistent closure at `66568`, idle closure-application globals `(1, 2)`,
and a concrete adapted linked module `n` containing the actual emitted
`closureMatchFunction` (for both a matching call `(`f, 1, 0)` and a mismatching
call `(`f, 2, 0)`) and `takeClosureApplicationFunction`, and applies
`closureMatches_hostedStoreRel_mismatch_or_persistent_return`,
`closureMatches_hostedStoreRel_mismatch_or_persistent_walk`, and
`closureMatches_hostedStoreRel_mismatch_return` end-to-end. -/
theorem closureMatches_hostedStoreRel_persistent_match_nonvacuous :
    let dispatch : ClosureDispatchTable := #[`f]
    let descriptors : ClosureDescriptorTable := #[#[]]
    let T : Table :=
      { code := fun _ _ _ => False
        shape := fun _ => ⟨0, 0⟩
        kept := fun _ => False
        func := id
        global := fun i => i + 3 }
    ∃ (n : Wasm.Module) (a aMatch aMismatch : Store Host) (b : Store Unit),
      HostedStoreRel n T 66568 0 0 dispatch descriptors (fun _ _ => True) a b ∧
      ClosureJustified a [.i32 66568] ∧
      ClosureGlobalsIdle T 0 1 2 a b ∧
      TerminatesWith {} n 0 b [.i32 66568]
        (fun b' out => out = [.i32 1] ∧
          HostedStoreRel n T 66568 0 0 dispatch descriptors (fun _ _ => True) aMatch b') ∧
      (∃ b' t',
        HostedStoreRel n T 66568 0 0 dispatch descriptors (fun _ _ => True) aMatch b' ∧
        More ⟨0, 0⟩ ⟨[], [], [.i32 1]⟩ t' ∧
        ∀ rest frames,
          Walk n (Quiet (fun _ => ()) (callDepth frames) b')
            (Quiet (fun _ => ()) (callDepth frames) b)
            ⟨b, .running ⟨[], [], [.i32 66568]⟩ ([.call 0] ++ rest), frames⟩
            ⟨b', .running t' rest, frames⟩) ∧
      TerminatesWith {} n 2 b [.i32 66568]
        (fun b' out => b' = b ∧ out = [.i32 0] ∧
          HostedStoreRel n T 66568 0 0 dispatch descriptors (fun _ _ => True) aMismatch b') := by
  let dispatch : ClosureDispatchTable := #[`f]
  let descriptors : ClosureDescriptorTable := #[#[]]
  let T : Table :=
    { code := fun _ _ _ => False
      shape := fun _ => ⟨0, 0⟩
      kept := fun _ => False
      func := id
      global := fun i => i + 3 }
  -- 1. Build concrete emitted & adapted linked module `n`
  have h1 : ∃ fMatch, closureMatchFunction dispatch true (.closureMatches `f 1 0) = .ok fMatch ∧
      fMatch.name = `fir_cmatch_0_1_0 := by
    unfold closureMatchFunction checkedClosureWord
    simp [dispatch, Fir.Wasm.Emit.ResidentRuntime.closureMatchCoordinate?,
      Fir.Wasm.Emit.ResidentRuntime.closureMatchName?, UInt32.size,
      Bind.bind, Except.bind, pure, Except.pure]
    decide
  have h2 : ∃ tfSym, takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk 1 2) false = .ok tfSym ∧
      tfSym.name = takeClosureApplicationName := by
    unfold takeClosureApplicationFunction
    rw [closureDescriptorApplicationBody, closureDescriptorApplicationBody]
    simp [descriptors, beginClosureApplication, projectedCaptureCount, clearClosureApplication,
      checkedClosureWord, UInt32.size, Bind.bind, Except.bind, pure, Except.pure]
  have h3 : ∃ fMis, closureMatchFunction dispatch true (.closureMatches `f 2 0) = .ok fMis ∧
      fMis.name = `fir_cmatch_0_2_0 := by
    unfold closureMatchFunction checkedClosureWord
    simp [dispatch, Fir.Wasm.Emit.ResidentRuntime.closureMatchCoordinate?,
      Fir.Wasm.Emit.ResidentRuntime.closureMatchName?, UInt32.size,
      Bind.bind, Except.bind, pure, Except.pure]
    decide
  obtain ⟨fMatch, hEmitMatch, hMName⟩ := h1
  obtain ⟨tfSym, hEmitTake, hTName⟩ := h2
  obtain ⟨fMis, hEmitMis, _⟩ := h3
  let sm : Fir.Wasm.Module :=
    { imports := #[], functions := #[fMatch, tfSym, fMis], exports := #[],
      initializers := #[], runtimeOperations := #[],
      closureDispatch := dispatch, closureDescriptors := descriptors }
  have hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some 1 := by
    have hImp : FirTalos.findImportTarget? sm (.declaration takeClosureApplicationName) = none := by
      simp [FirTalos.findImportTarget?, sm]
    have hFn : FirTalos.findFunctionTarget? sm takeClosureApplicationName = some 1 := by
      unfold FirTalos.findFunctionTarget?
      rw [Array.findIdx?, Array.findIdx?.loop]
      have hNe0 : (fMatch.name == takeClosureApplicationName) = false := by
        rw [hMName]; decide
      simp only [sm, List.size_toArray, List.length_cons, List.length_nil,
        show (0 : Nat) < 3 from by decide, ↓reduceDIte, List.getElem_toArray,
        List.getElem_cons_zero, hNe0, Bool.false_eq_true, ↓reduceIte]
      rw [Array.findIdx?.loop]
      simp [hTName, takeClosureApplicationName]
    simp [FirTalos.callIndex?, hImp, hFn]
  have hFitsAppend : ∀ d a b, fits d (a ++ b) = (fits d a && fits d b) := by
    intro d a b; induction a with
    | nil => simp [fits]
    | cons hd tl ih => simp [fits, ih, Bool.and_assoc]
  have hTermFits : ∀ m f, fits 0 (FirTalos.functionTerminal m f) = true := by
    intro m f
    unfold FirTalos.functionTerminal
    dsimp only
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  have hG1 : ∃ wfMatch, FirTalos.function sm fMatch = .ok wfMatch ∧ fits 0 wfMatch.body = true := by
    have hM' := hEmitMatch
    unfold closureMatchFunction checkedClosureWord at hM'
    simp [dispatch, Fir.Wasm.Emit.ResidentRuntime.closureMatchCoordinate?,
      Fir.Wasm.Emit.ResidentRuntime.closureMatchName?, UInt32.size,
      Bind.bind, Except.bind, pure, Except.pure] at hM'
    have hInsts : ∃ code, FirTalos.instructions sm fMatch [] fMatch.body = .ok code ∧ fits 0 code = true := by
      rw [← hM']
      simp [FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
        hTakeIdx, closureHeapBody, liveClosureBody, offset, equalsConst, loadFlags, requireFlag,
        Fir.Wasm.Emit.ResidentRuntime.objectParam, Fir.Wasm.Emit.ResidentRuntime.resultLocal,
        Bind.bind, Except.bind, pure, Except.pure]
      decide
    obtain ⟨code, hCode, hCodeFits⟩ := hInsts
    refine ⟨{ params := fMatch.params.toList.map fun e => FirTalos.abiKind e.snd
              locals := fMatch.locals.toList.map fun e => FirTalos.abiKind e.snd
              results := fMatch.results.toList.map FirTalos.abiKind
              body := code ++ FirTalos.functionTerminal sm fMatch }, ?_, ?_⟩
    · simp only [FirTalos.function, hCode, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [hFitsAppend, hCodeFits, hTermFits, Bool.and_self]
  have hG2 : ∃ tfWasm, FirTalos.function sm tfSym = .ok tfWasm ∧ fits 0 tfWasm.body = true := by
    have hT' := hEmitTake
    unfold takeClosureApplicationFunction at hT'
    rw [closureDescriptorApplicationBody, closureDescriptorApplicationBody] at hT'
    simp [descriptors, checkedClosureWord, UInt32.size,
      Bind.bind, Except.bind, pure, Except.pure] at hT'
    cases hBeg : beginClosureApplication (ClosureApplicationGlobals.mk 1 2) #[] false with
    | error e =>
        have hOk : (beginClosureApplication (ClosureApplicationGlobals.mk 1 2) #[] false).isOk = true := by
          unfold beginClosureApplication projectedCaptureCount clearClosureApplication
          simp [checkedClosureWord, UInt32.size, Bind.bind, Except.bind, pure, Except.pure, Except.isOk]
          rfl
        rw [hBeg] at hOk; cases hOk
    | ok begBody =>
    rw [hBeg] at hT'
    simp only [Except.ok.injEq] at hT'
    have hInstAppendOk : ∀ (ls : FirTalos.LabelContext) (p q : List Fir.Wasm.Instruction) (cp cq : List Wasm.Instruction),
        FirTalos.instructions sm tfSym ls p = .ok cp →
        FirTalos.instructions sm tfSym ls q = .ok cq →
        FirTalos.instructions sm tfSym ls (p ++ q) = .ok (cp ++ cq) := by
      intro ls p q
      induction p with
      | nil =>
          intro cp cq hp hq
          simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hp
          subst hp; simpa using hq
      | cons hd tl ih =>
          intro cp cq hp hq
          simp only [List.cons_append, FirTalos.instructions, Bind.bind, Except.bind] at hp ⊢
          cases h1 : FirTalos.instruction sm tfSym ls hd with
          | error _ => simp [h1] at hp
          | ok c1 =>
              simp only at ⊢
              cases h2 : FirTalos.instructions sm tfSym ls tl with
              | error _ => simp [h1, h2] at hp
              | ok c2 =>
                  simp only [h1, h2, pure, Except.pure, Except.ok.injEq] at hp
                  subst hp
                  rw [ih c2 cq h2 hq]
                  rfl
    have hCan : ∃ cCan,
        (∀ ls, FirTalos.instructions sm tfSym ls (canonicalClosureApplicationRelease false) = .ok cCan) ∧
        (∀ d, fits d cCan = true) := by
      have hParams : tfSym.params = #[(objectParam, AbiKind.tobject)] := by rw [← hT']
      have hLocals : tfSym.locals = #[(closureRefCountLocal, AbiKind.uint32)] := by rw [← hT']
      simp [canonicalClosureApplicationRelease, offset, FirTalos.instructions,
        FirTalos.instruction, FirTalos.findFVar?, hParams, hLocals,
        Fir.Wasm.Emit.ResidentRuntime.objectParam,
        Bind.bind, Except.bind, pure, Except.pure, fits, fitsOne, ordinary]
    obtain ⟨cCan, hCanEq, hCanFits⟩ := hCan
    have hBegInsts : ∃ cBeg,
        (∀ ls, FirTalos.instructions sm tfSym ls begBody = .ok cBeg) ∧
        (∀ d, fits d cBeg = true) := by
      have hBeg' := hBeg
      unfold beginClosureApplication projectedCaptureCount clearClosureApplication at hBeg'
      simp [checkedClosureWord, UInt32.size, retainClosureCaptures,
        Bind.bind, Except.bind, pure, Except.pure] at hBeg'
      have hParams : tfSym.params = #[(objectParam, AbiKind.tobject)] := by rw [← hT']
      have hLocals : tfSym.locals = #[(closureRefCountLocal, AbiKind.uint32)] := by rw [← hT']
      have hCanApp : ∀ ls rest cRest,
          FirTalos.instructions sm tfSym ls rest = .ok cRest →
          FirTalos.instructions sm tfSym ls (canonicalClosureApplicationRelease false ++ rest) =
            .ok (cCan ++ cRest) := fun ls rest cRest hR =>
        hInstAppendOk ls (canonicalClosureApplicationRelease false) rest cCan cRest (hCanEq ls) hR
      rw [← hBeg']
      simp [hCanApp, offset, equalsConst, loadFlags,
        FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?, hParams, hLocals,
        Fir.Wasm.Emit.ResidentRuntime.objectParam,
        Fir.Wasm.Emit.ResidentRuntime.closureRefCountLocal,
        Bind.bind, Except.bind, pure, Except.pure, fits, fitsOne, ordinary, hFitsAppend, hCanFits]
    obtain ⟨cBeg, hBegEq, hBegFits⟩ := hBegInsts
    have hInsts : ∃ code, FirTalos.instructions sm tfSym [] tfSym.body = .ok code ∧ fits 0 code = true := by
      have hParams : tfSym.params = #[(objectParam, AbiKind.tobject)] := by rw [← hT']
      have hLocals : tfSym.locals = #[(closureRefCountLocal, AbiKind.uint32)] := by rw [← hT']
      have hBody : tfSym.body = closureHeapBody
          (Fir.Wasm.Instruction.localGet objectParam ::
            Fir.Wasm.Instruction.i32Load AbiKind.uint32 (offset headerAux3Offset) ::
            (equalsConst AbiKind.uint32 0 ++
              [Fir.Wasm.Instruction.ifElse
                (Fir.Wasm.Instruction.localGet objectParam ::
                  Fir.Wasm.Instruction.i32Load AbiKind.uint32 (offset headerAux2Offset) ::
                  (equalsConst AbiKind.uint32 0 ++
                    [Fir.Wasm.Instruction.ifElse begBody [Fir.Wasm.Instruction.unreachable]]))
                [Fir.Wasm.Instruction.unreachable]])) ++ [Fir.Wasm.Instruction.ret] := by rw [← hT']
      rw [hBody]
      simp [hBegEq, closureHeapBody, liveClosureBody, offset, equalsConst, loadFlags, requireFlag,
        FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?, hParams, hLocals,
        Fir.Wasm.Emit.ResidentRuntime.objectParam,
        Fir.Wasm.Emit.ResidentRuntime.closureRefCountLocal,
        Bind.bind, Except.bind, pure, Except.pure, fits, fitsOne, ordinary, hBegFits]
    obtain ⟨code, hCode, hCodeFits⟩ := hInsts
    refine ⟨{ params := tfSym.params.toList.map fun e => FirTalos.abiKind e.snd
              locals := tfSym.locals.toList.map fun e => FirTalos.abiKind e.snd
              results := tfSym.results.toList.map FirTalos.abiKind
              body := code ++ FirTalos.functionTerminal sm tfSym }, ?_, ?_⟩
    · simp only [FirTalos.function, hCode, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [hFitsAppend, hCodeFits, hTermFits, Bool.and_self]
  have hG3 : ∃ wfMis, FirTalos.function sm fMis = .ok wfMis ∧ fits 0 wfMis.body = true := by
    have hMis' := hEmitMis
    unfold closureMatchFunction checkedClosureWord at hMis'
    simp [dispatch, Fir.Wasm.Emit.ResidentRuntime.closureMatchCoordinate?,
      Fir.Wasm.Emit.ResidentRuntime.closureMatchName?, UInt32.size,
      Bind.bind, Except.bind, pure, Except.pure] at hMis'
    have hInsts : ∃ code, FirTalos.instructions sm fMis [] fMis.body = .ok code ∧ fits 0 code = true := by
      rw [← hMis']
      simp [FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
        hTakeIdx, closureHeapBody, liveClosureBody, offset, equalsConst, loadFlags, requireFlag,
        Fir.Wasm.Emit.ResidentRuntime.objectParam, Fir.Wasm.Emit.ResidentRuntime.resultLocal,
        Bind.bind, Except.bind, pure, Except.pure]
      decide
    obtain ⟨code, hCode, hCodeFits⟩ := hInsts
    refine ⟨{ params := fMis.params.toList.map fun e => FirTalos.abiKind e.snd
              locals := fMis.locals.toList.map fun e => FirTalos.abiKind e.snd
              results := fMis.results.toList.map FirTalos.abiKind
              body := code ++ FirTalos.functionTerminal sm fMis }, ?_, ?_⟩
    · simp only [FirTalos.function, hCode, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [hFitsAppend, hCodeFits, hTermFits, Bool.and_self]
  obtain ⟨wfMatch, hAdaptMatch, hFits1⟩ := hG1
  obtain ⟨tfWasm, hAdaptTake, hFits2⟩ := hG2
  obtain ⟨wfMis, hAdaptMis, hFits3⟩ := hG3
  let n : Wasm.Module := { imports := [], funcs := [wfMatch, tfWasm, wfMis] }
  have hEmittedN : Emitted n := by
    intro fn hMem
    simp only [n, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact hFits1
    · exact hFits2
    · exact hFits3
  -- 2. Build concrete related stores `(a, b)` with a canonical persistent closure at `66568`
  --    (`persistent = true`, `refCount = 0`, `arity = 1`, `fixed = 0`) and idle globals `(0, 0)`.
  let persLiveFlag : UInt32 := liveFlag ||| persistentFlag
  let clByte (x : Nat) : UInt8 :=
    if 66568 ≤ x ∧ x < 66572 then leByte ObjectKind.closure.code (x - 66568)
    else if 66572 ≤ x ∧ x < 66576 then leByte persLiveFlag (x - 66572)
    else if 66580 ≤ x ∧ x < 66584 then leByte 32 (x - 66580)
    else if 66588 ≤ x ∧ x < 66592 then leByte 1 (x - 66588)
    else 0
  obtain ⟨memArr, hSz, hGet?, hGet⟩ := exists_mkMem (2 * wasmPageBytes) clByte
  let heap : MemoryState := { memory := memArr, heapCursor := 66600, released := [] }
  let a : Store Host :=
    { globals := { globals := [] }
      mem := { pages := 0, bytes := fun _ => 0 }
      host :=
        { runtime := { heap := heap, world := 0 }
          closureDispatch := dispatch
          closureDescriptors := descriptors
          failure? := none } }
  let b : Store Unit :=
    { globals := { globals := [.i32 (UInt32.ofNat 66600), .i32 0, .i32 0] }
      mem := { pages := 2, bytes := fun x => if x < 2 * wasmPageBytes then clByte x else 0 }
      memoryCaps := [2]
      host := () }
  have hFront : heap.FrontierInvariant := {
    cursorAligned := by show 66600 % 8 = 0; omega
    cursorInBounds := by simp only [heap, hSz, wasmPageBytes]; omega
    unusedZero := fun x hLo hHi => by
      have hLo' : 66600 ≤ x := hLo
      have hHi' : x < 2 * wasmPageBytes := by simpa [heap, hSz] using hHi
      simp only [heap, hGet?, hHi', ↓reduceIte, Option.some.injEq]
      simp only [clByte]; repeat' rw [ite_eq_right (by omega)]
  }
  have hRes : ResidentMemoryRel heap b.mem := {
    size_eq := by simp [heap, hSz, b]
    size_le := by simp only [heap, hSz, wasmPageBytes, UInt32.size]; omega
    byte_eq := fun x hx => by
      have hLt : x < 2 * wasmPageBytes := by simpa [heap, hSz] using hx
      simp [heap, hGet, b, hLt]
  }
  have hMir : Mirrors 66568 heap heap := {
    bytes := fun _ _ _ => rfl
    size := Nat.le_refl _
    cursor := rfl
    frontier := hFront
    low := fun x hLt v hGot => by
      simp only [heap, hGet?] at hGot
      split at hGot
      · simp only [Option.some.injEq] at hGot
        rw [← hGot]; simp only [clByte]; repeat' rw [ite_eq_right (by omega)]
      · cases hGot
    aligned := by omega
    least := fun _ h => by cases h
  }
  have hLists : FreeLists b.mem 66600 [] := free_lists_empty (by unfold UInt32.size; omega) fun x hLt => by
    have hLt' : x < 1024 := hLt
    have hPg : wasmPageBytes = 65536 := rfl
    simp only [b, clByte, hPg]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hRel : HostedStoreRel n T 66568 0 0 dispatch descriptors (fun _ _ => True) a b := {
    store := ⟨⟨heap, hRes, hMir⟩, hLists, rfl⟩
    startBase := by simp only [heapBase]; omega
    startLe := by simp only [a, heap]; omega
    releasedAbove := fun _ h => by cases h
    frontier := hFront
    pageAlign := by simp [a, heap, hSz, Nat.mul_mod_left]
    zeroTail := fun x hOut => by
      have hOut' : 2 * wasmPageBytes ≤ x := by simpa [b, wasmPageBytes] using hOut
      simp only [b]; rw [ite_eq_right (fun h => absurd h (by omega))]
    cap := by simp [b, Wasm.Store.memoryCap]
    separate := fun _ _ h => by simp [a] at h
    distinct := fun _ _ _ _ h => by simp [a] at h
    globals := fun _ _ _ h => by simp [a] at h
    world := rfl
    low := trivial
    dispatchEq := rfl
    descriptorsEq := rfl
    noFailure := rfl
  }
  have hIdle : ClosureGlobalsIdle T 0 1 2 a b := {
    objZero := rfl
    remInBounds := ⟨.i32 0, rfl⟩
    objNeFront := by decide
    remNeFront := by decide
    objNeRem := by decide
    objSeparate := fun _ _ h => by simp [a] at h
    remSeparate := fun _ _ h => by simp [a] at h
  }
  have hRead : ∀ off w,
      (off = 0 ∧ w = ObjectKind.closure.code) ∨
      (off = 4 ∧ w = persLiveFlag) ∨
      (off = 8 ∧ w = 0) ∨
      (off = 12 ∧ w = 32) ∨
      (off = 16 ∧ w = 0) ∨
      (off = 20 ∧ w = 1) ∨
      (off = 24 ∧ w = 0) ∨
      (off = 28 ∧ w = 0) →
      memArr.readUInt32 (66568 + off) = .ok w := by
    intro off w hCase
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      exact linearMemory_readUInt32_of_leBytes (by simp only [hSz, wasmPageBytes]; omega)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
        (by simp only [hGet?, clByte, wasmPageBytes]; repeat' (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); rfl)
  have hVal66568 : (Word32.ofUInt32 66568).value = 66568 := by simp [Word32.ofUInt32]
  have hCls66568 : (Word32.ofUInt32 66568).classify = .heap := by
    unfold Word32.classify; rw [hVal66568]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by show 66568 % 8 = 0; omega)]
  let expHdr : Header :=
    { kind := .closure, persistent := true, live := true, refCount := 0,
      allocationBytes := 32, aux0 := 0, aux1 := 1, aux2 := 0, aux3 := 0 }
  have hLive66568 : heap.readLiveHeader (Word32.ofUInt32 66568) = .ok expHdr := by
    unfold MemoryState.readLiveHeader Header.read
    rw [hCls66568, hVal66568]
    have h0 := hRead 0 _ (.inl ⟨rfl, rfl⟩)
    have h4 := hRead 4 _ (.inr (.inl ⟨rfl, rfl⟩))
    have h8 := hRead 8 _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    have h12 := hRead 12 _ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    have h16 := hRead 16 _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    have h20 := hRead 20 _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    have h24 := hRead 24 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    have h28 := hRead 28 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
    have hOf2 : ObjectKind.ofCode? ObjectKind.closure.code = some .closure := rfl
    have hFlP : decide (persLiveFlag.toNat % 2 = 1) = true := by decide
    have hFlL : decide (persLiveFlag.toNat / 2 % 2 = 1) = true := by decide
    simp only [↓reduceIte, heap, headerKindOffset, headerFlagsOffset, headerRefCountOffset,
      headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
      headerAux3Offset, h0, h4, h8, h12, h16, h20, h24, h28, Bind.bind, Except.bind,
      pure, Except.pure, hOf2, hFlP, hFlL, headerBytes, hSz, wasmPageBytes, target]
    rw [show decide (66568 + (32 : UInt32).toNat ≤ 2 * 65536) = true from
      decide_eq_true (by simp only [UInt32.toNat_ofNat]; omega)]
    rfl
  -- 3. Prove `ClosureJustified a [.i32 66568]` via `MemRel true` on a 1-cell source heap
  let tables : ClosureTables := ⟨dispatch, descriptors⟩
  let cell0 : Spec.HeapCell .bits32 :=
    { object := .closure `f 1 #[], rc := 0, persistent := true, frozen := false, live := true }
  let hSpec : Spec.Heap .bits32 := #[cell0]
  let am : AddrMap := fun l => if l = 0 then some (Word32.ofUInt32 66568) else none
  have hExactHdr : expHdr.ExactWords heap.memory (Word32.ofUInt32 66568) := by
    constructor
    intro i w hAt
    rw [hVal66568]
    have hWords : expHdr.words =
        [ObjectKind.closure.code, persLiveFlag, 0, 32, 0, 1, 0, 0] := by
      decide
    rw [hWords] at hAt
    match i with
    | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 0 _ (.inl ⟨rfl, rfl⟩)
    | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 4 _ (.inr (.inl ⟨rfl, rfl⟩))
    | 2 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 8 _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    | 3 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 12 _ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    | 4 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 16 _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    | 5 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 20 _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    | 6 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 24 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    | 7 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt; exact hRead 28 _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
    | n + 8 => simp at hAt
  have hSpecSize : hSpec.size = 1 := rfl
  have hHeapRel : HeapRel tables hSpec heap am := {
    frontier := hFront
    cursorPos := by simp [heap]
    domainBound := fun l addr hMap => by
      dsimp only [am] at hMap
      split at hMap
      · subst l; simp [hSpecSize]
      · cases hMap
    live := fun l c hAt _ => by
      have hl0 : l = 0 :=
        Nat.lt_one_iff.mp (by simpa [hSpecSize] using (Array.getElem?_eq_some_iff.mp hAt).1)
      subst hl0
      simp only [hSpec, Array.getElem?_eq_getElem (show 0 < #[cell0].size from by decide),
        Option.some.injEq] at hAt
      subst hAt
      refine ⟨Word32.ofUInt32 66568, rfl, hCls66568, expHdr, hLive66568, ?_, ?_, ?_⟩
      · rw [hVal66568]; simp only [expHdr, heap]; decide
      · refine ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl, by decide, #[], rfl, rfl, fun i k _ hk => by simp at hk⟩
    disjoint := fun l₁ l₂ _ _ _ _ _ _ hNe h1 _ h2 _ _ _ _ _ => by
      have hl1 : l₁ = 0 :=
        Nat.lt_one_iff.mp (by simpa [hSpecSize] using (Array.getElem?_eq_some_iff.mp h1).1)
      have hl2 : l₂ = 0 :=
        Nat.lt_one_iff.mp (by simpa [hSpecSize] using (Array.getElem?_eq_some_iff.mp h2).1)
      exact absurd (hl1.trans hl2.symm) hNe
  }
  have hCanon : CanonicalHeaders hSpec heap am := {
    cursor := by simp only [heap, heapBase]; omega
    header := fun l c addr hdr hAt _ hMap hReadL => by
      have hl0 : l = 0 :=
        Nat.lt_one_iff.mp (by simpa [hSpecSize] using (Array.getElem?_eq_some_iff.mp hAt).1)
      subst hl0
      simp only [am, ↓reduceIte, Option.some.injEq] at hMap
      subst hMap
      rw [hLive66568, Except.ok.injEq] at hReadL
      subst hReadL
      refine ⟨?_, hExactHdr, fun _ => rfl⟩
      rw [hVal66568]; simp only [heapBase]; omega
  }
  have hMemRel : MemRel true tables hSpec heap am := by
    simpa [heap] using MemRel.emptied true hHeapRel hCanon
  have hJust : ClosureJustified a [.i32 66568] := by
    refine ⟨tables, hSpec, am, hMemRel, rfl, rfl, Word32.ofUInt32 66568, 0, cell0, ?_, ?_, ?_,
      `f, 1, #[], rfl⟩
    · simp [objectArg]
    · exact .heap 0 (Word32.ofUInt32 66568) rfl hCls66568
    · rfl
  -- 4. Evaluate both concrete hosted calls (`match` on `(`f, 1, 0)` and `mismatch` on `(`f, 2, 0)`)
  have hHdr66568 : readClosureHeader heap (Word32.ofUInt32 66568) = .ok expHdr := by
    unfold readClosureHeader
    simp only [hCls66568, ↓reduceIte, hLive66568, liftMemory, Bind.bind, Except.bind,
      pure, Except.pure, align8, headerBytes, captureSlotBytes, expHdr]
    rfl
  have hMeta66568 : readClosureMetadata heap dispatch descriptors (Word32.ofUInt32 66568) = .ok {
      header := expHdr, function := `f, targetId := 0, descriptorId := 0,
      arity := 1, fixed := 0, captureKinds := #[] } := by
    unfold readClosureMetadata
    simp only [hHdr66568, Bind.bind, Except.bind, pure, Except.pure, dispatch, descriptors,
      ClosureDispatchTable.lookup?, ClosureDescriptorTable.lookup?, expHdr]
    rfl
  let app : ClosureApplication :=
    { object := Word32.ofUInt32 66568, function := `f, arity := 1,
      captureKinds := #[], captures := #[] }
  let aMatch : Store Host :=
    { a with host := { a.host with closureApplication? := some app } }
  have hJustHostingMatch : Justified (.closureMatches `f 1 0) a [.i32 66568] :=
    closureJustified_iff.mpr hJust
  have hJustHostingMis : Justified (.closureMatches `f 2 0) a [.i32 66568] :=
    closureJustified_iff.mpr hJust
  have hRanMatch : (CallGuard.strict.wrap (.closureMatches `f 1 0)
      (closureMatchesFn `f 1 0)).invoke a [.i32 66568] = .Return [.i32 1] aMatch := by
    simp only [CallGuard.wrap, CallGuard.strict, hJustHostingMatch, decide_eq_true_eq, ↓reduceIte]
    change closureMatchesStep `f 1 0 a [.i32 66568] = .Return [.i32 1] aMatch
    have hM1 : Fir.Wasm.Concrete.closureMatches heap dispatch descriptors
        (Word32.ofUInt32 66568) `f 1 0 = .ok 1 := by
      unfold Fir.Wasm.Concrete.closureMatches
      simp only [hMeta66568, Bind.bind, Except.bind, pure, Except.pure]; rfl
    have hT1 : takeClosureApplication heap dispatch descriptors
        (Word32.ofUInt32 66568) = .ok (heap, app) := by
      unfold takeClosureApplication readClosureCaptures
      simp only [hMeta66568, Bind.bind, Except.bind, pure, Except.pure, expHdr]; rfl
    unfold closureMatchesStep; dsimp only [clearFailure]
    have hM' : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 66568) `f 1 0 = .ok 1 := hM1
    have hT' : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 66568) = .ok (heap, app) := hT1
    rw [hM']; dsimp only; rw [hT']; rfl
  have hRanMis : (CallGuard.strict.wrap (.closureMatches `f 2 0)
      (closureMatchesFn `f 2 0)).invoke a [.i32 66568] = .Return [.i32 0] a := by
    simp only [CallGuard.wrap, CallGuard.strict, hJustHostingMis, decide_eq_true_eq, ↓reduceIte]
    change closureMatchesStep `f 2 0 a [.i32 66568] = .Return [.i32 0] a
    have hM0 : Fir.Wasm.Concrete.closureMatches heap dispatch descriptors
        (Word32.ofUInt32 66568) `f 2 0 = .ok 0 := by
      unfold Fir.Wasm.Concrete.closureMatches
      simp only [hMeta66568, Bind.bind, Except.bind, pure, Except.pure]; rfl
    unfold closureMatchesStep; dsimp only [clearFailure]
    have hM' : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 66568) `f 2 0 = .ok 0 := hM0
    rw [hM']; rfl
  have hNodup : dispatch.toList.Nodup := by decide
  have hPersOnMatch : ∀ bits md, ([Value.i32 66568] : List Value) = [Value.i32 bits] →
      ([Value.i32 1] : List Value) = [Value.i32 1] →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true := by
    intro bits md hEq _ hMd
    cases hEq
    change readClosureMetadata heap dispatch descriptors (Word32.ofUInt32 66568) = .ok md at hMd
    rw [hMeta66568, Except.ok.injEq] at hMd
    rw [← hMd]
  -- 5. Apply all three pointwise transport theorems!
  have hRetMatch := closureMatches_hostedStoreRel_mismatch_or_persistent_return
    (n := n) (T := T) (start := 66568) (g := 0) (world0 := 0) (objGlobal := 1) (remGlobal := 2)
    (i := 0) (takeIdx := 1) (tail := [])
    hNodup rfl hEmitMatch hAdaptMatch hTakeIdx hEmitTake hAdaptTake
    (by simp [n]) (by simp [n]) hRel hJust hIdle hRanMatch hPersOnMatch
  let imp0 : ImportDecl := { module := "env", name := "cm", params := [.i32], results := [.i32] }
  let mIdeal : Wasm.Module := { imports := [imp0], funcs := [] }
  let envIdeal : HostEnv Host :=
    { funcs := [CallGuard.strict.wrap (.closureMatches `f 1 0) (closureMatchesFn `f 1 0)] }
  have hDoneIdeal : execOne 1 mIdeal a ⟨[], [], [.i32 66568]⟩ (.call 0) envIdeal =
      .Fallthrough aMatch ⟨[], [], [.i32 1]⟩ := by
    rw [execOne_call_eq]
    simp only [Wasm.run, mIdeal, envIdeal, imp0, List.getElem?_cons_zero,
      List.length_singleton, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, hRanMatch, List.drop_succ_cons, List.drop_zero,
      List.append_nil]
  have hMore0 : More ⟨0, 0⟩ ⟨[], [], [.i32 66568]⟩ ⟨[], [], [.i32 66568]⟩ :=
    ⟨rfl, ⟨[], rfl, rfl⟩, rfl, rfl⟩
  have hWalkMatch := closureMatches_hostedStoreRel_mismatch_or_persistent_walk
    (view := fun (_ : Store Unit) => ())
    (m := mIdeal) (n := n) (env := envIdeal)
    (T := T) (start := 66568) (g := 0) (world0 := 0) (objGlobal := 1) (remGlobal := 2)
    (k := 0) (i := 0) (takeIdx := 1) (imp := imp0)
    hNodup rfl hEmittedN hEmitMatch hAdaptMatch hTakeIdx hEmitTake hAdaptTake
    (by simp [n]) (by simp [n]) (by simp [mIdeal]) rfl (by simp [envIdeal])
    hRel hMore0 hDoneIdeal hJust hIdle
    (fun bits md hArgs _ hMd => hPersOnMatch bits md (by simpa [imp0] using hArgs) rfl hMd)
  have hRetMis := closureMatches_hostedStoreRel_mismatch_return
    (n := n) (T := T) (start := 66568) (g := 0) (world0 := 0)
    (i := 2) (tail := [])
    hNodup rfl hEmitMis hAdaptMis (by simp [n]) hRel hJust hRanMis rfl
  exact ⟨n, a, aMatch, a, b, hRel, hJust, hIdle, hRetMatch, hWalkMatch, hRetMis⟩

end FirTalos.Linking
