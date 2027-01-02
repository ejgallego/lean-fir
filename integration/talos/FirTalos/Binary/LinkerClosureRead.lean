module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentRuntime
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.ResidentUnbox
import all Fir.Wasm.Emit.ResidentRuntime

/-!
# Closure metadata matching and capture projection for the linking theorem

Proves `Wasm.TerminatesWith` and `Linking.Operation` theorems over
`ResidentMemoryRel` ALONE (ZERO global `Header.ExactWords` assumption!) for the
actual emitted closure-read helpers in `Fir.Wasm.Emit.ResidentRuntime`:

1. **`closureMatchFunction dispatch false (.closureMatches fn arity fixed)`**
   (standalone pure-read mode): `closureMatches_standalone_runs` proves exact
   agreement with `Fir.Wasm.Concrete.closureMatches` for both match (`1`) and
   mismatch (`0`) whenever `dispatch.toList.Nodup`.
2. **`closureMatchFunction dispatch true (.closureMatches fn arity fixed)`**
   (linked mode): `closureMatches_linked_mismatch_runs` and
   `operation_closureMatches_mismatch` prove that on EVERY mismatch (`0`), the
   linked helper is a pure read that leaves memory and globals untouched and
   never invokes `takeClosureApplicationFunction`.
3. **`closureProjectionFunction globals false index result`** (standalone pure-read
   mode): `closureProj_standalone_runs` proves exact agreement with
   `Fir.Wasm.Concrete.projectClosureCapture` across all 10 supported `AbiKind`s
   (all 4 Wasm value types: `.i32`, `.i64`, `.f32`, `.f64`).
4. **`closureProjectionFunction globals true index result recycle`** (linked mode):
   `closureProj_linked_nonReleasing_runs` and `operation_closureProj_nonReleasing`
   prove exact execution for ALL non-releasing projections (either intermediate
   `remaining ≠ 1`, or final `remaining = 1` on a persistent or shared non-zero
   `refCount` closure), updating only `globals.remaining` (and clearing
   `(globals.object, globals.remaining)` on final projection) while leaving
   linear memory completely unchanged.

### Architectural boundary discovered for linked exclusive closure applications
In linked mode (`applicationOwnership = true`), `closureMatchesStep` on a match
(`matched = 1`) is **not** a pure read: it invokes `takeClosureApplication`.
Moreover, for an **exclusive** (`!persistent ∧ refCount = 1`) closure with
`projectedCaptureCount > 0`:
- The concrete host (`Fir.Wasm.Concrete.takeClosureApplication`) **immediately**
  calls `deleteObject`, overwriting the closure header in `a.host.runtime.heap`
  with `ObjectKind.freed`, while snapshotting its captures in
  `a.host.closureApplication?`.
- The linked resident emitter (`ResidentRuntime.beginClosureApplication`) sets
  `header.refCount := 0` while keeping `header.kind = .closure, live = true`,
  and **defers** `canonicalClosureApplicationRelease` (`ObjectKind.freed`) to
  `finishClosureProjection` on the final `closureProjectionFunction` call
  (`globals.remaining == 0`).

Thus `SameMemory` (`ResidentMemoryRel a.host.runtime.heap b.mem`) holds on
mismatches, persistent closures, and shared closures, but is intentionally
broken mid-prefix on exclusive closures between `closureMatches` (match) and
the final `closureProj` (where both memories re-synchronize). Linking exclusive
closure applications therefore requires a two-phase closure-application
invariant generalizing `SameMemory`, not a single-op pure-read proof.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentUnbox
open Fir.Wasm.Emit.ResidentRuntime
open private equalsConst loadFlags requireFlag liveClosureBody checkedProjectionOffset
  checkedClosureWord
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (clearClosureApplication)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining closureHeapBody
  requireActiveClosureApplication finishClosureProjection closureProjectionSuffix?
  closureProjectionFunction takeClosureApplicationName closureMatchFunction)
open Fir.Wasm.Emit.ResidentRuntime (offset)

/-! ## Shared closure-header and capture-load helpers (no `ExactWords`) -/

private theorem abiKind_refines_valueType {actual expected : AbiKind}
    (h : actual.refines expected = true) :
    actual.valueType = expected.valueType := by
  cases actual <;> cases expected <;> simp [AbiKind.refines, AbiKind.valueType] at h ⊢

private theorem closureHeader_facts
    {s : MemoryState} {a : Word32} {hdr : Header}
    (read : readClosureHeader s a = .ok hdr) :
    a.classify = .heap ∧
    a.value ≠ 0 ∧
    a.value % 8 = 0 ∧
    s.readLiveHeader a = .ok hdr ∧
    hdr.kind = .closure ∧
    hdr.aux2.toNat < hdr.aux1.toNat ∧
    align8 (headerBytes + captureSlotBytes * hdr.aux2.toNat) ≤ hdr.allocationBytes.toNat ∧
    a.value + headerBytes + captureSlotBytes * hdr.aux2.toNat ≤ s.memory.size := by
  unfold readClosureHeader at read
  by_cases hCls : a.classify = .heap
  · simp only [hCls, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at read
    cases hLive : s.readLiveHeader a with
    | error e => simp [hLive, liftMemory] at read
    | ok h =>
        simp only [hLive, liftMemory] at read
        cases hKindB : (h.kind == .closure) with
        | false => simp [hKindB] at read
        | true =>
            simp only [hKindB, ↓reduceIte] at read
            have hKind : h.kind = .closure := by
              cases hk : h.kind <;> first | rfl | (rw [hk] at hKindB; exact absurd hKindB (by decide))
            split at read
            · rename_i hCond
              simp only [Except.ok.injEq] at read
              subst read
              obtain ⟨_, _, _, _, _, hInside⟩ :=
                MemoryState.PrefixExtension.readLiveHeader_facts s a h hLive
              have hShape : a.value ≠ 0 ∧ a.value % 8 = 0 := by
                unfold Word32.classify at hCls
                split at hCls; · cases hCls
                split at hCls; · cases hCls
                split at hCls
                · rename_i hNe hMod
                  exact ⟨by assumption, by simpa [target] using hMod⟩
                · cases hCls
              have hFixLt : h.aux2.toNat < h.aux1.toNat :=
                decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hCond).1
              have hReqLe : align8 (headerBytes + captureSlotBytes * h.aux2.toNat) ≤
                  h.allocationBytes.toNat :=
                decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hCond).2
              have hAlignGe : headerBytes + captureSlotBytes * h.aux2.toNat ≤
                  align8 (headerBytes + captureSlotBytes * h.aux2.toNat) := by
                unfold align8; omega
              exact ⟨hCls, hShape.1, hShape.2, rfl, hKind, hFixLt, hReqLe, by omega⟩
            · simp at read
  · simp [hCls, Bind.bind, Except.bind] at read

private theorem closureMetadata_facts
    {s : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {a : Word32} {md : ClosureMetadata}
    (read : readClosureMetadata s dispatch descriptors a = .ok md) :
    readClosureHeader s a = .ok md.header ∧
    dispatch.lookup? md.header.aux0 = some md.function ∧
    descriptors.lookup? md.header.aux3 = some md.captureKinds ∧
    md.targetId = md.header.aux0 ∧
    md.descriptorId = md.header.aux3 ∧
    md.arity = md.header.aux1.toNat ∧
    md.fixed = md.header.aux2.toNat ∧
    md.captureKinds.size = md.header.aux2.toNat := by
  unfold readClosureMetadata at read
  cases hHdr : readClosureHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hFn : dispatch.lookup? hdr.aux0 with
      | none => simp [hFn] at read
      | some fn =>
          simp only [hFn] at read
          cases hDesc : descriptors.lookup? hdr.aux3 with
          | none => simp [hDesc] at read
          | some ck =>
              simp only [hDesc, pure, Except.pure] at read
              split at read
              · rename_i hSz
                simp only [Except.ok.injEq] at read
                subst read
                exact ⟨rfl, hFn, hDesc, rfl, rfl, rfl, rfl, beq_iff_eq.mp hSz⟩
              · simp at read

private theorem wp_weaken {host : Type} {module : Wasm.Module} {prog : Wasm.Program}
    {P Q : Wasm.Assertion host} {st : Wasm.Store host} {ls : Wasm.Locals} {env : Wasm.HostEnv host}
    (h : Wasm.wp module prog P st ls env)
    (imp : ∀ c, P c → Q c) :
    Wasm.wp module prog Q st ls env := by
  unfold Wasm.wp at h ⊢
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun fuel hle => imp _ (hN fuel hle)⟩

private theorem wp_closureHeapBody
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {Q : Wasm.Assertion host}
    {st : Wasm.Store host} {hdr : Header} {a : UInt32} {initLocal : Wasm.Value}
    {body rest : Wasm.Program}
    (hw : LiveHeaderWords st.mem a hdr)
    (hNonzero : a ≠ 0)
    (hAligned : a &&& UInt32.ofNat (target.heapAlignment - 1) = 0)
    (hClosure : hdr.kind = .closure)
    (bodyStep :
      Wasm.wp module body
        (fun c => ∃ st' ps ls, c = .Fallthrough st' ⟨ps, ls, []⟩ ∧
          Wasm.wp module rest Q st' ⟨ps, ls, []⟩ env)
        st ⟨[.i32 a], [initLocal], []⟩ env) :
    Wasm.wp module
      ([.localGet 0, .const 0, .eq,
        .iff 0 0 [.unreachable]
          [.localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .const 0, .eq,
            .iff 0 0
              [.localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and,
                .const liveFlag, .eq,
                .iff 0 0
                  [.localGet 0, .load32 (UInt32.ofNat (4 * 0)),
                    .const ObjectKind.closure.code, .eq,
                    .iff 0 0 body [.unreachable]]
                  [.unreachable]]
              [.unreachable]]] ++ rest)
      Q st ⟨[.i32 a], [initLocal], []⟩ env := by
  have hLoc0 (l : List Wasm.Value) :
      (⟨[.i32 a], [initLocal], l⟩ : Wasm.Locals).get 0 = some (.i32 a) := rfl
  have hBnd := hw.bound
  have hBoundWord (i : Nat) (hi : i < 8) :
      ¬ (a.toNat + (UInt32.ofNat (4 * i)).toNat + 4 > st.mem.pages * 65536) := by
    have hSmall : (UInt32.ofNat (4 * i)).toNat = 4 * i :=
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    rw [hSmall]; unfold headerBytes wasmPageBytes at hBnd; omega
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hLoc0,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, hNonzero, ite_false]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, hAligned]
  simp only [Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundWord 1 (by decide),
    ite_false, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, hw.liveFlag]
  simp only [Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundWord 0 (by decide),
    ite_false, hw.kind, hClosure, Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  exact wp_weaken bodyStep fun c hc => by
    rcases hc with ⟨st', ps, ls, rfl, hNext⟩
    simpa [Wasm.wp_nil] using hNext

/-! ## 1. `closureMatchFunction` (standalone & linked mismatch) -/

private def closureMatchCompareProgram (targetId arity fixed : UInt32) : Wasm.Program := [
  .localGet 0, .load32 (UInt32.ofNat (4 * 4)), .const targetId, .eq,
  .localGet 0, .load32 (UInt32.ofNat (4 * 5)), .const arity, .eq, .and,
  .localGet 0, .load32 (UInt32.ofNat (4 * 6)), .const fixed, .eq, .and,
  .localSet 1]

def closureHeapProgram (body : Wasm.Program) : Wasm.Program := [
  .localGet 0, .const 0, .eq,
  .iff 0 0 [.unreachable]
    [.localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .const 0, .eq,
      .iff 0 0
        [.localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and,
          .const liveFlag, .eq,
          .iff 0 0
            [.localGet 0, .load32 (UInt32.ofNat (4 * 0)),
              .const ObjectKind.closure.code, .eq,
              .iff 0 0 body [.unreachable]]
            [.unreachable]]
        [.unreachable]]]

private def closureMatchStandaloneProgram (targetId arity fixed : UInt32) : Wasm.Program :=
  closureHeapProgram (closureMatchCompareProgram targetId arity fixed) ++ [.localGet 1, .ret]

private def closureMatchLinkedProgram (targetId arity fixed : UInt32) (takeIdx : Nat) :
    Wasm.Program :=
  closureHeapProgram (closureMatchCompareProgram targetId arity fixed) ++
    [.localGet 1, .iff 0 0 [.localGet 0, .call takeIdx] [], .localGet 1, .ret]

private theorem closureMatchFunction_fields
    {dispatch : Array Lean.Name} {appOwn : Bool} {fn : Lean.Name}
    {arity fixed : Nat} {f : Fir.Wasm.Function}
    (emitted : closureMatchFunction dispatch appOwn (.closureMatches fn arity fixed) = .ok f) :
    ∃ targetId,
      dispatch.findIdx? (· == fn) = some targetId ∧
      targetId < UInt32.size ∧
      arity < UInt32.size ∧
      fixed < UInt32.size ∧
      f.params = #[(objectParam, .tobject)] ∧
      f.results = #[.uint32] ∧
      f.locals = #[(resultLocal, .uint32)] ∧
      f.body = closureHeapBody
          ([.localGet objectParam, .i32Load .uint32 (offset headerAux0Offset)] ++
            equalsConst .uint32 (UInt32.ofNat targetId) ++
            [.localGet objectParam, .i32Load .uint32 (offset headerAux1Offset)] ++
            equalsConst .uint32 (UInt32.ofNat arity) ++
            [.i32And, .localGet objectParam, .i32Load .uint32 (offset headerAux2Offset)] ++
            equalsConst .uint32 (UInt32.ofNat fixed) ++
            [.i32And, .localSet resultLocal]) ++
        (if appOwn then [.localGet resultLocal, .ifElse [.localGet objectParam, .call (.declaration takeClosureApplicationName)] []] else []) ++
        [.localGet resultLocal, .ret] := by
  unfold closureMatchFunction at emitted
  simp only [closureMatchName?, closureMatchCoordinate?] at emitted
  cases hIdx : dispatch.findIdx? (· == fn) with
  | none => simp [hIdx, RuntimeOp.closureTarget?, throw, throwThe, MonadExceptOf.throw] at emitted
  | some tid =>
      by_cases hT : tid < UInt32.size <;>
        by_cases hA : arity < UInt32.size <;>
        by_cases hF : fixed < UInt32.size
      · simp only [hIdx, Option.map_some, checkedClosureWord, hT, hA, hF, ↓reduceIte,
          Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
        subst f
        exact ⟨tid, rfl, hT, hA, hF, rfl, rfl, rfl, rfl⟩
      all_goals
        simp [hIdx, checkedClosureWord, hT, hA, hF, Bind.bind, Except.bind,
          pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at emitted

set_option maxRecDepth 4000 in
private theorem closureMatchStandalone_adapted
    {sm : Fir.Wasm.Module} {dispatch : Array Lean.Name} {fn : Lean.Name}
    {arity fixed : Nat} {f : Fir.Wasm.Function} {tf : Wasm.Function}
    (emitted : closureMatchFunction dispatch false (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok tf) :
    ∃ tid,
      dispatch.findIdx? (· == fn) = some tid ∧
      tid < UInt32.size ∧ arity < UInt32.size ∧ fixed < UInt32.size ∧
      tf.body = closureMatchStandaloneProgram
          (UInt32.ofNat tid) (UInt32.ofNat arity) (UInt32.ofNat fixed) ++
        FirTalos.functionTerminal sm f := by
  obtain ⟨tid, hIdx, hT, hA, hF, hP, hR, hL, hB⟩ := closureMatchFunction_fields emitted
  refine ⟨tid, hIdx, hT, hA, hF, ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_⟩
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.uint32)]
      objectParam = some 0 := by simp [FirTalos.findFVar?]
  have hRes : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.uint32)]
      resultLocal = some 1 := by simp [FirTalos.findFVar?, objectParam, resultLocal]
  rw [hB]
  simp [closureMatchStandaloneProgram, closureHeapProgram, closureMatchCompareProgram,
    closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst, offset, hP, hL,
    FirTalos.instructions, FirTalos.instruction, hObj, hRes,
    headerKindOffset, headerFlagsOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
    Bind.bind, Except.bind, pure, Except.pure]

set_option maxRecDepth 4000 in
private theorem closureMatchLinked_adapted
    {sm : Fir.Wasm.Module} {dispatch : Array Lean.Name} {fn : Lean.Name}
    {arity fixed : Nat} {f : Fir.Wasm.Function} {tf : Wasm.Function}
    (emitted : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok tf) :
    ∃ tid takeIdx,
      dispatch.findIdx? (· == fn) = some tid ∧
      tid < UInt32.size ∧ arity < UInt32.size ∧ fixed < UInt32.size ∧
      FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx ∧
      tf.body = closureMatchLinkedProgram
          (UInt32.ofNat tid) (UInt32.ofNat arity) (UInt32.ofNat fixed) takeIdx ++
        FirTalos.functionTerminal sm f := by
  obtain ⟨tid, hIdx, hT, hA, hF, hP, hR, hL, hB⟩ := closureMatchFunction_fields emitted
  have hBodyAdapted : ∃ body, FirTalos.instructions sm f [] f.body = .ok body ∧
      tf.body = body ++ FirTalos.functionTerminal sm f := by
    cases hI : FirTalos.instructions sm f [] f.body with
    | error e =>
        unfold FirTalos.function at adapted
        rw [hI] at adapted; simp [Bind.bind, Except.bind] at adapted
    | ok body =>
        exact ⟨body, rfl, ResidentPrimitives.adaptedFunction_body_of_exact adapted hI⟩
  obtain ⟨body, hInst, hTfBody⟩ := hBodyAdapted
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.uint32)]
      objectParam = some 0 := by simp [FirTalos.findFVar?]
  have hRes : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.uint32)]
      resultLocal = some 1 := by simp [FirTalos.findFVar?, objectParam, resultLocal]
  cases hTake : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) with
  | none =>
      rw [hB] at hInst
      simp [closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst, offset, hP, hL,
        FirTalos.instructions, FirTalos.instruction, hObj, hRes, hTake,
        Bind.bind, Except.bind, pure, Except.pure] at hInst
  | some takeIdx =>
      rw [hB] at hInst
      simp [closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst, offset, hP, hL,
        FirTalos.instructions, FirTalos.instruction, hObj, hRes, hTake,
        headerKindOffset, headerFlagsOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
        Bind.bind, Except.bind, pure, Except.pure] at hInst
      subst body
      exact ⟨tid, takeIdx, hIdx, hT, hA, hF, rfl, hTfBody⟩

private theorem array_findIdx?_loop_eq_some_get {α : Type} {xs : Array α} {p : α → Bool}
    {i tid : Nat}
    (hLoop : Array.findIdx?.loop p xs i = some tid) :
    ∃ hLt : tid < xs.size, p xs[tid] = true := by
  unfold Array.findIdx?.loop at hLoop
  split at hLoop
  · rename_i hI
    split at hLoop
    · rename_i hP
      cases hLoop
      exact ⟨hI, hP⟩
    · exact array_findIdx?_loop_eq_some_get hLoop
  · cases hLoop
termination_by xs.size - i

private theorem array_findIdx?_eq_some_get {α : Type} {xs : Array α} {p : α → Bool} {tid : Nat}
    (hFind : xs.findIdx? p = some tid) :
    ∃ hLt : tid < xs.size, p xs[tid] = true :=
  array_findIdx?_loop_eq_some_get (i := 0) hFind

private theorem findIdx?_eq_some_iff_of_nodup {xs : Array Lean.Name} {fn : Lean.Name}
    {tid i : Nat}
    (nodup : xs.toList.Nodup)
    (hFind : xs.findIdx? (· == fn) = some tid)
    (hLook : xs[i]? = some fn) :
    i = tid := by
  obtain ⟨hTLt', hPred⟩ := array_findIdx?_eq_some_get hFind
  have hTidMem : xs[tid]? = some fn := by
    rw [Array.getElem?_eq_getElem hTLt']
    exact congrArg some (beq_iff_eq.mp hPred)
  have hILt : i < xs.toList.length := by
    have := (Array.getElem?_eq_some_iff.mp hLook).1; simpa using this
  have hTLt : tid < xs.toList.length := by simpa using hTLt'
  have hEq : xs.toList[i] = xs.toList[tid] := by
    have h1 : xs[i]? = some xs.toList[i] := by
      rw [Array.getElem?_eq_getElem (by simpa using hILt)]; rfl
    have h2 : xs[tid]? = some xs.toList[tid] := by
      rw [Array.getElem?_eq_getElem hTLt']; rfl
    rw [hLook] at h1; rw [hTidMem] at h2
    exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
  exact (List.Nodup.getElem_inj_iff nodup).mp hEq

private theorem closureMatch_eq_bool
    {dispatch : ClosureDispatchTable} {md : ClosureMetadata} {fn : Lean.Name}
    {arity fixed tid : Nat}
    (nodup : dispatch.toList.Nodup)
    (hFind : dispatch.findIdx? (· == fn) = some tid)
    (hLook : dispatch.lookup? md.header.aux0 = some md.function)
    (hT : tid < UInt32.size) (hA : arity < UInt32.size) (hF : fixed < UInt32.size)
    (hAr : md.arity = md.header.aux1.toNat) (hFx : md.fixed = md.header.aux2.toNat) :
    ((if md.header.aux2 = UInt32.ofNat fixed then (1 : UInt32) else 0) &&&
      ((if md.header.aux1 = UInt32.ofNat arity then (1 : UInt32) else 0) &&&
        (if md.header.aux0 = UInt32.ofNat tid then (1 : UInt32) else 0))) =
    (if (md.function == fn && md.arity == arity && md.fixed == fixed) = true then 1 else 0) := by
  have hAux0Iff : md.header.aux0 = UInt32.ofNat tid ↔ md.function = fn := by
    constructor
    · intro hEq
      obtain ⟨hLt, hPred⟩ := array_findIdx?_eq_some_get hFind
      have hToNat : md.header.aux0.toNat = tid := by
        rw [hEq, UInt32.toNat_ofNat_of_lt' hT]
      unfold ClosureDispatchTable.lookup? at hLook
      rw [hToNat, Array.getElem?_eq_getElem hLt] at hLook
      have hFnEq := Option.some.inj hLook
      have hBeq := beq_iff_eq.mp hPred
      exact hFnEq.symm.trans hBeq
    · intro hEq
      subst hEq
      have hNat : md.header.aux0.toNat = tid :=
        findIdx?_eq_some_iff_of_nodup nodup hFind hLook
      apply UInt32.toNat_inj.mp
      rw [hNat, UInt32.toNat_ofNat_of_lt' hT]
  have hAux1Iff : md.header.aux1 = UInt32.ofNat arity ↔ md.arity = arity := by
    rw [hAr]
    constructor
    · intro h; rw [h, UInt32.toNat_ofNat_of_lt' hA]
    · intro h; apply UInt32.toNat_inj.mp; rw [h, UInt32.toNat_ofNat_of_lt' hA]
  have hAux2Iff : md.header.aux2 = UInt32.ofNat fixed ↔ md.fixed = fixed := by
    rw [hFx]
    constructor
    · intro h; rw [h, UInt32.toNat_ofNat_of_lt' hF]
    · intro h; apply UInt32.toNat_inj.mp; rw [h, UInt32.toNat_ofNat_of_lt' hF]
  by_cases h0 : md.function = fn <;> by_cases h1 : md.arity = arity <;> by_cases h2 : md.fixed = fixed
  · simp [h0, h1, h2, hAux0Iff.mpr h0, hAux1Iff.mpr h1, hAux2Iff.mpr h2]
  · simp [h0, h1, h2, hAux0Iff.mpr h0, hAux1Iff.mpr h1, mt hAux2Iff.mp h2]
  · simp [h0, h1, h2, hAux0Iff.mpr h0, mt hAux1Iff.mp h1, hAux2Iff.mpr h2]
  · simp [h0, h1, h2, hAux0Iff.mpr h0, mt hAux1Iff.mp h1, mt hAux2Iff.mp h2]
  · simp [h0, h1, h2, mt hAux0Iff.mp h0, hAux1Iff.mpr h1, hAux2Iff.mpr h2]
  · simp [h0, h1, h2, mt hAux0Iff.mp h0, hAux1Iff.mpr h1, mt hAux2Iff.mp h2]
  · simp [h0, h1, h2, mt hAux0Iff.mp h0, mt hAux1Iff.mp h1, hAux2Iff.mpr h2]
  · simp [h0, h1, h2, mt hAux0Iff.mp h0, mt hAux1Iff.mp h1, mt hAux2Iff.mp h2]

private theorem wp_closureMatchCompare
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {Q : Wasm.Assertion host}
    {st : Wasm.Store host} {hdr : Header} {a targetId arity fixed : UInt32}
    (hw : LiveHeaderWords st.mem a hdr)
    (done : Q (.Fallthrough st
      ⟨[.i32 a],
        [.i32 ((if hdr.aux2 = fixed then (1 : UInt32) else 0) &&&
          ((if hdr.aux1 = arity then (1 : UInt32) else 0) &&&
            (if hdr.aux0 = targetId then (1 : UInt32) else 0)))],
        []⟩)) :
    Wasm.wp module (closureMatchCompareProgram targetId arity fixed) Q st
      ⟨[.i32 a], [.i32 0], []⟩ env := by
  have hLoc0 (l : List Wasm.Value) :
      (⟨[.i32 a], [.i32 0], l⟩ : Wasm.Locals).get 0 = some (.i32 a) := rfl
  have hBnd := hw.bound
  have hBoundWord (i : Nat) (hi : i < 8) :
      ¬ (a.toNat + (UInt32.ofNat (4 * i)).toNat + 4 > st.mem.pages * 65536) := by
    have hSmall : (UInt32.ofNat (4 * i)).toNat = 4 * i :=
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    rw [hSmall]; unfold headerBytes wasmPageBytes at hBnd; omega
  simp only [closureMatchCompareProgram, Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons,
    hBoundWord 4 (by decide), hBoundWord 5 (by decide), hBoundWord 6 (by decide), ite_false,
    hw.aux0, hw.aux1, hw.aux2, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton, Nat.lt_irrefl,
    show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    ite_true, Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
  exact done

/-- Standalone (`applicationOwnership = false`) `closureMatchFunction` matches
`Fir.Wasm.Concrete.closureMatches` for both match (`1`) and mismatch (`0`) over
`ResidentMemoryRel` alone (ZERO `ExactWords`!). -/
theorem closureMatches_standalone_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {fn : Lean.Name} {arity fixed idx : Nat}
    {f : Fir.Wasm.Function} {g : Wasm.Function} {s : MemoryState} {b : Store Unit}
    {bits matched : UInt32} {tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : closureMatchFunction dispatch false (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (hMatch : Fir.Wasm.Concrete.closureMatches s dispatch descriptors
      (Word32.ofUInt32 bits) fn arity fixed = .ok matched) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 matched :: tail) := by
  obtain ⟨tid, hFind, hT, hA, hF, hBody⟩ := closureMatchStandalone_adapted emitted adapted
  obtain ⟨_, _, _, _, _, hP, hR, hL, _⟩ := closureMatchFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have locals_ : g.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
  have results : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  unfold Fir.Wasm.Concrete.closureMatches at hMatch
  cases hMd : readClosureMetadata s dispatch descriptors (Word32.ofUInt32 bits) with
  | error e => simp [hMd, Bind.bind, Except.bind] at hMatch
  | ok md =>
      simp only [hMd, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hMatch
      subst matched
      obtain ⟨hHdr, hLook, _, _, _, hAr, hFx, _⟩ := closureMetadata_facts hMd
      obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
      have hChecks := heapWord_checks hCls
      have hw := liveHeaderWords_of_readLiveHeader memRel hLive
      have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
        simp [Word32.ofUInt32]
      rw [hWordEq] at hw
      have hResEq := closureMatch_eq_bool nodup hFind hLook hT hA hF hAr hFx
      apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
      rw [hBody]
      simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
        List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, closureMatchStandaloneProgram, closureHeapProgram, List.append_assoc]
      refine wp_closureHeapBody hw hChecks.2.1 hChecks.2.2 hKind ?_
      refine wp_closureMatchCompare hw ?_
      refine ⟨_, _, _, rfl, ?_⟩
      rw [hResEq]
      simp [Wasm.Locals.get, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
        params, results]

/-- Linked (`applicationOwnership = true`) `closureMatchFunction` on ANY mismatch
(`closureMatches ... = .ok 0`) is a pure read that leaves linear memory AND globals
untouched and never invokes `takeClosureApplicationFunction` (ZERO `ExactWords`!). -/
theorem closureMatches_linked_mismatch_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {fn : Lean.Name} {arity fixed idx : Nat}
    {f : Fir.Wasm.Function} {g : Wasm.Function} {s : MemoryState} {b : Store Unit}
    {bits : UInt32} {tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (hMismatch : Fir.Wasm.Concrete.closureMatches s dispatch descriptors
      (Word32.ofUInt32 bits) fn arity fixed = .ok 0) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 0 :: tail) := by
  obtain ⟨tid, takeIdx, hFind, hT, hA, hF, _, hBody⟩ := closureMatchLinked_adapted emitted adapted
  obtain ⟨_, _, _, _, _, hP, hR, hL, _⟩ := closureMatchFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have locals_ : g.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
  have results : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  unfold Fir.Wasm.Concrete.closureMatches at hMismatch
  cases hMd : readClosureMetadata s dispatch descriptors (Word32.ofUInt32 bits) with
  | error e => simp [hMd, Bind.bind, Except.bind] at hMismatch
  | ok md =>
      simp only [hMd, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hMismatch
      obtain ⟨hHdr, hLook, _, _, _, hAr, hFx, _⟩ := closureMetadata_facts hMd
      obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
      have hChecks := heapWord_checks hCls
      have hw := liveHeaderWords_of_readLiveHeader memRel hLive
      have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
        simp [Word32.ofUInt32]
      rw [hWordEq] at hw
      have hResEq := (closureMatch_eq_bool nodup hFind hLook hT hA hF hAr hFx).trans hMismatch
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
      rw [ite_eq_right (by decide)]
      simp [Wasm.Locals.get, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
        params, results]

/-- `Linking.Operation` for the linked `closureMatchFunction dispatch true` on any
store relation `R` restricted to mismatch calls (`closureMatches = .ok 0`),
demonstrating that mismatches are pure reads under `SameMemory` alone. -/
theorem operation_closureMatches_mismatch {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i arity fixed : Nat} {fn : Lean.Name} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {dispatch : ClosureDispatchTable}
    {f : Fir.Wasm.Function} {g : Wasm.Function}
    (nodup : dispatch.toList.Nodup)
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (dispatchEq : ∀ {a b}, R a b → a.host.closureDispatch = dispatch)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends (closureMatchesFn fn arity fixed))
    (mismatchOnly : ∀ {a b bits matched}, R a b →
      Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) fn arity fixed = .ok matched →
      matched = 0)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (closureMatchesFn fn arity fixed)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change closureMatchesStep fn arity fixed a args = .Return vs a' at ran
  unfold closureMatchesStep at ran
  dsimp only [clearFailure] at ran
  split at ran
  · next bits =>
      cases hM : Fir.Wasm.Concrete.closureMatches a.host.runtime.heap a.host.closureDispatch
          a.host.closureDescriptors (Word32.ofUInt32 bits) fn arity fixed with
      | error e => simp [hM, trap] at ran
      | ok matched =>
          have hZero := mismatchOnly rel hM
          subst matched
          simp only [hM, beq_self_eq_true, ↓reduceIte, Wasm.HostResult.Return.injEq] at ran
          obtain ⟨rfl, rfl⟩ := ran
          rw [dispatchEq rel] at hM
          have hRuns := closureMatches_linked_mismatch_runs (n := n) (f := f) (g := g)
            (idx := i) (tail := tail) nodup (memory rel) function adapted
            (by rw [closed]; rfl) (by rw [closed]; exact found) hM
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
          subst st
          refine ⟨out, b, hRun, ?_, clear rel⟩
          simp [hOut, resultsLen]
  all_goals simp [trap] at ran

/-! ## 2. `closureProjectionFunction` (standalone & linked non-releasing) -/

def closureCaptureLoadProgram (fieldOffset : UInt32) (result : AbiKind) : Wasm.Program :=
  match result.valueType with
  | .i32 => [.localGet 0, .load32 fieldOffset, .localSet 1]
  | .i64 => [.localGet 0, .load64 fieldOffset, .localSet 1]
  | .f32 => [.localGet 0, .load32 fieldOffset, .f32ReinterpretI32, .localSet 1]
  | .f64 => [.localGet 0, .load64 fieldOffset, .f64ReinterpretI64, .localSet 1]

private def closureProjStandaloneProgram (fieldOffset : UInt32) (result : AbiKind) : Wasm.Program :=
  closureHeapProgram (closureCaptureLoadProgram fieldOffset result) ++ [.localGet 1, .ret]

def closureProjLinkedProgram (objGlobal remGlobal : Nat)
    (fieldOffset : UInt32) (result : AbiKind) (releaseProg : Wasm.Program) : Wasm.Program :=
  [.globalGet objGlobal, .localGet 0, .eq, .iff 0 0 [] [.unreachable],
   .globalGet remGlobal, .const 0, .eq, .iff 0 0 [.unreachable] []] ++
  closureHeapProgram (closureCaptureLoadProgram fieldOffset result) ++
  [.globalGet remGlobal, .const 1, .sub, .globalSet remGlobal,
   .globalGet remGlobal, .const 0, .eq,
   .iff 0 0
     [.localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const persistentFlag, .and,
       .const persistentFlag, .eq,
       .iff 0 0 []
         [.localGet 0, .load32 (UInt32.ofNat (4 * 2)), .const 0, .eq,
           .iff 0 0 releaseProg []],
       .const 0, .globalSet objGlobal,
       .const 0, .globalSet remGlobal]
     [],
   .localGet 1, .ret]

theorem closureProjectionFunction_fields
    {globals : ClosureApplicationGlobals} {appOwn : Bool} {index : Nat}
    {result : AbiKind} {recycle : Bool} {f : Fir.Wasm.Function}
    (emitted : closureProjectionFunction globals appOwn index result recycle = .ok f) :
    headerBytes + captureSlotBytes * index < UInt32.size ∧
    (closureProjectionSuffix? result).isSome = true ∧
    f.params = #[(objectParam, .tobject)] ∧
    f.results = #[result] ∧
    f.locals = #[(resultLocal, result)] ∧
    f.body =
      (if appOwn then requireActiveClosureApplication globals else []) ++
      closureHeapBody
        (([.localGet objectParam] ++
          match result.valueType with
          | .i32 => [.i32Load result (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .i64 => [.i64Load result (UInt32.ofNat (headerBytes + captureSlotBytes * index))]
          | .f32 => [.i32Load .uint32 (UInt32.ofNat (headerBytes + captureSlotBytes * index)),
              .f32ReinterpretI32 .float32]
          | .f64 => [.i64Load .uint64 (UInt32.ofNat (headerBytes + captureSlotBytes * index)),
              .f64ReinterpretI64 .float]) ++
        [.localSet resultLocal]) ++
      (if appOwn then finishClosureProjection globals recycle else []) ++
      [.localGet resultLocal, .ret] := by
  unfold closureProjectionFunction at emitted
  cases hName : closureProjectionName? (.closureProj `resident (index + 2) (index + 1) index result) with
  | none => simp [hName] at emitted
  | some name =>
      have hSuf : (closureProjectionSuffix? result).isSome = true := by
        unfold closureProjectionName? closureProjectionCoordinate? at hName
        cases hS : closureProjectionSuffix? result <;> simp [hS] at hName ⊢
      simp only [hName] at emitted
      unfold checkedProjectionOffset at emitted
      split at emitted
      · rename_i hLt
        simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
        subst f
        exact ⟨hLt, hSuf, rfl, rfl, rfl, rfl⟩
      · simp [Bind.bind, Except.bind] at emitted

set_option maxRecDepth 4000 in
private theorem closureProjStandalone_adapted
    {sm : Fir.Wasm.Module} {globals : ClosureApplicationGlobals} {index : Nat}
    {result : AbiKind} {recycle : Bool} {f : Fir.Wasm.Function} {tf : Wasm.Function}
    (emitted : closureProjectionFunction globals false index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok tf) :
    headerBytes + captureSlotBytes * index < UInt32.size ∧
    tf.body = closureProjStandaloneProgram
        (UInt32.ofNat (headerBytes + captureSlotBytes * index)) result ++
      FirTalos.functionTerminal sm f := by
  obtain ⟨hLt, hSuf, hP, hR, hL, hB⟩ := closureProjectionFunction_fields emitted
  refine ⟨hLt, ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_⟩
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, result)]
      objectParam = some 0 := by
    cases result <;> simp [closureProjectionSuffix?] at hSuf <;> simp [FirTalos.findFVar?]
  have hRes : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, result)]
      resultLocal = some 1 := by
    cases result <;> simp [closureProjectionSuffix?] at hSuf <;> simp [FirTalos.findFVar?, objectParam, resultLocal]
  rw [hB]
  cases result <;> simp [closureProjectionSuffix?] at hSuf
  all_goals
    simp [closureProjStandaloneProgram, closureHeapProgram, closureCaptureLoadProgram,
      closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst, offset, hP, hL,
      AbiKind.valueType, FirTalos.instructions, FirTalos.instruction, hObj, hRes,
      headerKindOffset, headerFlagsOffset, Bind.bind, Except.bind, pure, Except.pure]

set_option maxRecDepth 4000 in
theorem closureProjLinked_adapted
    {sm : Fir.Wasm.Module} {objGlobal remGlobal index : Nat}
    {result : AbiKind} {recycle : Bool} {f : Fir.Wasm.Function} {tf : Wasm.Function}
    (emitted : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal)
      true index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok tf) :
    headerBytes + captureSlotBytes * index < UInt32.size ∧
    ∃ releaseProg,
      FirTalos.instructions sm f [none, none, none] (canonicalClosureApplicationRelease recycle) =
        .ok releaseProg ∧
      tf.body = closureProjLinkedProgram objGlobal remGlobal
          (UInt32.ofNat (headerBytes + captureSlotBytes * index)) result releaseProg ++
        FirTalos.functionTerminal sm f := by
  obtain ⟨hLt, hSuf, hP, hR, hL, hB⟩ := closureProjectionFunction_fields emitted
  have hBodyAdapted : ∃ body, FirTalos.instructions sm f [] f.body = .ok body ∧
      tf.body = body ++ FirTalos.functionTerminal sm f := by
    cases hI : FirTalos.instructions sm f [] f.body with
    | error e =>
        unfold FirTalos.function at adapted
        rw [hI] at adapted; simp [Bind.bind, Except.bind] at adapted
    | ok body =>
        exact ⟨body, rfl, ResidentPrimitives.adaptedFunction_body_of_exact adapted hI⟩
  obtain ⟨body, hInst, hTfBody⟩ := hBodyAdapted
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, result)]
      objectParam = some 0 := by
    cases result <;> simp [closureProjectionSuffix?] at hSuf <;> simp [FirTalos.findFVar?]
  have hRes : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, result)]
      resultLocal = some 1 := by
    cases result <;> simp [closureProjectionSuffix?] at hSuf <;> simp [FirTalos.findFVar?, objectParam, resultLocal]
  cases hRel : FirTalos.instructions sm f [none, none, none] (canonicalClosureApplicationRelease recycle) with
  | error e =>
      rw [hB] at hInst
      cases result <;> simp [closureProjectionSuffix?] at hSuf
      all_goals
        simp [requireActiveClosureApplication, finishClosureProjection, clearClosureApplication,
          closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst, offset, hP, hL,
          AbiKind.valueType, FirTalos.instructions, FirTalos.instruction, hObj, hRes,
          headerKindOffset, headerFlagsOffset, headerRefCountOffset,
          Bind.bind, Except.bind, pure, Except.pure, hRel] at hInst
  | ok releaseProg =>
      refine ⟨hLt, releaseProg, rfl, ?_⟩
      rw [hB] at hInst
      cases result <;> simp [closureProjectionSuffix?] at hSuf
      all_goals
        simp [requireActiveClosureApplication, finishClosureProjection, clearClosureApplication,
          closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst, offset, hP, hL,
          AbiKind.valueType, FirTalos.instructions, FirTalos.instruction, hObj, hRes,
          headerKindOffset, headerFlagsOffset, headerRefCountOffset,
          Bind.bind, Except.bind, pure, Except.pure, hRel] at hInst
        subst body
        simpa [closureProjLinkedProgram, closureHeapProgram, closureCaptureLoadProgram,
          AbiKind.valueType, List.cons_append, List.nil_append, List.append_assoc] using hTfBody

private theorem readClosureCapture_transport
    {s : MemoryState} {mem : Wasm.Mem} {a : Word32} {index : Nat}
    {actualKind result : AbiKind} {lane : LaneValue}
    (memRel : ResidentMemoryRel s mem)
    (hRef : actualKind.refines result = true)
    (hOffLt : headerBytes + captureSlotBytes * index < UInt32.size)
    (hRead : s.memory.readClosureCapture (closureCaptureAddress a.value index) actualKind = .ok lane) :
    let off := UInt32.ofNat (headerBytes + captureSlotBytes * index)
    let bits := UInt32.ofNat a.value
    match result.valueType with
    | .i32 =>
        bits.toNat + off.toNat + 4 ≤ mem.pages * wasmPageBytes ∧
        physicalOfLane lane = .i32 (mem.read32 (bits + off))
    | .i64 =>
        bits.toNat + off.toNat + 8 ≤ mem.pages * wasmPageBytes ∧
        physicalOfLane lane = .i64 (mem.read64 (bits + off))
    | .f32 =>
        bits.toNat + off.toNat + 4 ≤ mem.pages * wasmPageBytes ∧
        physicalOfLane lane = .f32 (mem.read32 (bits + off))
    | .f64 =>
        bits.toNat + off.toNat + 8 ≤ mem.pages * wasmPageBytes ∧
        physicalOfLane lane = .f64 (mem.read64 (bits + off)) := by
  have hVt := abiKind_refines_valueType hRef
  have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have hToNatOff : (UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat =
      headerBytes + captureSlotBytes * index :=
    UInt32.toNat_ofNat_of_lt' hOffLt
  have hAddrSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + captureSlotBytes * index) =
      UInt32.ofNat (closureCaptureAddress a.value index) := by
    rw [← UInt32.ofNat_add]; unfold closureCaptureAddress; congr 1; omega
  have hMemSz := memRel.size_eq
  unfold LinearMemory.readClosureCapture at hRead
  rw [hVt] at hRead
  cases hResVt : result.valueType with
  | i32 =>
      rw [hResVt] at hRead
      simp only [Bind.bind, Except.bind] at hRead
      cases hW : s.memory.readWord32 (closureCaptureAddress a.value index) with
      | error e => simp [hW] at hRead
      | ok w =>
          simp only [hW] at hRead
          cases hPad : s.memory.readUInt32 (closureCaptureAddress a.value index + 4) with
          | error e => simp [hPad] at hRead
          | ok pad =>
              simp only [hPad, pure, Except.pure] at hRead
              split at hRead
              · simp only [Except.ok.injEq] at hRead
                subst lane
                have hIn : closureCaptureAddress a.value index + 3 < s.memory.size := by
                  unfold LinearMemory.readWord32 at hW
                  cases hU : s.memory.readUInt32 (closureCaptureAddress a.value index) with
                  | error _ => simp [hU, Bind.bind, Except.bind] at hW
                  | ok _ =>
                      unfold LinearMemory.readUInt32 at hU
                      cases h0 : s.memory.readByte (closureCaptureAddress a.value index) with
                      | error _ => simp [h0, Bind.bind, Except.bind] at hU
                      | ok _ =>
                          cases h1 : s.memory.readByte (closureCaptureAddress a.value index + 1) with
                          | error _ => simp [h0, h1, Bind.bind, Except.bind] at hU
                          | ok _ =>
                              cases h2 : s.memory.readByte (closureCaptureAddress a.value index + 2) with
                              | error _ => simp [h0, h1, h2, Bind.bind, Except.bind] at hU
                              | ok _ =>
                                  cases h3 : s.memory.readByte (closureCaptureAddress a.value index + 3) with
                                  | error _ => simp [h0, h1, h2, h3, Bind.bind, Except.bind] at hU
                                  | ok _ =>
                                      unfold LinearMemory.readByte at h3
                                      split at h3
                                      · rename_i _ hAt; exact (Array.getElem?_eq_some_iff.mp hAt).1
                                      · cases h3
                have hEq := memRel.readWord32_eq_read32 hIn hW
                refine ⟨?_, ?_⟩
                · rw [hToNatA, hToNatOff, ← hMemSz]; unfold closureCaptureAddress at hIn; omega
                · rw [hAddrSum, hEq]; rfl
              · simp at hRead
  | i64 =>
      rw [hResVt] at hRead
      simp only [Bind.bind, Except.bind] at hRead
      cases hU : s.memory.readUInt64 (closureCaptureAddress a.value index) with
      | error e => simp [hU] at hRead
      | ok v =>
          simp only [hU, pure, Except.pure, Except.ok.injEq] at hRead
          subst lane
          have hIn : closureCaptureAddress a.value index + 7 < s.memory.size := by
            unfold LinearMemory.readUInt64 at hU
            cases hLo : s.memory.readUInt32 (closureCaptureAddress a.value index) with
            | error _ => simp [hLo, Bind.bind, Except.bind] at hU
            | ok _ =>
                cases hHi : s.memory.readUInt32 (closureCaptureAddress a.value index + 4) with
                | error _ => simp [hLo, hHi, Bind.bind, Except.bind] at hU
                | ok _ =>
                    unfold LinearMemory.readUInt32 at hHi
                    cases h0 : s.memory.readByte (closureCaptureAddress a.value index + 4) with
                    | error _ => simp [h0, Bind.bind, Except.bind] at hHi
                    | ok _ =>
                        cases h1 : s.memory.readByte (closureCaptureAddress a.value index + 4 + 1) with
                        | error _ => simp [h0, h1, Bind.bind, Except.bind] at hHi
                        | ok _ =>
                            cases h2 : s.memory.readByte (closureCaptureAddress a.value index + 4 + 2) with
                            | error _ => simp [h0, h1, h2, Bind.bind, Except.bind] at hHi
                            | ok _ =>
                                cases h3 : s.memory.readByte (closureCaptureAddress a.value index + 4 + 3) with
                                | error _ => simp [h0, h1, h2, h3, Bind.bind, Except.bind] at hHi
                                | ok _ =>
                                    unfold LinearMemory.readByte at h3
                                    split at h3
                                    · rename_i _ hAt; have := (Array.getElem?_eq_some_iff.mp hAt).1; omega
                                    · cases h3
          have hEq := memRel.readUInt64_eq_read64 hIn
          rw [hU] at hEq
          refine ⟨?_, ?_⟩
          · rw [hToNatA, hToNatOff, ← hMemSz]; unfold closureCaptureAddress at hIn; omega
          · rw [hAddrSum, ← Except.ok.inj hEq]; rfl
  | f32 =>
      rw [hResVt] at hRead
      simp only [Bind.bind, Except.bind] at hRead
      cases hU : s.memory.readUInt32 (closureCaptureAddress a.value index) with
      | error e => simp [hU] at hRead
      | ok v =>
          simp only [hU] at hRead
          cases hPad : s.memory.readUInt32 (closureCaptureAddress a.value index + 4) with
          | error e => simp [hPad] at hRead
          | ok pad =>
              simp only [hPad, pure, Except.pure] at hRead
              split at hRead
              · simp only [Except.ok.injEq] at hRead
                subst lane
                have hIn : closureCaptureAddress a.value index + 3 < s.memory.size := by
                  unfold LinearMemory.readUInt32 at hU
                  cases h0 : s.memory.readByte (closureCaptureAddress a.value index) with
                  | error _ => simp [h0, Bind.bind, Except.bind] at hU
                  | ok _ =>
                      cases h1 : s.memory.readByte (closureCaptureAddress a.value index + 1) with
                      | error _ => simp [h0, h1, Bind.bind, Except.bind] at hU
                      | ok _ =>
                          cases h2 : s.memory.readByte (closureCaptureAddress a.value index + 2) with
                          | error _ => simp [h0, h1, h2, Bind.bind, Except.bind] at hU
                          | ok _ =>
                              cases h3 : s.memory.readByte (closureCaptureAddress a.value index + 3) with
                              | error _ => simp [h0, h1, h2, h3, Bind.bind, Except.bind] at hU
                              | ok _ =>
                                  unfold LinearMemory.readByte at h3
                                  split at h3
                                  · rename_i _ hAt; exact (Array.getElem?_eq_some_iff.mp hAt).1
                                  · cases h3
                have hEq := memRel.readUInt32_eq_read32 hIn
                rw [hU] at hEq
                refine ⟨?_, ?_⟩
                · rw [hToNatA, hToNatOff, ← hMemSz]; unfold closureCaptureAddress at hIn; omega
                · rw [hAddrSum, ← Except.ok.inj hEq]; rfl
              · simp at hRead
  | f64 =>
      rw [hResVt] at hRead
      simp only [Bind.bind, Except.bind] at hRead
      cases hU : s.memory.readUInt64 (closureCaptureAddress a.value index) with
      | error e => simp [hU] at hRead
      | ok v =>
          simp only [hU, pure, Except.pure, Except.ok.injEq] at hRead
          subst lane
          have hIn : closureCaptureAddress a.value index + 7 < s.memory.size := by
            unfold LinearMemory.readUInt64 at hU
            cases hLo : s.memory.readUInt32 (closureCaptureAddress a.value index) with
            | error _ => simp [hLo, Bind.bind, Except.bind] at hU
            | ok _ =>
                cases hHi : s.memory.readUInt32 (closureCaptureAddress a.value index + 4) with
                | error _ => simp [hLo, hHi, Bind.bind, Except.bind] at hU
                | ok _ =>
                    unfold LinearMemory.readUInt32 at hHi
                    cases h0 : s.memory.readByte (closureCaptureAddress a.value index + 4) with
                    | error _ => simp [h0, Bind.bind, Except.bind] at hHi
                    | ok _ =>
                        cases h1 : s.memory.readByte (closureCaptureAddress a.value index + 4 + 1) with
                        | error _ => simp [h0, h1, Bind.bind, Except.bind] at hHi
                        | ok _ =>
                            cases h2 : s.memory.readByte (closureCaptureAddress a.value index + 4 + 2) with
                            | error _ => simp [h0, h1, h2, Bind.bind, Except.bind] at hHi
                            | ok _ =>
                                cases h3 : s.memory.readByte (closureCaptureAddress a.value index + 4 + 3) with
                                | error _ => simp [h0, h1, h2, h3, Bind.bind, Except.bind] at hHi
                                | ok _ =>
                                    unfold LinearMemory.readByte at h3
                                    split at h3
                                    · rename_i _ hAt; have := (Array.getElem?_eq_some_iff.mp hAt).1; omega
                                    · cases h3
          have hEq := memRel.readUInt64_eq_read64 hIn
          rw [hU] at hEq
          refine ⟨?_, ?_⟩
          · rw [hToNatA, hToNatOff, ← hMemSz]; unfold closureCaptureAddress at hIn; omega
          · rw [hAddrSum, ← Except.ok.inj hEq]; rfl

private theorem wp_closureCaptureLoad
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {Q : Wasm.Assertion host}
    {st : Wasm.Store host} {s : MemoryState} {bits : UInt32} {index : Nat}
    {actualKind result : AbiKind} {lane : LaneValue} {initLocal : Wasm.Value}
    (memRel : ResidentMemoryRel s st.mem)
    (hRef : actualKind.refines result = true)
    (hOffLt : headerBytes + captureSlotBytes * index < UInt32.size)
    (hRead : s.memory.readClosureCapture
      (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind = .ok lane)
    (done : Q (.Fallthrough st ⟨[.i32 bits], [physicalOfLane lane], []⟩)) :
    Wasm.wp module
      (closureCaptureLoadProgram (UInt32.ofNat (headerBytes + captureSlotBytes * index)) result)
      Q st ⟨[.i32 bits], [initLocal], []⟩ env := by
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  have hTr := readClosureCapture_transport memRel hRef hOffLt hRead
  dsimp only at hTr
  rw [hWordEq] at hTr
  have hLoc0 (l : List Wasm.Value) :
      (⟨[.i32 bits], [initLocal], l⟩ : Wasm.Locals).get 0 =
        some (.i32 bits) := rfl
  unfold closureCaptureLoadProgram
  cases hVt : result.valueType with
  | i32 =>
      rw [hVt] at hTr
      obtain ⟨hBnd, hVal⟩ := hTr
      have hNotGt : ¬ (bits.toNat +
          (UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + 4 >
          st.mem.pages * 65536) := by unfold wasmPageBytes at hBnd; omega
      simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hNotGt, ite_false,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton, Nat.lt_irrefl,
        show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
        ite_true, Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
      rw [← hVal]; exact done
  | i64 =>
      rw [hVt] at hTr
      obtain ⟨hBnd, hVal⟩ := hTr
      have hNotGt : ¬ (bits.toNat +
          (UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + 8 >
          st.mem.pages * 65536) := by unfold wasmPageBytes at hBnd; omega
      simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load64_cons, hNotGt, ite_false,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton, Nat.lt_irrefl,
        show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
        ite_true, Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
      rw [← hVal]; exact done
  | f32 =>
      rw [hVt] at hTr
      obtain ⟨hBnd, hVal⟩ := hTr
      have hNotGt : ¬ (bits.toNat +
          (UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + 4 >
          st.mem.pages * 65536) := by unfold wasmPageBytes at hBnd; omega
      simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hNotGt, ite_false,
        Wasm.wp_f32ReinterpretI32_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.length_singleton, Nat.lt_irrefl,
        show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
        ite_true, Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
      rw [← hVal]; exact done
  | f64 =>
      rw [hVt] at hTr
      obtain ⟨hBnd, hVal⟩ := hTr
      have hNotGt : ¬ (bits.toNat +
          (UInt32.ofNat (headerBytes + captureSlotBytes * index)).toNat + 8 >
          st.mem.pages * 65536) := by unfold wasmPageBytes at hBnd; omega
      simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load64_cons, hNotGt, ite_false,
        Wasm.wp_f64ReinterpretI64_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.length_singleton, Nat.lt_irrefl,
        show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
        ite_true, Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
      rw [← hVal]; exact done

/-- Shared heap-validation and typed capture-load prefix for linked projection
functions. The continuation starts with the projected lane in local 1. -/
theorem closureProj_linked_capture_prefix
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {Q : Wasm.Assertion host}
    {st : Wasm.Store host} {hdr : Header} {bits : UInt32} {index : Nat}
    {actualKind result : AbiKind} {lane : LaneValue} {initLocal : Wasm.Value}
    {s : MemoryState} {rest : Wasm.Program}
    (hw : LiveHeaderWords st.mem bits hdr)
    (hNonzero : bits ≠ 0)
    (hAligned : bits &&& UInt32.ofNat (target.heapAlignment - 1) = 0)
    (hClosure : hdr.kind = .closure)
    (memRel : ResidentMemoryRel s st.mem)
    (hRef : actualKind.refines result = true)
    (hOffLt : headerBytes + captureSlotBytes * index < UInt32.size)
    (hRead : s.memory.readClosureCapture
      (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind = .ok lane)
    (done : Wasm.wp module rest Q st ⟨[.i32 bits], [physicalOfLane lane], []⟩ env) :
    Wasm.wp module
      (closureHeapProgram (closureCaptureLoadProgram
        (UInt32.ofNat (headerBytes + captureSlotBytes * index)) result) ++ rest)
      Q st ⟨[.i32 bits], [initLocal], []⟩ env := by
  refine wp_closureHeapBody hw hNonzero hAligned hClosure ?_
  refine wp_closureCaptureLoad memRel hRef hOffLt hRead ?_
  exact ⟨st, [.i32 bits], [physicalOfLane lane], rfl, done⟩

/-- Standalone (`applicationOwnership = false`) `closureProjectionFunction` matches
`Fir.Wasm.Concrete.projectClosureCapture` across all 10 supported `AbiKind`s
over `ResidentMemoryRel` alone (ZERO `ExactWords`!). -/
theorem closureProj_standalone_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {fn : Lean.Name} {arity fixed index idx : Nat} {result : AbiKind} {recycle : Bool}
    {f : Fir.Wasm.Function} {g : Wasm.Function} {s : MemoryState} {b : Store Unit}
    {bits : UInt32} {lane : LaneValue} {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) false
      index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (hProj : projectClosureCapture s dispatch descriptors
      (Word32.ofUInt32 bits) fn arity fixed index result = .ok lane) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = physicalOfLane lane :: tail) := by
  obtain ⟨hOffLt, hBody⟩ := closureProjStandalone_adapted emitted adapted
  obtain ⟨_, _, hP, hR, hL, _⟩ := closureProjectionFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have locals_ : g.locals.map Wasm.ValueType.zero = [Wasm.ValueType.zero (FirTalos.abiKind result)] := by
    rw [localsEq, hL]; rfl
  have results : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  unfold projectClosureCapture at hProj
  cases hMd : readClosureMetadata s dispatch descriptors (Word32.ofUInt32 bits) with
  | error e => simp [hMd, Bind.bind, Except.bind] at hProj
  | ok md =>
      simp only [hMd, Bind.bind, Except.bind] at hProj
      split at hProj
      · split at hProj
        · cases hAk : md.captureKinds[index]? with
          | none => simp [hAk] at hProj
          | some actualKind =>
              simp only [hAk] at hProj
              split at hProj
              · rename_i hRef
                simp only [liftMemory] at hProj
                cases hRd : s.memory.readClosureCapture
                    (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind with
                | error e => rw [hRd] at hProj; cases hProj
                | ok l =>
                    rw [hRd] at hProj; cases hProj
                    obtain ⟨hHdr, _, _, _, _, _, _, _⟩ := closureMetadata_facts hMd
                    obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
                    have hChecks := heapWord_checks hCls
                    have hw := liveHeaderWords_of_readLiveHeader memRel hLive
                    have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
                      simp [Word32.ofUInt32]
                    rw [hWordEq] at hw
                    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
                    rw [hBody]
                    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
                      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
                      List.nil_append, closureProjStandaloneProgram, closureHeapProgram,
                      List.append_assoc]
                    refine wp_closureHeapBody hw hChecks.2.1 hChecks.2.2 hKind ?_
                    refine wp_closureCaptureLoad memRel hRef hOffLt hRd ?_
                    refine ⟨_, _, _, rfl, ?_⟩
                    simp [Wasm.Locals.get, FirTalos.Correctness.FunctionBodyPost,
                      Wasm.Function.numParams, params, results]
              · simp at hProj
        · simp at hProj
      · simp at hProj

/-- Expected updated Wasm global table after one non-releasing linked
`closureProjectionFunction` step (`rem ≠ 0` and either `rem ≠ 1` or the closure
does not release on final projection). -/
def nextClosureGlobals (objGlobal remGlobal : Nat) (gs : List Value)
    (rem : UInt32) : List Value :=
  let gs1 := gs.set remGlobal (.i32 (rem - 1))
  if rem - 1 = 0 then
    (gs1.set objGlobal (.i32 0)).set remGlobal (.i32 0)
  else
    gs1

/-- Linked (`applicationOwnership = true`) `closureProjectionFunction` for every
non-releasing projection (either intermediate `rem ≠ 1`, or final `rem = 1` on a
persistent or shared non-zero `refCount` closure): reads the exact capture lane
from linear memory, updates only `b.globals` via `nextClosureGlobals`, and leaves
`b.mem` completely unchanged (ZERO `ExactWords`!). -/
theorem closureProj_linked_nonReleasing_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {objGlobal remGlobal : Nat}
    {index idx : Nat} {result actualKind : AbiKind} {recycle : Bool}
    {f : Fir.Wasm.Function} {g : Wasm.Function} {s : MemoryState} {b : Store Unit}
    {bits rem : UInt32} {hdr : Header} {lane : LaneValue} {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (hDist : objGlobal ≠ remGlobal)
    (hObjG : b.globals.globals[objGlobal]? = some (.i32 bits))
    (hRemG : b.globals.globals[remGlobal]? = some (.i32 rem))
    (hRemNe : rem ≠ 0)
    (hHdr : readClosureHeader s (Word32.ofUInt32 bits) = .ok hdr)
    (hNoRelease : rem - 1 = 0 → hdr.persistent = true ∨ hdr.refCount ≠ 0)
    (hRef : actualKind.refines result = true)
    (hRead : s.memory.readClosureCapture
      (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind = .ok lane) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values =>
        final = { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } } ∧
        values = physicalOfLane lane :: tail) := by
  obtain ⟨hOffLt, releaseProg, _, hBody⟩ := closureProjLinked_adapted emitted adapted
  obtain ⟨_, _, hP, hR, hL, _⟩ := closureProjectionFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have locals_ : g.locals.map Wasm.ValueType.zero = [Wasm.ValueType.zero (FirTalos.abiKind result)] := by
    rw [localsEq, hL]; rfl
  have results : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
  have hChecks := heapWord_checks hCls
  have hw := liveHeaderWords_of_readLiveHeader memRel hLive
  have hLiveMem := liveHeaderMem_of_readLiveHeader memRel hLive
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  rw [hWordEq] at hw hLiveMem
  have hObjLt : objGlobal < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp hObjG).1
  have hRemLt : remGlobal < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp hRemG).1
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, closureProjLinkedProgram, closureHeapProgram, List.cons_append]
  -- Prefix: active closure object & remaining > 0
  simp only [Wasm.wp_globalGet_cons, hObjG, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
    Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_nil, Wasm.wp_globalGet_cons, hRemG, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    hRemNe, ite_false]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil]
  -- Closure heap header checks + typed capture load
  refine closureProj_linked_capture_prefix hw hChecks.2.1 hChecks.2.2 hKind
    memRel hRef hOffLt hRead ?_
  -- Suffix: decrement remGlobal
  have hGs1Rem : (b.globals.globals.set remGlobal (.i32 (rem - 1)))[remGlobal]? =
      some (.i32 (rem - 1)) := List.getElem?_set_self hRemLt
  have hGs1Obj : (b.globals.globals.set remGlobal (.i32 (rem - 1)))[objGlobal]? =
      some (.i32 bits) := by
    rw [List.getElem?_set_ne hDist.symm]; exact hObjG
  simp only [Wasm.wp_globalGet_cons, hRemG, Wasm.wp_const_cons, Wasm.wp_sub_cons,
    Wasm.wp_globalSet_cons, hGs1Rem, Wasm.wp_eq_cons]
  by_cases hDone : rem - 1 = 0
  · simp only [hDone, ite_true]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide)]
    have hBnd := hLiveMem.bound
    obtain ⟨fl, hFlRead, _, hFlPers⟩ := hLiveMem.flags
    have hFlBnd : ¬ (bits.toNat + (UInt32.ofNat (4 * 1)).toNat + 4 > b.mem.pages * 65536) := by
      have : (UInt32.ofNat (4 * 1)).toNat = 4 := rfl
      rw [this]; unfold headerBytes wasmPageBytes at hBnd; omega
    have hRcBnd : ¬ (bits.toNat + (UInt32.ofNat (4 * 2)).toNat + 4 > b.mem.pages * 65536) := by
      have : (UInt32.ofNat (4 * 2)).toNat = 8 := rfl
      rw [this]; unfold headerBytes wasmPageBytes at hBnd; omega
    have hGs2Obj :
        ((b.globals.globals.set remGlobal (.i32 0)).set objGlobal (.i32 0))[remGlobal]? =
          some (.i32 0) := by
      rw [List.getElem?_set_ne hDist, ← hDone]; exact hGs1Rem
    have hGs1Obj0 : (b.globals.globals.set remGlobal (.i32 0))[objGlobal]? = some (.i32 bits) := by
      rw [← hDone]; exact hGs1Obj
    have hLoc0 : (⟨[.i32 bits], [physicalOfLane lane], []⟩ : Wasm.Locals).get 0 = some (.i32 bits) := rfl
    simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hFlBnd, ite_false]
    change Wasm.wp n (.const persistentFlag :: _) _ _
      { params := [.i32 bits], locals := [physicalOfLane lane],
        values := [.i32 (b.mem.read32 (bits + UInt32.ofNat headerFlagsOffset))] } {}
    rw [hFlRead]
    simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
    rw [UInt32.and_comm]
    rcases hNoRelease hDone with hPers | hRcNe
    · have hPersAnd : fl &&& persistentFlag = persistentFlag := hFlPers.mpr hPers
      rw [hPersAnd]
      simp only [Wasm.wp_eq_cons, ite_true]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_nil, Wasm.wp_const_cons, Wasm.wp_globalSet_cons, hGs1Obj0, hGs2Obj,
        Wasm.Locals.get, List.length_singleton, Nat.lt_irrefl, ite_false,
        show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
        ite_true, Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_ret_cons,
        FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results,
        nextClosureGlobals, hDone]
      simp
    · by_cases hPersBit : fl &&& persistentFlag = persistentFlag
      · rw [hPersBit]
        simp only [Wasm.wp_eq_cons, ite_true]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        simp only [Wasm.wp_nil, Wasm.wp_const_cons, Wasm.wp_globalSet_cons, hGs1Obj0, hGs2Obj,
          Wasm.Locals.get, List.length_singleton, Nat.lt_irrefl, ite_false,
          show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
          ite_true, Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_ret_cons,
          FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results,
          nextClosureGlobals, hDone]
        simp
      · simp only [Wasm.wp_eq_cons, hPersBit, ite_false]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hRcBnd, ite_false]
        change Wasm.wp n (.const 0 :: _) _ _
          { params := [.i32 bits], locals := [physicalOfLane lane],
            values := [.i32 (b.mem.read32 (bits + UInt32.ofNat headerRefCountOffset))] } {}
        rw [hLiveMem.refCount]
        simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hRcNe, ite_false]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, Wasm.wp_const_cons, Wasm.wp_globalSet_cons, hGs1Obj0, hGs2Obj,
          Wasm.Locals.get, List.length_singleton, Nat.lt_irrefl, ite_false,
          show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
          ite_true, Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_ret_cons,
          FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results,
          nextClosureGlobals, hDone]
        simp
  · simp only [hDone, ite_false]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.lt_irrefl, ite_false,
      show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
      ite_true, Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results,
      nextClosureGlobals, ite_eq_right hDone]
    simp

/-- `Linking.Operation` for the linked `closureProjectionFunction` over any
relation `R` carrying `ResidentMemoryRel`, active closure globals,
snapshot-to-memory agreement on non-releasing projections, and global-step
preservation (ZERO `ExactWords`!). -/
theorem operation_closureProj_nonReleasing {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i arity fixed index objGlobal remGlobal : Nat} {fn : Lean.Name}
    {result : AbiKind} {recycle : Bool} {imp : ImportDecl}
    {sm : Fir.Wasm.Module}
    {f : Fir.Wasm.Function} {g : Wasm.Function}
    (hDist : objGlobal ≠ remGlobal)
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (fault : ReadFault R ends (closureProjFn fn arity fixed index result))
    (active : ∀ {a b bits app lane}, R a b →
      a.host.closureApplication? = some app →
      app.project (Word32.ofUInt32 bits) fn arity fixed index result = .ok lane →
      ∃ rem hdr actualKind,
        b.globals.globals[objGlobal]? = some (.i32 bits) ∧
        b.globals.globals[remGlobal]? = some (.i32 rem) ∧
        rem ≠ 0 ∧
        readClosureHeader a.host.runtime.heap (Word32.ofUInt32 bits) = .ok hdr ∧
        (rem - 1 = 0 → hdr.persistent = true ∨ hdr.refCount ≠ 0) ∧
        actualKind.refines result = true ∧
        a.host.runtime.heap.memory.readClosureCapture
          (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind = .ok lane ∧
        R (clearFailure a)
          { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } })
    (closed : n.imports = []) (emitted : Emitted n)
    (function : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (closureProjFn fn arity fixed index result)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change closureProjStep fn arity fixed index result a args = .Return vs a' at ran
  unfold closureProjStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      have hAppEq : (clearFailure a).host.closureApplication? = a.host.closureApplication? := rfl
      rw [hAppEq] at ran
      cases hApp : a.host.closureApplication? with
      | none => simp [hApp, trap] at ran
      | some app =>
          simp only [hApp] at ran
          cases hProj : app.project (Word32.ofUInt32 bits) fn arity fixed index result with
          | error e => simp [hProj, trap] at ran
          | ok lane =>
              simp only [hProj, Wasm.HostResult.Return.injEq] at ran
              obtain ⟨rfl, rfl⟩ := ran
              obtain ⟨rem, hdr, actualKind, hObjG, hRemG, hRemNe, hHdr, hNoRel, hRef, hRead, hNext⟩ :=
                active rel hApp hProj
              have hRuns := closureProj_linked_nonReleasing_runs (n := n) (f := f) (g := g)
                (idx := i) (tail := tail) (memory rel) function adapted
                (by rw [closed]; rfl) (by rw [closed]; exact found)
                hDist hObjG hRemG hRemNe hHdr hNoRel hRef hRead
              obtain ⟨N, hRuns⟩ := hRuns
              refine ⟨N, fun fuel hle => ?_⟩
              obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
              subst st
              refine ⟨out, _, hRun, ?_, hNext⟩
              simp [hOut, resultsLen]
  all_goals simp [trap] at ran

end FirTalos.Linking
