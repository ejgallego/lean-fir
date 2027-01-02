module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkerArrayWrite
import all FirTalos.Binary.LinkerArrayWrite

/-!
# Complete Shared/Grow, `Allocating`, and Headroom Refinement for Resident `Array` Writes

Completes the Wasm execution, `LinkerAllocBlock.Allocating` (`StoreView` reuse / bump /
marked OOM), and headroom/capacity-doubling audit for all 7 clean `Array` allocation &
mutation primitives in `Fir.Wasm.Emit.ResidentArray` (`Array.emptyWithCapacity`,
`Array.mkEmpty`, `Array.swap`, `Array.pop`, `Array.uset`, `Array.set`, `Array.push`),
building directly on `FirTalos.Binary.LinkerArrayWrite` (which already covers linker
placement, helper shipping/staying, `allocateEmpty`, and exclusive/in-place paths).

## Sections

1. **Reusable Subprogram WP Lemmas:**
   - `copyUpdatedElementsProg` & `wp_copyUpdatedElements` (`Array.uset`/`Array.set` shared copy loop)
   - `wp_initArrayHeaderProg` (clean header-init WP for all shared/grow paths)
   - `growCapacityProg` & `wp_growCapacity_ok` / `wp_growCapacity_oom` (`2 * (base + 1)` with OOM)
   - `wp_trustedSetCallSiteProg_shared_ok` & `wp_trustedSetCallSiteProg_shared_oom` (inline `Array.set`
     cold fallback when `hdr.refCount ≠ 1`)
2. **Complete Shared-Array & Grow Wasm Execution Refinements (Return + Marked OOM):**
   - **2A (`Array.emptyWithCapacity`, `Array.mkEmpty`):** `emptyWithCapacity_runs_bigNat_oom` and
     `mkEmpty_runs_bigNat_oom` (all valid heap `Nat`s: 1-limb `hi = 0`, 1-limb `hi ≠ 0`, multi-limb)
   - **2B (`Array.swap`):** `swapTrusted_runs_shared_ok`, `swapTrusted_runs_shared_oom_overflow`,
     `swapTrusted_runs_shared_oom_alloc`
   - **2C (`Array.pop`):** `popTrusted_runs_shared_ok` (unified shared empty & nonempty),
     `popTrusted_runs_shared_oom_overflow`, `popTrusted_runs_shared_oom_alloc`
   - **2D (`Array.uset`, cold `Array.set`):** `usetTrusted_runs_shared_ok`,
     `usetTrusted_runs_shared_oom_overflow`, `usetTrusted_runs_shared_oom_alloc`,
     `setTrusted_runs_shared_ok`, `setTrusted_runs_shared_oom_overflow`,
     `setTrusted_runs_shared_oom_alloc`
   - **2E (`Array.push`):** `pushTrusted_runs_grow_exclusive_ok`, `pushTrusted_runs_shared_ok`,
     `pushTrusted_runs_grow_exclusive_oom_overflow`, `pushTrusted_runs_shared_oom_overflow`,
     `pushTrusted_runs_grow_exclusive_oom_alloc`, `pushTrusted_runs_shared_oom_alloc`
3. **Full `Allocating` / `StoreView` (Reuse / Bump / Marked OOM) Dispatch & Wrappers:**
   - `array_allocBlock_dispatch` over `LinkerAllocBlock.Allocating n R view full ends start g`
   - End-to-end `Allocating` dispatch lemmas for `allocateEmpty`, `emptyWithCapacity`, `mkEmpty`,
     and marked-OOM propagation for all 7 ops (`swap`, `pop`, `uset`, `set`, `push`)
4. **Exact Headroom & Capacity-Doubling Audit against `Contract.objectBytes`,
   `Contract.reservedBytes`, and `SmallRun`:**
   - `mkEmpty_bigNat_exceeds_uint32`, `emptyWithCapacity_bigNat_exceeds_uint32`
   - `push_grow_overflow_exceeds_uint32`, `push_allocBytes_exact_margin`
   - `wasmPushSeqBytes_le_linear`, `wasmPushSeqBytes_le_specPushSeqBytes`
   - `pop_shared_empty_allocates_32_witness`, `swap_shared_same_index_allocates_witness`
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.LinkerArrayWriteFull

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Resident.Reuse FirTalos.ResidentArrayReads
open FirTalos.Binary.LinkerArrayWrite
open FirTalos.Binary.LinkerStringRead
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Concrete.ResidentRelease (releaseHeaderMemory)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction oomTrapFunction oomFrontierMark)

open private adaptedArr_body_of_map adaptedArr_body_prefix adaptedArr_body_ifElse_then
  locals_set?_values locals_set?_withValues locals_get_withValues locals_withValues_eq_self
  locals_set?_step u32_ofNat_lt_iff u32_wrap_extend u32_double_double wp_load_hdr encodeImmediate_shr1
  from FirTalos.Binary.LinkerArrayWrite

/-! ## Section 1: Reusable Subprogram WP Lemmas -/

section ReusableSubprograms

/-- Adapt a function body split as `pre ++ [.ifElse thenB elseB] ++ post`, adapting `pre`,
`elseB`, and `post` via `adaptArrInstrs` while leaving `thenB` existential. -/
private theorem adaptedArr_body_ifElse_else {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {g : Wasm.Function} {pre thenB elseB post : List Fir.Wasm.Instruction}
    {preP elseP postP : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hSplit : f.body = pre ++ (.ifElse thenB elseB :: post))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hPre : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] pre = some preP)
    (hElse : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [none] elseB = some elseP)
    (hPost : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] post = some postP) :
    ∃ thenP, g.body = (preP ++ (.iff 0 0 thenP elseP :: postP)) ++ FirTalos.functionTerminal sm f := by
  unfold FirTalos.function at hAdapt
  cases hBody : FirTalos.instructions sm f [] f.body with
  | error e => simp [hBody, Bind.bind, Except.bind] at hAdapt
  | ok allProg =>
    simp only [hBody, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst g
    rw [hSplit, FirTalos.Correctness.instructions_append,
      adaptArrInstrs_sound sm f calls hCalls [] pre preP hPre] at hBody
    simp only [FirTalos.instructions, FirTalos.instruction,
      adaptArrInstrs_sound sm f calls hCalls [none] elseB elseP hElse,
      adaptArrInstrs_sound sm f calls hCalls [] post postP hPost,
      Bind.bind, Except.bind, pure, Except.pure] at hBody
    cases hThen : FirTalos.instructions sm f [none] thenB with
    | error e => simp [hThen] at hBody
    | ok thenP =>
      simp only [hThen, Except.ok.injEq] at hBody
      exact ⟨thenP, by rw [← hBody]⟩

private theorem wp_conseq {n : Wasm.Module} {p : Wasm.Program} {P Q : Wasm.Assertion Unit}
    {st : Wasm.Store Unit} {l : Wasm.Locals}
    (hImp : ∀ c, P c → Q c) (h : Wasm.wp n p P st l {}) :
    Wasm.wp n p Q st l {} := by
  unfold Wasm.wp at h ⊢
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf => hImp _ (hN f hf)⟩

private theorem wp_store32_local_step {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l : Wasm.Locals}
    {addrIdx valIdx : Nat} {addr val : UInt32}
    (hVal : l.values = [])
    (hGetAddr : l.get addrIdx = some (.i32 addr))
    (hGetVal : l.get valIdx = some (.i32 val))
    (hIn : addr.toNat + 4 ≤ st.mem.pages * wasmPageBytes)
    (hCont : Wasm.wp n rest Q { st with mem := st.mem.write32 addr val } l {}) :
    Wasm.wp n (.localGet addrIdx :: .localGet valIdx :: .store32 0 :: rest) Q st l {} := by
  have hB : ¬ (addr.toNat + (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
    unfold wasmPageBytes at hIn; simp; omega
  rw [← locals_withValues_eq_self hVal]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hGetAddr, locals_get_withValues _ hGetVal,
    Wasm.wp_store32_cons, UInt32.add_zero, ite_eq_right hB, locals_withValues_eq_self hVal]
  exact hCont

/-- Adapt a function body split as `pre ++ [.ifElse thenB []] ++ post` where `post` is split
into 3 chunks at `k1` and `k1 + k2` so `adaptArrInstrs` never hits `maxRecDepth`. -/
private theorem adaptedArr_body_skip_ifElse3 {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {g : Wasm.Function} {pre thenB post : List Fir.Wasm.Instruction}
    {k1 k2 : Nat} {preP p1 p2 p3 : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hSplit : f.body = pre ++ (.ifElse thenB [] :: post))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hPre : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] pre = some preP)
    (hP1 : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] (post.take k1) = some p1)
    (hP2 : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] ((post.drop k1).take k2) = some p2)
    (hP3 : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] (post.drop (k1 + k2)) = some p3) :
    ∃ thenP, g.body = (preP ++ (.iff 0 0 thenP [] :: (p1 ++ p2 ++ p3))) ++ FirTalos.functionTerminal sm f := by
  have hPostOk : FirTalos.instructions sm f [] post = .ok (p1 ++ p2 ++ p3) := by
    have hPostEq : post = post.take k1 ++ (post.drop k1).take k2 ++ post.drop (k1 + k2) := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    rw [hPostEq]
    exact instructions_append_ok
      (instructions_append_ok
        (adaptArrInstrs_sound sm f calls hCalls [] _ p1 hP1)
        (adaptArrInstrs_sound sm f calls hCalls [] _ p2 hP2))
      (adaptArrInstrs_sound sm f calls hCalls [] _ p3 hP3)
  unfold FirTalos.function at hAdapt
  cases hBody : FirTalos.instructions sm f [] f.body with
  | error e => simp [hBody, Bind.bind, Except.bind] at hAdapt
  | ok allProg =>
    simp only [hBody, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst g
    rw [hSplit, FirTalos.Correctness.instructions_append,
      adaptArrInstrs_sound sm f calls hCalls [] pre preP hPre] at hBody
    simp only [FirTalos.instructions, FirTalos.instruction,
      adaptArrInstrs_sound sm f calls hCalls [none] [] [] rfl,
      hPostOk, Bind.bind, Except.bind, pure, Except.pure] at hBody
    cases hThen : FirTalos.instructions sm f [none] thenB with
    | error e => simp [hThen] at hBody
    | ok thenP =>
      simp only [hThen, Except.ok.injEq] at hBody
      exact ⟨thenP, by rw [← hBody]⟩

/-- Adapt a function body split as `pre ++ [.ifElse thenB elseB] ++ post` where `elseB` is split
into 4 chunks at `k1`, `k1 + k2`, and `k1 + k2 + k3`. -/
private theorem adaptedArr_body_ifElse_else4 {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {g : Wasm.Function} {pre thenB elseB post : List Fir.Wasm.Instruction}
    {k1 k2 k3 : Nat} {preP e1 e2 e3 e4 postP : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hSplit : f.body = pre ++ (.ifElse thenB elseB :: post))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hPre : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] pre = some preP)
    (hE1 : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [none] (elseB.take k1) = some e1)
    (hE2 : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [none] ((elseB.drop k1).take k2) = some e2)
    (hE3 : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [none] ((elseB.drop (k1 + k2)).take k3) = some e3)
    (hE4 : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [none] (elseB.drop (k1 + k2 + k3)) = some e4)
    (hPost : adaptArrInstrs (f.params.toList ++ f.locals.toList) calls [] post = some postP) :
    ∃ thenP, g.body = (preP ++ (.iff 0 0 thenP (e1 ++ e2 ++ e3 ++ e4) :: postP)) ++ FirTalos.functionTerminal sm f := by
  have hElseOk : FirTalos.instructions sm f [none] elseB = .ok (e1 ++ e2 ++ e3 ++ e4) := by
    have hElseEq : elseB = elseB.take k1 ++ (elseB.drop k1).take k2 ++
        (elseB.drop (k1 + k2)).take k3 ++ elseB.drop (k1 + k2 + k3) := by
      rw [List.append_assoc, List.append_assoc, ← List.drop_drop (i := k3), List.take_append_drop,
        ← List.drop_drop (i := k2), List.take_append_drop, List.take_append_drop]
    rw [hElseEq]
    exact instructions_append_ok
      (instructions_append_ok
        (instructions_append_ok
          (adaptArrInstrs_sound sm f calls hCalls [none] _ e1 hE1)
          (adaptArrInstrs_sound sm f calls hCalls [none] _ e2 hE2))
        (adaptArrInstrs_sound sm f calls hCalls [none] _ e3 hE3))
      (adaptArrInstrs_sound sm f calls hCalls [none] _ e4 hE4)
  unfold FirTalos.function at hAdapt
  cases hBody : FirTalos.instructions sm f [] f.body with
  | error e => simp [hBody, Bind.bind, Except.bind] at hAdapt
  | ok allProg =>
    simp only [hBody, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst g
    rw [hSplit, FirTalos.Correctness.instructions_append,
      adaptArrInstrs_sound sm f calls hCalls [] pre preP hPre] at hBody
    simp only [FirTalos.instructions, FirTalos.instruction, hElseOk,
      adaptArrInstrs_sound sm f calls hCalls [] post postP hPost,
      Bind.bind, Except.bind, pure, Except.pure] at hBody
    cases hThen : FirTalos.instructions sm f [none] thenB with
    | error e => simp [hThen] at hBody
    | ok thenP =>
      simp only [hThen, Except.ok.injEq] at hBody
      exact ⟨thenP, by rw [← hBody]⟩

/-- Compiled Wasm program corresponding to `ResidentArray.copyUpdatedElementsBody`:
copies `sizeIdx` object slots from `arrIdx + 32` to `addrIdx + 32`, writing `valIdx` at
`count = idxIdx` (without retaining) and retaining via `incIdx` before writing every
other element `count ≠ idxIdx`. -/
def copyUpdatedElementsProg
    (arrIdx addrIdx sizeIdx idxIdx valIdx cntIdx srcIdx dstIdx elemIdx incIdx : Nat) :
    Wasm.Program := [
  .localGet arrIdx, .const (UInt32.ofNat headerBytes), .add, .localSet srcIdx,
  .localGet addrIdx, .const (UInt32.ofNat headerBytes), .add, .localSet dstIdx,
  .const 0, .localSet cntIdx,
  .loop 0 0 [
    .localGet cntIdx, .localGet sizeIdx, .ltU,
    .iff 0 0 [
      .localGet srcIdx, .load32 0, .localSet elemIdx,
      .localGet cntIdx, .localGet idxIdx, .eq,
      .iff 0 0
        [.localGet dstIdx, .localGet valIdx, .store32 0]
        [.localGet elemIdx, .call incIdx,
         .localGet dstIdx, .localGet elemIdx, .store32 0],
      .localGet srcIdx, .const (UInt32.ofNat objectSlotBytes), .add, .localSet srcIdx,
      .localGet dstIdx, .const (UInt32.ofNat objectSlotBytes), .add, .localSet dstIdx,
      .localGet cntIdx, .const 1, .add, .localSet cntIdx,
      .br 1] []]]

/-- Parametric WP loop theorem for `copyUpdatedElementsProg` (`copyUpdatedElementsBody`):
at `k = idx`, writes `val` directly into `dst + 32 + 4 * k` without calling `incIdx`
(consuming the caller's owned share); at `k ≠ idx`, calls `incIdx` on the loaded element
and writes it into `dst + 32 + 4 * k`. -/
theorem wp_copyUpdatedElements {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st0 : Wasm.Store Unit}
    {arrIdx addrIdx sizeIdx idxIdx valIdx cntIdx srcIdx dstIdx elemIdx incIdx : Nat}
    {a dst val : UInt32} {sz idx : Nat}
    {lInit lA lB : Wasm.Locals} {lLoop : Nat → UInt32 → Wasm.Locals}
    {Inv : Nat → Wasm.Store Unit → Prop}
    (hValInit : lInit.values = [])
    (hSzLt : sz < UInt32.size)
    (hIdxLt : idx < UInt32.size)
    (hInv0 : Inv 0 st0)
    (hGetArr : lInit.get arrIdx = some (.i32 a))
    (hSetSrc0 : lInit.set? srcIdx (.i32 (UInt32.ofNat headerBytes + a)) = some lA)
    (hGetAddr : lA.get addrIdx = some (.i32 dst))
    (hSetDst0 : lA.set? dstIdx (.i32 (UInt32.ofNat headerBytes + dst)) = some lB)
    (hSetCnt0 : lB.set? cntIdx (.i32 0) = some (lLoop 0 (0 : UInt32)))
    (hLoopVal : ∀ k e, (lLoop k e).values = [])
    (hLoopCnt : ∀ k e, (lLoop k e).get cntIdx = some (.i32 (UInt32.ofNat k)))
    (hLoopSize : ∀ k e, (lLoop k e).get sizeIdx = some (.i32 (UInt32.ofNat sz)))
    (hLoopSrc : ∀ k e, (lLoop k e).get srcIdx =
      some (.i32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))))
    (hLoopStep : ∀ k e e', k < sz →
      ∃ l1 l2 l3,
        (lLoop k e).set? elemIdx (.i32 e') = some l1 ∧
        l1.get cntIdx = some (.i32 (UInt32.ofNat k)) ∧
        l1.get idxIdx = some (.i32 (UInt32.ofNat idx)) ∧
        l1.get valIdx = some (.i32 val) ∧
        l1.get elemIdx = some (.i32 e') ∧
        l1.get dstIdx = some (.i32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l1.get srcIdx = some (.i32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l1.set? srcIdx (.i32 (UInt32.ofNat objectSlotBytes +
          (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))) = some l2 ∧
        l2.get dstIdx = some (.i32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) ∧
        l2.set? dstIdx (.i32 (UInt32.ofNat objectSlotBytes +
          (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))) = some l3 ∧
        l3.get cntIdx = some (.i32 (UInt32.ofNat k)) ∧
        l3.set? cntIdx (.i32 (1 + UInt32.ofNat k)) = some (lLoop (k + 1) e'))
    (hStep : ∀ k s, k < sz → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      (if k = idx then
        dstK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s with mem := s.mem.write32 dstK val }
      else
        ∃ s1,
          Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
          dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
          Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem }))
    (hCont : ∀ sFin eFin, Inv sz sFin → Wasm.wp n rest Q sFin (lLoop sz eFin) {}) :
    Wasm.wp n (copyUpdatedElementsProg arrIdx addrIdx sizeIdx idxIdx valIdx cntIdx srcIdx dstIdx
      elemIdx incIdx ++ rest) Q st0 lInit {} := by
  have hB : headerBytes = 32 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hVA : lA.values = [] := (locals_set?_values hSetSrc0).trans hValInit
  have hVB : lB.values = [] := (locals_set?_values hSetDst0).trans hVA
  rw [← locals_withValues_eq_self hValInit]
  unfold copyUpdatedElementsProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetArr,
    Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSetSrc0,
    locals_get_withValues _ hGetAddr, locals_set?_withValues _ hSetDst0,
    locals_set?_withValues _ hSetCnt0, locals_withValues_eq_self (hLoopVal 0 0)]
  let LInv : Wasm.AssertionF Unit := fun s loc =>
    ∃ k e, k ≤ sz ∧ Inv k s ∧ loc = lLoop k e
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ loc =>
    match loc.get cntIdx with
    | some (.i32 c) => sz - c.toNat
    | _ => 0
  refine Wasm.wp_loop_cons LInv μ ⟨0, 0, Nat.zero_le _, hInv0, rfl⟩ ?_
  rintro s loc ⟨k, e, hkLe, hInvK, rfl⟩
  rw [← locals_withValues_eq_self (hLoopVal k e)]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ (hLoopCnt k e),
    locals_get_withValues _ (hLoopSize k e), Wasm.wp_ltU_cons]
  by_cases hk : k < sz
  · have hLt : UInt32.ofNat k < UInt32.ofNat sz := by
      rw [u32_ofNat_lt_iff (by omega) hSzLt]; exact hk
    rw [ite_eq_left hLt]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    obtain ⟨hSrcIn, hBranch⟩ := hStep k s hk hInvK
    have hInSrc : ¬ ((a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
        s.mem.pages * 65536) :=
      Nat.not_lt.mpr (by simpa only [show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero, wasmPageBytes] using hSrcIn)
    obtain ⟨l1, l2, l3, hS1, hG1c, hG1i, hG1v, hG1e, hG1d, hG1s, hS2, hG2d, hS3, hG3c, hS4⟩ :=
      hLoopStep k e (s.mem.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) hk
    have hV1 : l1.values = [] := (locals_set?_values hS1).trans (hLoopVal k e)
    have hV2 : l2.values = [] := (locals_set?_values hS2).trans hV1
    have hV3 : l3.values = [] := (locals_set?_values hS3).trans hV2
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self (hLoopVal k e),
      Wasm.wp_localGet_cons, locals_get_withValues _ (hLoopSrc k e),
      Wasm.wp_load32_cons, ite_eq_right hInSrc, UInt32.add_zero,
      Wasm.wp_localSet_cons, locals_set?_withValues _ hS1,
      locals_get_withValues _ hG1c, locals_get_withValues _ hG1i, Wasm.wp_eq_cons, hLoopVal k e]
    by_cases hEq : k = idx
    · subst hEq
      simp only [↓reduceIte] at hBranch ⊢
      obtain ⟨hDstIn, hInvNext⟩ := hBranch
      have hInDst : ¬ ((dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
          s.mem.pages * 65536) :=
        Nat.not_lt.mpr (by simpa only [show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero, wasmPageBytes] using hDstIn)
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_withValues _ hG1d, locals_get_withValues _ hG1v,
        Wasm.wp_store32_cons, ite_eq_right hInDst, UInt32.add_zero]
      rw [Wasm.wp_nil]; dsimp only
      simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hG1s,
        Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
        locals_set?_withValues _ hS2, locals_get_withValues _ hG2d,
        locals_set?_withValues _ hS3, locals_get_withValues _ hG3c,
        locals_set?_withValues _ hS4]
      rw [Wasm.wp_br_cons]
      dsimp only
      refine ⟨⟨k + 1, s.mem.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)),
        by omega, hInvNext, locals_withValues_eq_self (hLoopVal (k + 1) _)⟩, ?_⟩
      simp only [μ, locals_withValues_eq_self (hLoopVal (k + 1) _),
        hLoopCnt k e, hLoopCnt (k + 1) _,
        UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
        UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
      omega
    · have hNeU32 : UInt32.ofNat k ≠ UInt32.ofNat idx := by
        intro hEqU
        have hN := congrArg UInt32.toNat hEqU
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hIdxLt] at hN
        exact hEq hN
      simp only [hEq, ↓reduceIte] at hBranch
      rw [ite_eq_right hNeU32]
      obtain ⟨s1, hIncCall, hDstIn, hInvNext⟩ := hBranch
      have hInDst : ¬ ((dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
          s1.mem.pages * 65536) :=
        Nat.not_lt.mpr (by simpa only [show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero, wasmPageBytes] using hDstIn)
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, locals_get_withValues _ hG1e]
      refine Wasm.wp_call_tw hIncCall ?_
      rintro s1' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hG1d, locals_get_withValues _ hG1e,
        Wasm.wp_store32_cons, ite_eq_right hInDst, UInt32.add_zero]
      rw [Wasm.wp_nil]; dsimp only
      simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hG1s,
        Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
        locals_set?_withValues _ hS2, locals_get_withValues _ hG2d,
        locals_set?_withValues _ hS3, locals_get_withValues _ hG3c,
        locals_set?_withValues _ hS4]
      rw [Wasm.wp_br_cons]
      dsimp only
      refine ⟨⟨k + 1, s.mem.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)),
        by omega, hInvNext, locals_withValues_eq_self (hLoopVal (k + 1) _)⟩, ?_⟩
      simp only [μ, locals_withValues_eq_self (hLoopVal (k + 1) _),
        hLoopCnt k e, hLoopCnt (k + 1) _,
        UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
        UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
      omega
  · have hEq : k = sz := by omega
    subst k
    have hNotLt : ¬ (UInt32.ofNat sz < UInt32.ofNat sz) := by
      rw [u32_ofNat_lt_iff hSzLt hSzLt]; omega
    rw [ite_eq_right hNotLt]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      locals_withValues_eq_self (hLoopVal sz e)]
    rw [Wasm.wp_nil]; dsimp only
    exact (locals_withValues_eq_self (hLoopVal sz e)) ▸ hCont s e hInvK

/-- WP lemma for the eight stores in `initArrayHeaderWordsProg` with local operands. -/
theorem wp_initArrayHeaderWords_locals {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l : Wasm.Locals}
    {addrIdx bytesIdx szIdx capIdx : Nat} {addr allocBytes sz cap : UInt32}
    (hVal : l.values = [])
    (hGetAddr : l.get addrIdx = some (.i32 addr))
    (hGetBytes : l.get bytesIdx = some (.i32 allocBytes))
    (hGetSz : l.get szIdx = some (.i32 sz))
    (hGetCap : l.get capIdx = some (.i32 cap))
    (hAddrIn : addr.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hCont : Wasm.wp n rest Q
      { st with mem := (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
          ResidentArray.arrayMarker sz cap allocBytes) } l {}) :
    Wasm.wp n (initArrayHeaderWordsProg addrIdx bytesIdx [.localGet szIdx] [.localGet capIdx] ++ rest)
      Q st l {} := by
  have hU : UInt32.size = 4294967296 := rfl
  have hIn : ∀ off : Nat, off ≤ 28 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > st.mem.pages * 65536) := fun off ho => by
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    unfold wasmPageBytes headerBytes at hAddrIn; omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  have hWrPages : ∀ (m : Wasm.Mem) (p v : UInt32), (m.write32 p v).pages = m.pages := fun _ _ _ => rfl
  rw [← locals_withValues_eq_self hVal]
  unfold initArrayHeaderWordsProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetAddr,
    locals_get_withValues _ hGetBytes, locals_get_withValues _ hGetSz,
    locals_get_withValues _ hGetCap, Wasm.wp_const_cons, Wasm.wp_store32_cons,
    hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8,
    ite_eq_right hIn12, ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24,
    ite_eq_right hIn28, locals_withValues_eq_self hVal]
  exact hCont

/-- WP lemma for the eight stores in `initArrayHeaderWordsProg` with
`newSize = size + 1`. -/
theorem wp_initArrayHeaderWords_succ {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l : Wasm.Locals}
    {addrIdx bytesIdx szIdx capIdx : Nat} {addr allocBytes sz cap : UInt32}
    (hVal : l.values = [])
    (hGetAddr : l.get addrIdx = some (.i32 addr))
    (hGetBytes : l.get bytesIdx = some (.i32 allocBytes))
    (hGetSz : l.get szIdx = some (.i32 sz))
    (hGetCap : l.get capIdx = some (.i32 cap))
    (hAddrIn : addr.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hCont : Wasm.wp n rest Q
      { st with mem := (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
          ResidentArray.arrayMarker (1 + sz) cap allocBytes) } l {}) :
    Wasm.wp n (initArrayHeaderWordsProg addrIdx bytesIdx [.localGet szIdx, .const 1, .add]
      [.localGet capIdx] ++ rest) Q st l {} := by
  have hU : UInt32.size = 4294967296 := rfl
  have hIn : ∀ off : Nat, off ≤ 28 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > st.mem.pages * 65536) := fun off ho => by
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    unfold wasmPageBytes headerBytes at hAddrIn; omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  have hWrPages : ∀ (m : Wasm.Mem) (p v : UInt32), (m.write32 p v).pages = m.pages := fun _ _ _ => rfl
  rw [← locals_withValues_eq_self hVal]
  unfold initArrayHeaderWordsProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetAddr,
    locals_get_withValues _ hGetBytes, locals_get_withValues _ hGetSz,
    locals_get_withValues _ hGetCap, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_store32_cons,
    hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8,
    ite_eq_right hIn12, ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24,
    ite_eq_right hIn28, locals_withValues_eq_self hVal]
  exact hCont

/-- Compose the header stores with the exact emitted words32 tail clear. The tail
WP is supplied for the same cursor and allocation locals used by the emitter. -/
theorem wp_initArrayHeader_locals {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l lTail : Wasm.Locals}
    {addrIdx cursorIdx bytesIdx szIdx capIdx : Nat} {addr allocBytes sz cap : UInt32}
    (hVal : l.values = [])
    (hGetAddr : l.get addrIdx = some (.i32 addr))
    (hGetBytes : l.get bytesIdx = some (.i32 allocBytes))
    (hGetSz : l.get szIdx = some (.i32 sz))
    (hGetCap : l.get capIdx = some (.i32 cap))
    (hAddrIn : addr.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hTail : Wasm.wp n
      (arrayTailStartProg cursorIdx [.localGet szIdx] ++
        ContainerTail.zeroTailWords32Program addrIdx cursorIdx bytesIdx)
      (fun result => result = .Fallthrough
        { st with mem := (ArrayTail.afterUsedSlots
          (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
            ResidentArray.arrayMarker sz cap allocBytes) addr sz allocBytes) }
        lTail)
      { st with mem := (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
          ResidentArray.arrayMarker sz cap allocBytes) } l {})
    (hCont : Wasm.wp n rest Q
      { st with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
          ResidentArray.arrayMarker sz cap allocBytes) addr sz allocBytes) }
      lTail {}) :
    Wasm.wp n (initArrayHeaderProg addrIdx cursorIdx bytesIdx
      [.localGet szIdx] [.localGet capIdx] ++ rest) Q st l {} := by
  have hHeader := wp_initArrayHeaderWords_locals hVal hGetAddr hGetBytes hGetSz hGetCap
    hAddrIn (rest := arrayTailStartProg cursorIdx [.localGet szIdx] ++
      ContainerTail.zeroTailWords32Program addrIdx cursorIdx bytesIdx) hTail
  simpa [initArrayHeaderProg, List.append_assoc] using
    (ContainerTail.wp_append_exact_fallthrough hHeader hCont)

/-- `size + 1` variant used by `pushAllocatedValue`; the exact tail clear starts
after the newly extended live prefix and ends at the allocated capacity. -/
theorem wp_initArrayHeader_succ {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l lTail : Wasm.Locals}
    {addrIdx cursorIdx bytesIdx szIdx capIdx : Nat} {addr allocBytes sz cap : UInt32}
    (hVal : l.values = [])
    (hGetAddr : l.get addrIdx = some (.i32 addr))
    (hGetBytes : l.get bytesIdx = some (.i32 allocBytes))
    (hGetSz : l.get szIdx = some (.i32 sz))
    (hGetCap : l.get capIdx = some (.i32 cap))
    (hAddrIn : addr.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hTail : Wasm.wp n
      (arrayTailStartProg cursorIdx [.localGet szIdx, .const 1, .add] ++
        ContainerTail.zeroTailWords32Program addrIdx cursorIdx bytesIdx)
      (fun result => result = .Fallthrough
        { st with mem := (ArrayTail.afterUsedSlots
          (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
            ResidentArray.arrayMarker (1 + sz) cap allocBytes) addr (1 + sz) allocBytes) }
        lTail)
      { st with mem := (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
          ResidentArray.arrayMarker (1 + sz) cap allocBytes) } l {})
    (hCont : Wasm.wp n rest Q
      { st with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 st.mem addr ObjectKind.opaque.code
          ResidentArray.arrayMarker (1 + sz) cap allocBytes) addr (1 + sz) allocBytes) }
      lTail {}) :
    Wasm.wp n (initArrayHeaderProg addrIdx cursorIdx bytesIdx
      [.localGet szIdx, .const 1, .add] [.localGet capIdx] ++ rest) Q st l {} := by
  have hHeader := wp_initArrayHeaderWords_succ hVal hGetAddr hGetBytes hGetSz hGetCap
    hAddrIn (rest := arrayTailStartProg cursorIdx [.localGet szIdx, .const 1, .add] ++
      ContainerTail.zeroTailWords32Program addrIdx cursorIdx bytesIdx) hTail
  simpa [initArrayHeaderProg, List.append_assoc] using
    (ContainerTail.wp_append_exact_fallthrough hHeader hCont)

private theorem wp_arrayTailAfterUsedSlots
    {n : Wasm.Module} {st : Wasm.Store Unit} {l lStart lTail : Wasm.Locals}
    {pfx : Wasm.Program} {addressIndex cursorIndex endIndex : Nat}
    {address cursor endOffset sizeWord : UInt32} {size : Nat}
    (hPrefix : Wasm.wp n pfx
      (fun result => result = .Fallthrough st lStart) st l {})
    (hAddressGet : lStart.get addressIndex = some (.i32 address))
    (hCursorGet : lStart.get cursorIndex = some (.i32 cursor))
    (hEndGet : lStart.get endIndex = some (.i32 endOffset))
    (hIndicesDistinct : addressIndex ≠ cursorIndex ∧
      addressIndex ≠ endIndex ∧ cursorIndex ≠ endIndex)
    (hEmptyStack : lStart.values = [])
    (hSetEnd : lStart.set? cursorIndex (.i32 endOffset) = some lTail)
    (hSizeWord : sizeWord.toNat = size)
    (hCursorNat : cursor.toNat = headerBytes + 4 * size)
    (hCursorLeEnd : cursor.toNat ≤ endOffset.toNat)
    (hEndAligned : endOffset.toNat % 8 = 0)
    (hAddressNoWrap : address.toNat + endOffset.toNat ≤ UInt32.size)
    (hMemoryBound : address.toNat + endOffset.toNat ≤ st.mem.pages * wasmPageBytes) :
    Wasm.wp n (pfx ++ ContainerTail.zeroTailWords32Program
      addressIndex cursorIndex endIndex)
      (fun result => result = .Fallthrough
        { st with mem := (ArrayTail.afterUsedSlots st.mem address sizeWord endOffset)} lTail)
      st l {} := by
  have hWords := ContainerTail.wp_zeroTailWords32Body
    (module := n) (env := {}) (initial := st) (locals := lStart)
    (addressIndex := addressIndex) (cursorIndex := cursorIndex) (endIndex := endIndex)
    (address := address) (cursor := cursor) (endOffset := endOffset)
    hAddressGet hCursorGet hEndGet hIndicesDistinct hEmptyStack hCursorLeEnd
    (by rw [hCursorNat]; norm_num [headerBytes]) hEndAligned
    hAddressNoWrap hMemoryBound
  have hAppend := ContainerTail.wp_append_exact_fallthrough hPrefix hWords
  have hCursorEqNat : cursor.toNat = headerBytes + 4 * sizeWord.toNat := by
    rw [hSizeWord]
    exact hCursorNat
  have hCursorEq : cursor = UInt32.ofNat (headerBytes + 4 * sizeWord.toNat) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (by rw [← hCursorEqNat]; exact cursor.toNat_lt)]
    exact hCursorEqNat
  have hMemEq : ContainerTail.zeroTailFill st.mem address cursor endOffset =
      ArrayTail.afterUsedSlots st.mem address sizeWord endOffset := by
    unfold ArrayTail.afterUsedSlots
    rw [← hCursorEq]
  have hPostEq : ContainerTail.zeroTailPost st lStart cursorIndex address cursor endOffset =
      (fun result => result = .Fallthrough
        { st with mem := ArrayTail.afterUsedSlots st.mem address sizeWord endOffset }
        lTail) := by
    funext result
    unfold ContainerTail.zeroTailPost
    apply propext
    constructor
    · rintro ⟨actualLocals, hSet, hResult⟩
      have hLocalsEq : actualLocals = lTail :=
        Option.some.inj (hSet.symm.trans hSetEnd)
      subst actualLocals
      simpa [hMemEq] using hResult
    · intro hResult
      refine ⟨lTail, hSetEnd, ?_⟩
      simpa [← hMemEq] using hResult
  simpa [hPostEq] using hAppend

/-- Compiled Wasm program shared by BOTH `ResidentArray.growCapacityBody` (base = `capacityLocal`)
and `ResidentArray.sharedPushCapacityBody` (base = `sizeLocal`): computes `2 * (base + 1)`
with unsigned overflow checks trapping via `oomIdx`. -/
def growCapacityProg (baseIdx cntIdx newCapIdx oomIdx : Nat) : Wasm.Program := [
  .localGet baseIdx, .const 1, .add, .localSet cntIdx,
  .localGet cntIdx, .localGet baseIdx, .ltU, .iff 0 0 [.call oomIdx] [],
  .localGet cntIdx, .localGet cntIdx, .add, .localSet newCapIdx,
  .localGet newCapIdx, .localGet cntIdx, .ltU, .iff 0 0 [.call oomIdx] []]

/-- When `2 * (base + 1) < UInt32.size`, `growCapacityProg` sets `cntIdx := base + 1` and
`newCapIdx := 2 * (base + 1)` without trapping or modifying memory. -/
theorem wp_growCapacity_ok {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit}
    {l l1 l2 : Wasm.Locals} {baseIdx cntIdx newCapIdx oomIdx base : Nat}
    (hFit : 2 * (base + 1) < UInt32.size)
    (hVal : l.values = [])
    (hGetBase0 : l.get baseIdx = some (.i32 (UInt32.ofNat base)))
    (hSet1 : l.set? cntIdx (.i32 (UInt32.ofNat (base + 1))) = some l1)
    (hGetCnt1 : l1.get cntIdx = some (.i32 (UInt32.ofNat (base + 1))))
    (hGetBase1 : l1.get baseIdx = some (.i32 (UInt32.ofNat base)))
    (hSet2 : l1.set? newCapIdx (.i32 (UInt32.ofNat (2 * (base + 1)))) = some l2)
    (hGetNewCap2 : l2.get newCapIdx = some (.i32 (UInt32.ofNat (2 * (base + 1)))))
    (hGetCnt2 : l2.get cntIdx = some (.i32 (UInt32.ofNat (base + 1))))
    (hCont : Wasm.wp n rest Q st l2 {}) :
    Wasm.wp n (growCapacityProg baseIdx cntIdx newCapIdx oomIdx ++ rest) Q st l {} := by
  have hU : UInt32.size = 4294967296 := rfl
  have hAdd1 : (1 : UInt32) + UInt32.ofNat base = UInt32.ofNat (base + 1) := by
    change UInt32.ofNat 1 + UInt32.ofNat base = _
    rw [← UInt32.ofNat_add]; congr 1; omega
  have hAdd2 : UInt32.ofNat (base + 1) + UInt32.ofNat (base + 1) = UInt32.ofNat (2 * (base + 1)) := by
    rw [← UInt32.ofNat_add]; congr 1; omega
  have hNotLt1 : ¬ (UInt32.ofNat (base + 1) < UInt32.ofNat base) := by
    rw [u32_ofNat_lt_iff (by omega) (by omega)]; omega
  have hNotLt2 : ¬ (UInt32.ofNat (2 * (base + 1)) < UInt32.ofNat (base + 1)) := by
    rw [u32_ofNat_lt_iff hFit (by omega)]; omega
  have hV1 : l1.values = [] := (locals_set?_values hSet1).trans hVal
  have hV2 : l2.values = [] := (locals_set?_values hSet2).trans hV1
  rw [← locals_withValues_eq_self hVal]
  unfold growCapacityProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetBase0,
    Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd1,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hSet1,
    locals_get_withValues _ hGetCnt1, locals_get_withValues _ hGetBase1,
    Wasm.wp_ltU_cons, ite_eq_right hNotLt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, hV1, locals_withValues_eq_self hV1,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetCnt1,
    Wasm.wp_add_cons, hAdd2, Wasm.wp_localSet_cons, locals_set?_withValues _ hSet2,
    locals_get_withValues _ hGetNewCap2, locals_get_withValues _ hGetCnt2,
    Wasm.wp_ltU_cons, ite_eq_right hNotLt2]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hV2]
  exact hCont

/-- When `base < UInt32.size` and `UInt32.size ≤ 2 * (base + 1)`, `growCapacityProg` wraps on
either `base + 1` or `2 * (base + 1)` and invokes `oomIdx`, trapping in `bOom`. -/
theorem wp_growCapacity_oom {n : Wasm.Module} {rest : Wasm.Program}
    {st bOom : Wasm.Store Unit} {l l1 l2 : Wasm.Locals}
    {baseIdx cntIdx newCapIdx oomIdx base : Nat}
    (hBaseLt : base < UInt32.size)
    (hOverflow : UInt32.size ≤ 2 * (base + 1))
    (hOomTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n oomIdx st [] {} = .Trap bOom "unreachable")
    (hVal : l.values = [])
    (hGetBase0 : l.get baseIdx = some (.i32 (UInt32.ofNat base)))
    (hSet1 : l.set? cntIdx (.i32 (1 + UInt32.ofNat base)) = some l1)
    (hGetCnt1 : l1.get cntIdx = some (.i32 (1 + UInt32.ofNat base)))
    (hGetBase1 : l1.get baseIdx = some (.i32 (UInt32.ofNat base)))
    (hSet2 : l1.set? newCapIdx (.i32 ((1 + UInt32.ofNat base) + (1 + UInt32.ofNat base))) = some l2)
    (hGetNewCap2 : l2.get newCapIdx = some (.i32 ((1 + UInt32.ofNat base) + (1 + UInt32.ofNat base))))
    (hGetCnt2 : l2.get cntIdx = some (.i32 (1 + UInt32.ofNat base))) :
    Wasm.wp n (growCapacityProg baseIdx cntIdx newCapIdx oomIdx ++ rest)
      (fun c => c = .Trap bOom "unreachable") st l {} := by
  have hU : UInt32.size = 4294967296 := rfl
  have hV1 : l1.values = [] := (locals_set?_values hSet1).trans hVal
  have hV2 : l2.values = [] := (locals_set?_values hSet2).trans hV1
  rw [← locals_withValues_eq_self hVal]
  unfold growCapacityProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hGetBase0,
    Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, locals_set?_withValues _ hSet1,
    locals_get_withValues _ hGetCnt1, locals_get_withValues _ hGetBase1, Wasm.wp_ltU_cons]
  by_cases h1 : UInt32.size ≤ base + 1
  · have hLt1 : (1 : UInt32) + UInt32.ofNat base < UInt32.ofNat base := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hBaseLt]
      change (1 + base) % UInt32.size < base; rw [hU] at *; omega
    rw [ite_eq_left hLt1]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    exact wp_call_trap hOomTrap rfl
  · have hCntLt : base + 1 < UInt32.size := by omega
    have hCntNat : ((1 : UInt32) + UInt32.ofNat base).toNat = base + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hBaseLt]
      change (1 + base) % UInt32.size = base + 1; rw [hU] at *; omega
    have hNotLt1 : ¬ ((1 : UInt32) + UInt32.ofNat base < UInt32.ofNat base) := by
      rw [UInt32.lt_iff_toNat_lt, hCntNat, UInt32.toNat_ofNat_of_lt' hBaseLt]; omega
    rw [ite_eq_right hNotLt1]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, locals_withValues_eq_self hV1,
      Wasm.wp_localGet_cons, locals_get_withValues _ hGetCnt1, Wasm.wp_add_cons,
      Wasm.wp_localSet_cons, locals_set?_withValues _ hSet2,
      locals_get_withValues _ hGetNewCap2, locals_get_withValues _ hGetCnt2,
      Wasm.wp_ltU_cons, hV1]
    have hLt2 : ((1 : UInt32) + UInt32.ofNat base) + ((1 : UInt32) + UInt32.ofNat base) <
        (1 : UInt32) + UInt32.ofNat base := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, hCntNat]; omega
    rw [ite_eq_left hLt2]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    exact wp_call_trap hOomTrap rfl

/-- **Inline Shared/Cold Fallback for `trustedSetCallSiteRewrite` (Returning Path):**
On any shared or persistent array (`HeaderAt b.mem a hdr`, `hdr.refCount ≠ 1`), the inline
`Array.set` call-site rewrite takes the `else` branch and invokes `setIdx` (`setTrustedFn`)
with `[.i32 e0, .i32 val, .i32 idxWord, .i32 a, .i32 e0]`, preserving every non-scratch caller
local and pushing the returned `.i32 res` onto the stack. -/
theorem wp_trustedSetCallSiteProg_shared_ok {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b b' : Wasm.Store Unit} {l : Wasm.Locals}
    {eL aL ipL vL iL cL elL rL decIdx setIdx : Nat}
    {a idxWord val e0 p0 res : UInt32} {hdr : Header}
    (hBounds : ∀ k ∈ [eL, aL, ipL, vL, iL, cL, elL, rL], k < l.params.length + l.locals.length)
    (hNodup : [eL, aL, ipL, vL, iL, cL, elL, rL].Nodup)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hSetCall : Wasm.TerminatesWith {} n setIdx b
      [.i32 e0, .i32 val, .i32 idxWord, .i32 a, .i32 e0]
      (fun next vs => next = b' ∧ vs = [.i32 res]))
    (hCont : ∀ l' : Wasm.Locals,
      l'.params.length = l.params.length →
      l'.locals.length = l.locals.length →
      l'.values = [.i32 res] →
      (∀ j, j ∉ [eL, aL, ipL, vL, iL, cL, elL, rL] → l'.get j = l.get j) →
      Wasm.wp n rest Q b' l' {}) :
    Wasm.wp n (trustedSetCallSiteProg eL aL ipL vL iL cL elL rL decIdx setIdx ++ rest) Q b
      { l with values := [.i32 p0, .i32 val, .i32 idxWord, .i32 a, .i32 e0] } {} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  rcases hNodup with ⟨⟨hne_e_a, hne_e_ip, hne_e_v, _, _, _, hne_e_r⟩,
    ⟨hne_a_ip, hne_a_v, _, _, _, hne_a_r⟩,
    ⟨hne_ip_v, _, _, _, hne_ip_r⟩,
    ⟨_, _, _, hne_v_r⟩, _, _, _, _⟩
  let l0 : Wasm.Locals := { l with values := [] }
  obtain ⟨l1, hS1, hP1, hLoc1, hV1, _, hO1⟩ := locals_set?_step (l := l0) (k := eL) (v := .i32 p0) (hBounds eL (by simp))
  obtain ⟨l2, hS2, hP2, hLoc2, hV2, hG2_v, hO2⟩ := locals_set?_step (l := l1) (k := vL) (v := .i32 val) (by rw [hP1, hLoc1]; exact hBounds vL (by simp))
  obtain ⟨l3, hS3, hP3, hLoc3, hV3, hG3_ip, hO3⟩ := locals_set?_step (l := l2) (k := ipL) (v := .i32 idxWord) (by rw [hP2, hLoc2, hP1, hLoc1]; exact hBounds ipL (by simp))
  obtain ⟨l4, hS4, hP4, hLoc4, hV4, hG4_a, hO4⟩ := locals_set?_step (l := l3) (k := aL) (v := .i32 a) (by rw [hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds aL (by simp))
  obtain ⟨l5, hS5, hP5, hLoc5, hV5, hG5_e, hO5⟩ := locals_set?_step (l := l4) (k := eL) (v := .i32 e0) (by rw [hP4, hLoc4, hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds eL (by simp))
  have h5_len : l5.params.length + l5.locals.length = l.params.length + l.locals.length := by
    rw [hP5, hLoc5, hP4, hLoc4, hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]
  have hG5_a : l5.get aL = some (.i32 a) := by rw [hO5 _ (Ne.symm hne_e_a)]; exact hG4_a
  have hG5_ip : l5.get ipL = some (.i32 idxWord) := by
    rw [hO5 _ (Ne.symm hne_e_ip), hO4 _ (Ne.symm hne_a_ip)]; exact hG3_ip
  have hG5_v : l5.get vL = some (.i32 val) := by
    rw [hO5 _ (Ne.symm hne_e_v), hO4 _ (Ne.symm hne_a_v), hO3 _ (Ne.symm hne_ip_v)]; exact hG2_v
  obtain ⟨l6, hS6, hP6, hLoc6, hV6, hG6_r, hO6⟩ := locals_set?_step (l := l5) (k := rL) (v := .i32 res) (by rw [h5_len]; exact hBounds rL (by simp))
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  change Wasm.wp n _ Q b { l0 with values := _ } {}
  unfold trustedSetCallSiteProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS1, locals_set?_withValues _ hS2,
    locals_set?_withValues _ hS3, locals_set?_withValues _ hS4, locals_set?_withValues _ hS5,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_a]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_e, locals_get_withValues _ hG5_a,
    locals_get_withValues _ hG5_ip, locals_get_withValues _ hG5_v]
  refine Wasm.wp_call_tw hSetCall ?_
  rintro b1' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, locals_set?_withValues _ hS6, Wasm.wp_nil,
    locals_get_withValues _ hG6_r]
  refine hCont { l6 with values := [.i32 res] } ?_ ?_ rfl ?_
  · dsimp only; rw [hP6, hP5, hP4, hP3, hP2, hP1]
  · dsimp only; rw [hLoc6, hLoc5, hLoc4, hLoc3, hLoc2, hLoc1]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rcases hj with ⟨hje, hja, hjip, hjv, _, _, _, hjr⟩
    change l6.get j = l.get j
    rw [hO6 _ hjr, hO5 _ hje, hO4 _ hja, hO3 _ hjip, hO2 _ hjv, hO1 _ hje]
    rfl

/-- **Inline Shared/Cold Fallback for `trustedSetCallSiteRewrite` (OOM Trap Path):**
On any shared or persistent array (`hdr.refCount ≠ 1`), if the cold `setTrustedFn` call traps
(e.g. marked OOM), the inline call-site rewrite propagates the exact trap store `bOom`. -/
theorem wp_trustedSetCallSiteProg_shared_oom {n : Wasm.Module} {rest : Wasm.Program}
    {b bOom : Wasm.Store Unit} {l : Wasm.Locals}
    {eL aL ipL vL iL cL elL rL decIdx setIdx : Nat}
    {a idxWord val e0 p0 : UInt32} {hdr : Header}
    (hBounds : ∀ k ∈ [eL, aL, ipL, vL, iL, cL, elL, rL], k < l.params.length + l.locals.length)
    (hNodup : [eL, aL, ipL, vL, iL, cL, elL, rL].Nodup)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hSetTrap : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n setIdx b [.i32 e0, .i32 val, .i32 idxWord, .i32 a, .i32 e0] {} =
        .Trap bOom "unreachable") :
    Wasm.wp n (trustedSetCallSiteProg eL aL ipL vL iL cL elL rL decIdx setIdx ++ rest)
      (fun c => c = .Trap bOom "unreachable") b
      { l with values := [.i32 p0, .i32 val, .i32 idxWord, .i32 a, .i32 e0] } {} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  rcases hNodup with ⟨⟨hne_e_a, hne_e_ip, hne_e_v, _, _, _, _⟩,
    ⟨hne_a_ip, hne_a_v, _, _, _, _⟩,
    ⟨hne_ip_v, _, _, _, _⟩, _, _, _, _, _⟩
  let l0 : Wasm.Locals := { l with values := [] }
  obtain ⟨l1, hS1, hP1, hLoc1, _, _, hO1⟩ := locals_set?_step (l := l0) (k := eL) (v := .i32 p0) (hBounds eL (by simp))
  obtain ⟨l2, hS2, hP2, hLoc2, _, hG2_v, hO2⟩ := locals_set?_step (l := l1) (k := vL) (v := .i32 val) (by rw [hP1, hLoc1]; exact hBounds vL (by simp))
  obtain ⟨l3, hS3, hP3, hLoc3, _, hG3_ip, hO3⟩ := locals_set?_step (l := l2) (k := ipL) (v := .i32 idxWord) (by rw [hP2, hLoc2, hP1, hLoc1]; exact hBounds ipL (by simp))
  obtain ⟨l4, hS4, hP4, hLoc4, _, hG4_a, hO4⟩ := locals_set?_step (l := l3) (k := aL) (v := .i32 a) (by rw [hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds aL (by simp))
  obtain ⟨l5, hS5, _, _, _, hG5_e, hO5⟩ := locals_set?_step (l := l4) (k := eL) (v := .i32 e0) (by rw [hP4, hLoc4, hP3, hLoc3, hP2, hLoc2, hP1, hLoc1]; exact hBounds eL (by simp))
  have hG5_a : l5.get aL = some (.i32 a) := by rw [hO5 _ (Ne.symm hne_e_a)]; exact hG4_a
  have hG5_ip : l5.get ipL = some (.i32 idxWord) := by
    rw [hO5 _ (Ne.symm hne_e_ip), hO4 _ (Ne.symm hne_a_ip)]; exact hG3_ip
  have hG5_v : l5.get vL = some (.i32 val) := by
    rw [hO5 _ (Ne.symm hne_e_v), hO4 _ (Ne.symm hne_a_v), hO3 _ (Ne.symm hne_ip_v)]; exact hG2_v
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  change Wasm.wp n _ _ b { l0 with values := _ } {}
  unfold trustedSetCallSiteProg
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localSet_cons, locals_set?_withValues _ hS1, locals_set?_withValues _ hS2,
    locals_set?_withValues _ hS3, locals_set?_withValues _ hS4, locals_set?_withValues _ hS5,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_a]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, locals_get_withValues _ hG5_e, locals_get_withValues _ hG5_a,
    locals_get_withValues _ hG5_ip, locals_get_withValues _ hG5_v]
  exact wp_call_trap hSetTrap rfl

/-- Store transition performed by `consumeSharedArrayProg`:
no-op on persistent or sticky-RC arrays, and decrements `headerRefCountOffset` by 1
on ordinary shared arrays (`1 < hdr.refCount ≤ stickyRefCountThresholdU32`). -/
def consumeSharedStore (st : Wasm.Store Unit) (a : UInt32) (hdr : Header) : Wasm.Store Unit :=
  if hdr.flags &&& persistentFlag = persistentFlag then st
  else if stickyRefCountThresholdU32 < hdr.refCount then st
  else { st with mem := st.mem.write32 (a + UInt32.ofNat headerRefCountOffset) (hdr.refCount - 1) }

theorem consumeSharedStore_pages (st : Wasm.Store Unit) (a : UInt32) (hdr : Header) :
    (consumeSharedStore st a hdr).mem.pages = st.mem.pages := by
  unfold consumeSharedStore
  split <;> [rfl; (split <;> rfl)]

theorem consumeSharedStore_bytes_outside (st : Wasm.Store Unit) (a : UInt32) (hdr : Header) {x : Nat}
    (hFit : a.toNat + headerBytes ≤ UInt32.size)
    (hOut : x < a.toNat + headerRefCountOffset ∨ a.toNat + headerRefCountOffset + 4 ≤ x) :
    (consumeSharedStore st a hdr).mem.bytes x = st.mem.bytes x := by
  unfold consumeSharedStore
  split
  · rfl
  · split
    · rfl
    · have hAddr : (a + UInt32.ofNat headerRefCountOffset).toNat = a.toNat + headerRefCountOffset := by
        have hH : headerBytes = 32 := rfl
        have hO : headerRefCountOffset = 8 := rfl
        have hU : UInt32.size = 4294967296 := rfl
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact mem_write32_byte_outside (by rw [hAddr]; exact hOut)

/-- Unified WP rule for `consumeSharedArrayProg` covering persistent, sticky, and ordinary shared
arrays (`hdr.flags &&& persistentFlag = persistentFlag ∨ 1 < hdr.refCount`). -/
theorem wp_consumeSharedArray {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {l l1 : Wasm.Locals}
    {arrIdx inAddrIdx rcIdx : Nat} {a : UInt32} {hdr : Header}
    (hVal : l.values = [])
    (hHdr : HeaderAt st.mem a hdr)
    (hGetArr : l.get arrIdx = some (.i32 a))
    (hGetIn0 : l.get inAddrIdx = some (.i32 a))
    (hSetRc : l.set? rcIdx (.i32 hdr.refCount) = some l1)
    (hGetRc1 : l1.get rcIdx = some (.i32 hdr.refCount))
    (hGetIn1 : l1.get inAddrIdx = some (.i32 a))
    (hValid : hdr.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdr.refCount)
    (hCont : ∀ lOut, (lOut = l ∨ lOut = l1) →
      Wasm.wp n rest Q (consumeSharedStore st a hdr) lOut {}) :
    Wasm.wp n (consumeSharedArrayProg arrIdx inAddrIdx rcIdx ++ rest) Q st l {} := by
  by_cases hPers : hdr.flags &&& persistentFlag = persistentFlag
  · refine wp_consumeSharedArray_persistent hVal hHdr hGetArr hPers ?_
    simpa [consumeSharedStore, hPers] using hCont l (Or.inl rfl)
  · have hShared : (1 : UInt32) < hdr.refCount := hValid.resolve_left hPers
    refine wp_consumeSharedArray_shared hVal hHdr hGetArr hGetIn0 hSetRc hGetRc1 hGetIn1 hPers hShared ?_
    simpa [consumeSharedStore, hPers] using hCont l1 (Or.inr rfl)

theorem u32_cursor_init (p : UInt32) :
    UInt32.ofNat headerBytes + p = p + UInt32.ofNat headerBytes + UInt32.ofNat (4 * 0) := by
  rw [UInt32.add_comm, show UInt32.ofNat (4 * 0) = 0 from rfl, UInt32.add_zero]

theorem u32_cursor_step (p : UInt32) (k : Nat) :
    UInt32.ofNat objectSlotBytes + (p + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)) =
      p + UInt32.ofNat headerBytes + UInt32.ofNat (4 * (k + 1)) := by
  have hO : objectSlotBytes = 4 := rfl
  rw [hO, UInt32.add_comm (UInt32.ofNat 4), UInt32.add_assoc, ← UInt32.ofNat_add,
    show 4 * k + 4 = 4 * (k + 1) by omega]

private theorem u32_cursor_step_simp (p : UInt32) (k : Nat) :
    4 + (p + UInt32.ofNat headerBytes + 4 * UInt32.ofNat k) =
      p + UInt32.ofNat headerBytes + 4 * (UInt32.ofNat k + 1) := by
  rw [UInt32.mul_add, UInt32.mul_one, UInt32.add_comm 4, UInt32.add_assoc,
    UInt32.add_comm (4 * UInt32.ofNat k) 4]

theorem u32_one_add_ofNat (k : Nat) :
    (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
  change UInt32.ofNat 1 + UInt32.ofNat k = _
  rw [← UInt32.ofNat_add]; congr 1; omega

theorem arraySlotAddr_ofNat_eq (dst : UInt32) (sz : Nat) :
    dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * sz) =
      arraySlotAddr dst (UInt32.ofNat sz) := by
  rw [arraySlotAddr_eq, show (4 : UInt32) = UInt32.ofNat 4 from rfl, ← UInt32.ofNat_mul]

end ReusableSubprograms

/-! ## Section 2: Complete Shared-Array, Big-Nat, & Grow Wasm Execution Refinements -/

section ExecutionRefinements

/-! ### 2A. `Array.emptyWithCapacity` & `Array.mkEmpty` on Arbitrary Heap `Nat` (`> maxImmediatePayload`) -/

private theorem emptyWrapper_runs_bigNat_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {decl : Name} {idx allocEmptyIdx oomIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a erasedW : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (_hDecl : decl = ``Array.emptyWithCapacity ∨ decl = ``Array.mkEmpty)
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm
      (if decl == ``Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hBase : heapBase ≤ a.toNat)
    (hAlign : a.toNat % 8 = 0)
    (hLive : (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) ∨
      (hdr.flags = persistentFlag + liveFlag ∧ hdr.refCount = 0))
    (hKind : hdr.kind = .natural)
    (hAux0 : hdr.aux0 = bigNaturalMarker)
    (hAux3 : hdr.aux3 = 0)
    (hLimbsPos : hdr.aux1 ≠ 0)
    (hOneLimb : hdr.aux1 = 1 →
      hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) ∧
      a.toNat + headerBytes + naturalLimbBytes ≤ b.mem.pages * wasmPageBytes ∧
      (b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = 0 →
        UInt32.ofNat maxImmediatePayload < b.mem.read32 (a + UInt32.ofNat headerBytes) ∧
        ∃ N, ∀ fuel ≥ N,
          Wasm.run fuel n allocEmptyIdx b [.i32 (b.mem.read32 (a + UInt32.ofNat headerBytes))] {} =
            .Trap (setFrontierStore b g oomFrontierMark) "unreachable")) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 erasedW] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hBodyEq : ∀ (fn : Fir.Wasm.Function),
      (fn = emptyWithCapacityFn ∨ fn = mkEmptyFn) →
      FirTalos.function sm fn = .ok gf →
      gf.body = [
        .localGet 1, .const 1, .and,
        .iff 0 0 [.localGet 1, .const 1, .shrU, .localSet 2] [
          .localGet 1, .const (UInt32.ofNat heapBase), .ltU, .const 0, .eq,
          .iff 0 0 [] [.unreachable],
          .localGet 1, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .const 0, .eq,
          .iff 0 0 [] [.unreachable],
          .localGet 1, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
          .iff 0 0
            [.localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq,
             .iff 0 0 [.unreachable] []]
            [.localGet 1, .load32 (UInt32.ofNat headerFlagsOffset),
             .const (persistentFlag + liveFlag), .eq, .iff 0 0 [] [.unreachable],
             .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset),
             .iff 0 0 [.unreachable] []],
          .localGet 1, .load32 (UInt32.ofNat headerKindOffset),
          .const ObjectKind.natural.code, .eq, .iff 0 0 [] [.unreachable],
          .localGet 1, .load32 (UInt32.ofNat headerAux0Offset),
          .const bigNaturalMarker, .eq, .iff 0 0 [] [.unreachable],
          .localGet 1, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .const 0, .eq,
          .iff 0 0 [.unreachable] [],
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
          .iff 0 0
            [.localGet 1, .load32 (UInt32.ofNat headerAllocationBytesOffset),
             .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
             .iff 0 0 [] [.unreachable],
             .localGet 1, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
             .iff 0 0
               [.const (UInt32.ofNat maxImmediatePayload),
                .localGet 1, .load32 (UInt32.ofNat headerBytes), .ltU,
                .iff 0 0 [] [.unreachable],
                .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 2]
               [.call oomIdx]]
            [.call oomIdx]],
        .localGet 2, .call allocEmptyIdx, .ret] ++ FirTalos.functionTerminal sm fn ∧
      gf.numParams = 2 ∧ gf.locals = [.i32] := by
    intro fn hFn hA
    have hSig := FirTalos.Correctness.function_preserves_signature hA
    rcases hFn with rfl | rfl
    · refine ⟨adaptedArr_body_of_map [
          (ResidentAllocator.oomTrapName, oomIdx),
          (ResidentArray.allocateEmptyName, allocEmptyIdx)] hA
          (by simp [hOomCall, hAECall]) rfl,
        by simp [Wasm.Function.numParams, hSig.1]; rfl,
        by rw [hSig.2.1]; rfl⟩
    · refine ⟨adaptedArr_body_of_map [
          (ResidentAllocator.oomTrapName, oomIdx),
          (ResidentArray.allocateEmptyName, allocEmptyIdx)] hA
          (by simp [hOomCall, hAECall]) rfl,
        by simp [Wasm.Function.numParams, hSig.1]; rfl,
        by rw [hSig.2.1]; rfl⟩
  have hFnChoice : (if decl == ``Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) =
        emptyWithCapacityFn ∨
      (if decl == ``Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn) = mkEmptyFn := by
    split <;> simp
  obtain ⟨hBody, hNP, hLoc⟩ := hBodyEq _ hFnChoice hAdapt
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  have hAnd1 : (1 : UInt32) &&& a = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by rfl, Nat.and_comm, Nat.and_one_is_mod]
    change a.toNat % 2 = 0; omega
  have hNotLtBase : ¬ (a < UInt32.ofNat heapBase) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide)]; omega
  have hAnd7 : UInt32.ofNat (target.heapAlignment - 1) &&& a = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, show (UInt32.ofNat (target.heapAlignment - 1)).toNat = 7 by decide,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod a.toNat 3]
    change a.toNat % 8 = 0; exact hAlign
  have hW0 : hdr.words[0]? = some hdr.kind.code := rfl
  have hW1 : hdr.words[1]? = some hdr.flags := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hW3 : hdr.words[3]? = some hdr.allocationBytes := rfl
  have hW4 : hdr.words[4]? = some hdr.aux0 := rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW7 : hdr.words[7]? = some hdr.aux3 := rfl
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 a, Wasm.Value.i32 erasedW] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 erasedW, Wasm.Value.i32 a],
        locals := [Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, hAnd1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLtBase, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_and_cons, hAnd7, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine wp_load_hdr (i := 1) hHdr hW1 ?_
  have hAfterLive : ∀ (QCont : Wasm.Assertion Unit),
      (∀ s' : Wasm.Locals,
        s'.get 2 = some (.i32 (b.mem.read32 (a + UInt32.ofNat headerBytes))) →
        (∃ N, ∀ fuel ≥ N,
          Wasm.run fuel n allocEmptyIdx b [.i32 (b.mem.read32 (a + UInt32.ofNat headerBytes))] {} =
            .Trap (setFrontierStore b g oomFrontierMark) "unreachable") →
        QCont (.Fallthrough b s')) →
      QCont (.Trap (setFrontierStore b g oomFrontierMark) "unreachable") →
      Wasm.wp n
        [.localGet 1, .load32 (UInt32.ofNat headerKindOffset),
          .const ObjectKind.natural.code, .eq, .iff 0 0 [] [.unreachable],
          .localGet 1, .load32 (UInt32.ofNat headerAux0Offset),
          .const bigNaturalMarker, .eq, .iff 0 0 [] [.unreachable],
          .localGet 1, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .const 0, .eq,
          .iff 0 0 [.unreachable] [],
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
          .iff 0 0
            [.localGet 1, .load32 (UInt32.ofNat headerAllocationBytesOffset),
             .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
             .iff 0 0 [] [.unreachable],
             .localGet 1, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
             .iff 0 0
               [.const (UInt32.ofNat maxImmediatePayload),
                .localGet 1, .load32 (UInt32.ofNat headerBytes), .ltU,
                .iff 0 0 [] [.unreachable],
                .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 2]
               [.call oomIdx]]
            [.call oomIdx]]
        QCont b { params := [.i32 erasedW, .i32 a], locals := [.i32 0], values := [] } {} := by
    intro QCont hFall hTrapQ
    rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 0) hHdr hW0 ?_
    simp only [hKind, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 4) hHdr hW4 ?_
    simp only [hAux0, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 7) hHdr hW7 ?_
    rw [hAux3]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 5) hHdr hW5 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hLimbsPos]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 5) hHdr hW5 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
    by_cases h1 : hdr.aux1 = 1
    · rw [h1]; simp only [↓reduceIte]
      obtain ⟨hAllocEq, hLimbBound, hHiZero⟩ := hOneLimb h1
      have hInLo : ¬ (a.toNat + (UInt32.ofNat headerBytes).toNat + 4 > b.mem.pages * 65536) := by
        have hH : headerBytes = 32 := rfl; have hN : naturalLimbBytes = 8 := rfl
        have hO : (UInt32.ofNat headerBytes).toNat = 32 := by decide
        unfold wasmPageBytes at hLimbBound; omega
      have hInHi : ¬ (a.toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 > b.mem.pages * 65536) := by
        have hH : headerBytes = 32 := rfl; have hN : naturalLimbBytes = 8 := rfl
        have hO : (UInt32.ofNat (headerBytes + 4)).toNat = 36 := by decide
        unfold wasmPageBytes at hLimbBound; omega
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      refine wp_load_hdr (i := 3) hHdr hW3 ?_
      simp only [hAllocEq, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
      simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_load32_cons, ite_eq_right hInHi, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      by_cases hHi0 : b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = 0
      · rw [hHi0]; simp only [↓reduceIte]
        obtain ⟨hLoGt, hAEOom⟩ := hHiZero hHi0
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_const_cons, Wasm.wp_localGet_cons]
        simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
          List.getElem?_cons_succ, List.getElem?_cons_zero,
          Wasm.wp_load32_cons, ite_eq_right hInLo, Wasm.wp_ltU_cons, ite_eq_left hLoGt]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
        simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
        simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
          List.getElem?_cons_succ, List.getElem?_cons_zero,
          Wasm.wp_load32_cons, ite_eq_right hInLo, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          show ¬ (2 < 2) by decide, show 2 < 2 + 1 by decide, show 2 - 2 = 0 by decide,
          List.set_cons_zero]
        rw [Wasm.wp_nil]; dsimp only
        rw [Wasm.wp_nil]; dsimp only
        rw [Wasm.wp_nil]
        exact hFall _ rfl hAEOom
      · rw [ite_eq_right hHi0]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        exact wp_call_trap hOomTrap hTrapQ
    · rw [ite_eq_right h1]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      exact wp_call_trap hOomTrap hTrapQ
  have hApplyAfter : ∀ (QCont : Wasm.Assertion Unit),
      (∀ st' s',
        QCont (.Fallthrough st' s') ↔
          Wasm.wp n (.localGet 2 :: .call allocEmptyIdx :: .ret ::
            FirTalos.functionTerminal sm
              (if decl == ``Array.emptyWithCapacity then emptyWithCapacityFn else mkEmptyFn))
            (fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
            st' { params := s'.params, locals := s'.locals, values := [] } {}) →
      QCont (.Trap (setFrontierStore b g oomFrontierMark) "unreachable") →
      Wasm.wp n
        [.localGet 1, .load32 (UInt32.ofNat headerKindOffset),
          .const ObjectKind.natural.code, .eq, .iff 0 0 [] [.unreachable],
          .localGet 1, .load32 (UInt32.ofNat headerAux0Offset),
          .const bigNaturalMarker, .eq, .iff 0 0 [] [.unreachable],
          .localGet 1, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .const 0, .eq,
          .iff 0 0 [.unreachable] [],
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
          .iff 0 0
            [.localGet 1, .load32 (UInt32.ofNat headerAllocationBytesOffset),
             .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
             .iff 0 0 [] [.unreachable],
             .localGet 1, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
             .iff 0 0
               [.const (UInt32.ofNat maxImmediatePayload),
                .localGet 1, .load32 (UInt32.ofNat headerBytes), .ltU,
                .iff 0 0 [] [.unreachable],
                .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 2]
               [.call oomIdx]]
            [.call oomIdx]]
        QCont b { params := [.i32 erasedW, .i32 a], locals := [.i32 0], values := [] } {} := by
    intro QCont hFallIff hTrapQ
    refine hAfterLive QCont (fun s' hG2 hAEOom => (hFallIff b s').mpr ?_) hTrapQ
    rw [Wasm.wp_localGet_cons, locals_get_withValues _ hG2]
    exact wp_call_trap hAEOom rfl
  rcases hLive with ⟨hF, hRcNz⟩ | ⟨hF, hRc0⟩
  · simp only [hF, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 2) hHdr hW2 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hRcNz]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    rw [Wasm.wp_nil]; dsimp only
    exact hApplyAfter _ (fun _ _ => by simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]) rfl
  · have hNeLive : persistentFlag + liveFlag ≠ liveFlag := by decide
    simp only [hF, Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNeLive]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 1) hHdr hW1 ?_
    simp only [hF, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]; rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_load_hdr (i := 2) hHdr hW2 ?_
    rw [hRc0]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    rw [Wasm.wp_nil]; dsimp only
    exact hApplyAfter _ (fun _ _ => by simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]) rfl

/-- For ANY valid heap `Nat` (`> maxImmediatePayload`, whether 1-limb or multi-limb),
`Array.emptyWithCapacity` deterministically traps with marked OOM (`setFrontierStore b g oomFrontierMark`). -/
theorem emptyWithCapacity_runs_bigNat_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocEmptyIdx oomIdx allocIdx g : Nat} {gf gAE gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a erasedW : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm emptyWithCapacityFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hBase : heapBase ≤ a.toNat)
    (hAlign : a.toNat % 8 = 0)
    (hLive : (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) ∨
      (hdr.flags = persistentFlag + liveFlag ∧ hdr.refCount = 0))
    (hKind : hdr.kind = .natural)
    (hAux0 : hdr.aux0 = bigNaturalMarker)
    (hAux3 : hdr.aux3 = 0)
    (hLimbsPos : hdr.aux1 ≠ 0)
    (hOneLimb : hdr.aux1 = 1 →
      hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) ∧
      a.toNat + headerBytes + naturalLimbBytes ≤ b.mem.pages * wasmPageBytes ∧
      (b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = 0 →
        UInt32.ofNat maxImmediatePayload < b.mem.read32 (a + UInt32.ofNat headerBytes))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 erasedW] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  refine emptyWrapper_runs_bigNat_oom (decl := ``Array.emptyWithCapacity) (Or.inl rfl)
    hClosed hOomCall hAECall hAdapt hFound hOomAdapt hOomFound hGlobal
    hHdr hBase hAlign hLive hKind hAux0 hAux3 hLimbsPos fun h1 => ?_
  obtain ⟨hAB, hLB, hLo⟩ := hOneLimb h1
  refine ⟨hAB, hLB, fun hHi0 => ?_⟩
  have hGt := hLo hHi0
  refine ⟨hGt, ?_⟩
  set lo := b.mem.read32 (a + UInt32.ofNat headerBytes)
  have hLoEq : UInt32.ofNat lo.toNat = lo := UInt32.ofNat_toNat
  have hLoGtNat : maxImmediatePayload < lo.toNat := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide)] at hGt
    exact hGt
  have hOverflow : UInt32.size ≤ arrayAllocBytes lo.toNat := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    change 4294967296 ≤ (32 + 4 * lo.toNat + 7) / 8 * 8
    omega
  simpa [hLoEq] using allocateEmpty_runs_oom_overflow (tail := []) hClosed hOomCall hAllocCall
    hAEAdapt hAEFound hOomAdapt hOomFound hGlobal lo.toNat_lt hOverflow

/-- For ANY valid heap `Nat` (`> maxImmediatePayload`, whether 1-limb or multi-limb),
`Array.mkEmpty` deterministically traps with marked OOM (`setFrontierStore b g oomFrontierMark`). -/
theorem mkEmpty_runs_bigNat_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocEmptyIdx oomIdx allocIdx g : Nat} {gf gAE gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a erasedW : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm mkEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hBase : heapBase ≤ a.toNat)
    (hAlign : a.toNat % 8 = 0)
    (hLive : (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) ∨
      (hdr.flags = persistentFlag + liveFlag ∧ hdr.refCount = 0))
    (hKind : hdr.kind = .natural)
    (hAux0 : hdr.aux0 = bigNaturalMarker)
    (hAux3 : hdr.aux3 = 0)
    (hLimbsPos : hdr.aux1 ≠ 0)
    (hOneLimb : hdr.aux1 = 1 →
      hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) ∧
      a.toNat + headerBytes + naturalLimbBytes ≤ b.mem.pages * wasmPageBytes ∧
      (b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = 0 →
        UInt32.ofNat maxImmediatePayload < b.mem.read32 (a + UInt32.ofNat headerBytes))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 erasedW] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  refine emptyWrapper_runs_bigNat_oom (decl := ``Array.mkEmpty) (Or.inr rfl)
    hClosed hOomCall hAECall hAdapt hFound hOomAdapt hOomFound hGlobal
    hHdr hBase hAlign hLive hKind hAux0 hAux3 hLimbsPos fun h1 => ?_
  obtain ⟨hAB, hLB, hLo⟩ := hOneLimb h1
  refine ⟨hAB, hLB, fun hHi0 => ?_⟩
  have hGt := hLo hHi0
  refine ⟨hGt, ?_⟩
  set lo := b.mem.read32 (a + UInt32.ofNat headerBytes)
  have hLoEq : UInt32.ofNat lo.toNat = lo := UInt32.ofNat_toNat
  have hLoGtNat : maxImmediatePayload < lo.toNat := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide)] at hGt
    exact hGt
  have hOverflow : UInt32.size ≤ arrayAllocBytes lo.toNat := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    change 4294967296 ≤ (32 + 4 * lo.toNat + 7) / 8 * 8
    omega
  simpa [hLoEq] using allocateEmpty_runs_oom_overflow (tail := []) hClosed hOomCall hAllocCall
    hAEAdapt hAEFound hOomAdapt hOomFound hGlobal lo.toNat_lt hOverflow

/-! ### 2B. `Array.swap` (`swapTrustedFn`) Shared Copy Path (Return + Marked OOM) -/

private theorem swapTrusted_body_shared {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {oomIdx allocIdx incIdx swapElemIdx : Nat}
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hSwapCall : FirTalos.callIndex? sm (.declaration ResidentArray.swapElementsName) = some swapElemIdx)
    (hAdapt : FirTalos.function sm swapTrustedFn = .ok gf) :
    ∃ exclProg,
      gf.body =
        ([.localGet 1, .extendUI32, .wrapI64, .localSet 8,
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 7,
          .localGet 2, .const 1, .shrU, .localSet 12,
          .localGet 3, .const 1, .shrU, .localSet 13,
          .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 10,
          .localGet 10] ++
         (.iff 0 0 exclProg [] ::
          ([.localGet 7, .localSet 9] ++
           allocationBytesProg 9 14 17 oomIdx ++
           [.localGet 17, .call allocIdx, .localSet 6] ++
           initArrayHeaderProg 6 14 17 [.localGet 7] [.localGet 9] ++
           copyElementsRetainProg 1 6 7 14 15 16 20 incIdx ++
           consumeSharedArrayProg 1 8 11 ++
           [.localGet 6, .localGet 12, .localGet 13, .call swapElemIdx] ++
           retypeAddressValueProg 6 18 19 ++ [.ret]))) ++
        FirTalos.functionTerminal sm swapTrustedFn := by
  have hSplit : swapTrustedFn.body =
      swapTrustedFn.body.take 21 ++
        (.ifElse
          (match swapTrustedFn.body[21]? with | some (Fir.Wasm.Instruction.ifElse t _) => t | _ => [])
          [] ::
          swapTrustedFn.body.drop 22) := rfl
  obtain ⟨thenP, hB⟩ := adaptedArr_body_skip_ifElse3 (k1 := 37) (k2 := 41) [
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentAllocator.allocateName, allocIdx),
    (ResidentReferenceCount.incrementOnceName, incIdx),
    (ResidentArray.swapElementsName, swapElemIdx)] hAdapt hSplit
    (by simp [hOomCall, hAllocCall, hIncCall, hSwapCall])
    (preP := [.localGet 1, .extendUI32, .wrapI64, .localSet 8,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 7,
      .localGet 2, .const 1, .shrU, .localSet 12,
      .localGet 3, .const 1, .shrU, .localSet 13,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 10,
      .localGet 10])
    (p1 := [.localGet 7, .localSet 9] ++ allocationBytesProg 9 14 17 oomIdx ++
      [.localGet 17, .call allocIdx, .localSet 6])
    (p2 := initArrayHeaderProg 6 14 17 [.localGet 7] [.localGet 9])
    (p3 := copyElementsRetainProg 1 6 7 14 15 16 20 incIdx ++
      consumeSharedArrayProg 1 8 11 ++
      [.localGet 6, .localGet 12, .localGet 13, .call swapElemIdx] ++
      retypeAddressValueProg 6 18 19 ++ [.ret]) rfl rfl rfl rfl
  exact ⟨thenP, by simpa [List.append_assoc] using hB⟩

/-- Shared/persistent (`hdr.refCount ≠ 1`) execution refinement for `swapTrustedFn`
(`fir_ext_Array_swap`): allocates a fresh block `dst` of `arrayAllocBytes sz`, initializes the
array header `(sz, sz)`, retains and copies all `sz` elements via `wp_copyElements_retain`,
consumes the input array's shared reference via `consumeSharedArray`, swaps slots `i` and `j`
in `dst` via `swapElementsFn`, restores scratch word 0, and returns `dst`. -/
theorem swapTrusted_runs_shared_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx swapElemIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a dst : UInt32} {hdr : Header}
    {i j : Nat} {hi : i ≤ maxImmediatePayload} {hj : j ≤ maxImmediatePayload}
    {e0 p1 p2 : UInt32} {tail : List Wasm.Value}
    {Inv : Nat → Wasm.Store Unit → Prop} {Post : Wasm.Store Unit → Prop}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hSwapCall : FirTalos.callIndex? sm (.declaration ResidentArray.swapElementsName) = some swapElemIdx)
    (hAdapt : FirTalos.function sm swapTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes hdr.aux1.toNat) dst)
    (hInv0 : Inv 0 { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code ResidentArray.arrayMarker
          hdr.aux1 hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)))
        dst hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)) )})
    (hIncStep : ∀ k s, k < hdr.aux1.toNat → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      ∃ s1,
        Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
        dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem })
    (hAfterCopy : ∀ sFin, Inv hdr.aux1.toNat sFin →
      ∃ hdrA bPost,
        HeaderAt sFin.mem a hdrA ∧
        (hdrA.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdrA.refCount) ∧
        Wasm.TerminatesWith {} n swapElemIdx (consumeSharedStore sFin a hdrA)
          [.i32 (UInt32.ofNat j), .i32 (UInt32.ofNat i), .i32 dst]
          (fun next vs => next = bPost ∧ vs = []) ∧
        0 < bPost.mem.pages ∧ Post bPost) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 p2, .i32 p1,
        .i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
        .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
        .i32 a, .i32 e0] ++ tail)
      (fun st' out => Post st' ∧ out = .i32 dst :: tail) := by
  obtain ⟨exclProg, hBody⟩ := swapTrusted_body_shared hOomCall hAllocCall hIncCall hSwapCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set sz := hdr.aux1.toNat
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  have hSzLt : sz < UInt32.size := hdr.aux1.toNat_lt
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      (([Wasm.Value.i32 p2, Wasm.Value.i32 p1,
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
         Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          Wasm.Value.i32 p1, Wasm.Value.i32 p2],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide, show 8 - 6 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    encodeImmediate_shr1 hi, encodeImmediate_shr1 hj, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show 2 < 6 by decide, show 3 < 6 by decide,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide, show 7 - 6 = 1 by decide,
    show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide, show 12 - 6 = 6 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, show 13 - 6 = 7 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, show 10 - 6 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide, show 7 - 6 = 1 by decide,
    show ¬ (9 < 6) by decide, show 9 < 6 + 16 by decide, show 9 - 6 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  rw [← hSzEq]
  let mkLoc : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Wasm.Locals :=
    fun addrW rcW cntW srcW dstW bytesW elW _ =>
      { params := [.i32 e0, .i32 a,
          .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          .i32 p1, .i32 p2],
        locals := [.i32 addrW, .i32 (UInt32.ofNat sz), .i32 a, .i32 (UInt32.ofNat sz), .i32 0,
          .i32 rcW, .i32 (UInt32.ofNat i), .i32 (UInt32.ofNat j), .i32 cntW, .i32 srcW, .i32 dstW,
          .i32 bytesW, .i32 0, .i32 0, .i32 elW, .i32 0],
        values := [] }
  change Wasm.wp n (allocationBytesProg 9 14 17 oomIdx ++ _) _ b (mkLoc 0 0 0 0 0 0 0 0) {}
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (l1 := mkLoc 0 0 0 0 0 (UInt32.ofNat (2 * sz)) 0 0)
    (l2 := mkLoc 0 0 (UInt32.ofNat (2 * sz)) 0 0 (UInt32.ofNat (2 * sz)) 0 0)
    (l3 := mkLoc 0 0 (UInt32.ofNat (2 * sz)) 0 0 (UInt32.ofNat (4 * sz)) 0 0)
    (l4 := mkLoc 0 0 (UInt32.ofNat (4 * sz)) 0 0 (UInt32.ofNat (4 * sz)) 0 0)
    (l5 := mkLoc 0 0 (UInt32.ofNat (4 * sz)) 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0 0)
    (l6 := mkLoc 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0 0)
    (l7 := mkLoc 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0 0 (UInt32.ofNat (4 * sz + headerBytes + 4)) 0 0) ?_
  intro lOut hLOut _
  have hOutShape : ∃ cntW, lOut = mkLoc 0 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes sz)) 0 0 := by
    have hDef : arrayAllocBytes sz = (32 + 4 * sz + 7) / 8 * 8 := rfl
    have hB : headerBytes = 32 := rfl
    split at hLOut
    · next hM0 =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * sz), by
        have hEq : 4 * sz + headerBytes = arrayAllocBytes sz := by rw [hDef, hB]; rw [hB] at hM0; omega
        rw [hEq]⟩
    · next hMNz =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * sz + headerBytes), by
        have hEq : 4 * sz + headerBytes + 4 = arrayAllocBytes sz := by rw [hDef, hB]; rw [hB] at hMNz; omega
        rw [hEq]⟩
  obtain ⟨cntW, rfl⟩ := hOutShape
  simp only [Wasm.wp_localGet_cons, mkLoc, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (17 < 6) by decide, show 17 - 6 = 11 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hAllocRun.run ?_
  rintro b1' _ ⟨hEq1, rfl⟩; subst b1'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (6 < 6) by decide, show 6 < 6 + 16 by decide, show 6 - 6 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  have hExtentNat : (UInt32.ofNat (arrayAllocBytes sz)).toNat = arrayAllocBytes sz :=
    UInt32.toNat_ofNat_of_lt' hFits
  have hDstIn : dst.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
    exact Nat.le_trans
      (Nat.add_le_add_left (arrayAllocBytes_least sz) dst.toNat)
      hAllocRun.extentInMemory
  change Wasm.wp n (initArrayHeaderProg 6 14 17 [.localGet 7] [.localGet 9] ++ _) _ b1
    (mkLoc dst 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes sz)) 0 0) {}
  let lAlloc : Wasm.Locals := mkLoc dst 0 cntW 0 0
    (UInt32.ofNat (arrayAllocBytes sz)) 0 0
  let lStart : Wasm.Locals := mkLoc dst 0
    (UInt32.ofNat (headerBytes + 4 * sz)) 0 0
    (UInt32.ofNat (arrayAllocBytes sz)) 0 0
  let lTail : Wasm.Locals := mkLoc dst 0
    (UInt32.ofNat (arrayAllocBytes sz)) 0 0
    (UInt32.ofNat (arrayAllocBytes sz)) 0 0
  let bHdrWords : Wasm.Store Unit := { b1 with mem :=
    (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code ResidentArray.arrayMarker
      (UInt32.ofNat sz) (UInt32.ofNat sz) (UInt32.ofNat (arrayAllocBytes sz))) }
  let bHdr : Wasm.Store Unit := { bHdrWords with mem :=
    (ArrayTail.afterUsedSlots bHdrWords.mem dst (UInt32.ofNat sz)
      (UInt32.ofNat (arrayAllocBytes sz))) }
  have hStart : Wasm.wp n (arrayTailStartProg 14 [.localGet 7])
      (fun result => result = .Fallthrough bHdrWords lStart) bHdrWords lAlloc {} := by
    simp [arrayTailStartProg, mkLoc, lAlloc, lStart, Wasm.Locals.get,
      Wasm.Locals.set?, u32_double_double, headerBytes]
  have hCursorFit : headerBytes + 4 * sz < UInt32.size := by
    have hCovers := arrayAllocBytes_coversCapacity sz
    omega
  have hCursorNat : (UInt32.ofNat (headerBytes + 4 * sz)).toNat = headerBytes + 4 * sz :=
    UInt32.toNat_ofNat_of_lt' hCursorFit
  have hSetTail : lStart.set? 14
      (.i32 (UInt32.ofNat (arrayAllocBytes sz))) = some lTail := by
    simp [lStart, lTail, mkLoc, Wasm.Locals.set?]
  have hTail := wp_arrayTailAfterUsedSlots
      (addressIndex := 6) (cursorIndex := 14) (endIndex := 17)
      (address := dst) (cursor := UInt32.ofNat (headerBytes + 4 * sz))
      (endOffset := UInt32.ofNat (arrayAllocBytes sz)) (size := sz)
      (sizeWord := UInt32.ofNat sz) hStart
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by omega) rfl hSetTail
      (by
        have hSizeFit : sz < UInt32.size := by
          have h := hCursorFit
          norm_num [UInt32.size, headerBytes] at h ⊢
          omega
        exact UInt32.toNat_ofNat_of_lt' hSizeFit)
      hCursorNat
      (by
        rw [hCursorNat, hExtentNat]
        exact arrayAllocBytes_coversCapacity sz)
      (by rw [hExtentNat]; exact arrayAllocBytes_aligned sz)
      (by rw [hExtentNat]; exact hAllocRun.extentNoWrap)
      (by rw [hExtentNat]; exact hAllocRun.extentInMemory)
  refine wp_initArrayHeader_locals rfl rfl rfl rfl rfl hDstIn hTail ?_
  have hInv0' : Inv 0 bHdr := by
    rw [← hSzEq] at hInv0
    simpa [bHdr] using hInv0
  let lLoop : Nat → UInt32 → Wasm.Locals := fun k e =>
    mkLoc dst 0 (UInt32.ofNat k)
      (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (UInt32.ofNat (arrayAllocBytes sz)) e 0
  change Wasm.wp n (copyElementsRetainProg 1 6 7 14 15 16 20 incIdx ++ _) _ bHdr _ {}
  refine wp_copyElements_retain (lLoop := lLoop) (Inv := Inv)
    rfl hSzLt hInv0' rfl rfl rfl rfl
    (by simp [lTail, mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_init])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k e e' _ => ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_step_simp, u32_one_add_ofNat]⟩)
    hIncStep ?_
  intro sFin eFin hInvFin
  obtain ⟨hdrA, bPost, hHdrA, hValidA, hSwapRun, hPagesPost, hPost⟩ := hAfterCopy sFin hInvFin
  change Wasm.wp n (consumeSharedArrayProg 1 8 11 ++ _) _ sFin (lLoop sz eFin) {}
  refine wp_consumeSharedArray rfl hHdrA rfl rfl rfl rfl rfl hValidA ?_
  intro lOut hLOut
  have hG6 : lOut.get 6 = some (.i32 dst) := by rcases hLOut with rfl | rfl <;> rfl
  have hG12 : lOut.get 12 = some (.i32 (UInt32.ofNat i)) := by rcases hLOut with rfl | rfl <;> rfl
  have hG13 : lOut.get 13 = some (.i32 (UInt32.ofNat j)) := by rcases hLOut with rfl | rfl <;> rfl
  have hValOut : lOut.values = [] := by rcases hLOut with rfl | rfl <;> rfl
  rw [← locals_withValues_eq_self hValOut]
  simp only [Wasm.wp_localGet_cons,
    locals_get_withValues _ hG6, locals_get_withValues _ hG12, locals_get_withValues _ hG13]
  refine Wasm.wp_call_tw hSwapRun ?_
  rintro bPost' _ ⟨rfl, rfl⟩
  rw [locals_withValues_eq_self hValOut]
  rcases hLOut with rfl | rfl
  · refine wp_retypeAddressValueProg hPagesPost rfl rfl rfl rfl rfl rfl ?_
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨hPost, trivial⟩
  · refine wp_retypeAddressValueProg hPagesPost rfl rfl rfl rfl rfl rfl ?_
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨hPost, trivial⟩

/-- Marked OOM trap of shared `swapTrustedFn` when `arrayAllocBytes hdr.aux1.toNat` overflows `UInt32`. -/
theorem swapTrusted_runs_shared_oom_overflow {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx swapElemIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a : UInt32} {hdr : Header}
    {i j : Nat} {hi : i ≤ maxImmediatePayload} {hj : j ≤ maxImmediatePayload}
    {e0 p1 p2 : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hSwapCall : FirTalos.callIndex? sm (.declaration ResidentArray.swapElementsName) = some swapElemIdx)
    (hAdapt : FirTalos.function sm swapTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOverflow : UInt32.size ≤ arrayAllocBytes hdr.aux1.toNat) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 p2, .i32 p1,
          .i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := swapTrusted_body_shared hOomCall hAllocCall hIncCall hSwapCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  set sz := hdr.aux1.toNat
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      (([Wasm.Value.i32 p2, Wasm.Value.i32 p1,
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
         Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          Wasm.Value.i32 p1, Wasm.Value.i32 p2],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide, show 8 - 6 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    encodeImmediate_shr1 hi, encodeImmediate_shr1 hj, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show 2 < 6 by decide, show 3 < 6 by decide,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide, show 7 - 6 = 1 by decide,
    show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide, show 12 - 6 = 6 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, show 13 - 6 = 7 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, show 10 - 6 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide, show 7 - 6 = 1 by decide,
    show ¬ (9 < 6) by decide, show 9 < 6 + 16 by decide, show 9 - 6 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  rw [← hSzEq]
  exact wp_allocationBytesProg_oom hdr.aux1.toNat_lt hOverflow hOomTrap
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- OOM trap propagation through shared `swapTrustedFn` when `ResidentAllocator.allocateFunction` traps. -/
theorem swapTrusted_runs_shared_oom_alloc {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx swapElemIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {a : UInt32} {hdr : Header}
    {i j : Nat} {hi : i ≤ maxImmediatePayload} {hj : j ≤ maxImmediatePayload}
    {e0 p1 p2 : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hSwapCall : FirTalos.callIndex? sm (.declaration ResidentArray.swapElementsName) = some swapElemIdx)
    (hAdapt : FirTalos.function sm swapTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 p2, .i32 p1,
          .i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] ++ tail) {} =
        .Trap bOom "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := swapTrusted_body_shared hOomCall hAllocCall hIncCall hSwapCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set sz := hdr.aux1.toNat
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      (([Wasm.Value.i32 p2, Wasm.Value.i32 p1,
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
         Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
         Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          Wasm.Value.i32 p1, Wasm.Value.i32 p2],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide, show 8 - 6 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    encodeImmediate_shr1 hi, encodeImmediate_shr1 hj, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 6 by decide, show 2 < 6 by decide, show 3 < 6 by decide,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide, show 7 - 6 = 1 by decide,
    show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide, show 12 - 6 = 6 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, show 13 - 6 = 7 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, show 10 - 6 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide, show 7 - 6 = 1 by decide,
    show ¬ (9 < 6) by decide, show 9 < 6 + 16 by decide, show 9 - 6 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  rw [← hSzEq]
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro lOut hLOut hBytesOut
  have hVOut : lOut.values = [] := by split at hLOut <;> simp [hLOut]
  rw [← locals_withValues_eq_self hVOut]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hBytesOut]
  exact wp_call_trap hAllocOom rfl

/-! ### 2C. `Array.pop` (`popTrustedFn`) Shared Path (Empty & Nonempty, Return + Marked OOM) -/

private theorem popTrusted_body_shared {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {oomIdx allocIdx incIdx : Nat}
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf) :
    ∃ exclProg,
      gf.body =
        ([.localGet 1, .extendUI32, .wrapI64, .localSet 4,
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 3,
          .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 6,
          .localGet 6] ++
         (.iff 0 0 exclProg [] ::
          ([.localGet 3, .const 0, .eq,
            .iff 0 0 [] [.localGet 3, .const 1, .sub, .localSet 3],
            .localGet 3, .localSet 5] ++
           allocationBytesProg 5 9 12 oomIdx ++
           [.localGet 12, .call allocIdx, .localSet 2] ++
           initArrayHeaderProg 2 9 12 [.localGet 3] [.localGet 5] ++
           copyElementsRetainProg 1 2 3 9 10 11 15 incIdx ++
           consumeSharedArrayProg 1 4 7 ++
           retypeAddressValueProg 2 13 14 ++ [.ret]))) ++
        FirTalos.functionTerminal sm popTrustedFn := by
  have hSplit : popTrustedFn.body =
      popTrustedFn.body.take 13 ++
        (.ifElse
          (match popTrustedFn.body[13]? with | some (Fir.Wasm.Instruction.ifElse t _) => t | _ => [])
          [] ::
          popTrustedFn.body.drop 14) := rfl
  obtain ⟨thenP, hB⟩ := adaptedArr_body_skip_ifElse3 (k1 := 41) (k2 := 41) [
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentAllocator.allocateName, allocIdx),
    (ResidentReferenceCount.incrementOnceName, incIdx)] hAdapt hSplit
    (by simp [hOomCall, hAllocCall, hIncCall])
    (preP := [.localGet 1, .extendUI32, .wrapI64, .localSet 4,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 3,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 6,
      .localGet 6])
    (p1 := [.localGet 3, .const 0, .eq,
      .iff 0 0 [] [.localGet 3, .const 1, .sub, .localSet 3],
      .localGet 3, .localSet 5] ++
      allocationBytesProg 5 9 12 oomIdx ++
      [.localGet 12, .call allocIdx, .localSet 2])
    (p2 := initArrayHeaderProg 2 9 12 [.localGet 3] [.localGet 5])
    (p3 := copyElementsRetainProg 1 2 3 9 10 11 15 incIdx ++
      consumeSharedArrayProg 1 4 7 ++
      retypeAddressValueProg 2 13 14 ++ [.ret]) rfl rfl rfl rfl
  exact ⟨thenP, by simpa [List.append_assoc] using hB⟩

private theorem u32_pred_of_ne_zero {x : UInt32} (hx : x ≠ 0) :
    x - 1 = UInt32.ofNat (x.toNat - 1) := by
  have hPos : 0 < x.toNat := by
    by_contra h0
    apply hx
    apply UInt32.toNat_inj.mp
    simp [Nat.eq_zero_of_not_pos h0]
  have hU : UInt32.size = 4294967296 := rfl
  have hLt := x.toNat_lt
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact hPos),
    UInt32.toNat_ofNat_of_lt' (by omega)]
  rfl

/-- Unified shared/persistent (`hdr.refCount ≠ 1`) execution refinement for `popTrustedFn`
(`fir_ext_Array_pop`) covering BOTH shared empty (`hdr.aux1 = 0`, `newSz = 0`, allocates 32B!)
and shared nonempty (`hdr.aux1 > 0`, `newSz = hdr.aux1.toNat - 1`, copies/retains `newSz` elements). -/
theorem popTrusted_runs_shared_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a dst e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    {Inv : Nat → Wasm.Store Unit → Prop} {Post : Wasm.Store Unit → Prop}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes (hdr.aux1.toNat - 1) < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes (hdr.aux1.toNat - 1)) dst)
    (hInv0 : Inv 0 { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker (UInt32.ofNat (hdr.aux1.toNat - 1))
          (UInt32.ofNat (hdr.aux1.toNat - 1))
          (UInt32.ofNat (arrayAllocBytes (hdr.aux1.toNat - 1))))
        dst (UInt32.ofNat (hdr.aux1.toNat - 1))
          (UInt32.ofNat (arrayAllocBytes (hdr.aux1.toNat - 1))) )})
    (hIncStep : ∀ k s, k < hdr.aux1.toNat - 1 → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      ∃ s1,
        Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
        dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem })
    (hAfterCopy : ∀ sFin, Inv (hdr.aux1.toNat - 1) sFin →
      ∃ hdrA,
        HeaderAt sFin.mem a hdrA ∧
        (hdrA.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdrA.refCount) ∧
        0 < sFin.mem.pages ∧ Post (consumeSharedStore sFin a hdrA)) :
    Wasm.TerminatesWith {} n idx b ([.i32 a, .i32 e0] ++ tail)
      (fun st' out => Post st' ∧ out = .i32 dst :: tail) := by
  obtain ⟨exclProg, hBody⟩ := popTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set newSz := hdr.aux1.toNat - 1
  have hU : UInt32.size = 4294967296 := rfl
  have hNewSzLt : newSz < UInt32.size := by have := hdr.aux1.toNat_lt; omega
  let mkLoc : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Wasm.Locals :=
    fun addrW szW capW rcW cntW srcW dstW bytesW =>
      { params := [.i32 e0, .i32 a],
        locals := [.i32 addrW, .i32 szW, .i32 a, .i32 capW, .i32 0, .i32 rcW, .i32 0,
          .i32 cntW, .i32 srcW, .i32 dstW, .i32 bytesW, .i32 0, .i32 0, .i32 0],
        values := [] }
  have hPostSize : Wasm.wp n
      ((allocationBytesProg 5 9 12 oomIdx ++
        [.localGet 12, .call allocIdx, .localSet 2] ++
        initArrayHeaderProg 2 9 12 [.localGet 3] [.localGet 5] ++
        copyElementsRetainProg 1 2 3 9 10 11 15 incIdx ++
        consumeSharedArrayProg 1 4 7 ++
        retypeAddressValueProg 2 13 14 ++ [.ret]) ++
        FirTalos.functionTerminal sm popTrustedFn)
      (FunctionBodyPost gf ([.i32 a, .i32 e0] ++ tail)
        (fun st' out => Post st' ∧ out = .i32 dst :: tail))
      b (mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 0 0 0 0) {} := by
    simp only [List.append_assoc]
    refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (l1 := mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 0 0 0 (UInt32.ofNat (2 * newSz)))
      (l2 := mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 (UInt32.ofNat (2 * newSz)) 0 0 (UInt32.ofNat (2 * newSz)))
      (l3 := mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 (UInt32.ofNat (2 * newSz)) 0 0 (UInt32.ofNat (4 * newSz)))
      (l4 := mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 (UInt32.ofNat (4 * newSz)) 0 0 (UInt32.ofNat (4 * newSz)))
      (l5 := mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 (UInt32.ofNat (4 * newSz)) 0 0 (UInt32.ofNat (4 * newSz + headerBytes)))
      (l6 := mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 (UInt32.ofNat (4 * newSz + headerBytes)) 0 0 (UInt32.ofNat (4 * newSz + headerBytes)))
      (l7 := mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 (UInt32.ofNat (4 * newSz + headerBytes)) 0 0 (UInt32.ofNat (4 * newSz + headerBytes + 4))) ?_
    intro lOut hLOut _
    have hOutShape : ∃ cntW, lOut =
        mkLoc 0 (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes newSz)) := by
      have hDef : arrayAllocBytes newSz = (32 + 4 * newSz + 7) / 8 * 8 := rfl
      have hB : headerBytes = 32 := rfl
      split at hLOut
      · next hM0 =>
        rw [hLOut]
        exact ⟨UInt32.ofNat (4 * newSz), by
          have hEq : 4 * newSz + headerBytes = arrayAllocBytes newSz := by rw [hDef, hB]; rw [hB] at hM0; omega
          rw [hEq]⟩
      · next hMNz =>
        rw [hLOut]
        exact ⟨UInt32.ofNat (4 * newSz + headerBytes), by
          have hEq : 4 * newSz + headerBytes + 4 = arrayAllocBytes newSz := by rw [hDef, hB]; rw [hB] at hMNz; omega
          rw [hEq]⟩
    obtain ⟨cntW, rfl⟩ := hOutShape
    simp only [List.cons_append, Wasm.wp_localGet_cons, mkLoc, Wasm.Locals.get,
      List.length_cons, List.length_nil, show ¬ (12 < 2) by decide, show 12 - 2 = 10 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hAllocRun.run ?_
    rintro b1' _ ⟨hEq1, rfl⟩; subst b1'
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show ¬ (2 < 2) by decide, show 2 < 2 + 14 by decide, show 2 - 2 = 0 by decide,
      ↓reduceIte, List.set_cons_zero]
    change Wasm.wp n (initArrayHeaderProg 2 9 12 [.localGet 3] [.localGet 5] ++ _) _ b1
      (mkLoc dst (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes newSz))) {}
    have hExtentNat : (UInt32.ofNat (arrayAllocBytes newSz)).toNat = arrayAllocBytes newSz :=
      UInt32.toNat_ofNat_of_lt' hFits
    have hDstIn : dst.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
      exact Nat.le_trans
        (Nat.add_le_add_left (arrayAllocBytes_least newSz) dst.toNat)
        hAllocRun.extentInMemory
    let bHdrWords : Wasm.Store Unit := { b1 with mem := (writeHeader32Aux2 b1.mem dst
        ObjectKind.opaque.code ResidentArray.arrayMarker
          (UInt32.ofNat newSz) (UInt32.ofNat newSz) (UInt32.ofNat (arrayAllocBytes newSz)) )}
    let bHdr : Wasm.Store Unit := { bHdrWords with mem := (ArrayTail.afterUsedSlots bHdrWords.mem
        dst (UInt32.ofNat newSz) (UInt32.ofNat (arrayAllocBytes newSz)) )}
    let lAlloc : Wasm.Locals := mkLoc dst (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0 cntW 0 0
        (UInt32.ofNat (arrayAllocBytes newSz))
    let lStart : Wasm.Locals := mkLoc dst (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0
        (UInt32.ofNat (headerBytes + 4 * newSz)) 0 0 (UInt32.ofNat (arrayAllocBytes newSz))
    let lTail : Wasm.Locals := mkLoc dst (UInt32.ofNat newSz) (UInt32.ofNat newSz) 0
        (UInt32.ofNat (arrayAllocBytes newSz)) 0 0 (UInt32.ofNat (arrayAllocBytes newSz))
    have hStart : Wasm.wp n (arrayTailStartProg 9 [.localGet 3])
        (fun result => result = .Fallthrough bHdrWords lStart) bHdrWords lAlloc {} := by
      simp [arrayTailStartProg, mkLoc, lAlloc, lStart, Wasm.Locals.get,
        Wasm.Locals.set?, u32_double_double, headerBytes]
    have hCursorFit : headerBytes + 4 * newSz < UInt32.size := by
      have hCovers := arrayAllocBytes_coversCapacity newSz
      omega
    have hCursorNat : (UInt32.ofNat (headerBytes + 4 * newSz)).toNat = headerBytes + 4 * newSz :=
      UInt32.toNat_ofNat_of_lt' hCursorFit
    have hSetTail : lStart.set? 9 (.i32 (UInt32.ofNat (arrayAllocBytes newSz))) = some lTail := by
      simp [lStart, lTail, mkLoc, Wasm.Locals.set?]
    have hTail := wp_arrayTailAfterUsedSlots
        (addressIndex := 2) (cursorIndex := 9) (endIndex := 12)
        (address := dst) (cursor := UInt32.ofNat (headerBytes + 4 * newSz))
        (endOffset := UInt32.ofNat (arrayAllocBytes newSz)) (size := newSz)
        (sizeWord := UInt32.ofNat newSz) hStart
        (by simp [lStart, mkLoc, Wasm.Locals.get])
        (by simp [lStart, mkLoc, Wasm.Locals.get])
        (by simp [lStart, mkLoc, Wasm.Locals.get])
        (by omega) rfl hSetTail
        (by
          have hSizeFit : newSz < UInt32.size := by
            have h := hCursorFit
            norm_num [UInt32.size, headerBytes] at h ⊢
            omega
          exact UInt32.toNat_ofNat_of_lt' hSizeFit)
        hCursorNat
        (by rw [hCursorNat, hExtentNat]; exact arrayAllocBytes_coversCapacity newSz)
        (by rw [hExtentNat]; exact arrayAllocBytes_aligned newSz)
        (by rw [hExtentNat]; exact hAllocRun.extentNoWrap)
        (by rw [hExtentNat]; exact hAllocRun.extentInMemory)
    refine wp_initArrayHeader_locals rfl rfl rfl rfl rfl hDstIn hTail ?_
    have hInv0' : Inv 0 bHdr := by simpa [bHdr] using hInv0
    let lLoop : Nat → UInt32 → Wasm.Locals := fun k e =>
      { params := [.i32 e0, .i32 a],
        locals := [.i32 dst, .i32 (UInt32.ofNat newSz), .i32 a, .i32 (UInt32.ofNat newSz), .i32 0,
          .i32 0, .i32 0, .i32 (UInt32.ofNat k),
          .i32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)),
          .i32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)),
          .i32 (UInt32.ofNat (arrayAllocBytes newSz)), .i32 0, .i32 0, .i32 e],
        values := [] }
    change Wasm.wp n (copyElementsRetainProg 1 2 3 9 10 11 15 incIdx ++ _) _ bHdr _ {}
    refine wp_copyElements_retain (lLoop := lLoop) (Inv := Inv)
      rfl hNewSzLt hInv0' rfl rfl rfl rfl
      (by simp [lTail, mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_init])
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k e e' _ => ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [lLoop, Wasm.Locals.set?, u32_cursor_step_simp, u32_one_add_ofNat]⟩)
      hIncStep ?_
    intro sFin eFin hInvFin
    obtain ⟨hdrA, hHdrA, hValidA, hPagesFin, hPost⟩ := hAfterCopy sFin hInvFin
    change Wasm.wp n (consumeSharedArrayProg 1 4 7 ++ _) _ sFin (lLoop newSz eFin) {}
    refine wp_consumeSharedArray rfl hHdrA rfl rfl rfl rfl rfl hValidA ?_
    intro lOut hLOut
    have hPagesPost : 0 < (consumeSharedStore sFin a hdrA).mem.pages := by
      rw [consumeSharedStore_pages]; exact hPagesFin
    rcases hLOut with rfl | rfl
    · refine wp_retypeAddressValueProg hPagesPost rfl rfl rfl rfl rfl rfl ?_
      simp only [List.cons_append, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append]
      exact ⟨hPost, trivial⟩
    · refine wp_retypeAddressValueProg hPagesPost rfl rfl rfl rfl rfl rfl ?_
      simp only [List.cons_append, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append]
      exact ⟨hPost, trivial⟩
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 2 by decide, show ¬ (4 < 2) by decide, show 4 < 2 + 14 by decide, show 4 - 2 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 2) by decide, show 6 < 2 + 14 by decide, show 6 - 2 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases hEmpty : hdr.aux1 = 0
  · simp only [hEmpty, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil,
      show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
      show ¬ (5 < 2) by decide, show 5 < 2 + 14 by decide, show 5 - 2 = 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    have hNew0 : UInt32.ofNat newSz = 0 := by simp [newSz, hEmpty]
    simpa [List.append_assoc, mkLoc, hNew0] using hPostSize
  · rw [ite_eq_right hEmpty]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, u32_pred_of_ne_zero hEmpty]
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.length_cons, List.length_nil,
      show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
      show ¬ (5 < 2) by decide, show 5 < 2 + 14 by decide, show 5 - 2 = 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    simpa [List.append_assoc, mkLoc, newSz] using hPostSize

/-- Marked OOM trap of shared `popTrustedFn` when `arrayAllocBytes (hdr.aux1.toNat - 1)` overflows `UInt32`. -/
theorem popTrusted_runs_shared_oom_overflow {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOverflow : UInt32.size ≤ arrayAllocBytes (hdr.aux1.toNat - 1)) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := popTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  set newSz := hdr.aux1.toNat - 1
  have hNonempty : hdr.aux1 ≠ 0 := by
    intro h0
    simp [newSz, h0, arrayAllocBytes, align8, headerBytes, objectSlotBytes, target, UInt32.size] at hOverflow
  have hU : UInt32.size = 4294967296 := rfl
  have hNewSzLt : newSz < UInt32.size := by have := hdr.aux1.toNat_lt; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 2 by decide, show ¬ (4 < 2) by decide, show 4 < 2 + 14 by decide, show 4 - 2 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 2) by decide, show 6 < 2 + 14 by decide, show 6 - 2 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNonempty]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, u32_pred_of_ne_zero hNonempty]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    show ¬ (5 < 2) by decide, show 5 < 2 + 14 by decide, show 5 - 2 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  exact wp_allocationBytesProg_oom hNewSzLt hOverflow hOomTrap
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- OOM trap propagation through shared `popTrustedFn` when `ResidentAllocator.allocateFunction` traps
(covers BOTH shared empty `hdr.aux1 = 0` and shared nonempty `hdr.aux1 ≠ 0`). -/
theorem popTrusted_runs_shared_oom_alloc {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {a e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes (hdr.aux1.toNat - 1) < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes (hdr.aux1.toNat - 1)))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 e0] ++ tail) {} =
        .Trap bOom "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := popTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set newSz := hdr.aux1.toNat - 1
  let mkLoc : UInt32 → Wasm.Locals := fun w =>
    { params := [.i32 e0, .i32 a],
      locals := [.i32 0, .i32 w, .i32 a, .i32 w, .i32 0, .i32 0, .i32 0,
        .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
      values := [] }
  have hPostSize : Wasm.wp n
      ((allocationBytesProg 5 9 12 oomIdx ++
        [.localGet 12, .call allocIdx, .localSet 2] ++
        initArrayHeaderProg 2 9 12 [.localGet 3] [.localGet 5] ++
        copyElementsRetainProg 1 2 3 9 10 11 15 incIdx ++
        consumeSharedArrayProg 1 4 7 ++
        retypeAddressValueProg 2 13 14 ++ [.ret]) ++
        FirTalos.functionTerminal sm popTrustedFn)
      (fun c => c = .Trap bOom "unreachable")
      b (mkLoc (UInt32.ofNat newSz)) {} := by
    simp only [List.append_assoc]
    change Wasm.wp n (allocationBytesProg 5 9 12 oomIdx ++ _) _ _ _ {}
    dsimp only [mkLoc]
    refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro lOut hLOut hBytesOut
    have hVOut : lOut.values = [] := by split at hLOut <;> simp [hLOut]
    rw [← locals_withValues_eq_self hVOut]
    simp only [List.cons_append, Wasm.wp_localGet_cons, locals_get_withValues _ hBytesOut]
    exact wp_call_trap hAllocOom rfl
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 2 by decide, show ¬ (4 < 2) by decide, show 4 < 2 + 14 by decide, show 4 - 2 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 2) by decide, show 6 < 2 + 14 by decide, show 6 - 2 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases hEmpty : hdr.aux1 = 0
  · simp only [hEmpty, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil,
      show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
      show ¬ (5 < 2) by decide, show 5 < 2 + 14 by decide, show 5 - 2 = 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    have hNew0 : UInt32.ofNat newSz = 0 := by simp [newSz, hEmpty]
    simpa [List.append_assoc, mkLoc, hNew0] using hPostSize
  · rw [ite_eq_right hEmpty]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, u32_pred_of_ne_zero hEmpty]
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.length_cons, List.length_nil,
      show ¬ (3 < 2) by decide, show 3 < 2 + 14 by decide, show 3 - 2 = 1 by decide,
      show ¬ (5 < 2) by decide, show 5 < 2 + 14 by decide, show 5 - 2 = 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    simpa [List.append_assoc, mkLoc, newSz] using hPostSize

/-! ### 2D. `Array.uset` (`usetTrustedFn`) & Cold `Array.set` (`setTrustedFn`) Shared Copy Path -/

private def replaceSharedSuffixProg (oomIdx allocIdx incIdx : Nat) : Wasm.Program :=
  [.localGet 1, .load32 (UInt32.ofNat headerAux2Offset), .localSet 8,
   .localGet 6, .localSet 8] ++
  allocationBytesProg 8 12 15 oomIdx ++
  [.localGet 15, .call allocIdx, .localSet 5] ++
  initArrayHeaderProg 5 12 15 [.localGet 6] [.localGet 8] ++
  copyUpdatedElementsProg 1 5 6 11 3 12 13 14 18 incIdx ++
  consumeSharedArrayProg 1 7 10 ++
  retypeAddressValueProg 5 16 17 ++ [.ret]

private theorem usetTrusted_body_shared {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {oomIdx allocIdx incIdx : Nat}
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm usetTrustedFn = .ok gf) :
    ∃ exclProg,
      gf.body =
        ([.localGet 1, .extendUI32, .wrapI64, .localSet 7,
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 6,
          .localGet 2, .extendUI32, .wrapI64, .localSet 11,
          .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq] ++
         (.iff 0 0 exclProg [] :: replaceSharedSuffixProg oomIdx allocIdx incIdx)) ++
        FirTalos.functionTerminal sm usetTrustedFn := by
  have hSplit : usetTrustedFn.body =
      usetTrustedFn.body.take 15 ++
        (.ifElse
          (match usetTrustedFn.body[15]? with | some (Fir.Wasm.Instruction.ifElse t _) => t | _ => [])
          [] ::
          usetTrustedFn.body.drop 16) := rfl
  obtain ⟨thenP, hB⟩ := adaptedArr_body_skip_ifElse3 (k1 := 40) (k2 := 41) [
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentAllocator.allocateName, allocIdx),
    (ResidentReferenceCount.incrementOnceName, incIdx)] hAdapt hSplit
    (by simp [hOomCall, hAllocCall, hIncCall])
    (preP := [.localGet 1, .extendUI32, .wrapI64, .localSet 7,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 6,
      .localGet 2, .extendUI32, .wrapI64, .localSet 11,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq])
    (p1 := [.localGet 1, .load32 (UInt32.ofNat headerAux2Offset), .localSet 8,
      .localGet 6, .localSet 8] ++
      allocationBytesProg 8 12 15 oomIdx ++
      [.localGet 15, .call allocIdx, .localSet 5])
    (p2 := initArrayHeaderProg 5 12 15 [.localGet 6] [.localGet 8])
    (p3 := copyUpdatedElementsProg 1 5 6 11 3 12 13 14 18 incIdx ++
      consumeSharedArrayProg 1 7 10 ++
      retypeAddressValueProg 5 16 17 ++ [.ret]) rfl rfl rfl rfl
  exact ⟨thenP, by simpa [replaceSharedSuffixProg, List.append_assoc] using hB⟩

private theorem setTrusted_body_shared {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {oomIdx allocIdx incIdx : Nat}
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm setTrustedFn = .ok gf) :
    ∃ exclProg,
      gf.body =
        ([.localGet 1, .extendUI32, .wrapI64, .localSet 7,
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 6,
          .localGet 2, .const 1, .shrU, .localSet 11,
          .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq] ++
         (.iff 0 0 exclProg [] :: replaceSharedSuffixProg oomIdx allocIdx incIdx)) ++
        FirTalos.functionTerminal sm setTrustedFn := by
  have hSplit : setTrustedFn.body =
      setTrustedFn.body.take 15 ++
        (.ifElse
          (match setTrustedFn.body[15]? with | some (Fir.Wasm.Instruction.ifElse t _) => t | _ => [])
          [] ::
          setTrustedFn.body.drop 16) := rfl
  obtain ⟨thenP, hB⟩ := adaptedArr_body_skip_ifElse3 (k1 := 40) (k2 := 41) [
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentAllocator.allocateName, allocIdx),
    (ResidentReferenceCount.incrementOnceName, incIdx)] hAdapt hSplit
    (by simp [hOomCall, hAllocCall, hIncCall])
    (preP := [.localGet 1, .extendUI32, .wrapI64, .localSet 7,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 6,
      .localGet 2, .const 1, .shrU, .localSet 11,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq])
    (p1 := [.localGet 1, .load32 (UInt32.ofNat headerAux2Offset), .localSet 8,
      .localGet 6, .localSet 8] ++
      allocationBytesProg 8 12 15 oomIdx ++
      [.localGet 15, .call allocIdx, .localSet 5])
    (p2 := initArrayHeaderProg 5 12 15 [.localGet 6] [.localGet 8])
    (p3 := copyUpdatedElementsProg 1 5 6 11 3 12 13 14 18 incIdx ++
      consumeSharedArrayProg 1 7 10 ++
      retypeAddressValueProg 5 16 17 ++ [.ret]) rfl rfl rfl rfl
  exact ⟨thenP, by simpa [replaceSharedSuffixProg, List.append_assoc] using hB⟩

private theorem wp_replaceSharedSuffix_ok {n : Wasm.Module} {term : Wasm.Program}
    {gf : Wasm.Function} {oomIdx allocIdx incIdx : Nat}
    {b b1 : Wasm.Store Unit} {a idxParam val e0 p0 dst : UInt32} {hdr : Header}
    {idx : Nat} {tail : List Wasm.Value}
    {Inv : Nat → Wasm.Store Unit → Prop} {Post : Wasm.Store Unit → Prop}
    (hNP : gf.numParams = 5)
    (hNR : gf.results.length = 1)
    (hHdr : HeaderAt b.mem a hdr)
    (hIdxLt : idx < UInt32.size)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes hdr.aux1.toNat) dst)
    (hInv0 : Inv 0 { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker hdr.aux1 hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)))
        dst hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)) )})
    (hStep : ∀ k s, k < hdr.aux1.toNat → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      (if k = idx then
        dstK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s with mem := s.mem.write32 dstK val }
      else
        ∃ s1,
          Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
          dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
          Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem }))
    (hAfterCopy : ∀ sFin, Inv hdr.aux1.toNat sFin →
      ∃ hdrA,
        HeaderAt sFin.mem a hdrA ∧
        (hdrA.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdrA.refCount) ∧
        0 < sFin.mem.pages ∧ Post (consumeSharedStore sFin a hdrA)) :
    Wasm.wp n (replaceSharedSuffixProg oomIdx allocIdx incIdx ++ term)
      (FunctionBodyPost gf ([.i32 p0, .i32 val, .i32 idxParam, .i32 a, .i32 e0] ++ tail)
        (fun st' out => Post st' ∧ out = .i32 dst :: tail))
      b
      { params := [.i32 e0, .i32 a, .i32 idxParam, .i32 val, .i32 p0],
        locals := [.i32 0, .i32 hdr.aux1, .i32 a, .i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat idx),
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } {} := by
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  set sz := hdr.aux1.toNat
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  have hSzLt : sz < UInt32.size := hdr.aux1.toNat_lt
  unfold replaceSharedSuffixProg
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 5 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (8 < 5) by decide, show 8 < 5 + 14 by decide, show 8 - 5 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  rw [← hSzEq]
  let mkLoc : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Wasm.Locals :=
    fun addrW rcW cntW srcW dstW bytesW elW =>
      { params := [.i32 e0, .i32 a, .i32 idxParam, .i32 val, .i32 p0],
        locals := [.i32 addrW, .i32 (UInt32.ofNat sz), .i32 a, .i32 (UInt32.ofNat sz), .i32 0,
          .i32 rcW, .i32 (UInt32.ofNat idx), .i32 cntW, .i32 srcW, .i32 dstW,
          .i32 bytesW, .i32 0, .i32 0, .i32 elW],
        values := [] }
  change Wasm.wp n (allocationBytesProg 8 12 15 oomIdx ++ _) _ b (mkLoc 0 0 0 0 0 0 0) {}
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (l1 := mkLoc 0 0 0 0 0 (UInt32.ofNat (2 * sz)) 0)
    (l2 := mkLoc 0 0 (UInt32.ofNat (2 * sz)) 0 0 (UInt32.ofNat (2 * sz)) 0)
    (l3 := mkLoc 0 0 (UInt32.ofNat (2 * sz)) 0 0 (UInt32.ofNat (4 * sz)) 0)
    (l4 := mkLoc 0 0 (UInt32.ofNat (4 * sz)) 0 0 (UInt32.ofNat (4 * sz)) 0)
    (l5 := mkLoc 0 0 (UInt32.ofNat (4 * sz)) 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0)
    (l6 := mkLoc 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0)
    (l7 := mkLoc 0 0 (UInt32.ofNat (4 * sz + headerBytes)) 0 0 (UInt32.ofNat (4 * sz + headerBytes + 4)) 0) ?_
  intro lOut hLOut _
  have hOutShape : ∃ cntW, lOut = mkLoc 0 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes sz)) 0 := by
    have hDef : arrayAllocBytes sz = (32 + 4 * sz + 7) / 8 * 8 := rfl
    have hB : headerBytes = 32 := rfl
    split at hLOut
    · next hM0 =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * sz), by
        have hEq : 4 * sz + headerBytes = arrayAllocBytes sz := by rw [hDef, hB]; rw [hB] at hM0; omega
        rw [hEq]⟩
    · next hMNz =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * sz + headerBytes), by
        have hEq : 4 * sz + headerBytes + 4 = arrayAllocBytes sz := by rw [hDef, hB]; rw [hB] at hMNz; omega
        rw [hEq]⟩
  obtain ⟨cntW, rfl⟩ := hOutShape
  simp only [Wasm.wp_localGet_cons, mkLoc, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (15 < 5) by decide, show 15 - 5 = 10 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hAllocRun.run ?_
  rintro b1' _ ⟨hEq1, rfl⟩; subst b1'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (5 < 5) by decide, show 5 < 5 + 14 by decide, show 5 - 5 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  change Wasm.wp n (initArrayHeaderProg 5 12 15 [.localGet 6] [.localGet 8] ++ _) _ b1
    (mkLoc dst 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes sz)) 0) {}
  have hExtentNat : (UInt32.ofNat (arrayAllocBytes sz)).toNat = arrayAllocBytes sz :=
    UInt32.toNat_ofNat_of_lt' hFits
  have hDstIn : dst.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
    exact Nat.le_trans
      (Nat.add_le_add_left (arrayAllocBytes_least sz) dst.toNat)
      hAllocRun.extentInMemory
  let bHdrWords : Wasm.Store Unit := { b1 with mem := (writeHeader32Aux2 b1.mem dst
      ObjectKind.opaque.code ResidentArray.arrayMarker
        (UInt32.ofNat sz) (UInt32.ofNat sz) (UInt32.ofNat (arrayAllocBytes sz)) )}
  let bHdr : Wasm.Store Unit := { bHdrWords with mem := (ArrayTail.afterUsedSlots bHdrWords.mem
      dst (UInt32.ofNat sz) (UInt32.ofNat (arrayAllocBytes sz)) )}
  let lAlloc : Wasm.Locals := mkLoc dst 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes sz)) 0
  let lStart : Wasm.Locals := mkLoc dst 0 (UInt32.ofNat (headerBytes + 4 * sz)) 0 0
      (UInt32.ofNat (arrayAllocBytes sz)) 0
  let lTail : Wasm.Locals := mkLoc dst 0 (UInt32.ofNat (arrayAllocBytes sz)) 0 0
      (UInt32.ofNat (arrayAllocBytes sz)) 0
  have hStart : Wasm.wp n (arrayTailStartProg 12 [.localGet 6])
      (fun result => result = .Fallthrough bHdrWords lStart) bHdrWords lAlloc {} := by
    simp [arrayTailStartProg, mkLoc, lAlloc, lStart, Wasm.Locals.get,
      Wasm.Locals.set?, u32_double_double, headerBytes]
  have hCursorFit : headerBytes + 4 * sz < UInt32.size := by
    have hCovers := arrayAllocBytes_coversCapacity sz
    omega
  have hCursorNat : (UInt32.ofNat (headerBytes + 4 * sz)).toNat = headerBytes + 4 * sz :=
    UInt32.toNat_ofNat_of_lt' hCursorFit
  have hSetTail : lStart.set? 12 (.i32 (UInt32.ofNat (arrayAllocBytes sz))) = some lTail := by
    simp [lStart, lTail, mkLoc, Wasm.Locals.set?]
  have hTail := wp_arrayTailAfterUsedSlots
      (addressIndex := 5) (cursorIndex := 12) (endIndex := 15)
      (address := dst) (cursor := UInt32.ofNat (headerBytes + 4 * sz))
      (endOffset := UInt32.ofNat (arrayAllocBytes sz)) (size := sz)
      (sizeWord := UInt32.ofNat sz) hStart
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by omega) rfl hSetTail
      (by
        have hSizeFit : sz < UInt32.size := by
          have h := hCursorFit
          norm_num [UInt32.size, headerBytes] at h ⊢
          omega
        exact UInt32.toNat_ofNat_of_lt' hSizeFit)
      hCursorNat
      (by rw [hCursorNat, hExtentNat]; exact arrayAllocBytes_coversCapacity sz)
      (by rw [hExtentNat]; exact arrayAllocBytes_aligned sz)
      (by rw [hExtentNat]; exact hAllocRun.extentNoWrap)
      (by rw [hExtentNat]; exact hAllocRun.extentInMemory)
  refine wp_initArrayHeader_locals rfl rfl rfl rfl rfl hDstIn hTail ?_
  have hInv0' : Inv 0 bHdr := by
    rw [← hSzEq] at hInv0
    simpa [bHdr] using hInv0
  let lLoop : Nat → UInt32 → Wasm.Locals := fun k e =>
    mkLoc dst 0 (UInt32.ofNat k)
      (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (UInt32.ofNat (arrayAllocBytes sz)) e
  change Wasm.wp n (copyUpdatedElementsProg 1 5 6 11 3 12 13 14 18 incIdx ++ _) _ bHdr _ {}
  refine wp_copyUpdatedElements (lLoop := lLoop) (Inv := Inv)
    rfl hSzLt hIdxLt hInv0' rfl rfl rfl rfl
    (by simp [lTail, mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_init])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k e e' _ => ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_step_simp, u32_one_add_ofNat]⟩)
    hStep ?_
  intro sFin eFin hInvFin
  obtain ⟨hdrA, hHdrA, hValidA, hPagesFin, hPost⟩ := hAfterCopy sFin hInvFin
  change Wasm.wp n (consumeSharedArrayProg 1 7 10 ++ _) _ sFin (lLoop sz eFin) {}
  refine wp_consumeSharedArray rfl hHdrA rfl rfl rfl rfl rfl hValidA ?_
  intro lOut hLOut
  have hPagesPost : 0 < (consumeSharedStore sFin a hdrA).mem.pages := by
    rw [consumeSharedStore_pages]; exact hPagesFin
  rcases hLOut with rfl | rfl
  · refine wp_retypeAddressValueProg hPagesPost rfl rfl rfl rfl rfl rfl ?_
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨hPost, trivial⟩
  · refine wp_retypeAddressValueProg hPagesPost rfl rfl rfl rfl rfl rfl ?_
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨hPost, trivial⟩

private theorem wp_replaceSharedSuffix_oom_overflow {n : Wasm.Module} {term : Wasm.Program}
    {oomIdx allocIdx incIdx : Nat} {b bOom : Wasm.Store Unit}
    {a idxParam val e0 p0 : UInt32} {hdr : Header} {idx : Nat}
    (hHdr : HeaderAt b.mem a hdr)
    (hOverflow : UInt32.size ≤ arrayAllocBytes hdr.aux1.toNat)
    (hOomTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n oomIdx b [] {} = .Trap bOom "unreachable") :
    Wasm.wp n (replaceSharedSuffixProg oomIdx allocIdx incIdx ++ term)
      (fun c => c = .Trap bOom "unreachable") b
      { params := [.i32 e0, .i32 a, .i32 idxParam, .i32 val, .i32 p0],
        locals := [.i32 0, .i32 hdr.aux1, .i32 a, .i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat idx),
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } {} := by
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  set sz := hdr.aux1.toNat
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  unfold replaceSharedSuffixProg
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 5 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (8 < 5) by decide, show 8 < 5 + 14 by decide, show 8 - 5 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  rw [← hSzEq]
  exact wp_allocationBytesProg_oom hdr.aux1.toNat_lt hOverflow hOomTrap
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem wp_replaceSharedSuffix_oom_alloc {n : Wasm.Module} {term : Wasm.Program}
    {oomIdx allocIdx incIdx : Nat} {b bOom : Wasm.Store Unit}
    {a idxParam val e0 p0 : UInt32} {hdr : Header} {idx : Nat}
    (hHdr : HeaderAt b.mem a hdr)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat))] {} =
        .Trap bOom "unreachable") :
    Wasm.wp n (replaceSharedSuffixProg oomIdx allocIdx incIdx ++ term)
      (fun c => c = .Trap bOom "unreachable") b
      { params := [.i32 e0, .i32 a, .i32 idxParam, .i32 val, .i32 p0],
        locals := [.i32 0, .i32 hdr.aux1, .i32 a, .i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat idx),
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } {} := by
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  set sz := hdr.aux1.toNat
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  unfold replaceSharedSuffixProg
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 5 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (8 < 5) by decide, show 8 < 5 + 14 by decide, show 8 - 5 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  rw [← hSzEq]
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro lOut hLOut hBytesOut
  have hVOut : lOut.values = [] := by split at hLOut <;> simp [hLOut]
  rw [← locals_withValues_eq_self hVOut]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hBytesOut]
  exact wp_call_trap hAllocOom rfl

/-- Shared/persistent (`hdr.refCount ≠ 1`) execution refinement for `usetTrustedFn`
(`fir_ext_Array_uset`): allocates `arrayAllocBytes sz`, writes header `(sz, sz)`, runs
`copyUpdatedElementsProg` (storing `val` at `i` without retaining and retaining every `k ≠ i`),
consumes the input array's shared reference, and returns `dst`. -/
theorem usetTrusted_runs_shared_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a i val e0 p0 dst : UInt32} {hdr : Header} {tail : List Wasm.Value}
    {Inv : Nat → Wasm.Store Unit → Prop} {Post : Wasm.Store Unit → Prop}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm usetTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes hdr.aux1.toNat) dst)
    (hInv0 : Inv 0 { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker hdr.aux1 hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)))
        dst hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)) )})
    (hStep : ∀ k s, k < hdr.aux1.toNat → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      (if k = i.toNat then
        dstK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s with mem := s.mem.write32 dstK val }
      else
        ∃ s1,
          Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
          dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
          Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem }))
    (hAfterCopy : ∀ sFin, Inv hdr.aux1.toNat sFin →
      ∃ hdrA,
        HeaderAt sFin.mem a hdrA ∧
        (hdrA.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdrA.refCount) ∧
        0 < sFin.mem.pages ∧ Post (consumeSharedStore sFin a hdrA)) :
    Wasm.TerminatesWith {} n idx b ([.i32 p0, .i32 val, .i32 i, .i32 a, .i32 e0] ++ tail)
      (fun st' out => Post st' ∧ out = .i32 dst :: tail) := by
  obtain ⟨exclProg, hBody⟩ := usetTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val, Wasm.Value.i32 i,
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 i,
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have hiEq : UInt32.ofNat i.toNat = i := UInt32.ofNat_toNat
  simpa [hiEq] using wp_replaceSharedSuffix_ok hNP hNR hHdr i.toNat_lt hFits hAllocRun hInv0 hStep hAfterCopy

/-- Marked OOM trap of shared `usetTrustedFn` when `arrayAllocBytes hdr.aux1.toNat` overflows `UInt32`. -/
theorem usetTrusted_runs_shared_oom_overflow {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a i val e0 p0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm usetTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOverflow : UInt32.size ≤ arrayAllocBytes hdr.aux1.toNat) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 p0, .i32 val, .i32 i, .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := usetTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val, Wasm.Value.i32 i,
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 i,
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have hiEq : UInt32.ofNat i.toNat = i := UInt32.ofNat_toNat
  simpa [hiEq] using wp_replaceSharedSuffix_oom_overflow (idx := i.toNat) hHdr hOverflow hOomTrap

/-- OOM trap propagation through shared `usetTrustedFn` when `ResidentAllocator.allocateFunction` traps. -/
theorem usetTrusted_runs_shared_oom_alloc {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {a i val e0 p0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm usetTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 p0, .i32 val, .i32 i, .i32 a, .i32 e0] ++ tail) {} =
        .Trap bOom "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := usetTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val, Wasm.Value.i32 i,
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 i,
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have hiEq : UInt32.ofNat i.toNat = i := UInt32.ofNat_toNat
  simpa [hiEq] using wp_replaceSharedSuffix_oom_alloc (idx := i.toNat) hHdr hFits hAllocOom

/-- Shared/persistent (`hdr.refCount ≠ 1`) execution refinement for cold `setTrustedFn`
(`fir_ext_Array_set`): decodes immediate index `i ≤ maxImmediatePayload`, allocates
`arrayAllocBytes sz`, writes header `(sz, sz)`, runs `copyUpdatedElementsProg`,
consumes the input array's shared reference, and returns `dst`. -/
theorem setTrusted_runs_shared_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a val e0 p0 dst : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload} {tail : List Wasm.Value}
    {Inv : Nat → Wasm.Store Unit → Prop} {Post : Wasm.Store Unit → Prop}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm setTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes hdr.aux1.toNat) dst)
    (hInv0 : Inv 0 { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker hdr.aux1 hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)))
        dst hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)) )})
    (hStep : ∀ k s, k < hdr.aux1.toNat → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      (if k = i then
        dstK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s with mem := s.mem.write32 dstK val }
      else
        ∃ s1,
          Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
          dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
          Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem }))
    (hAfterCopy : ∀ sFin, Inv hdr.aux1.toNat sFin →
      ∃ hdrA,
        HeaderAt sFin.mem a hdrA ∧
        (hdrA.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdrA.refCount) ∧
        0 < sFin.mem.pages ∧ Post (consumeSharedStore sFin a hdrA)) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 p0, .i32 val, .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
        .i32 a, .i32 e0] ++ tail)
      (fun st' out => Post st' ∧ out = .i32 dst :: tail) := by
  obtain ⟨exclProg, hBody⟩ := setTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hiLt : i < UInt32.size := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val,
      Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    encodeImmediate_shr1 hi, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  exact wp_replaceSharedSuffix_ok hNP hNR hHdr hiLt hFits hAllocRun hInv0 hStep hAfterCopy

/-- Marked OOM trap of shared cold `setTrustedFn` when `arrayAllocBytes hdr.aux1.toNat` overflows `UInt32`. -/
theorem setTrusted_runs_shared_oom_overflow {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a val e0 p0 : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm setTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOverflow : UInt32.size ≤ arrayAllocBytes hdr.aux1.toNat) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 p0, .i32 val, .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := setTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val,
      Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    encodeImmediate_shr1 hi, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  exact wp_replaceSharedSuffix_oom_overflow (idx := i) hHdr hOverflow hOomTrap

/-- OOM trap propagation through shared cold `setTrustedFn` when `ResidentAllocator.allocateFunction` traps. -/
theorem setTrusted_runs_shared_oom_alloc {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {a val e0 p0 : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm setTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 p0, .i32 val, .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] ++ tail) {} =
        .Trap bOom "unreachable" := by
  obtain ⟨exclProg, hBody⟩ := setTrusted_body_shared hOomCall hAllocCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 p0, Wasm.Value.i32 val,
      Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
      Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a,
          Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          Wasm.Value.i32 val, Wasm.Value.i32 p0],
        locals := List.replicate 14 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show ¬ (7 < 5) by decide, show 7 < 5 + 14 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    encodeImmediate_shr1 hi, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 14 by decide, show 6 - 5 = 1 by decide,
    show ¬ (11 < 5) by decide, show 11 < 5 + 14 by decide, show 11 - 5 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  exact wp_replaceSharedSuffix_oom_alloc (idx := i) hHdr hFits hAllocOom

/-! ### 2E. `Array.push` (`pushTrustedFn`) Exclusive-Grow & Shared Copy Paths (Return + Marked OOM) -/

private def pushAllocatedProg (oomIdx allocIdx recycleIdx incIdx : Nat) : Wasm.Program :=
  [.localGet 8,
   .iff 0 0 (growCapacityProg 6 12 7 oomIdx) (growCapacityProg 4 12 7 oomIdx),
   .localGet 7, .localSet 6] ++
  allocationBytesProg 6 12 15 oomIdx ++
  [.localGet 15, .call allocIdx, .localSet 3] ++
  initArrayHeaderProg 3 12 15 [.localGet 4, .const 1, .add] [.localGet 6] ++
  [.localGet 8,
   .iff 0 0
     (copyElementsNoRetainProg 1 3 4 12 13 14 18 ++ retireTransferredArrayProg 5 recycleIdx)
     (copyElementsRetainProg 1 3 4 12 13 14 18 incIdx ++ consumeSharedArrayProg 1 5 10),
   .localGet 14, .localGet 2, .store32 0] ++
  retypeAddressValueProg 3 16 17 ++ [.localSet 17]

private theorem pushTrusted_body_allocated {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {oomIdx allocIdx recycleIdx incIdx : Nat}
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf) :
    ∃ inPlaceProg,
      gf.body =
        ([.localGet 1, .extendUI32, .wrapI64, .localSet 5,
          .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 4,
          .localGet 1, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
          .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 8,
          .const 0, .localSet 9,
          .localGet 8, .iff 0 0 [.localGet 4, .localGet 6, .ltU, .iff 0 0 [.const 1, .localSet 9] []] [],
          .localGet 9] ++
         (.iff 0 0 inPlaceProg (pushAllocatedProg oomIdx allocIdx recycleIdx incIdx) ::
          [.localGet 17, .ret])) ++
        FirTalos.functionTerminal sm pushTrustedFn := by
  have hSplit : pushTrustedFn.body =
      pushTrustedFn.body.take 20 ++
        (.ifElse
          (match pushTrustedFn.body[20]? with | some (Fir.Wasm.Instruction.ifElse t _) => t | _ => [])
          (match pushTrustedFn.body[20]? with | some (Fir.Wasm.Instruction.ifElse _ e) => e | _ => []) ::
          pushTrustedFn.body.drop 21) := rfl
  obtain ⟨inPlaceProg, hB⟩ := adaptedArr_body_ifElse_else4 (k1 := 4) (k2 := 35) (k3 := 45) [
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentAllocator.allocateName, allocIdx),
    (ResidentAllocator.recycleName, recycleIdx),
    (ResidentReferenceCount.incrementOnceName, incIdx)] hAdapt hSplit
    (by simp [hOomCall, hAllocCall, hRecycleCall, hIncCall])
    (preP := [.localGet 1, .extendUI32, .wrapI64, .localSet 5,
      .localGet 1, .load32 (UInt32.ofNat headerAux1Offset), .localSet 4,
      .localGet 1, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq, .localSet 8,
      .const 0, .localSet 9,
      .localGet 8, .iff 0 0 [.localGet 4, .localGet 6, .ltU, .iff 0 0 [.const 1, .localSet 9] []] [],
      .localGet 9])
    (e1 := [.localGet 8,
      .iff 0 0 (growCapacityProg 6 12 7 oomIdx) (growCapacityProg 4 12 7 oomIdx),
      .localGet 7, .localSet 6])
    (e2 := allocationBytesProg 6 12 15 oomIdx ++ [.localGet 15, .call allocIdx, .localSet 3])
    (e3 := initArrayHeaderProg 3 12 15 [.localGet 4, .const 1, .add] [.localGet 6])
    (e4 := [.localGet 8,
      .iff 0 0
        (copyElementsNoRetainProg 1 3 4 12 13 14 18 ++ retireTransferredArrayProg 5 recycleIdx)
        (copyElementsRetainProg 1 3 4 12 13 14 18 incIdx ++ consumeSharedArrayProg 1 5 10),
      .localGet 14, .localGet 2, .store32 0] ++
      retypeAddressValueProg 3 16 17 ++ [.localSet 17])
    (postP := [.localGet 17, .ret]) rfl rfl rfl rfl rfl rfl
  exact ⟨inPlaceProg, by simpa [pushAllocatedProg, List.append_assoc] using hB⟩

/-- Exclusive-grow (`hdr.refCount = 1` and `¬ (hdr.aux1 < hdr.aux2)`) execution refinement
for `pushTrustedFn` (`fir_ext_Array_push`):
computes `newCap = 2 * (hdr.aux2.toNat + 1)`, allocates `arrayAllocBytes newCap`, writes header
`(1 + hdr.aux1, newCap)`, zeroes the unused suffix through the aligned allocation end, copies
`sz` elements without retaining (`wp_copyElements_noRetain`), retires and recycles the old
exclusive array (`wp_retireTransferredArrayProg`), stores `val` at `arraySlotAddr dst hdr.aux1`,
restores scratch word 0, and returns `dst`. This is a
`program-instance` / `retain-control` theorem; the live size/capacity invariant is explicit. -/
theorem pushTrusted_runs_grow_exclusive_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf : Wasm.Function}
    {b b1 bRec : Wasm.Store Unit} {a dst val e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hFull : ¬ (hdr.aux1 < hdr.aux2))
    (hSizeLeCap : hdr.aux1.toNat ≤ hdr.aux2.toNat)
    (hFits : arrayAllocBytes (2 * (hdr.aux2.toNat + 1)) < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes (2 * (hdr.aux2.toNat + 1))) dst)
    (hSrcFit : a.toNat + headerBytes + 4 * hdr.aux1.toNat ≤ b1.mem.pages * wasmPageBytes)
    (hSrcStrict : a.toNat + headerBytes + 4 * hdr.aux1.toNat < UInt32.size)
    (hDisj : dst.toNat + headerBytes + 4 * hdr.aux1.toNat ≤ a.toNat + headerBytes ∨
      a.toNat + headerBytes + 4 * hdr.aux1.toNat ≤ dst.toNat + headerBytes)
    (hOldHdrIn : a.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes)
    (hRecycleRun :
      let memHdr := ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker (1 + hdr.aux1) (UInt32.ofNat (2 * (hdr.aux2.toNat + 1)))
          (UInt32.ofNat (arrayAllocBytes (2 * (hdr.aux2.toNat + 1)))))
        dst (1 + hdr.aux1) (UInt32.ofNat (arrayAllocBytes (2 * (hdr.aux2.toNat + 1))))
      let memCopy := copyMemWords memHdr (dst + UInt32.ofNat headerBytes)
        (fun k => memHdr.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))
        hdr.aux1.toNat
      Wasm.TerminatesWith {} n recycleIdx { b1 with mem := releaseHeaderMemory memCopy a }
        [.i32 a] (fun next vs => next = bRec ∧ vs = []))
    (hSlotIn : (arraySlotAddr dst hdr.aux1).toNat + 4 ≤ bRec.mem.pages * wasmPageBytes)
    (hPagesRec : 0 < bRec.mem.pages) :
    Wasm.TerminatesWith {} n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail)
      (fun b' out =>
        b' = { bRec with mem := bRec.mem.write32 (arraySlotAddr dst hdr.aux1) val } ∧
        out = .i32 dst :: tail) := by
  obtain ⟨inPlaceProg, hBody⟩ := pushTrusted_body_allocated hOomCall hAllocCall hRecycleCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set sz := hdr.aux1.toNat
  set cap := hdr.aux2.toNat
  set newCap := 2 * (cap + 1)
  have hNoSzLtCap : ¬ sz < cap := by
    intro h
    apply hFull
    rw [UInt32.lt_iff_toNat_lt]
    simpa [sz, cap] using h
  have hCapLeSz : cap ≤ sz := Nat.le_of_not_gt hNoSzLtCap
  have hSzEqCap : sz = cap := by
    apply Nat.le_antisymm
    · exact hSizeLeCap
    · exact hCapLeSz
  have hSzEqHdr : sz = hdr.aux2.toNat := by simpa [cap] using hSzEqCap
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  have hCapEq : UInt32.ofNat cap = hdr.aux2 := UInt32.ofNat_toNat
  have hNewCapLt : newCap < UInt32.size := by
    have hD : arrayAllocBytes newCap = (32 + 4 * newCap + 7) / 8 * 8 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    omega
  have hNewSizeLt : sz + 1 < UInt32.size := by
    have hNewCapBound := hNewCapLt
    dsimp [newCap, cap] at hNewCapBound
    rw [hSzEqHdr]
    omega
  have hNewSizeEq : 1 + UInt32.ofNat sz = UInt32.ofNat (sz + 1) :=
    u32_one_add_ofNat sz
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val, Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 val],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ltU_cons, ite_eq_right hFull]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  unfold pushAllocatedProg
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  rw [← hCapEq, ← hSzEq]
  let mkLoc : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Wasm.Locals :=
    fun addrW capW newCapW cntW srcW dstW bytesW elW =>
      { params := [.i32 e0, .i32 a, .i32 val],
        locals := [.i32 addrW, .i32 (UInt32.ofNat sz), .i32 a, .i32 capW, .i32 newCapW,
          .i32 1, .i32 0, .i32 0, .i32 0, .i32 cntW, .i32 srcW, .i32 dstW, .i32 bytesW,
          .i32 0, .i32 0, .i32 elW],
        values := [] }
  change Wasm.wp n (growCapacityProg 6 12 7 oomIdx ++ []) _ b (mkLoc 0 (UInt32.ofNat cap) 0 0 0 0 0 0) {}
  refine wp_growCapacity_ok (base := cap) hNewCapLt rfl rfl rfl rfl rfl rfl rfl rfl ?_
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, mkLoc, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    show ¬ (7 < 3) by decide, show 7 < 3 + 16 by decide, show 7 - 3 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  change Wasm.wp n (allocationBytesProg 6 12 15 oomIdx ++ _) _ b
    (mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (cap + 1)) 0 0 0 0) {}
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (l1 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (cap + 1)) 0 0 (UInt32.ofNat (2 * newCap)) 0)
    (l2 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (2 * newCap)) 0 0 (UInt32.ofNat (2 * newCap)) 0)
    (l3 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (2 * newCap)) 0 0 (UInt32.ofNat (4 * newCap)) 0)
    (l4 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (4 * newCap)) 0 0 (UInt32.ofNat (4 * newCap)) 0)
    (l5 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (4 * newCap)) 0 0 (UInt32.ofNat (4 * newCap + headerBytes)) 0)
    (l6 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (4 * newCap + headerBytes)) 0 0 (UInt32.ofNat (4 * newCap + headerBytes)) 0)
    (l7 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat (4 * newCap + headerBytes)) 0 0 (UInt32.ofNat (4 * newCap + headerBytes + 4)) 0) ?_
  intro lOut hLOut _
  have hOutShape : ∃ cntW, lOut =
      mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) cntW 0 0 (UInt32.ofNat (arrayAllocBytes newCap)) 0 := by
    have hDef : arrayAllocBytes newCap = (32 + 4 * newCap + 7) / 8 * 8 := rfl
    have hB : headerBytes = 32 := rfl
    split at hLOut
    · next hM0 =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * newCap), by
        have hEq : 4 * newCap + headerBytes = arrayAllocBytes newCap := by rw [hDef, hB]; rw [hB] at hM0; omega
        rw [hEq]⟩
    · next hMNz =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * newCap + headerBytes), by
        have hEq : 4 * newCap + headerBytes + 4 = arrayAllocBytes newCap := by rw [hDef, hB]; rw [hB] at hMNz; omega
        rw [hEq]⟩
  obtain ⟨cntW, rfl⟩ := hOutShape
  simp only [Wasm.wp_localGet_cons, mkLoc, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (15 < 3) by decide, show 15 - 3 = 12 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hAllocRun.run ?_
  rintro b1' _ ⟨hEq1, rfl⟩; subst b1'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (3 < 3) by decide, show 3 < 3 + 16 by decide, show 3 - 3 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  change Wasm.wp n (initArrayHeaderProg 3 12 15 [.localGet 4, .const 1, .add] [.localGet 6] ++ _) _ b1
    (mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) cntW 0 0 (UInt32.ofNat (arrayAllocBytes newCap)) 0) {}
  have hExtentNat : (UInt32.ofNat (arrayAllocBytes newCap)).toNat = arrayAllocBytes newCap :=
    UInt32.toNat_ofNat_of_lt' hFits
  have hDstIn : dst.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
    exact Nat.le_trans
      (Nat.add_le_add_left (arrayAllocBytes_least newCap) dst.toNat)
      hAllocRun.extentInMemory
  let memHdrWords := writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
      ResidentArray.arrayMarker (1 + UInt32.ofNat sz) (UInt32.ofNat newCap)
      (UInt32.ofNat (arrayAllocBytes newCap))
  let memHdr := ArrayTail.afterUsedSlots memHdrWords dst (1 + UInt32.ofNat sz)
      (UInt32.ofNat (arrayAllocBytes newCap))
  have hMemHdrPages : memHdr.pages = b1.mem.pages := by
    simp [memHdr, memHdrWords]
  let lAlloc : Wasm.Locals :=
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) cntW 0 0
      (UInt32.ofNat (arrayAllocBytes newCap)) 0
  let lStart : Wasm.Locals :=
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap)
      (UInt32.ofNat (headerBytes + 4 * (sz + 1))) 0 0
      (UInt32.ofNat (arrayAllocBytes newCap)) 0
  let lTail : Wasm.Locals :=
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap)
      (UInt32.ofNat (arrayAllocBytes newCap)) 0 0
      (UInt32.ofNat (arrayAllocBytes newCap)) 0
  have hStart : Wasm.wp n (arrayTailStartProg 12 [.localGet 4, .const 1, .add])
      (fun result => result = .Fallthrough { b1 with mem := memHdrWords } lStart)
      { b1 with mem := memHdrWords } lAlloc {} := by
    simp [arrayTailStartProg, mkLoc, lAlloc, lStart, Wasm.Locals.get,
      Wasm.Locals.set?, u32_one_add_ofNat, u32_double_double, headerBytes]
  have hLiveEndLeAlloc : headerBytes + 4 * (sz + 1) ≤ arrayAllocBytes newCap := by
    have hCovers := arrayAllocBytes_coversCapacity newCap
    dsimp [newCap, cap] at hCovers ⊢
    rw [hSzEqHdr]
    omega
  have hLiveEndLtAlloc : headerBytes + 4 * (sz + 1) < arrayAllocBytes newCap := by
    have hCovers := arrayAllocBytes_coversCapacity newCap
    dsimp [newCap, cap] at hCovers ⊢
    rw [hSzEqHdr]
    omega
  have hCursorFit : headerBytes + 4 * (sz + 1) < UInt32.size := by
    exact Nat.lt_of_le_of_lt hLiveEndLeAlloc hFits
  have hCursorNat : (UInt32.ofNat (headerBytes + 4 * (sz + 1))).toNat =
      headerBytes + 4 * (sz + 1) := UInt32.toNat_ofNat_of_lt' hCursorFit
  have hSetTail : lStart.set? 12 (.i32 (UInt32.ofNat (arrayAllocBytes newCap))) = some lTail := by
    simp [lStart, lTail, mkLoc, Wasm.Locals.set?]
  have hTail := wp_arrayTailAfterUsedSlots
      (addressIndex := 3) (cursorIndex := 12) (endIndex := 15)
      (address := dst) (cursor := UInt32.ofNat (headerBytes + 4 * (sz + 1)))
      (endOffset := UInt32.ofNat (arrayAllocBytes newCap)) (size := sz + 1)
      (sizeWord := 1 + UInt32.ofNat sz) hStart
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by omega) rfl hSetTail
      (by
        rw [hNewSizeEq]
        exact UInt32.toNat_ofNat_of_lt' hNewSizeLt)
      hCursorNat
      (by rw [hCursorNat, hExtentNat]; exact hLiveEndLeAlloc)
      (by rw [hExtentNat]; exact arrayAllocBytes_aligned newCap)
      (by rw [hExtentNat]; exact hAllocRun.extentNoWrap)
      (by rw [hExtentNat]; exact hAllocRun.extentInMemory)
  have hDstFit : dst.toNat + headerBytes + 4 * sz ≤ b1.mem.pages * wasmPageBytes := by
    have hAllocIn : dst.toNat + arrayAllocBytes newCap ≤ b1.mem.pages * wasmPageBytes := by
      exact hAllocRun.extentInMemory
    omega
  have hDstStrict : dst.toNat + headerBytes + 4 * sz < UInt32.size := by
    have hAllocNoWrap : dst.toNat + arrayAllocBytes newCap ≤ UInt32.size := by
      exact hAllocRun.extentNoWrap
    omega
  have hTail' := by simpa [memHdrWords] using hTail
  refine wp_initArrayHeader_succ rfl rfl rfl rfl rfl hDstIn hTail' ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  let lLoop : Nat → UInt32 → Wasm.Locals := fun k e =>
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) (UInt32.ofNat k)
      (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (UInt32.ofNat (arrayAllocBytes newCap)) e
  change Wasm.wp n (copyElementsNoRetainProg 1 3 4 12 13 14 18 ++ retireTransferredArrayProg 5 recycleIdx) _
    { b1 with mem := memHdr } _ {}
  refine wp_copyElements_noRetain (lLoop := lLoop) rfl hdr.aux1.toNat_lt
    (by rw [hMemHdrPages]; exact hSrcFit) (by rw [hMemHdrPages]; exact hDstFit)
    hSrcStrict hDstStrict hDisj rfl rfl rfl rfl
    (by simp [lTail, mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_init])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k e e' _ => ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_step_simp, u32_one_add_ofNat]⟩) ?_
  intro eFin
  have hCopyPages : (copyMemWords memHdr (dst + UInt32.ofNat headerBytes)
      (fun k => memHdr.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) sz).pages =
      b1.mem.pages := by rw [copyMemWords_pages, hMemHdrPages]
  have hRecycleRun' : Wasm.TerminatesWith {} n recycleIdx
      { b1 with mem := releaseHeaderMemory (copyMemWords memHdr (dst + UInt32.ofNat headerBytes)
          (fun k => memHdr.read32 (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) sz) a }
      [.i32 a] (fun next vs => next = bRec ∧ vs = []) := by
    simpa [memHdr, memHdrWords, hSzEq, newCap, cap, sz] using hRecycleRun
  refine wp_retireTransferredArrayProg (rest := []) rfl rfl
    (by rw [hCopyPages]; exact hOldHdrIn) hRecycleRun' ?_
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have hGet14 : ({ params := (lLoop sz eFin).params, locals := (lLoop sz eFin).locals, values := [] } : Wasm.Locals).get 14 =
      some (.i32 (arraySlotAddr dst (UInt32.ofNat sz))) := by
    rw [← arraySlotAddr_ofNat_eq]; rfl
  refine wp_store32_local_step rfl hGet14 rfl (by rw [hSzEq]; exact hSlotIn) ?_
  have hPagesWr : 0 < (bRec.mem.write32 (arraySlotAddr dst (UInt32.ofNat sz)) val).pages := hPagesRec
  refine wp_retypeAddressValueProg hPagesWr rfl rfl rfl rfl rfl rfl ?_
  simp only [lLoop, mkLoc, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (17 < 3) by decide, show 17 < 3 + 16 by decide, show 17 - 3 = 14 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    List.length_cons, List.length_nil,
    show ¬ (17 < 3) by decide, show 17 < 3 + 16 by decide, show 17 - 3 = 14 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hSzEq]
  exact ⟨trivial, trivial⟩

/-- Shared/persistent (`hdr.refCount ≠ 1`) execution refinement for `pushTrustedFn`
(`fir_ext_Array_push`):
computes `newCap = 2 * (hdr.aux1.toNat + 1)`, allocates `arrayAllocBytes newCap`, writes header
`(1 + hdr.aux1, newCap)`, retains and copies all `sz` elements (`wp_copyElements_retain`),
consumes the input array's shared reference (`wp_consumeSharedArray`), stores `val` at
`arraySlotAddr dst hdr.aux1`, restores scratch word 0, and returns `dst`! -/
theorem pushTrusted_runs_shared_ok {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a dst val e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    {Inv : Nat → Wasm.Store Unit → Prop} {Post : Wasm.Store Unit → Prop}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes (2 * (hdr.aux1.toNat + 1)) < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes (2 * (hdr.aux1.toNat + 1))) dst)
    (hInv0 : Inv 0 { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker (1 + hdr.aux1)
          (UInt32.ofNat (2 * (hdr.aux1.toNat + 1)))
          (UInt32.ofNat (arrayAllocBytes (2 * (hdr.aux1.toNat + 1)))))
        dst (1 + hdr.aux1) (UInt32.ofNat (arrayAllocBytes (2 * (hdr.aux1.toNat + 1)))) )})
    (hIncStep : ∀ k s, k < hdr.aux1.toNat → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      ∃ s1,
        Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
        dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem })
    (hAfterCopy : ∀ sFin, Inv hdr.aux1.toNat sFin →
      ∃ hdrA,
        HeaderAt sFin.mem a hdrA ∧
        (hdrA.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdrA.refCount) ∧
        (arraySlotAddr dst hdr.aux1).toNat + 4 ≤ sFin.mem.pages * wasmPageBytes ∧
        0 < sFin.mem.pages ∧
        let sCons := consumeSharedStore sFin a hdrA
        Post { sCons with mem := sCons.mem.write32 (arraySlotAddr dst hdr.aux1) val }) :
    Wasm.TerminatesWith {} n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail)
      (fun st' out => Post st' ∧ out = .i32 dst :: tail) := by
  obtain ⟨inPlaceProg, hBody⟩ := pushTrusted_body_allocated hOomCall hAllocCall hRecycleCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set sz := hdr.aux1.toNat
  set newCap := 2 * (sz + 1)
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  have hNewCapLt : newCap < UInt32.size := by
    have hD : arrayAllocBytes newCap = (32 + 4 * newCap + 7) / 8 * 8 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    omega
  have hNewSizeLt : sz + 1 < UInt32.size := by
    dsimp [newCap] at hNewCapLt
    omega
  have hNewSizeEq : 1 + UInt32.ofNat sz = UInt32.ofNat (sz + 1) :=
    u32_one_add_ofNat sz
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val, Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 val],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  unfold pushAllocatedProg
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  rw [← hSzEq]
  let mkLoc : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Wasm.Locals :=
    fun addrW capW newCapW rcW cntW srcW dstW bytesW elW =>
      { params := [.i32 e0, .i32 a, .i32 val],
        locals := [.i32 addrW, .i32 (UInt32.ofNat sz), .i32 a, .i32 capW, .i32 newCapW,
          .i32 0, .i32 0, .i32 rcW, .i32 0, .i32 cntW, .i32 srcW, .i32 dstW, .i32 bytesW,
          .i32 0, .i32 0, .i32 elW],
        values := [] }
  change Wasm.wp n (growCapacityProg 4 12 7 oomIdx ++ []) _ b (mkLoc 0 hdr.aux2 0 0 0 0 0 0 0) {}
  refine wp_growCapacity_ok (base := sz) hNewCapLt rfl rfl rfl rfl rfl rfl rfl rfl ?_
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, mkLoc, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    show ¬ (7 < 3) by decide, show 7 < 3 + 16 by decide, show 7 - 3 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  change Wasm.wp n (allocationBytesProg 6 12 15 oomIdx ++ _) _ b
    (mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (sz + 1)) 0 0 0 0) {}
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (l1 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (sz + 1)) 0 0 (UInt32.ofNat (2 * newCap)) 0)
    (l2 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (2 * newCap)) 0 0 (UInt32.ofNat (2 * newCap)) 0)
    (l3 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (2 * newCap)) 0 0 (UInt32.ofNat (4 * newCap)) 0)
    (l4 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (4 * newCap)) 0 0 (UInt32.ofNat (4 * newCap)) 0)
    (l5 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (4 * newCap)) 0 0 (UInt32.ofNat (4 * newCap + headerBytes)) 0)
    (l6 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (4 * newCap + headerBytes)) 0 0 (UInt32.ofNat (4 * newCap + headerBytes)) 0)
    (l7 := mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat (4 * newCap + headerBytes)) 0 0 (UInt32.ofNat (4 * newCap + headerBytes + 4)) 0) ?_
  intro lOut hLOut _
  have hOutShape : ∃ cntW, lOut =
      mkLoc 0 (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes newCap)) 0 := by
    have hDef : arrayAllocBytes newCap = (32 + 4 * newCap + 7) / 8 * 8 := rfl
    have hB : headerBytes = 32 := rfl
    split at hLOut
    · next hM0 =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * newCap), by
        have hEq : 4 * newCap + headerBytes = arrayAllocBytes newCap := by rw [hDef, hB]; rw [hB] at hM0; omega
        rw [hEq]⟩
    · next hMNz =>
      rw [hLOut]
      exact ⟨UInt32.ofNat (4 * newCap + headerBytes), by
        have hEq : 4 * newCap + headerBytes + 4 = arrayAllocBytes newCap := by rw [hDef, hB]; rw [hB] at hMNz; omega
        rw [hEq]⟩
  obtain ⟨cntW, rfl⟩ := hOutShape
  simp only [Wasm.wp_localGet_cons, mkLoc, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (15 < 3) by decide, show 15 - 3 = 12 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hAllocRun.run ?_
  rintro b1' _ ⟨hEq1, rfl⟩; subst b1'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (3 < 3) by decide, show 3 < 3 + 16 by decide, show 3 - 3 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  change Wasm.wp n (initArrayHeaderProg 3 12 15 [.localGet 4, .const 1, .add] [.localGet 6] ++ _) _ b1
    (mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 cntW 0 0 (UInt32.ofNat (arrayAllocBytes newCap)) 0) {}
  have hExtentNat : (UInt32.ofNat (arrayAllocBytes newCap)).toNat = arrayAllocBytes newCap :=
    UInt32.toNat_ofNat_of_lt' hFits
  have hDstIn : dst.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
    exact Nat.le_trans
      (Nat.add_le_add_left (arrayAllocBytes_least newCap) dst.toNat)
      hAllocRun.extentInMemory
  let bHdrWords : Wasm.Store Unit := { b1 with mem := (writeHeader32Aux2 b1.mem dst
      ObjectKind.opaque.code ResidentArray.arrayMarker (UInt32.ofNat (sz + 1))
      (UInt32.ofNat newCap) (UInt32.ofNat (arrayAllocBytes newCap)) )}
  let bHdr : Wasm.Store Unit := { bHdrWords with mem := (ArrayTail.afterUsedSlots bHdrWords.mem
      dst (UInt32.ofNat (sz + 1)) (UInt32.ofNat (arrayAllocBytes newCap)) )}
  let lAlloc : Wasm.Locals :=
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 cntW 0 0
      (UInt32.ofNat (arrayAllocBytes newCap)) 0
  let lStart : Wasm.Locals :=
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0
      (UInt32.ofNat (headerBytes + 4 * (sz + 1))) 0 0
      (UInt32.ofNat (arrayAllocBytes newCap)) 0
  let lTail : Wasm.Locals :=
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0
      (UInt32.ofNat (arrayAllocBytes newCap)) 0 0
      (UInt32.ofNat (arrayAllocBytes newCap)) 0
  have hStart : Wasm.wp n (arrayTailStartProg 12 [.localGet 4, .const 1, .add])
      (fun result => result = .Fallthrough bHdrWords lStart) bHdrWords lAlloc {} := by
    simp [arrayTailStartProg, mkLoc, lAlloc, lStart, Wasm.Locals.get,
      Wasm.Locals.set?, u32_one_add_ofNat, u32_double_double, headerBytes]
  have hCapLe : sz + 1 ≤ newCap := by dsimp [newCap]; omega
  have hCoversNewCap := arrayAllocBytes_coversCapacity newCap
  have hLiveEndLeAlloc : headerBytes + 4 * (sz + 1) ≤ arrayAllocBytes newCap := by
    calc
      headerBytes + 4 * (sz + 1) ≤ headerBytes + 4 * newCap := by omega
      _ ≤ arrayAllocBytes newCap := hCoversNewCap
  have hCursorFit : headerBytes + 4 * (sz + 1) < UInt32.size := by
    exact Nat.lt_of_le_of_lt hLiveEndLeAlloc hFits
  have hCursorNat : (UInt32.ofNat (headerBytes + 4 * (sz + 1))).toNat =
      headerBytes + 4 * (sz + 1) := UInt32.toNat_ofNat_of_lt' hCursorFit
  have hSetTail : lStart.set? 12 (.i32 (UInt32.ofNat (arrayAllocBytes newCap))) = some lTail := by
    simp [lStart, lTail, mkLoc, Wasm.Locals.set?]
  have hTail := wp_arrayTailAfterUsedSlots
      (addressIndex := 3) (cursorIndex := 12) (endIndex := 15)
      (address := dst) (cursor := UInt32.ofNat (headerBytes + 4 * (sz + 1)))
      (endOffset := UInt32.ofNat (arrayAllocBytes newCap)) (size := sz + 1)
      (sizeWord := 1 + UInt32.ofNat sz) hStart
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by simp [lStart, mkLoc, Wasm.Locals.get])
      (by omega) rfl hSetTail
      (by
        rw [hNewSizeEq]
        exact UInt32.toNat_ofNat_of_lt' hNewSizeLt)
      hCursorNat
      (by
        rw [hCursorNat, hExtentNat]
        exact hLiveEndLeAlloc)
      (by rw [hExtentNat]; exact arrayAllocBytes_aligned newCap)
      (by rw [hExtentNat]; exact hAllocRun.extentNoWrap)
      (by rw [hExtentNat]; exact hAllocRun.extentInMemory)
  have hTail' := by simpa [bHdrWords, ← hNewSizeEq] using hTail
  refine wp_initArrayHeader_succ rfl rfl rfl rfl rfl hDstIn hTail' ?_
  have hInv0' : Inv 0 bHdr := by
    rw [← hSzEq, hNewSizeEq] at hInv0
    simpa [bHdr, bHdrWords] using hInv0
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  rw [hNewSizeEq]
  let lLoop : Nat → UInt32 → Wasm.Locals := fun k e =>
    mkLoc dst (UInt32.ofNat newCap) (UInt32.ofNat newCap) 0 (UInt32.ofNat k)
      (a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))
      (UInt32.ofNat (arrayAllocBytes newCap)) e
  change Wasm.wp n (copyElementsRetainProg 1 3 4 12 13 14 18 incIdx ++ consumeSharedArrayProg 1 5 10) _
    bHdr _ {}
  refine wp_copyElements_retain (lLoop := lLoop) (Inv := Inv)
    rfl hdr.aux1.toNat_lt hInv0' rfl rfl rfl rfl
    (by simp [mkLoc, lTail, lLoop, Wasm.Locals.set?, UInt32.add_comm])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k e e' _ => ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [mkLoc, lLoop, Wasm.Locals.set?, u32_cursor_step_simp, u32_one_add_ofNat]⟩)
    hIncStep ?_
  intro sFin eFin hInvFin
  obtain ⟨hdrA, hHdrA, hValidA, hSlotIn, hPagesFin, hPost⟩ := hAfterCopy sFin hInvFin
  refine wp_consumeSharedArray (rest := []) rfl hHdrA rfl rfl rfl rfl rfl hValidA ?_
  intro lOut hLOut
  rw [Wasm.wp_nil]; dsimp only
  have hPagesCons : 0 < (consumeSharedStore sFin a hdrA).mem.pages := by
    rw [consumeSharedStore_pages]; exact hPagesFin
  have hSlotInCons : (arraySlotAddr dst (UInt32.ofNat sz)).toNat + 4 ≤
      (consumeSharedStore sFin a hdrA).mem.pages * wasmPageBytes := by
    rw [consumeSharedStore_pages, hSzEq]; exact hSlotIn
  rcases hLOut with rfl | rfl
  · simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hGet14 : ({ params := (lLoop sz eFin).params, locals := (lLoop sz eFin).locals, values := [] } : Wasm.Locals).get 14 =
        some (.i32 (arraySlotAddr dst (UInt32.ofNat sz))) := by
      rw [← arraySlotAddr_ofNat_eq]; rfl
    refine wp_store32_local_step rfl hGet14 rfl hSlotInCons ?_
    refine wp_retypeAddressValueProg hPagesCons rfl rfl rfl rfl rfl rfl ?_
    simp only [lLoop, mkLoc, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show ¬ (17 < 3) by decide, show 17 < 3 + 16 by decide, show 17 - 3 = 14 by decide,
      ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      List.length_cons, List.length_nil,
      show ¬ (17 < 3) by decide, show 17 < 3 + 16 by decide, show 17 - 3 = 14 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hSzEq]
    exact ⟨hPost, trivial⟩
  · simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hGet14 : (Wasm.Locals.mk (lLoop sz eFin).params
        ((lLoop sz eFin).locals.set (10 - (lLoop sz eFin).params.length) (.i32 hdrA.refCount)) []).get 14 =
        some (.i32 (arraySlotAddr dst (UInt32.ofNat sz))) := by
      rw [← arraySlotAddr_ofNat_eq]; rfl
    refine wp_store32_local_step rfl hGet14 rfl hSlotInCons ?_
    refine wp_retypeAddressValueProg hPagesCons rfl rfl rfl rfl rfl rfl ?_
    simp only [lLoop, mkLoc, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show ¬ (17 < 3) by decide, show 17 < 3 + 16 by decide, show 17 - 3 = 14 by decide,
      ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      List.length_cons, List.length_nil,
      show ¬ (17 < 3) by decide, show 17 < 3 + 16 by decide, show 17 - 3 = 14 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hSzEq]
    exact ⟨hPost, trivial⟩

/-- Marked OOM trap of exclusive-grow `pushTrustedFn` when `arrayAllocBytes (2 * (hdr.aux2.toNat + 1))`
overflows `UInt32` (covering BOTH `growCapacityBody` overflow AND `allocationBytesBody` overflow!). -/
theorem pushTrusted_runs_grow_exclusive_oom_overflow {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx recycleIdx incIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a val e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hFull : ¬ (hdr.aux1 < hdr.aux2))
    (hOverflow : UInt32.size ≤ arrayAllocBytes (2 * (hdr.aux2.toNat + 1))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨inPlaceProg, hBody⟩ := pushTrusted_body_allocated hOomCall hAllocCall hRecycleCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  set cap := hdr.aux2.toNat
  set newCap := 2 * (cap + 1)
  have hCapEq : UInt32.ofNat cap = hdr.aux2 := UInt32.ofNat_toNat
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val, Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 val],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ltU_cons, ite_eq_right hFull]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  unfold pushAllocatedProg
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  rw [← hCapEq]
  by_cases hNewCapOvf : UInt32.size ≤ newCap
  · refine wp_conseq (P := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
      (by rintro _ rfl; rfl) ?_
    exact wp_growCapacity_oom (rest := []) (base := cap) hdr.aux2.toNat_lt hNewCapOvf
      hOomTrap rfl rfl rfl rfl rfl rfl rfl rfl
  · have hNewCapLt : newCap < UInt32.size := Nat.lt_of_not_ge hNewCapOvf
    refine wp_growCapacity_ok (rest := []) (base := cap) hNewCapLt rfl rfl rfl rfl rfl rfl rfl rfl ?_
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil,
      show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
      show ¬ (7 < 3) by decide, show 7 < 3 + 16 by decide, show 7 - 3 = 4 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    refine wp_conseq (P := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
      (by rintro _ rfl; rfl) ?_
    exact wp_allocationBytesProg_oom (cap := newCap) hNewCapLt hOverflow hOomTrap
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Marked OOM trap of shared `pushTrustedFn` when `arrayAllocBytes (2 * (hdr.aux1.toNat + 1))`
overflows `UInt32` (covering BOTH `sharedPushCapacityBody` overflow AND `allocationBytesBody` overflow!). -/
theorem pushTrusted_runs_shared_oom_overflow {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx recycleIdx incIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {a val e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOverflow : UInt32.size ≤ arrayAllocBytes (2 * (hdr.aux1.toNat + 1))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨inPlaceProg, hBody⟩ := pushTrusted_body_allocated hOomCall hAllocCall hRecycleCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  set sz := hdr.aux1.toNat
  set newCap := 2 * (sz + 1)
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val, Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 val],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  unfold pushAllocatedProg
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  rw [← hSzEq]
  by_cases hNewCapOvf : UInt32.size ≤ newCap
  · refine wp_conseq (P := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
      (by rintro _ rfl; rfl) ?_
    exact wp_growCapacity_oom (rest := []) (base := sz) hdr.aux1.toNat_lt hNewCapOvf
      hOomTrap rfl rfl rfl rfl rfl rfl rfl rfl
  · have hNewCapLt : newCap < UInt32.size := Nat.lt_of_not_ge hNewCapOvf
    refine wp_growCapacity_ok (rest := []) (base := sz) hNewCapLt rfl rfl rfl rfl rfl rfl rfl rfl ?_
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil,
      show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
      show ¬ (7 < 3) by decide, show 7 < 3 + 16 by decide, show 7 - 3 = 4 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    refine wp_conseq (P := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
      (by rintro _ rfl; rfl) ?_
    exact wp_allocationBytesProg_oom (cap := newCap) hNewCapLt hOverflow hOomTrap
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- OOM trap propagation through exclusive-grow `pushTrustedFn` when `ResidentAllocator.allocateFunction` traps. -/
theorem pushTrusted_runs_grow_exclusive_oom_alloc {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {a val e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hFull : ¬ (hdr.aux1 < hdr.aux2))
    (hFits : arrayAllocBytes (2 * (hdr.aux2.toNat + 1)) < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes (2 * (hdr.aux2.toNat + 1))))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail) {} =
        .Trap bOom "unreachable" := by
  obtain ⟨inPlaceProg, hBody⟩ := pushTrusted_body_allocated hOomCall hAllocCall hRecycleCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set cap := hdr.aux2.toNat
  set newCap := 2 * (cap + 1)
  have hCapEq : UInt32.ofNat cap = hdr.aux2 := UInt32.ofNat_toNat
  have hNewCapLt : newCap < UInt32.size := by
    have hD : arrayAllocBytes newCap = (32 + 4 * newCap + 7) / 8 * 8 := rfl
    have hU : UInt32.size = 4294967296 := rfl; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val, Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 val],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [hExcl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ltU_cons, ite_eq_right hFull]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  unfold pushAllocatedProg
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  rw [← hCapEq]
  refine wp_growCapacity_ok (rest := []) (base := cap) hNewCapLt rfl rfl rfl rfl rfl rfl rfl rfl ?_
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    show ¬ (7 < 3) by decide, show 7 < 3 + 16 by decide, show 7 - 3 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro lOut hLOut hBytesOut
  have hVOut : lOut.values = [] := by split at hLOut <;> simp [hLOut]
  rw [← locals_withValues_eq_self hVOut]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hBytesOut]
  exact wp_call_trap hAllocOom rfl

/-- OOM trap propagation through shared `pushTrustedFn` when `ResidentAllocator.allocateFunction` traps. -/
theorem pushTrusted_runs_shared_oom_alloc {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {a val e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes (2 * (hdr.aux1.toNat + 1)) < UInt32.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes (2 * (hdr.aux1.toNat + 1))))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail) {} =
        .Trap bOom "unreachable" := by
  obtain ⟨inPlaceProg, hBody⟩ := pushTrusted_body_allocated hOomCall hAllocCall hRecycleCall hIncCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1]; rfl
  have hLoc : gf.locals = List.replicate 16 .i32 := by rw [hSig.2.1]; rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hW6 : hdr.words[6]? = some hdr.aux2 := rfl
  have hW2 : hdr.words[2]? = some hdr.refCount := rfl
  set sz := hdr.aux1.toNat
  set newCap := 2 * (sz + 1)
  have hSzEq : UInt32.ofNat sz = hdr.aux1 := UInt32.ofNat_toNat
  have hNewCapLt : newCap < UInt32.size := by
    have hD : arrayAllocBytes newCap = (32 + 4 * newCap + 7) / 8 * 8 := rfl
    have hU : UInt32.size = 4294967296 := rfl; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val, Wasm.Value.i32 a, Wasm.Value.i32 e0] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 e0, Wasm.Value.i32 a, Wasm.Value.i32 val],
        locals := List.replicate 16 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_wrap_extend,
    Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 1 < 3 by decide, show ¬ (5 < 3) by decide, show 5 < 3 + 16 by decide, show 5 - 3 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 5) hHdr hW5 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 16 by decide, show 4 - 3 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 6) hHdr hW6 ?_
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 1 < 3 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_load_hdr (i := 2) hHdr hW2 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hShared,
    Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (9 < 3) by decide, show 9 < 3 + 16 by decide, show 9 - 3 = 6 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  unfold pushAllocatedProg
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.append_assoc, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 3) by decide, show 8 < 3 + 16 by decide, show 8 - 3 = 5 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  rw [← hSzEq]
  refine wp_growCapacity_ok (rest := []) (base := sz) hNewCapLt rfl rfl rfl rfl rfl rfl rfl rfl ?_
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (6 < 3) by decide, show 6 < 3 + 16 by decide, show 6 - 3 = 3 by decide,
    show ¬ (7 < 3) by decide, show 7 < 3 + 16 by decide, show 7 - 3 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_allocationBytesProg_ok hFits rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro lOut hLOut hBytesOut
  have hVOut : lOut.values = [] := by split at hLOut <;> simp [hLOut]
  rw [← locals_withValues_eq_self hVOut]
  simp only [Wasm.wp_localGet_cons, locals_get_withValues _ hBytesOut]
  exact wp_call_trap hAllocOom rfl

end ExecutionRefinements

/-! ## Section 3: Full `Allocating` / `StoreView` (Reuse / Bump / Marked OOM) Dispatch -/

section AllocatingDispatch

/-- Complete 3-way dispatch for bare-block array allocation (`arrayAllocBytes cap`) over
`LinkerAllocBlock.Allocating n R view full ends start g`:
1. **Free-list reuse:** `takeExact released (arrayAllocBytes cap) = some (blk, rest)`
   → returns `blk.address.value` with `FreeLists`, `AtFrontier`, and `ApartFrom`.
2. **Frontier bump:** `takeExact = none` and `frontier + bytes < UInt32.size` and
   `pagesFor (frontier + bytes) ≤ b.memoryCap n 0` → returns `frontier` with `AtFrontier`,
   `FreeLists`, and page-cap preservation.
3. **Marked OOM:** `takeExact = none` and either `UInt32.size ≤ frontier + bytes` or
   `b.memoryCap n 0 < pagesFor (frontier + bytes)` → traps in `setFrontierStore b g oomFrontierMark`
   with `full` and `view` preserved! -/
theorem array_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g allocIdx cap : Nat} {gAlloc : Wasm.Function}
    {a : Wasm.Store Host} {b : Wasm.Store Unit}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hFits : arrayAllocBytes cap < UInt32.size) :
    let bytes := arrayAllocBytes cap
    let s := a.host.runtime.heap
    (∃ blk rest place value,
      ReleasedBlockIndex.takeExact s.released bytes = some (blk, rest) ∧
      (place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y) ∧
      blk.bytes = bytes ∧
      heapBase ≤ blk.address.value ∧
      blk.address.value + bytes ≤ s.heapCursor ∧
      (∀ y ∈ rest, SpecHeap.Apart blk y) ∧
      AtFrontier { b with mem := b.mem.write32 place value } g s.heapCursor ∧
      FreeLists (b.mem.write32 place value) s.heapCursor rest ∧
      Wasm.TerminatesWith {} n allocIdx b [.i32 (UInt32.ofNat bytes)]
        (fun b1 vs => b1 = { b with mem := b.mem.write32 place value } ∧
          vs = [.i32 (UInt32.ofNat blk.address.value)])) ∨
    (ReleasedBlockIndex.takeExact s.released bytes = none ∧
      s.heapCursor + bytes < UInt32.size ∧
      pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0 ∧
      AtFrontier (bumped b g (s.heapCursor + bytes)) g (s.heapCursor + bytes) ∧
      FreeLists (bumped b g (s.heapCursor + bytes)).mem (s.heapCursor + bytes) s.released ∧
      (bumped b g (s.heapCursor + bytes)).mem.pages ≤ (bumped b g (s.heapCursor + bytes)).memoryCap n 0 ∧
      Wasm.TerminatesWith {} n allocIdx b [.i32 (UInt32.ofNat bytes)]
        (fun b1 vs => b1 = bumped b g (s.heapCursor + bytes) ∧
          vs = [.i32 (UInt32.ofNat s.heapCursor)])) ∨
    (ReleasedBlockIndex.takeExact s.released bytes = none ∧
      (UInt32.size ≤ s.heapCursor + bytes ∨
        b.memoryCap n 0 < pagesFor (s.heapCursor + bytes)) ∧
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b ∧
      ∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n allocIdx b [.i32 (UInt32.ofNat bytes)] {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
  have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
    rw [hClosed]; simpa using hAllocFound
  cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (arrayAllocBytes cap) with
  | some p =>
    rcases p with ⟨blk, rest⟩
    obtain ⟨place, value, hPl, hBy, hBa, hLi, hAp, hAt1, hLi1, hRun⟩ :=
      allocBlock_storeView_reuse sv hBase hAllocAdapt hNotImp hAt hTake
    exact Or.inl ⟨blk, rest, place, value, hTake, hPl, hBy, hBa, hLi, hAp, hAt1, hLi1, hRun⟩
  | none =>
    by_cases hRoom : a.host.runtime.heap.heapCursor + arrayAllocBytes cap < UInt32.size ∧
        pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) ≤ b.memoryCap n 0
    · obtain ⟨hAt1, hLi1, hCap1, hRun⟩ :=
        allocBlock_storeView_bump sv hBase (alloc.cap rel) hAllocAdapt hNotImp hAt hMem32
          hTake (arrayAllocBytes_least cap) (arrayAllocBytes_aligned cap) hRoom.1 hRoom.2
      exact Or.inr (Or.inl ⟨hTake, hRoom.1, hRoom.2, hAt1, hLi1, hCap1, hRun⟩)
    · have hOomCond : UInt32.size ≤ a.host.runtime.heap.heapCursor + arrayAllocBytes cap ∨
          b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) ∧
            b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) := by
        by_cases hU : a.host.runtime.heap.heapCursor + arrayAllocBytes cap < UInt32.size
        · right
          have hP : b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) := by
            have := mt (And.intro hU) hRoom; omega
          exact ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hP, hP⟩
        · exact Or.inl (Nat.le_of_not_lt hU)
      have hTrap := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
        hTake (arrayAllocBytes_least cap) (arrayAllocBytes_aligned cap) hFits hOomCond
      obtain ⟨hFull, hView⟩ := alloc.oom rel
      refine Or.inr (Or.inr ⟨hTake, ?_, hFull, hView, hTrap⟩)
      rcases hOomCond with hL | ⟨_, hR⟩
      · exact Or.inl hL
      · exact Or.inr hR

/-- End-to-end marked-OOM theorem for `allocateEmptyFn` over `Allocating`:
covers BOTH `arrayAllocBytes cap ≥ UInt32.size` (arithmetic overflow) AND allocator exhaustion
(`takeExact = none` with `heapCursor + bytes ≥ UInt32.size` or `memoryCap < pagesFor`),
preserving `full` and `view`! -/
theorem allocateEmpty_allocating_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx oomIdx allocIdx cap : Nat} {gf gAlloc gOom : Wasm.Function}
    {a : Wasm.Store Host} {b : Wasm.Store Unit} {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm allocateEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hCapLt : cap < UInt32.size)
    (hOomCase : UInt32.size ≤ arrayAllocBytes cap ∨
      (ReleasedBlockIndex.takeExact a.host.runtime.heap.released (arrayAllocBytes cap) = none ∧
        (UInt32.size ≤ a.host.runtime.heap.heapCursor + arrayAllocBytes cap ∨
          b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap)))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b (.i32 (UInt32.ofNat cap) :: tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBase).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  refine ⟨hFull, hView, ?_⟩
  by_cases hFits : arrayAllocBytes cap < UInt32.size
  · obtain ⟨hTake, hExh⟩ := hOomCase.resolve_left (Nat.not_le.mpr hFits)
    have hOomCond : UInt32.size ≤ a.host.runtime.heap.heapCursor + arrayAllocBytes cap ∨
        b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) ∧
          b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) := by
      rcases hExh with hL | hR
      · exact Or.inl hL
      · exact Or.inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hR, hR⟩
    have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
    have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
      rw [hClosed]; simpa using hAllocFound
    have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
      hTake (arrayAllocBytes_least cap) (arrayAllocBytes_aligned cap) hFits hOomCond
    exact allocateEmpty_runs_oom_alloc hClosed hOomCall hAllocCall hAdapt hFound hFits hAllocOom
  · exact allocateEmpty_runs_oom_overflow hClosed hOomCall hAllocCall hAdapt hFound
      hOomAdapt hOomFound hGlobal hCapLt (Nat.le_of_not_lt hFits)

/-- End-to-end `Allocating` marked-OOM theorem for `Array.emptyWithCapacity` on an immediate `Nat`
capacity (`cap ≤ maxImmediatePayload`): covers BOTH arithmetic overflow and allocator exhaustion,
preserving `full` and `view`! -/
theorem emptyWithCapacity_allocating_immediate_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx allocEmptyIdx oomIdx allocIdx cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {gf gAE gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {erasedW : UInt32} {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm emptyWithCapacityFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hOomCase : UInt32.size ≤ arrayAllocBytes cap ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released (arrayAllocBytes cap) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes cap ∨
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes cap)))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hCapLt : cap < UInt32.size := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl; omega
  obtain ⟨hFull, hView, hAEOom⟩ := allocateEmpty_allocating_oom (tail := []) alloc rel
    hClosed hMem32 hOomCall hAllocCall hAEAdapt hAEFound hAllocAdapt hAllocFound
    hOomAdapt hOomFound hCapLt hOomCase
  exact ⟨hFull, hView, emptyWithCapacity_runs_immediate_oom hClosed hOomCall hAECall hAdapt hFound hAEOom⟩

/-- End-to-end `Allocating` marked-OOM theorem for `Array.mkEmpty` on an immediate `Nat`
capacity (`cap ≤ maxImmediatePayload`): covers BOTH arithmetic overflow and allocator exhaustion,
preserving `full` and `view`! -/
theorem mkEmpty_allocating_immediate_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx allocEmptyIdx oomIdx allocIdx cap : Nat} {hImm : cap ≤ maxImmediatePayload}
    {gf gAE gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {erasedW : UInt32} {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm mkEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hOomCase : UInt32.size ≤ arrayAllocBytes cap ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released (arrayAllocBytes cap) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes cap ∨
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes cap)))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImm).value), .i32 erasedW] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hCapLt : cap < UInt32.size := by
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl; omega
  obtain ⟨hFull, hView, hAEOom⟩ := allocateEmpty_allocating_oom (tail := []) alloc rel
    hClosed hMem32 hOomCall hAllocCall hAEAdapt hAEFound hAllocAdapt hAllocFound
    hOomAdapt hOomFound hCapLt hOomCase
  exact ⟨hFull, hView, mkEmpty_runs_immediate_oom hClosed hOomCall hAECall hAdapt hFound hAEOom⟩

/-- End-to-end `Allocating` marked-OOM theorem for `Array.emptyWithCapacity` on ANY valid heap `Nat`
(`> maxImmediatePayload`, 1-limb or multi-limb), preserving `full` and `view`! -/
theorem emptyWithCapacity_allocating_bigNat_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx allocEmptyIdx oomIdx allocIdx : Nat} {gf gAE gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a erasedW : UInt32} {hdr : Header}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm emptyWithCapacityFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hBase : heapBase ≤ a.toNat)
    (hAlign : a.toNat % 8 = 0)
    (hLive : (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) ∨
      (hdr.flags = persistentFlag + liveFlag ∧ hdr.refCount = 0))
    (hKind : hdr.kind = .natural)
    (hAux0 : hdr.aux0 = bigNaturalMarker)
    (hAux3 : hdr.aux3 = 0)
    (hLimbsPos : hdr.aux1 ≠ 0)
    (hOneLimb : hdr.aux1 = 1 →
      hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) ∧
      a.toNat + headerBytes + naturalLimbBytes ≤ b.mem.pages * wasmPageBytes ∧
      (b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = 0 →
        UInt32.ofNat maxImmediatePayload < b.mem.read32 (a + UInt32.ofNat headerBytes))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 erasedW] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBaseH : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBaseH).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  exact ⟨hFull, hView, emptyWithCapacity_runs_bigNat_oom hClosed hOomCall hAllocCall hAECall
    hAdapt hFound hAEAdapt hAEFound hOomAdapt hOomFound hGlobal
    hHdr hBase hAlign hLive hKind hAux0 hAux3 hLimbsPos hOneLimb⟩

/-- End-to-end `Allocating` marked-OOM theorem for `Array.mkEmpty` on ANY valid heap `Nat`
(`> maxImmediatePayload`, 1-limb or multi-limb), preserving `full` and `view`! -/
theorem mkEmpty_allocating_bigNat_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx allocEmptyIdx oomIdx allocIdx : Nat} {gf gAE gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a erasedW : UInt32} {hdr : Header}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration ResidentArray.allocateEmptyName) = some allocEmptyIdx)
    (hAdapt : FirTalos.function sm mkEmptyFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hBase : heapBase ≤ a.toNat)
    (hAlign : a.toNat % 8 = 0)
    (hLive : (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) ∨
      (hdr.flags = persistentFlag + liveFlag ∧ hdr.refCount = 0))
    (hKind : hdr.kind = .natural)
    (hAux0 : hdr.aux0 = bigNaturalMarker)
    (hAux3 : hdr.aux3 = 0)
    (hLimbsPos : hdr.aux1 ≠ 0)
    (hOneLimb : hdr.aux1 = 1 →
      hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) ∧
      a.toNat + headerBytes + naturalLimbBytes ≤ b.mem.pages * wasmPageBytes ∧
      (b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = 0 →
        UInt32.ofNat maxImmediatePayload < b.mem.read32 (a + UInt32.ofNat headerBytes))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 erasedW] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBaseH : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBaseH).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  exact ⟨hFull, hView, mkEmpty_runs_bigNat_oom hClosed hOomCall hAllocCall hAECall
    hAdapt hFound hAEAdapt hAEFound hOomAdapt hOomFound hGlobal
    hHdr hBase hAlign hLive hKind hAux0 hAux3 hLimbsPos hOneLimb⟩

/-- Unified `Allocating` marked-OOM theorem for shared `swapTrustedFn` (overflow OR allocator OOM). -/
theorem swapTrusted_allocating_shared_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx oomIdx allocIdx incIdx swapElemIdx : Nat} {gf gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a e0 p1 p2 : UInt32} {hdr : Header}
    {i j : Nat} {hi : i ≤ maxImmediatePayload} {hj : j ≤ maxImmediatePayload}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hSwapCall : FirTalos.callIndex? sm (.declaration ResidentArray.swapElementsName) = some swapElemIdx)
    (hAdapt : FirTalos.function sm swapTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOomCase : UInt32.size ≤ arrayAllocBytes hdr.aux1.toNat ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released (arrayAllocBytes hdr.aux1.toNat) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat ∨
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat)))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 p2, .i32 p1,
          .i32 (UInt32.ofNat (Word32.encodeImmediate j hj).value),
          .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBase).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  refine ⟨hFull, hView, ?_⟩
  by_cases hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size
  · obtain ⟨hTake, hExh⟩ := hOomCase.resolve_left (Nat.not_le.mpr hFits)
    have hOomCond : UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat ∨
        b.mem.pages < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat) ∧
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat) := by
      rcases hExh with hL | hR
      · exact Or.inl hL
      · exact Or.inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hR, hR⟩
    have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
    have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
      rw [hClosed]; simpa using hAllocFound
    have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
      hTake (arrayAllocBytes_least _) (arrayAllocBytes_aligned _) hFits hOomCond
    exact swapTrusted_runs_shared_oom_alloc hClosed hOomCall hAllocCall hIncCall hSwapCall
      hAdapt hFound hHdr hShared hFits hAllocOom
  · exact swapTrusted_runs_shared_oom_overflow hClosed hOomCall hAllocCall hIncCall hSwapCall
      hAdapt hFound hOomAdapt hOomFound hGlobal hHdr hShared (Nat.le_of_not_lt hFits)

/-- Unified `Allocating` marked-OOM theorem for shared `popTrustedFn` (overflow OR allocator OOM). -/
theorem popTrusted_allocating_shared_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx oomIdx allocIdx incIdx : Nat} {gf gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a e0 : UInt32} {hdr : Header}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOomCase : UInt32.size ≤ arrayAllocBytes (hdr.aux1.toNat - 1) ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released (arrayAllocBytes (hdr.aux1.toNat - 1)) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes (hdr.aux1.toNat - 1) ∨
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes (hdr.aux1.toNat - 1))))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBase).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  refine ⟨hFull, hView, ?_⟩
  by_cases hFits : arrayAllocBytes (hdr.aux1.toNat - 1) < UInt32.size
  · obtain ⟨hTake, hExh⟩ := hOomCase.resolve_left (Nat.not_le.mpr hFits)
    have hOomCond : UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes (hdr.aux1.toNat - 1) ∨
        b.mem.pages < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes (hdr.aux1.toNat - 1)) ∧
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes (hdr.aux1.toNat - 1)) := by
      rcases hExh with hL | hR
      · exact Or.inl hL
      · exact Or.inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hR, hR⟩
    have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
    have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
      rw [hClosed]; simpa using hAllocFound
    have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
      hTake (arrayAllocBytes_least _) (arrayAllocBytes_aligned _) hFits hOomCond
    exact popTrusted_runs_shared_oom_alloc hClosed hOomCall hAllocCall hIncCall
      hAdapt hFound hHdr hShared hFits hAllocOom
  · exact popTrusted_runs_shared_oom_overflow hClosed hOomCall hAllocCall hIncCall
      hAdapt hFound hOomAdapt hOomFound hGlobal hHdr hShared (Nat.le_of_not_lt hFits)

/-- Unified `Allocating` marked-OOM theorem for shared `usetTrustedFn` (overflow OR allocator OOM). -/
theorem usetTrusted_allocating_shared_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx oomIdx allocIdx incIdx : Nat} {gf gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a i val e0 p0 : UInt32} {hdr : Header}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm usetTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOomCase : UInt32.size ≤ arrayAllocBytes hdr.aux1.toNat ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released (arrayAllocBytes hdr.aux1.toNat) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat ∨
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat)))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 p0, .i32 val, .i32 i, .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBase).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  refine ⟨hFull, hView, ?_⟩
  by_cases hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size
  · obtain ⟨hTake, hExh⟩ := hOomCase.resolve_left (Nat.not_le.mpr hFits)
    have hOomCond : UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat ∨
        b.mem.pages < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat) ∧
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat) := by
      rcases hExh with hL | hR
      · exact Or.inl hL
      · exact Or.inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hR, hR⟩
    have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
    have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
      rw [hClosed]; simpa using hAllocFound
    have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
      hTake (arrayAllocBytes_least _) (arrayAllocBytes_aligned _) hFits hOomCond
    exact usetTrusted_runs_shared_oom_alloc hClosed hOomCall hAllocCall hIncCall
      hAdapt hFound hHdr hShared hFits hAllocOom
  · exact usetTrusted_runs_shared_oom_overflow hClosed hOomCall hAllocCall hIncCall
      hAdapt hFound hOomAdapt hOomFound hGlobal hHdr hShared (Nat.le_of_not_lt hFits)

/-- Unified `Allocating` marked-OOM theorem for shared cold `setTrustedFn` (overflow OR allocator OOM). -/
theorem setTrusted_allocating_shared_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx oomIdx allocIdx incIdx : Nat} {gf gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a val e0 p0 : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload} {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm setTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOomCase : UInt32.size ≤ arrayAllocBytes hdr.aux1.toNat ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released (arrayAllocBytes hdr.aux1.toNat) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat ∨
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat)))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 p0, .i32 val, .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
          .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBase).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  refine ⟨hFull, hView, ?_⟩
  by_cases hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size
  · obtain ⟨hTake, hExh⟩ := hOomCase.resolve_left (Nat.not_le.mpr hFits)
    have hOomCond : UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat ∨
        b.mem.pages < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat) ∧
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes hdr.aux1.toNat) := by
      rcases hExh with hL | hR
      · exact Or.inl hL
      · exact Or.inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hR, hR⟩
    have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
    have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
      rw [hClosed]; simpa using hAllocFound
    have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
      hTake (arrayAllocBytes_least _) (arrayAllocBytes_aligned _) hFits hOomCond
    exact setTrusted_runs_shared_oom_alloc hClosed hOomCall hAllocCall hIncCall
      hAdapt hFound hHdr hShared hFits hAllocOom
  · exact setTrusted_runs_shared_oom_overflow hClosed hOomCall hAllocCall hIncCall
      hAdapt hFound hOomAdapt hOomFound hGlobal hHdr hShared (Nat.le_of_not_lt hFits)

/-- Unified `Allocating` marked-OOM theorem for exclusive-grow `pushTrustedFn`
(capacity/bytes overflow OR allocator OOM). -/
theorem pushTrusted_allocating_grow_exclusive_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a val e0 : UInt32} {hdr : Header}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hExcl : hdr.refCount = 1)
    (hFullArr : ¬ (hdr.aux1 < hdr.aux2))
    (hOomCase : UInt32.size ≤ arrayAllocBytes (2 * (hdr.aux2.toNat + 1)) ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released
          (arrayAllocBytes (2 * (hdr.aux2.toNat + 1))) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux2.toNat + 1)) ∨
          b.memoryCap n 0 < pagesFor
            (aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux2.toNat + 1)))))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBase).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  refine ⟨hFull, hView, ?_⟩
  by_cases hFits : arrayAllocBytes (2 * (hdr.aux2.toNat + 1)) < UInt32.size
  · obtain ⟨hTake, hExh⟩ := hOomCase.resolve_left (Nat.not_le.mpr hFits)
    have hOomCond : UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux2.toNat + 1)) ∨
        b.mem.pages < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux2.toNat + 1))) ∧
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux2.toNat + 1))) := by
      rcases hExh with hL | hR
      · exact Or.inl hL
      · exact Or.inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hR, hR⟩
    have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
    have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
      rw [hClosed]; simpa using hAllocFound
    have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
      hTake (arrayAllocBytes_least _) (arrayAllocBytes_aligned _) hFits hOomCond
    exact pushTrusted_runs_grow_exclusive_oom_alloc hClosed hOomCall hAllocCall hRecycleCall hIncCall
      hAdapt hFound hHdr hExcl hFullArr hFits hAllocOom
  · exact pushTrusted_runs_grow_exclusive_oom_overflow hClosed hOomCall hAllocCall hRecycleCall hIncCall
      hAdapt hFound hOomAdapt hOomFound hGlobal hHdr hExcl hFullArr (Nat.le_of_not_lt hFits)

/-- Unified `Allocating` marked-OOM theorem for shared `pushTrustedFn`
(capacity/bytes overflow OR allocator OOM). -/
theorem pushTrusted_allocating_shared_oom {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {start g idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf gAlloc gOom : Wasm.Function}
    {aH : Wasm.Store Host} {b : Wasm.Store Unit} {a val e0 : UInt32} {hdr : Header}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (hClosed : n.imports = [])
    (hMem32 : n.memIs64 = false)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRecycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocAdapt : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hOomCase : UInt32.size ≤ arrayAllocBytes (2 * (hdr.aux1.toNat + 1)) ∨
      (ReleasedBlockIndex.takeExact aH.host.runtime.heap.released
          (arrayAllocBytes (2 * (hdr.aux1.toNat + 1))) = none ∧
        (UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux1.toNat + 1)) ∨
          b.memoryCap n 0 < pagesFor
            (aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux1.toNat + 1)))))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 val, .i32 a, .i32 e0] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ aH.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hGlobal : g < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp (atFrontier_of_storeView sv hBase).global).1
  obtain ⟨hFull, hView⟩ := alloc.oom rel
  refine ⟨hFull, hView, ?_⟩
  by_cases hFits : arrayAllocBytes (2 * (hdr.aux1.toNat + 1)) < UInt32.size
  · obtain ⟨hTake, hExh⟩ := hOomCase.resolve_left (Nat.not_le.mpr hFits)
    have hOomCond : UInt32.size ≤ aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux1.toNat + 1)) ∨
        b.mem.pages < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux1.toNat + 1))) ∧
          b.memoryCap n 0 < pagesFor (aH.host.runtime.heap.heapCursor + arrayAllocBytes (2 * (hdr.aux1.toNat + 1))) := by
      rcases hExh with hL | hR
      · exact Or.inl hL
      · exact Or.inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hR, hR⟩
    have hNotImp : n.imports[allocIdx]? = none := by rw [hClosed]; simp
    have hAt : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by
      rw [hClosed]; simpa using hAllocFound
    have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAdapt hNotImp hAt hMem32
      hTake (arrayAllocBytes_least _) (arrayAllocBytes_aligned _) hFits hOomCond
    exact pushTrusted_runs_shared_oom_alloc hClosed hOomCall hAllocCall hRecycleCall hIncCall
      hAdapt hFound hHdr hShared hFits hAllocOom
  · exact pushTrusted_runs_shared_oom_overflow hClosed hOomCall hAllocCall hRecycleCall hIncCall
      hAdapt hFound hOomAdapt hOomFound hGlobal hHdr hShared (Nat.le_of_not_lt hFits)

end AllocatingDispatch

/-! ## Section 4: Exact Headroom, Capacity-Doubling, & `ArrayWriteHost` Design Audit -/

section HeadroomAudit

/-- Exact 16-byte spare headroom on every `Array.push` growth or shared-copy allocation:
`ResidentArray` allocates `40 + 8 * xs.size`, while `Contract.objectBytes` charges `56 + 8 * xs.size`. -/
theorem push_allocBytes_exact_margin (xs : Array (Spec.Value .bits32)) (v : Spec.Value .bits32) :
    arrayAllocBytes (2 * (xs.size + 1)) + 16 = objectBytes (.array (xs.push v)) := by
  rw [arrayAllocBytes_eq_of_even]
  simp only [objectBytes, Array.size_push, headerBytes]

/-- Whenever `cap > maxImmediatePayload` (any heap `Nat`), `Array.mkEmpty cap`'s `SmallRun`
charge exceeds `UInt32.size`, so `SmallRun` unconditionally admits the marked OOM trap proved
in `mkEmpty_runs_bigNat_oom`. -/
theorem mkEmpty_bigNat_exceeds_uint32 {cap : Nat} (hBig : maxImmediatePayload < cap) :
    UInt32.size ≤ objectBytes (.array #[]) + reservedBytes ``Array.mkEmpty #[.erased, .tagged cap] := by
  have hRes : reservedBytes ``Array.mkEmpty #[.erased, .tagged cap] = 4 * cap := rfl
  have hMax : maxImmediatePayload = 2147483647 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  rw [hRes]; simp only [objectBytes]; omega

/-- Whenever `cap > maxImmediatePayload` (any heap `Nat`), `Array.emptyWithCapacity cap`'s `SmallRun`
charge exceeds `UInt32.size`, so `SmallRun` unconditionally admits the marked OOM trap proved
in `emptyWithCapacity_runs_bigNat_oom`. -/
theorem emptyWithCapacity_bigNat_exceeds_uint32 {cap : Nat} (hBig : maxImmediatePayload < cap) :
    UInt32.size ≤ objectBytes (.array #[]) +
      reservedBytes ``Array.emptyWithCapacity #[.erased, .tagged cap] := by
  have hRes : reservedBytes ``Array.emptyWithCapacity #[.erased, .tagged cap] = 4 * cap := rfl
  have hMax : maxImmediatePayload = 2147483647 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  rw [hRes]; simp only [objectBytes]; omega

/-- Whenever `Array.push`'s capacity-doubling allocation overflows `UInt32.size`, the ideal
`Contract.objectBytes (.array (xs.push v))` also exceeds `UInt32.size` (with 16 bytes to spare),
so `SmallRun` always admits the marked OOM traps in `pushTrusted_runs_*_oom_overflow`. -/
theorem push_grow_overflow_exceeds_uint32 (xs : Array (Spec.Value .bits32)) (v : Spec.Value .bits32)
    (hOvf : UInt32.size ≤ arrayAllocBytes (2 * (xs.size + 1))) :
    UInt32.size ≤ objectBytes (.array (xs.push v)) := by
  have h := push_allocBytes_exact_margin xs v
  omega

/-- Exact capacity after `k` exclusive pushes starting from `Array.mkEmpty 0` under
`ResidentArray`'s `2 * (cap + 1)` doubling schedule (`0 → 2 → 6 → 14 → 30 → ...`). -/
def wasmPushCap : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let c := wasmPushCap k
    if k < c then c else 2 * (c + 1)

/-- Cumulative Wasm bytes allocated across `mkEmpty 0` followed by `k` exclusive pushes
under `ResidentArray`'s doubling schedule, **assuming ZERO free-list reuse** (worst case). -/
def wasmPushSeqBytes : Nat → Nat
  | 0 => arrayAllocBytes 0
  | k + 1 =>
    let c := wasmPushCap k
    wasmPushSeqBytes k + (if k < c then 0 else arrayAllocBytes (2 * (c + 1)))

/-- Cumulative `Contract.objectBytes` charged by `Spec.Heap` for `mkEmpty 0` followed by `k`
allocating pushes (one `Spec.alloc (.array xs_{i+1})` per push). -/
def specPushSeqBytes : Nat → Nat
  | 0 => 48
  | k + 1 => specPushSeqBytes k + (48 + 8 * (k + 1))

private theorem wasmPushCap_ge (k : Nat) : k ≤ wasmPushCap k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [wasmPushCap]
    split <;> omega

private theorem wasmPushSeqBytes_le_invariant (k : Nat) :
    wasmPushSeqBytes k ≤ 32 + 20 * wasmPushCap k := by
  induction k with
  | zero =>
    simp [wasmPushSeqBytes, wasmPushCap, arrayAllocBytes, align8, headerBytes, objectSlotBytes, target]
  | succ k ih =>
    simp only [wasmPushSeqBytes, wasmPushCap]
    split
    · omega
    · have hEq : arrayAllocBytes (2 * (wasmPushCap k + 1)) = 32 + 8 * (wasmPushCap k + 1) := by
        simpa [headerBytes] using arrayAllocBytes_eq_of_even (wasmPushCap k + 1)
      rw [hEq]; omega

private theorem wasmPushCap_le_double (k : Nat) :
    wasmPushCap k ≤ 2 * k := by
  induction k with
  | zero => simp [wasmPushCap]
  | succ k ih =>
    simp only [wasmPushCap]
    split
    · omega
    · have hGe := wasmPushCap_ge k
      omega

/-- **Amortized Linear Zero-Reuse Bound (`wasmPushSeqBytes k ≤ 32 + 40 * k`):**
Starting from `Array.mkEmpty 0`, `k` exclusive pushes under `ResidentArray`'s `2 * (cap + 1)`
doubling schedule allocate strictly linear cumulative Wasm bytes (`≤ 32 + 40 * k`, even assuming
ZERO free-list reuse!). -/
theorem wasmPushSeqBytes_le_linear (k : Nat) :
    wasmPushSeqBytes k ≤ 32 + 40 * k := by
  have h1 := wasmPushSeqBytes_le_invariant k
  have h2 := wasmPushCap_le_double k
  omega

/-- **Cumulative Zero-Reuse Headroom Theorem (`wasmPushSeqBytes k ≤ specPushSeqBytes k`):**
For EVERY `k : Nat`, the total Wasm bytes allocated across `Array.mkEmpty 0` followed by `k`
exclusive `Array.push` calls (with ZERO free-list reuse) is bounded by the cumulative
`Contract.objectBytes` charged by `Spec.Heap` (`48 + ∑_{i=1}^{k} (48 + 8i)`). -/
theorem wasmPushSeqBytes_le_specPushSeqBytes (k : Nat) :
    wasmPushSeqBytes k ≤ specPushSeqBytes k := by
  induction k with
  | zero =>
    simp [wasmPushSeqBytes, specPushSeqBytes, arrayAllocBytes, align8, headerBytes, objectSlotBytes, target]
  | succ k ih =>
    simp only [wasmPushSeqBytes, specPushSeqBytes]
    split
    · omega
    · have hGe := wasmPushCap_ge k
      have hCapEq : wasmPushCap k = k := by omega
      rw [hCapEq]
      have hEq : arrayAllocBytes (2 * (k + 1)) = 32 + 8 * (k + 1) := by
        simpa [headerBytes] using arrayAllocBytes_eq_of_even (k + 1)
      rw [hEq]; omega

/-- **`ArrayWriteHost` Design Witness #1 (Shared Empty `Array.pop` Allocates 32 Bytes):**
On a shared empty array (`hdr.refCount ≠ 1`, `hdr.aux1 = 0`), `popTrustedFn` DOES NOT return
the input cell `a`; it calls `ResidentAllocator.allocateName` for `arrayAllocBytes 0 = 32`
bytes, initializes a fresh empty array header at `dst`, consumes `a`'s shared reference, and
returns `dst`!
Therefore, `ArrayWriteHost` MUST perform `Spec.alloc h (.array #[])` (charging `objectBytes (.array #[]) = 48 ≥ 32`)
on shared `Array.pop` rather than returning the input cell at 0 charge. -/
theorem pop_shared_empty_allocates_32_witness {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a dst e0 : UInt32} {hdr : Header} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hAdapt : FirTalos.function sm popTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hValid : hdr.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdr.refCount)
    (hEmpty : hdr.aux1 = 0)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1 32 dst)
    (hPages1 : 0 < b1.mem.pages)
    (hHdrStill : HeaderAt (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
        ResidentArray.arrayMarker 0 0 32) a hdr) :
    arrayAllocBytes 0 = 32 ∧
    32 ≤ objectBytes (.array #[]) ∧
    Wasm.TerminatesWith {} n idx b ([.i32 a, .i32 e0] ++ tail)
      (fun st' out =>
        st' = consumeSharedStore
          { b1 with mem := (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
              ResidentArray.arrayMarker 0 0 32) } a hdr ∧
        out = .i32 dst :: tail) := by
  refine ⟨rfl, by simp [objectBytes, headerBytes], ?_⟩
  have hSub0 : hdr.aux1.toNat - 1 = 0 := by simp [hEmpty]
  have hAB0 : arrayAllocBytes (hdr.aux1.toNat - 1) = 32 := by rw [hSub0]; rfl
  refine popTrusted_runs_shared_ok
    (Inv := fun _ s => s = { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker 0 0 32) dst 0 32 )})
    (Post := fun st' => st' = consumeSharedStore
      { b1 with mem := (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker 0 0 32) } a hdr)
    hClosed hOomCall hAllocCall hIncCall hAdapt hFound hHdr hShared
    (by rw [hAB0]; decide)
    (by simpa [hAB0] using hAllocRun)
    (by simp [hEmpty, ArrayTail.afterUsedSlots, ContainerTail.zeroTailFill,
      arrayAllocBytes, headerBytes, Wasm.Mem.fill_zero])
    (fun k _ hk => by rw [hSub0] at hk; exact absurd hk (Nat.not_lt_zero _))
    (fun sFin hEq => by
      change sFin = { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
          ResidentArray.arrayMarker 0 0 32) dst 0 32 )} at hEq
      subst sFin
      have hNoTail : ArrayTail.afterUsedSlots
          (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
            ResidentArray.arrayMarker 0 0 32) dst 0 32 =
          writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code
            ResidentArray.arrayMarker 0 0 32 := by
        simp [ArrayTail.afterUsedSlots, ContainerTail.zeroTailFill, headerBytes,
          Wasm.Mem.fill_zero]
      refine ⟨hdr, ?_, hValid, ?_, ?_⟩
      · rw [hNoTail]
        exact hHdrStill
      · rw [ArrayTail.afterUsedSlots_pages, writeHeader32Aux2_pages]
        exact hPages1
      · simp [hNoTail])

/-- **`ArrayWriteHost` Design Witness #2 (Shared Same-Index `Array.swap` Still Allocates):**
On a shared array (`hdr.refCount ≠ 1`) even when `i = j`, `swapTrustedFn` allocates a fresh
block `dst` of `arrayAllocBytes hdr.aux1.toNat` bytes, copies/retains all elements, consumes
`a`'s shared reference, runs `swapElementsFn dst i i`, and returns `dst`!
Therefore, `ArrayWriteHost` should allocate a fresh cell on shared `Array.swap` even when `i = j`
(charging `objectBytes (.array xs) ≥ arrayAllocBytes xs.size`). -/
theorem swap_shared_same_index_allocates_witness {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx incIdx swapElemIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {a dst : UInt32} {hdr : Header}
    {i : Nat} {hi : i ≤ maxImmediatePayload} {e0 p1 p2 : UInt32} {tail : List Wasm.Value}
    {Inv : Nat → Wasm.Store Unit → Prop} {Post : Wasm.Store Unit → Prop}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hIncCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (hSwapCall : FirTalos.callIndex? sm (.declaration ResidentArray.swapElementsName) = some swapElemIdx)
    (hAdapt : FirTalos.function sm swapTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hHdr : HeaderAt b.mem a hdr)
    (hShared : hdr.refCount ≠ 1)
    (hFits : arrayAllocBytes hdr.aux1.toNat < UInt32.size)
    (hAllocRun : ArrayAllocationRun n allocIdx b b1
      (arrayAllocBytes hdr.aux1.toNat) dst)
    (hInv0 : Inv 0 { b1 with mem := (ArrayTail.afterUsedSlots
        (writeHeader32Aux2 b1.mem dst ObjectKind.opaque.code ResidentArray.arrayMarker
          hdr.aux1 hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)))
        dst hdr.aux1 (UInt32.ofNat (arrayAllocBytes hdr.aux1.toNat)) )})
    (hIncStep : ∀ k s, k < hdr.aux1.toNat → Inv k s →
      let srcK := a + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let dstK := dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
      let elem := s.mem.read32 srcK
      srcK.toNat + 4 ≤ s.mem.pages * wasmPageBytes ∧
      ∃ s1,
        Wasm.TerminatesWith {} n incIdx s [.i32 elem] (fun next vs => next = s1 ∧ vs = []) ∧
        dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
        Inv (k + 1) { s1 with mem := s1.mem.write32 dstK elem })
    (hAfterCopy : ∀ sFin, Inv hdr.aux1.toNat sFin →
      ∃ hdrA bPost,
        HeaderAt sFin.mem a hdrA ∧
        (hdrA.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdrA.refCount) ∧
        Wasm.TerminatesWith {} n swapElemIdx (consumeSharedStore sFin a hdrA)
          [.i32 (UInt32.ofNat i), .i32 (UInt32.ofNat i), .i32 dst]
          (fun next vs => next = bPost ∧ vs = []) ∧
        0 < bPost.mem.pages ∧ Post bPost) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 p2, .i32 p1,
        .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
        .i32 (UInt32.ofNat (Word32.encodeImmediate i hi).value),
        .i32 a, .i32 e0] ++ tail)
      (fun st' out => Post st' ∧ out = .i32 dst :: tail) :=
  swapTrusted_runs_shared_ok hClosed hOomCall hAllocCall hIncCall hSwapCall hAdapt hFound
    hHdr hShared hFits hAllocRun hInv0 hIncStep hAfterCopy

end HeadroomAudit

end FirTalos.Binary.LinkerArrayWriteFull
